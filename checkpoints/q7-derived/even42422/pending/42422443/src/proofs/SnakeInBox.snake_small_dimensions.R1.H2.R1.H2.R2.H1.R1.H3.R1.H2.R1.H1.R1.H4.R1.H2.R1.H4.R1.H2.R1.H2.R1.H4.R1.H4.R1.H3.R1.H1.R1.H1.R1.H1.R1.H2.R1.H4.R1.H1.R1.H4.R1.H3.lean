import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s40488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846250171) (lf 129752305074196) (lf 57349)) (node (lf 122606218043535) (lf 878294296783290396) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064438813) (lf 9298194926834138529820) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 990900781685899334) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 9740061028098481635332) (lf 3260675) (lf 8781532974780047196196) (lf 9740061028098481635332)) (node (lf 3154452519) (lf 963877534184423468) (lf 3154452519) (lf 3154452519)) (node (lf 680003) (lf 7084360466799689891884) (lf 680003) (lf 680003)) (node (lf 134706081079493) (lf 8781343808202534502408) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7748434236364146507923) (lf 3178801) (lf 13288210502) (lf 7748434236364146507923)) (node (lf 130303739076749) (lf 1035945575126450262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695939) (lf 891811141637423112) (lf 1695939) (lf 1695939)) (node (lf 1925227) (lf 8117306059743079727116) (lf 1925227) (lf 1925227))) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 516153) (lf 8486258964412544385052) (lf 516153) (lf 516153)) (node (lf 9003002017000365523092) (lf 1044933530176258074) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 108861181181966) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335431) (lf 139105067180221) (lf 7305757414586021543962) (lf 1335431)) (node (lf 6510092317) (lf 1035935127148740636) (lf 6510092317) (lf 6510092317)) (node (lf 106115557187741) (lf 9297942726354516951070) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699579551) (lf 135804450734160) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 110512261243017) (lf 3195149) (lf 8707863092075386617892) (lf 110512261243017)) (node (lf 2751782921) (lf 1144021519413788718) (lf 2751782921) (lf 2751782921)) (node (lf 1026930679425286276) (lf 8412670155297269645356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608643271) (lf 891787498379329544) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 99516339626131) (lf 3326269) (lf 8707908146763358076998) (lf 99516339626131)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 135799081926668) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 8560181039900245147660) (lf 7315693613) (lf 7315693613))) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (node (lf 2023615) (lf 9371720694350722990108) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 11006271524) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 8707854072781503954958) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630618117) (lf 14093884496544902398014) (lf 8117459189826991996954) (lf 4630618117)) (node (lf 1017911383462019235) (lf 963877533244899358) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905971869) (lf 7084360464600666636328) (lf 139100905971869) (lf 139100905971869)) (node (lf 106993846205060452603936802) (lf 16577790056) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1215997190170861574) (lf 3277077) (lf 129754989428796) (lf 1215997190170861574)) (node (lf 1044928033423917192) (lf 1026927929907249210) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 9298276001523035996206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032807) (lf 130851011411976) (lf 8121032807) (lf 8121032807))) (node (node (lf 2080579607) (lf 3244363) (lf 1071986461069115472) (lf 2080579607)) (node (lf 532521) (lf 7084324427007554584600) (lf 532521) (lf 532521)) (node (lf 5704933395) (lf 98415820800014) (lf 5704933395) (lf 5704933395)) (node (lf 8523735087) (lf 6051198666989325418510) (lf 8523735087) (lf 8523735087))) (node (node (lf 51131384569869) (lf 3219847) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622761) (lf 9297969746852769595420) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 1044938474622779443) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 7305649324896429572116) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1543577607) (lf 17114603713) (lf 8560280126788628873242) (lf 1543577607)) (node (lf 125906229436579) (lf 954870334661230632) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575599) (lf 9150539916047970631720) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280612) (lf 1112519965414375528) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1163404) (lf 3178785) (lf 1071964470836330564) (lf 1163404)) (node (lf 3020201997) (lf 963880284506996808) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 8412724220483030745172) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835916005) (lf 666609716033650700) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1253401) (lf 3359063) (lf 8707908159957497610334) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 7084261378811794538524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 1044933529773604884) (lf 64327135043605) (lf 64327135043605)) (node (lf 7315726417) (lf 8781343811501069385742) (lf 7315726417) (lf 7315726417))) (node (node (lf 1302559) (lf 878294296514854936) (lf 1302559) (lf 1302559)) (node (lf 138001528627387) (lf 8412616103305648078876) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890978005) (lf 990899682174271556) (lf 123709890978005) (lf 123709890978005)) (node (lf 1693419988264484920) (lf 8560172037099036901396) (lf 1693419988264484920) (lf 1693419988264484920))))) (node (node (node (node (lf 286727) (lf 68727732019293) (lf 8781641052375011262484) (lf 286727)) (node (lf 999903581552459926) (lf 878300893853155356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738221977629) (lf 6346436652957855711262) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364353055) (lf 999907976914124870) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 9740205152083657170948) (lf 3547567) (lf 8191246171619522560036) (lf 9740205152083657170948)) (node (lf 11342766243) (lf 1116999921515298860) (lf 11342766243) (lf 11342766243)) (node (lf 1728707) (lf 7822257251347178405932) (lf 1728707) (lf 1728707)) (node (lf 9003074085041039229124) (lf 90169080578056) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 46732801122323) (lf 3391797) (lf 1071965570347958342) (lf 46732801122323)) (node (lf 129753983254668) (lf 1026943873429831776) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794243) (lf 12013600776) (lf 1794243) (lf 1794243)) (node (lf 909419) (lf 7305757406889440149516) (lf 909419) (lf 909419))) (node (node (lf 10404369013426501148690) (lf 3457381) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 516119) (lf 6420241642551826022428) (lf 516119) (lf 516119)) (node (lf 52232641372183) (lf 1112519960179884058) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 9530114062) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597579) (lf 16980549821) (lf 8707709964190497603610) (lf 1597579)) (node (lf 1297089473536049180) (lf 1135014318951071772) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 139100906021045) (lf 9298194927933650157598) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161129118) (lf 135804584968272) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1269899) (lf 3326221) (lf 8117450201319434911804) (lf 1269899)) (node (lf 57727112224777) (lf 954870335466537012) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 8412679162496524402732) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526599) (lf 8560181037701221892104) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108525703317) (lf 3195205) (lf 14898937936) (lf 117108525703317)) (node (lf 130853629116558) (lf 6198808653873847435288) (lf 130853629116558) (lf 130853629116558)) (node (lf 7449731087) (lf 16577036300) (lf 7449731087) (lf 7449731087)) (node (lf 130307900350637) (lf 1044912086343876620) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 33537051025421) (lf 3473779) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 7379481341585722294300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 1044925280483172388) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 8781695092272004923406) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9463472261) (lf 17114816703) (lf 8781541976481743814682) (lf 9463472261)) (node (lf 55528894308389) (lf 1116999920575774750) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401632412) (lf 7822257249148155150376) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772442787) (lf 16577822828) (lf 15772442787) (lf 15772442787))) (node (node (lf 9961593105864873598982) (lf 3375385) (lf 8781695117560772362300) (lf 9961593105864873598982)) (node (lf 3959791651) (lf 1135014320964337722) (lf 3959791651) (lf 3959791651)) (node (lf 44535120453701) (lf 8412580087702768582708) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500754985) (lf 8707908112678497615880) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5838659591) (lf 3178833) (lf 130856648556636) (lf 5838659591)) (node (lf 483379) (lf 9150359763266782461976) (lf 483379) (lf 483379)) (node (lf 14698586323) (lf 1062947927880466446) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983758) (lf 81373390077966) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 103914386186381) (lf 3441021) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 8264979100320919928860) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 1071960077420576828) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 8707601874500905631764) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4764917767) (lf 16711950529) (lf 8781650062872800903194) (lf 4764917767)) (node (lf 125906229469349) (lf 1035935127954047016) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 8486529186987256873000) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 639585919246123016) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1543675923) (lf 3178789) (lf 129755526299716) (lf 1543675923)) (node (lf 7315234829) (lf 1117002671837872200) (lf 7315234829) (lf 7315234829)) (node (lf 110514207752328) (lf 9298185957018279116896) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835915945) (lf 6936669403027247153164) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10330428896601853558792) (lf 3539287) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447573) (lf 9150296715071022415900) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509764628) (lf 1071938083161489428) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1657385143260479568) (lf 8707601871202370748430) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 6375596059) (lf 864774700667502616) (lf 6375596059) (lf 6375596059)) (node (lf 1126004373065261234) (lf 8412670146501176623132) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890928797) (lf 1044942872669356083) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056315) (lf 108861583835156) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 548899) (lf 14020088513050675347516) (lf 8707908119275567382548) (lf 548899)) (node (lf 2080612377) (lf 900805696709787676) (lf 2080612377) (lf 2080612377)) (node (lf 68723570810925) (lf 6420241643651337650206) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658223678075989245982) (lf 1071965574978715718) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 92919001325703) (lf 3522823) (lf 999889283538616356) (lf 92919001325703)) (node (lf 11745419427) (lf 878300895061114926) (lf 11745419427) (lf 11745419427)) (node (lf 46734143692805) (lf 8265006130714777223212) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003074083391570215076) (lf 8560136001704948105224) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 46732801187861) (lf 3408183) (lf 129755660517446) (lf 46732801187861)) (node (lf 1433647) (lf 1144037463741677664) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 1112516660436992008) (lf 1925259) (lf 1925259)) (node (lf 15906726115) (lf 8781496932788888633356) (lf 15906726115) (lf 15906726115))) (node (node (lf 8043492070650799079562) (lf 3457383) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515687) (lf 7379472334386467536924) (lf 1515687) (lf 1515687)) (node (lf 122609976631447) (lf 882803944261713956) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 1062927584633421838) (lf 2056371) (lf 2056371)))) (node (node (node (lf 7158066364012550996100) (lf 139104664527069) (lf 107762474844186) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 783713205909569566) (lf 2617548835) (lf 2617548835)) (node (lf 106115557138605) (lf 6862963506918730334248) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051153) (lf 135805524607056) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 147337511141389) (lf 3260687) (lf 8117459208518689669180) (lf 147337511141389)) (node (lf 128104447402149) (lf 1035935128759353396) (lf 128104447402149) (lf 128104447402149)) (node (lf 98530627489893313900199942) (lf 9150611975841031946284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 999873890375827464) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136348821) (lf 3342661) (lf 999920069864292432) (lf 117110136348821)) (node (lf 3154485289) (lf 9297861658262689251352) (lf 3154485289) (lf 3154485289)) (node (lf 16040845519) (lf 1112516660705427468) (lf 16040845519) (lf 16040845519)) (node (lf 130307833233580) (lf 127552744914956) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 4093878293) (lf 3375481) (lf 4093878293) (lf 4093878293)) (node (lf 3825639449) (lf 8412499009715336232988) (lf 3825639449) (lf 3825639449)) (node (lf 6107586587) (lf 1071955128611618852) (lf 6107586587) (lf 6107586587)) (node (lf 16980582645) (lf 7231817312605183361044) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 10000375941) (lf 140204578824415) (lf 1044919782925271066) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 774711499381112872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592315) (lf 7822320299542938452008) (lf 4362592315) (lf 4362592315)) (node (lf 55531981545509) (lf 1044956071842349148) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11745353871) (lf 3162395) (lf 8191246189211708604484) (lf 11745353871)) (node (lf 1342130966965354530) (lf 1008911878976176192) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 44535120453641) (lf 9298023806540972556346) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258153) (lf 78074720927756) (lf 7047258153) (lf 7047258153))) (node (node (lf 10268893319) (lf 3293521) (lf 129757942218856) (lf 10268893319)) (node (lf 1532083) (lf 9371810764144247308312) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 882803943187972116) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712428351662) (lf 8707529813608332689422) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 121506572181645) (lf 3383707) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622809) (lf 9297996768450533867548) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 891820486345408580) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089207) (lf 8117414150532183326740) (lf 2089207) (lf 2089207)))) (node (node (node (lf 10134560903) (lf 139654621561024) (lf 7305757420083579682852) (lf 10134560903)) (node (lf 125906229436549) (lf 783720902490964012) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 9372080988917983051816) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 666607517010395144) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5570256915) (lf 3326245) (lf 8707854102468317904964) (lf 5570256915)) (node (lf 4094009357) (lf 1026937276360065108) (lf 4094009357) (lf 4094009357)) (node (lf 127556839309448) (lf 135802302988339) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108474212521) (lf 84671790792716) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84122707067016) (lf 3277149) (lf 84122707067016) (lf 84122707067016)) (node (lf 134702859460757) (lf 6420223628153316507676) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 882803943590625306) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007715) (lf 7305793436785970806798) (lf 1007715) (lf 1007715))) (node (node (lf 6375858207) (lf 1008889888743620632) (lf 6375858207) (lf 6375858207)) (node (lf 1548349) (lf 9371909845535072895004) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329564) (lf 1062957276212330564) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8523833403) (lf 9932767252) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1204357) (lf 16980599021) (lf 738675006653104154) (lf 1204357)) (node (lf 6509813785) (lf 963877533110681628) (lf 6509813785) (lf 6509813785)) (node (lf 95509714830349899919622172) (lf 8412490003615593103390) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025097375) (lf 974928) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 92919001325701) (lf 3260681) (lf 122056797306916) (lf 92919001325701)) (node (lf 15503515783) (lf 1026927929101942830) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 8265042159511796252716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808365639) (lf 8117450172732132589576) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 83418980840616371454885892) (lf 3178813) (lf 8781641079862801956934) (lf 83418980840616371454885892)) (node (lf 909359) (lf 1144039662764933220) (lf 909359) (lf 909359)) (node (lf 6376005711) (lf 806234502648332300) (lf 6376005711) (lf 6376005711)) (node (lf 1126030764565946594) (lf 8560172032700990390284) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 8412490002516081475612) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951382) (lf 1112497970618089508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056518695862450) (lf 127552879132686) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 2483101701) (lf 9335178535360133824700) (lf 8707745992987516633114) (lf 2483101701)) (node (lf 811043) (lf 864777999202385950) (lf 811043) (lf 811043)) (node (lf 139101174472877) (lf 8264916056523206393896) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101321437) (lf 14764925020) (lf 15101321437) (lf 15101321437))) (node (node (lf 11611119757) (lf 3490067) (lf 12617121852) (lf 11611119757)) (node (lf 128104447385737) (lf 878307492936286266) (lf 128104447385737) (lf 128104447385737)) (node (lf 127007083520135) (lf 7084387489496965791790) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274597) (lf 120955406614536) (lf 7047274597) (lf 7047274597))) (node (node (lf 7822230218758660702340) (lf 3342663) (lf 1044957166320730192) (lf 7822230218758660702340)) (node (lf 532527) (lf 9150341748868272947224) (lf 532527) (lf 532527)) (node (lf 6510223439) (lf 846775145766289422) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 8707854071681992327180) (lf 1957999) (lf 1957999))) (node (node (lf 6241624093) (lf 3473785) (lf 6241624093) (lf 6241624093)) (node (lf 3825541145) (lf 9371729701549977747484) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 12617932860) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 8191048004439824875540) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221666949) (lf 17114833121) (lf 122056126218266) (lf 13221666949)) (node (lf 99517145063587) (lf 878300894658461736) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 9150485872852442087464) (lf 8523341883) (lf 8523341883)) (node (lf 64328745918533) (lf 1062971569863491678) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9597722761) (lf 3293467) (lf 990899676335702084) (lf 9597722761)) (node (lf 499757) (lf 1116999922857476160) (lf 499757) (lf 499757)) (node (lf 57729259970569) (lf 8486529204579442917448) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 5682263784414951669772) (lf 8121032777) (lf 8121032777))) (node (node (lf 10671546503) (lf 3375445) (lf 8707863122861712195676) (lf 10671546503)) (node (lf 33538930286629) (lf 6346391615862070296604) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995624981) (lf 98416223453204) (lf 51132995624981) (lf 51132995624981)) (node (lf 909421) (lf 84671925010446) (lf 909421) (lf 909421))) (node (node (lf 990878240020267148) (lf 878287699444989976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124059) (lf 8265006121918684200988) (lf 4094124059) (lf 4094124059)) (node (lf 105181121531399715726983196) (lf 13153894451) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1693419988264583272) (lf 882786896194338836) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 13355835527) (lf 3195139) (lf 882795692287361060) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 878304193461829676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 7379481350381815316524) (lf 12953559225) (lf 12953559225)) (node (lf 130307766132901) (lf 8781316786604770230280) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161191059) (lf 3244331) (lf 8781650085962545086532) (lf 14161191059)) (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 745539) (lf 738665109102297096) (lf 745539) (lf 745539)) (node (lf 1049465172316979368) (lf 6936714439023520940044) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1269787) (lf 3211615) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 7379454319987958022172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 135800021450778) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 679987) (lf 8191237152325639897102) (lf 679987) (lf 679987))) (node (node (lf 122606218076311) (lf 1116999920173121560) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311931) (lf 9150611967044938924060) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 108863664291910) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 1062930883168305172) (lf 16980599003) (lf 16980599003)))))) (node (node (node (node (node (lf 155653) (lf 16846119099) (lf 130851816718356) (lf 155653)) (node (lf 122608365592719) (lf 774704907143184412) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860077) (lf 9298275991627431346204) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 1112510067527876678) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 9740205143286557491204) (lf 3318163) (lf 891802891542118436) (lf 9740205143286557491204)) (node (lf 6912548903) (lf 1008913530458210348) (lf 6912548903) (lf 6912548903)) (node (lf 811075) (lf 8264952087519248678956) (lf 811075) (lf 811075)) (node (lf 134706081079461) (lf 6936714436824497684488) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1220629) (lf 3211569) (lf 990900775847329862) (lf 1220629)) (node (lf 130304812884109) (lf 1117010368419266646) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794255) (lf 1112497968739041288) (lf 1794255) (lf 1794255)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939))) (node (node (lf 10404368998033204142098) (lf 3309923) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 516147) (lf 9150341751067296202780) (lf 516147) (lf 516147)) (node (lf 1098999269653250196) (lf 1062947928685772826) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007251) (lf 8191246159524894654478) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597575) (lf 139105067049149) (lf 103364428267546) (lf 1597575)) (node (lf 6510092313) (lf 1116978478823964700) (lf 6510092313) (lf 6510092313)) (node (lf 139101174472891) (lf 7084387480700872769566) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161194702) (lf 122052099571763) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7379454317793297612932) (lf 3244301) (lf 8781650068370359042084) (lf 7379454317793297612932)) (node (lf 3825541157) (lf 878304193998700596) (lf 3825541157) (lf 3825541157)) (node (lf 8412670170696942895236) (lf 9150539918246993887276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777095) (lf 108860778528776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117108525670547) (lf 3350935) (lf 8781695123058330501190) (lf 117108525670547)) (node (lf 131404458745999) (lf 1144050657881211000) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 9395658764) (lf 5302181903) (lf 5302181903)) (node (lf 8389500973) (lf 8707754992490189996044) (lf 8389500973) (lf 8389500973))) (node (node (lf 15944730714125) (lf 3359091) (lf 15944730714125) (lf 15944730714125)) (node (lf 1368215) (lf 6641611578635998052380) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 12013830180) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 8560289127390813863950) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 2483200005) (lf 14093884494345342271550) (lf 8191246166121964421146) (lf 2483200005)) (node (lf 1351717) (lf 1008893187278503966) (lf 1351717) (lf 1351717)) (node (lf 139100905906333) (lf 7379508369780556333096) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 15838576691) (lf 15504023779) (lf 15504023779))) (node (node (lf 1216014782356905990) (lf 3293461) (lf 130854501072956) (lf 1216014782356905990)) (node (lf 1044936279962468488) (lf 1035935129162006586) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486466154191170060422) (lf 9372080992216517935150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274569) (lf 8560280116893024223240) (lf 7047274569) (lf 7047274569))) (node (node (lf 5838675991) (lf 3260747) (lf 122060555403356) (lf 5838675991)) (node (lf 1369129474180087848) (lf 7822194189957278826520) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 5839151123) (lf 9529876494) (lf 5839151123) (lf 5839151123)) (node (lf 69826438291503) (lf 6936642382528994508814) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86322065875085) (lf 3375485) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622745) (lf 7084387479601361141788) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 1044938479656304700) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 738671708118220820) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617319431) (lf 16980582625) (lf 8707854079378573721626) (lf 2617319431)) (node (lf 99517413531813) (lf 963877533915988008) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 9298113868637915480104) (lf 12953575583) (lf 12953575583)) (node (lf 107598382910851810972958756) (lf 1112519965682810988) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1163400) (lf 3211553) (lf 120959433146436) (lf 1163400)) (node (lf 7315234853) (lf 1008916280780783688) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 9298185950421209350228) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659657) (lf 81373255860236) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1677910037) (lf 3408215) (lf 8781695136252470034526) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 7822131141761518780444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 1062947928283119636) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 893033) (lf 7305649321597894688782) (lf 893033) (lf 893033))) (node (node (lf 2080595991) (lf 878296495538143256) (lf 2080595991) (lf 2080595991)) (node (lf 138001394393243) (lf 8486403079600620503068) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766869) (lf 1112510067393658948) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114409) (lf 8707745989688981749780) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 548871) (lf 68727329235005) (lf 8560289130689348747284) (lf 548871)) (node (lf 999903581552459918) (lf 837755301926486044) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723839311925) (lf 6420223629252828135454) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664186958) (lf 1044943977214443590) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 10268778631) (lf 3358983) (lf 8707755005684329529380) (lf 10268778631)) (node (lf 11745435815) (lf 1135001673426501676) (lf 11745435815) (lf 11745435815)) (node (lf 1859779) (lf 8264979109117012951084) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229092) (lf 8117306057544056471560) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 29139004497941) (lf 3473717) (lf 120959567364166) (lf 29139004497941)) (node (lf 129754989961356) (lf 1035951072684589152) (lf 129754989961356) (lf 129754989961356)) (node (lf 1925315) (lf 990890333439754248) (lf 1925315) (lf 1925315)) (node (lf 876643) (lf 103363488743436) (lf 876643) (lf 876643))) (node (node (lf 102815008792731) (lf 3359079) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 6641602571436743295004) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 846766893926080548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023635) (lf 990869989521752078) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335443) (lf 16980484317) (lf 8781496940485470027802) (lf 1335443)) (node (lf 1297089473536049176) (lf 1144021518205829148) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 103916399599773) (lf 9372080983420424912926) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918370892693662) (lf 127555362160720) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1155085) (lf 3162383) (lf 8560172059089269456956) (lf 1155085)) (node (lf 7046766601) (lf 963877534721294388) (lf 7046766601) (lf 7046766601)) (node (lf 56630687899719) (lf 8412724198492798189612) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 8707754990291166740488) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 99516071190661) (lf 3227973) (lf 15570108496) (lf 99516071190661)) (node (lf 130854635823246) (lf 7084252369413516525592) (lf 130854635823246) (lf 130854635823246)) (node (lf 14966972615) (lf 1112510063635562508) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639725) (lf 1062926485121794060) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51129237069837) (lf 3506547) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 7822203199355556839452) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 1044933530847346724) (lf 6376087635) (lf 6376087635)) (node (lf 7852564565) (lf 8781713106670514438158) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 10000343173) (lf 17114718431) (lf 10335420442) (lf 10000343173)) (node (lf 55528894341157) (lf 1135014319085289502) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298010295745849426076) (lf 8412553059507934543912) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8634112179769926238370) (lf 15973376110) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10671480967) (lf 3408153) (lf 891820483728162884) (lf 10671480967)) (node (lf 1342104577880981538) (lf 900827140743299136) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273269289) (lf 8781695088973470040072) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 84023517438318590189256710) (lf 3211601) (lf 127558247841886) (lf 84023517438318590189256710)) (node (lf 417827) (lf 9297933715856727310360) (lf 417827) (lf 417827)) (node (lf 14295916691) (lf 806229005626982420) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 8117234003248553295886) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 121506572230797) (lf 3473789) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 8412553052910864777244) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 1112519962461585468) (lf 68725718605909) (lf 68725718605909)) (node (lf 974951) (lf 8781388850795878055956) (lf 974951) (lf 974951)))) (node (node (node (lf 4765048839) (lf 139654890193120) (lf 8707908122574102265882) (lf 4765048839)) (node (lf 125905424130181) (lf 1116999921246863400) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325179) (lf 9150611973642008690728) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425541) (lf 78074452492296) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1812111379) (lf 3195173) (lf 130855037943876) (lf 1812111379)) (node (lf 4094009381) (lf 1135017070347386952) (lf 4094009381) (lf 4094009381)) (node (lf 1044945627757707400) (lf 9150621013826612281444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 7231817308207136849932) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 84122774184073) (lf 3178845) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 9297870667660967264284) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 738675004706947098) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007733) (lf 103363622961166) (lf 1007733) (lf 1007733))) (node (node (lf 2080563215) (lf 878307490654584856) (lf 2080563215) (lf 2080563215)) (node (lf 9224227824150620029082) (lf 9150539909450900865052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 1044942877702815812) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523849851) (lf 8117459186528457113620) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 9518817198302440767492) (lf 14020088513050675216444) (lf 8781695095570539806740) (lf 9518817198302440767492)) (node (lf 4362330141) (lf 900827138327379996) (lf 4362330141) (lf 4362330141)) (node (lf 68723570810909) (lf 6862963501421172195358) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025195735) (lf 1112519963132674118) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 110511187370119) (lf 3178761) (lf 1062939679261327396) (lf 110511187370119)) (node (lf 15503515811) (lf 878307492130979886) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910847266882) (lf 8412580083304722071596) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9003074085041038983332) (lf 7305793433487435923464) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83417800140907063963435012) (lf 3522871) (lf 130855172161606) (lf 83417800140907063963435012)) (node (lf 385063) (lf 1035953271707844708) (lf 385063) (lf 385063)) (node (lf 1053962173398139018) (lf 1062947927477813256) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 16846266603) (lf 882782498147827724) (lf 16846266603) (lf 16846266603))) (node (node (lf 8043618172539944263818) (lf 3506535) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515671) (lf 7822194192156302082076) (lf 1515671) (lf 1515671)) (node (lf 118211661586583) (lf 1112496871106445348) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 1071934784022380558) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1089541) (lf 139104664527037) (lf 8117450182627737239578) (lf 1089541)) (node (lf 303139) (lf 878297595452440606) (lf 303139) (lf 303139)) (node (lf 106115557138589) (lf 7084324435803647606824) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338141) (lf 135805658841168) (lf 6510338141) (lf 6510338141))) (node (node (lf 1206988891270258692) (lf 3293455) (lf 8560181066288524214332) (lf 1206988891270258692)) (node (lf 128104447402121) (lf 1116999922052169780) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217785703672605851654) (lf 9298185928430976794668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 1044909887320621064) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6641530511650192507012) (lf 3162439) (lf 1044956066809086032) (lf 6641530511650192507012)) (node (lf 385069) (lf 6346436649659320827928) (lf 385069) (lf 385069)) (node (lf 14966972559) (lf 806225706689396750) (lf 14966972559) (lf 14966972559)) (node (lf 138554371817644) (lf 129751768203276) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 6241361941) (lf 3408249) (lf 6241361941) (lf 6241361941)) (node (lf 8120639541) (lf 8486285986010308657180) (lf 8120639541) (lf 8120639541)) (node (lf 8255135771) (lf 882808893070671932) (lf 8255135771) (lf 8255135771)) (node (lf 16712114405) (lf 693635711844433940) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11074117765) (lf 140203773386943) (lf 1062934181703188506) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 878296496611885096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 8265042157312772997160) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971973) (lf 1112516666074136668) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 13892837519) (lf 3195163) (lf 8560181070686570725444) (lf 13892837519)) (node (lf 1342130966965370914) (lf 1008913531800387648) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 57729259986953) (lf 9298059835337991585850) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 8117206980551277395980) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14429659287) (lf 3342673) (lf 130857453863016) (lf 14429659287)) (node (lf 1466531) (lf 8412724187497681911832) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 1112496870032703508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 8781316789903305113614) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121508719730837) (lf 3408255) (lf 121508719730837) (lf 121508719730837)) (node (lf 9150449853405299277976) (lf 9371783744745506291740) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718556701) (lf 1112497972765573188) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023655) (lf 8560136008302017871892) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11208302727) (lf 138555109933248) (lf 103365099356196) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 878297596391964716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 6641611587432091074604) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 81372987424776) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 82814444134824463330082835) (lf 3457321) (lf 8781641078763290329156) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 1035944475614822484) (lf 7315365933) (lf 7315365933)) (node (lf 647235) (lf 129754385539180) (lf 647235) (lf 647235)) (node (lf 136904835670185) (lf 8117261023746805940236) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 101165338640532) (lf 3293533) (lf 101165338640532) (lf 101165338640532)) (node (lf 134702322458773) (lf 6641584557038233780252) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 891811142845382682) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007699) (lf 882783597659455502) (lf 1007699) (lf 1007699))) (node (node (lf 52228882915343) (lf 1008913529116033048) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026805) (lf 8412724189696705167388) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520860) (lf 1112518863486812228) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255266875) (lf 990873288056635412) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 1335429) (lf 16980599005) (lf 8707601877799440515098) (lf 1335429)) (node (lf 6510092319) (lf 1008892087766876188) (lf 6510092319) (lf 6510092319)) (node (lf 95509714830349899516968988) (lf 6862972508620426952734) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862815) (lf 2023504) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 11342651529) (lf 3293449) (lf 127554355527716) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 1035935128356700206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 8412616112101741101100) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 8560172030501967134728) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980840616371656237060) (lf 3195197) (lf 8560289158177139441734) (lf 83418980840616371656237060)) (node (lf 3154436111) (lf 1117019164512288870) (lf 3154436111) (lf 3154436111)) (node (lf 7449747535) (lf 1112492471449255948) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 8707745985290935238668) (lf 1941613) (lf 1941613))) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (node (lf 1466519) (lf 8486276978811053899804) (lf 1466519) (lf 1466519)) (node (lf 1108003719927611542) (lf 90165322604580) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 2089087) (lf 8781532969282489057306) (lf 4630585349)) (node (lf 11208532131) (lf 878307491057238046) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472861) (lf 7822203205952626606120) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101313244) (lf 16577691740) (lf 15101313244) (lf 15101313244))) (node (node (lf 95118293049477) (lf 3178773) (lf 120958896275516) (lf 95118293049477)) (node (lf 128105521160329) (lf 900827140340645946) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 7379562416274619760686) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500755045) (lf 122054918258696) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822230220957683957892) (lf 3375433) (lf 1071978764487606352) (lf 7822230220957683957892)) (node (lf 4362444841) (lf 6420241640352802766872) (lf 4362444841) (lf 4362444841)) (node (lf 6510223433) (lf 882803942785318926) (lf 6510223433) (lf 6510223433)) (node (lf 8523735147) (lf 8707863078881247084556) (lf 8523735147) (lf 8523735147))) (node (node (lf 33537050976269) (lf 3506553) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639529) (lf 6862999529118679597084) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 16577429564) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 8707556838504631844884) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221798021) (lf 17114833089) (lf 127553684439066) (lf 13221798021)) (node (lf 125905424130211) (lf 878304193193394216) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341871) (lf 9298059825442386935848) (lf 8523341871) (lf 8523341871)) (node (lf 59930162274341) (lf 1112518865231642718) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9530605704) (lf 3326235) (lf 999906875724660804) (lf 9530605704)) (node (lf 368653) (lf 1135014321366990912) (lf 368653) (lf 368653)) (node (lf 57729796874249) (lf 9150611991234194735176) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032745) (lf 6936642381429482881036) (lf 8121032745) (lf 8121032745))) (node (node (lf 14429708439) (lf 3391829) (lf 8707908158857985982556) (lf 14429708439)) (node (lf 33538930286613) (lf 6420178592157042720796) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 135799618797588) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449944145) (lf 8191048001141289992206) (lf 7449944145) (lf 7449944145))) (node (node (lf 990895282651873428) (lf 711652313336627224) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228341787) (lf 8412580074508629049372) (lf 4228341787) (lf 4228341787)) (node (lf 12839492374438441861148) (lf 13154803780) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 13872496543863466164280) (lf 107762072190996) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 107763145932836) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 878307491996762156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 7822203208151649861676) (lf 106115624304824) (lf 106115624304824)) (node (lf 134705812644037) (lf 7305604282303086018568) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403111059) (lf 3260715) (lf 8707908145663846449220) (lf 10403111059)) (node (lf 59927477723149) (lf 1144030866671910996) (lf 59927477723149) (lf 59927477723149)) (node (lf 876611) (lf 806234502379896840) (lf 876611) (lf 876611)) (node (lf 9150634525732254580904) (lf 7231862344203410636812) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 32437673631771) (lf 3277151) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 7822176177757792567324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 990876586591281178) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 111830139851395718072385586) (lf 8560172033800502018062) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014032031887) (lf 1135014318682636312) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504365) (lf 9298185919634883772444) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034775) (lf 13289021510) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980598971) (lf 1071938082557263892) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 286725) (lf 9372081034554964132026) (lf 8560280123490093989908) (lf 286725)) (node (lf 855771350710796430) (lf 878296495806578716) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570860061) (lf 9372062967922403770396) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451359) (lf 999907975236206643) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9740205152082650513412) (lf 3326211) (lf 108862657576996) (lf 9740205152082650513412)) (node (lf 6912532515) (lf 1026927928967725100) (lf 6912532515) (lf 6912532515)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 130307497435301) (lf 7305649318299359805448) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 29138736029715) (lf 3244337) (lf 999907975236288582) (lf 29138736029715)) (node (lf 103365704188044) (lf 1135024766928781398) (lf 103365704188044) (lf 103365704188044)) (node (lf 1925327) (lf 98415418146824) (lf 1925327) (lf 1925327)) (node (lf 893035) (lf 8707601870102859120652) (lf 893035) (lf 893035))) (node (node (lf 10404369013426501156891) (lf 3391845) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 417831) (lf 9297915703657241051164) (lf 417831) (lf 417831)) (node (lf 1761367) (lf 1112518860668239898) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 8707754993589701623822) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204363) (lf 16980549869) (lf 8117414153830718210074) (lf 1204363)) (node (lf 1297071879068287000) (lf 1116999920441557020) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 103916399665325) (lf 8412553054010376405022) (lf 103916399665325) (lf 103916399665325)) (node (lf 8265145767599913156766) (lf 122057803939920) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1155211) (lf 3260685) (lf 7305793462074738245692) (lf 1155211)) (node (lf 2751766537) (lf 878307492533633076) (lf 2751766537) (lf 2751766537)) (node (lf 1026937276495052932) (lf 9298113870836938735660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777063) (lf 8117459179931387346952) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117110136283283) (lf 3547567) (lf 8781713137456840015942) (lf 117110136283283)) (node (lf 104465350049934) (lf 1144052853146370172) (lf 104465350049934) (lf 104465350049934)) (node (lf 7449862223) (lf 12013633548) (lf 7449862223) (lf 7449862223)) (node (lf 13429788191944845590572) (lf 9395896332) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 33537051025429) (lf 3391859) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023591) (lf 6862972507520915324956) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 990882084149420068) (lf 6241869907) (lf 6241869907)) (node (lf 8389566565) (lf 8781650056275731136526) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630683653) (lf 17114816751) (lf 8560181047596826542106) (lf 4630683653)) (node (lf 29140078370853) (lf 1008913529518686238) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697964) (lf 7084387486198430908456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789603) (lf 15839158380) (lf 15369789603) (lf 15369789603))) (node (node (lf 1216014783430647814) (lf 3326229) (lf 8560280145480326545468) (lf 1216014783430647814)) (node (lf 1044936279962452104) (lf 1116999922454822970) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8486466157489704943750) (lf 7084387492795500675124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274537) (lf 8781641045777941495816) (lf 7047274537) (lf 7047274537))) (node (node (lf 5838659603) (lf 3293515) (lf 127558113624156) (lf 5838659603)) (node (lf 1466419) (lf 8264916047727113371672) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 990890333842407438) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773485231) (lf 7231790287708884205582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914386186389) (lf 3391869) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 7379535384781250838556) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 1112516663926652988) (lf 16846119067) (lf 16846119067)) (node (lf 9298276040562678857908) (lf 90169885884436) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4764803079) (lf 16980582593) (lf 8560289133987883630618) (lf 4764803079)) (node (lf 95119098552453) (lf 1008913530189774888) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 9371900844932887904296) (lf 17114341567) (lf 17114341567)) (node (lf 107598678058756990325784612) (lf 630578719991365640) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1147016) (lf 3277089) (lf 122058944790596) (lf 1147016)) (node (lf 4094009357) (lf 1026930679290298440) (lf 4094009357) (lf 4094009357)) (node (lf 128106595131529) (lf 9150621006130030886998) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608659625) (lf 8117234002149041668108) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1677893641) (lf 3473751) (lf 8781713150650979549278) (lf 1677893641)) (node (lf 93091568007182266614972436) (lf 7895918118056491204636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262509879316) (lf 1112518860265586708) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 893009) (lf 738668409583337486) (lf 893009) (lf 893009))) (node (node (lf 2080595983) (lf 878300893584719896) (lf 2080595983) (lf 2080595983)) (node (lf 138001528610971) (lf 9150485866255372320796) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733455517) (lf 999906881429028932) (lf 121510733455517) (lf 121510733455517)) (node (lf 16712016057) (lf 8781532965983954173972) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 286739) (lf 68726792364093) (lf 8707863083279293595668) (lf 286739)) (node (lf 999903581552427150) (lf 878304192388087836) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723839311917) (lf 6862945487022662680606) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 1112516664597741638) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 11342520455) (lf 3383707) (lf 11006509092) (lf 11342520455)) (node (lf 11342766215) (lf 1135014320024813612) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 9297996777246626889772) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 7305757404690416893960) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 46731190542357) (lf 3506485) (lf 122059079008326) (lf 46731190542357)) (node (lf 1062952877763625100) (lf 1117015865977405536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925339) (lf 999897532694511624) (lf 1925339) (lf 1925339)) (node (lf 1007723) (lf 8117414146134136815628) (lf 1007723) (lf 1007723))) (node (node (lf 120407194837147) (lf 3408231) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515699) (lf 6862963500321660567580) (lf 1515699) (lf 1515699)) (node (lf 12618104419007622332438) (lf 846775147242684452) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 999877188910710798) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597587) (lf 16980484285) (lf 7305793443383040573466) (lf 1597587)) (node (lf 1297089473536032792) (lf 878294296917508126) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 139100906021037) (lf 6420241649148895789096) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371950412022486253726) (lf 135805256138832) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 147336437276676) (lf 3211535) (lf 8781532987974186729532) (lf 147336437276676)) (node (lf 89464347826474012186542088) (lf 1008913530995081268) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 47833655336967) (lf 9298167914032467279916) (lf 47833655336967) (lf 47833655336967)) (node (lf 131407143297191) (lf 9127460872) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108257235077) (lf 3260741) (lf 15838576720) (lf 117108257235077)) (node (lf 1071961176664227982) (lf 8264843990133075312664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714439) (lf 999897532962947084) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590573) (lf 120955675049996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51131384569883) (lf 3539315) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543157) (lf 7895990175650529263644) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 1062947929356861476) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 6051225691885624573972) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074084997) (lf 17114718399) (lf 990876586591518746) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 1144021518340046878) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808193998979228) (lf 9297996775047603634216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 999920075568562268) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3424537) (lf 108864805060676) (lf 11745222791)) (node (lf 1342130966160048162) (lf 954870336271843392) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 40136939708425) (lf 7379562422871689527354) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032805) (lf 8781713103371979554824) (lf 8121032805) (lf 8121032805))) (node (node (lf 10268893331) (lf 3244369) (lf 129757271130206) (lf 10268893331)) (node (lf 417811) (lf 8412526029114077249560) (lf 417811) (lf 417811)) (node (lf 14698602707) (lf 806234503185203220) (lf 14698602707) (lf 14698602707)) (node (lf 1076488969238724782) (lf 8191020979543525720078) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 121508719730843) (lf 3539325) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 8486340029205837201436) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 891820483057057843) (lf 68725987057749) (lf 68725987057749)) (node (lf 974935) (lf 7305757411287486660628) (lf 974935) (lf 974935)))) (node (node (node (lf 79187223900077411688054791) (lf 139654890193088) (lf 8781695098869074690074) (lf 79187223900077411688054791)) (node (lf 99517413499013) (lf 1135014319756378152) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 9150620980841263448104) (lf 12819226783) (lf 12819226783)) (node (lf 128108474425509) (lf 8559928836122088685576) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 5570207763) (lf 3227941) (lf 8191345268403510935620) (lf 5570207763)) (node (lf 3020201997) (lf 1144024269602144328) (lf 3020201997) (lf 3020201997)) (node (lf 1044945627757707400) (lf 9298276032309361573990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 7305604284502109274124) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101715094446217) (lf 3195229) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996881045) (lf 9371657643955939688476) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 806234503587856410) (lf 121510330785941) (lf 121510330785941)) (node (lf 958563) (lf 8117414147233648443406) (lf 958563) (lf 958563))) (node (node (lf 6375596055) (lf 900827138058944536) (lf 6375596055) (lf 6375596055)) (node (lf 1126003273486450842) (lf 9298113862040845713436) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 1044942873676283972) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615723) (lf 8560181044298291658772) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1106053) (lf 14020088513050138345532) (lf 8781713109969049321492) (lf 1106053)) (node (lf 6509813789) (lf 954848892238331932) (lf 6509813789) (lf 6509813789)) (node (lf 68723570745373) (lf 7084324430306089467934) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862871) (lf 655411) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 10268778629) (lf 3211529) (lf 1071946878650286116) (lf 10268778629)) (node (lf 11745419399) (lf 900827139535339566) (lf 11745419399) (lf 11745419399)) (node (lf 11953868501719538221060) (lf 9298023798844391161900) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455))) (node (node (lf 83418980732527781374738436) (lf 3359035) (lf 8191345269503022563398) (lf 83418980732527781374738436)) (node (lf 516143) (lf 1117018065000661092) (lf 516143) (lf 516143)) (node (lf 1695823) (lf 1071955126732570632) (lf 1695823) (lf 1695823)) (node (lf 16040943843) (lf 107761535320076) (lf 16040943843) (lf 16040943843))) (node (node (lf 8043618171440365453450) (lf 3195245) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023609) (lf 7895981168451274506268) (lf 2023609) (lf 2023609)) (node (lf 122609976533143) (lf 891802890870874148) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 120955809267726) (lf 1859763) (lf 1859763)))) (node (node (node (lf 872488965) (lf 139104664395965) (lf 8191237158922709663770) (lf 872488965)) (node (lf 6644080675) (lf 878300893987373086) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472885) (lf 7379472340983537303592) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338129) (lf 14764703795) (lf 6510338129) (lf 6510338129))) (node (node (lf 10537246853) (lf 3326223) (lf 8707755018878469062716) (lf 10537246853)) (node (lf 101716168319113) (lf 1135014320561684532) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821732469624815622) (lf 9372080991117006307372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1062924286098538504) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822122132367603810436) (lf 3211591) (lf 1062970465587003472) (lf 7822122132367603810436)) (node (lf 4362461225) (lf 6641584554839210524696) (lf 4362461225) (lf 4362461225)) (node (lf 16040714383) (lf 806229005224329230) (lf 16040714383) (lf 16040714383)) (node (lf 1135037413930598572) (lf 130851279847436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 4093878285) (lf 3424633) (lf 4093878285) (lf 4093878285)) (node (lf 4362543129) (lf 9150368772665060474908) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 891816092325429308) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 84672327663636) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13221601413) (lf 9408965512754617893054) (lf 1071941381092147226) (lf 13221601413)) (node (lf 88255274414894044227608580) (lf 783718703467708456) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 8412616109902717845544) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971941) (lf 1044957166320730163) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13892968591) (lf 3244315) (lf 8781541999571487998020) (lf 13892968591)) (node (lf 1417261) (lf 1026927930309902400) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 9298122885732774887482) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738601) (lf 8559928838321111941132) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546515) (lf 3227987) (lf 130857722298476) (lf 10671546515)) (node (lf 1466515) (lf 9150611964845915668504) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 891811142442729492) (lf 1744981) (lf 1744981)) (node (lf 7449976937) (lf 6936669404126758780942) (lf 7449976937) (lf 7449976937))) (node (node (lf 121508719730829) (lf 3441023) (lf 121508719730829) (lf 121508719730829)) (node (lf 1531963) (lf 7379562406379015110684) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 107764152664132) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023639) (lf 8781496937186935144468) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 8781496945983028166692) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 878300894926897196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532541) (lf 6862972516317008347180) (lf 532541) (lf 532541)) (node (lf 134706081112293) (lf 8191020976244990836744) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 10134659219) (lf 3162411) (lf 8560289157077627813956) (lf 10134659219)) (node (lf 7315234829) (lf 1117009268907638868) (lf 7315234829) (lf 7315234829)) (node (lf 745551) (lf 806225706286743560) (lf 745551) (lf 745551)) (node (lf 1117020816129425608) (lf 8707556834106585333772) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 101165338640520) (lf 3342685) (lf 101165338640520) (lf 101165338640520)) (node (lf 6936804533563976614036) (lf 6862945485923151052828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 84667764465690) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007667) (lf 107761669537806) (lf 1007667) (lf 1007667))) (node (node (lf 86441664369572064459407374) (lf 1026927927625547800) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222026797) (lf 9150593952646429409308) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135028616763703452) (lf 1071964475467087940) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114833147) (lf 999880487445594132) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597573) (lf 16980598973) (lf 8781388854094412939290) (lf 1597573)) (node (lf 4362313753) (lf 1008913529384468508) (lf 4362313753) (lf 4362313753)) (node (lf 106115557187765) (lf 7084333437505344225310) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612375) (lf 120952453726259) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13490135177) (lf 3326217) (lf 129753378816036) (lf 13490135177)) (node (lf 1384489) (lf 1116999921649516590) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404162) (lf 9298059827641410191404) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108203214782563847118569510) (lf 8707745983091911983112) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 99516071190675) (lf 3277117) (lf 8707863110767084290118) (lf 99516071190675)) (node (lf 7449468943) (lf 1135033563021803622) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 891811141905858572) (lf 5436465167) (lf 5436465167)) (node (lf 7315742821) (lf 8781532961585907662860) (lf 7315742821) (lf 7315742821))) (node (node (lf 1946378253) (lf 3441009) (lf 1946378253) (lf 1946378253)) (node (lf 1564839) (lf 9150359765465805717532) (lf 1564839) (lf 1564839)) (node (lf 1108007568553853078) (lf 98417297195044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389599349) (lf 130851414065166) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1409392645) (lf 14093884496544902529118) (lf 891797393983979546) (lf 1409392645)) (node (lf 15235063971) (lf 900827138461597726) (lf 15235063971) (lf 15235063971)) (node (lf 103915996946589) (lf 9297942731852075089960) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040483) (lf 15570722920) (lf 6913040483) (lf 6913040483))) (node (node (lf 774704907278172292) (lf 3195157) (lf 122058407919676) (lf 774704907278172292)) (node (lf 828755251310133384) (lf 954870335869190202) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466157489772093634) (lf 8412580084404233699374) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273498697) (lf 127552476479496) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822230220957885309060) (lf 3162443) (lf 1062977062656868432) (lf 7822230220957885309060)) (node (lf 368681) (lf 6641602569237720039448) (lf 368681) (lf 368681)) (node (lf 1513262256791076936) (lf 891811142040076302) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8523735143) (lf 8707908114877520871436) (lf 8523735143) (lf 8523735143))) (node (node (lf 51129237020685) (lf 3539321) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639513) (lf 7084360458003596869660) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 990895278289027123) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 6936714443421567451156) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1105927) (lf 17114800353) (lf 129752707727386) (lf 1105927)) (node (lf 99517413499043) (lf 878307491728326696) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 8265096200508301541416) (lf 8523341855) (lf 8523341855)) (node (lf 64328208785445) (lf 1112518865902731368) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9530605704) (lf 3440927) (lf 1044942872669454404) (lf 9530605704)) (node (lf 892973) (lf 1144021520621748288) (lf 892973) (lf 892973)) (node (lf 12101532526851584983048) (lf 9150620998433449492552) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047028777) (lf 7231790286609372577804) (lf 7047028777) (lf 7047028777))) (node (node (lf 14429642887) (lf 3473749) (lf 8781695135152958406748) (lf 14429642887)) (node (lf 33538661720085) (lf 6641539521041959993372) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 12013699092) (lf 64327672045637) (lf 64327672045637)) (node (lf 909417) (lf 8559982882616152113166) (lf 909417) (lf 909417))) (node (node (lf 990895282651873420) (lf 878288798956634136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8254873627) (lf 9298023790048298139676) (lf 8254873627) (lf 8254873627)) (node (lf 12839492372788973043740) (lf 13154312260) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1693419988264583224) (lf 8117450179329202356244) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 13356032135) (lf 3227907) (lf 8117450188125295378468) (lf 13356032135)) (node (lf 8412526040113757855876) (lf 900827139401121836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 134705812644005) (lf 693629114774667272) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14161207443) (lf 3309867) (lf 8781695121958818873412) (lf 14161207443)) (node (lf 103915460010125) (lf 1008923977362178134) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 846775145363636232) (lf 876635) (lf 876635)) (node (lf 1117020816129196200) (lf 738667310071709708) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 32437539397651) (lf 3318163) (lf 32437539397651) (lf 32437539397651)) (node (lf 9002857884217955877012) (lf 8264898035527627112476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 990890334647713818) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 8707745986390446866446) (lf 2023669) (lf 2023669))) (node (node (lf 122606218076303) (lf 878288799225069596) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064504349) (lf 9371972895929856196636) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034719) (lf 13288529990) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816731) (lf 120956211920916) (lf 17114816731) (lf 17114816731)))))) (node (node (node (node (node (lf 155655) (lf 2072701) (lf 8707854076080038838292) (lf 155655)) (node (lf 999886538786652302) (lf 878297595318222876) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738221977645) (lf 9372080982320913285148) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 999907980940656710) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9740205152083657170950) (lf 3514795) (lf 8117459195324550135844) (lf 9740205152083657170950)) (node (lf 6912598055) (lf 1035935128222482476) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 7084387488397454164012) (lf 1630403) (lf 1630403)) (node (lf 134705543946405) (lf 738665111048454152) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 29139004465171) (lf 3309873) (lf 1062958370958999622) (lf 29139004465171)) (node (lf 129754989961380) (lf 1144031966183538774) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695883) (lf 135798813491208) (lf 1695883) (lf 1695883)) (node (lf 8255299691) (lf 7231970430594467725324) (lf 8255299691) (lf 8255299691))) (node (node (lf 10404369013426366930962) (lf 3424613) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 417815) (lf 9371702679952213475356) (lf 417815) (lf 417815)) (node (lf 52232641470535) (lf 1071955127940530202) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056439) (lf 8781541969884674048014) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 16980549853) (lf 8560136011600552755226) (lf 1335435)) (node (lf 1297089471254331416) (lf 1134992877333479452) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 103916399665309) (lf 8412724190796216795166) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161194654) (lf 122053777408080) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1171595) (lf 3293453) (lf 107764756545596) (lf 1171595)) (node (lf 7046766629) (lf 900827139937992756) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 9371900847131911159852) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 8191246156226359771144) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 99516339658901) (lf 3178821) (lf 14764703824) (lf 99516339658901)) (node (lf 130854635823270) (lf 1144052856904466556) (lf 130854635823270) (lf 130854635823270)) (node (lf 6375989263) (lf 9396215820) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639781) (lf 990868890010124300) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 51129237069845) (lf 3424627) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023575) (lf 7084333436405832597532) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 990890335318802468) (lf 8255152219) (lf 8255152219)) (node (lf 8389566549) (lf 8707908115977032499214) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630814725) (lf 17114816735) (lf 8707755000186771390490) (lf 4630814725)) (node (lf 55528357437477) (lf 1026927928028200990) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697948) (lf 7379535391378320605224) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 15838666860) (lf 15504007331) (lf 15504007331))) (node (node (lf 1216014783430770703) (lf 3227927) (lf 8781641074365243818044) (lf 1216014783430770703)) (node (lf 3959808045) (lf 1135009370007896122) (lf 3959808045) (lf 3959808045)) (node (lf 1646665) (lf 9297996781644673400884) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 8560289124092278980616) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5838725143) (lf 3342667) (lf 129757136912476) (lf 5838725143)) (node (lf 434227) (lf 8412490000317058220056) (lf 434227) (lf 434227)) (node (lf 14430150867) (lf 1044933529370951694) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 666610815545278478) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506572230805) (lf 3416479) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526441) (lf 7822257242551085383708) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675162) (lf 1071960072789655603) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 8117306064141126238228) (lf 991351) (lf 991351)))) (node (node (node (lf 4764852231) (lf 16980385985) (lf 8707863086577828479002) (lf 4764852231)) (node (lf 125905692598437) (lf 1026927928699289640) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 9298167911833444024360) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304034852) (lf 76974940848136) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1204243) (lf 3326241) (lf 127556503011396) (lf 1204243)) (node (lf 7315365933) (lf 1035937878545055816) (lf 7315365933) (lf 7315365933)) (node (lf 127556839325892) (lf 9372081014206750490710) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 8559955859918876213260) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3825410069) (lf 3490135) (lf 8781713156148537688168) (lf 3825410069)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 1071938082557026324) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 860241) (lf 90169483231246) (lf 860241) (lf 860241))) (node (node (lf 4228112411) (lf 878304192119652376) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844221082) (lf 8265096193911231774748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218709) (lf 1112511166905303108) (lf 139103322218709) (lf 139103322218709)) (node (lf 1121531563521933496) (lf 891794095449096212) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548883) (lf 14020088513050675347548) (lf 8781650059574266019860) (lf 548883)) (node (lf 8191210140077751713934) (lf 878307490923020316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33538661785629) (lf 7084306415907579953182) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664121374) (lf 1062958375723958342) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 13490004103) (lf 3424519) (lf 990882084149657636) (lf 13490004103)) (node (lf 15503532199) (lf 1144021519279570988) (lf 15503532199) (lf 15503532199)) (node (lf 55531042054213) (lf 7379562415175108132908) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003056068993060733092) (lf 103363220307976) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 46732801155093) (lf 3522869) (lf 127556637229126) (lf 46732801155093)) (node (lf 1062952877763625100) (lf 1135030264486920288) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794187) (lf 1044933528968298504) (lf 1794187) (lf 1794187)) (node (lf 16040960235) (lf 8560136003903971360780) (lf 16040960235) (lf 16040960235))) (node (node (lf 6862900449933387776138) (lf 3424615) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564857) (lf 7084324429206577840156) (lf 1564857) (lf 1564857)) (node (lf 122609976631495) (lf 1112492473059868708) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 1044913185855504398) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597603) (lf 16980353213) (lf 882790194729222170) (lf 1597603)) (node (lf 1335331) (lf 878296495940796446) (lf 1335331) (lf 1335331)) (node (lf 139100906021021) (lf 6641602578033813061672) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 129754385449040) (lf 1843297) (lf 1843297))) (node (node (lf 147337511018500) (lf 3244303) (lf 108864268189756) (lf 147337511018500)) (node (lf 92919941079177) (lf 1026927929504596020) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768226848834) (lf 8486529189186280128556) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266394310) (lf 990866690986868744) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136316053) (lf 3293509) (lf 15972810832) (lf 117110136316053)) (node (lf 1071961176664227982) (lf 8412417942723020161048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13893165199) (lf 1044933529236733964) (lf 13893165199) (lf 13893165199)) (node (lf 138554371817700) (lf 122055186694156) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946329101) (lf 3252619) (lf 1946329101) (lf 1946329101)) (node (lf 3825639465) (lf 8264925057125391384604) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 1071946878650048548) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 6936669407425293664276) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 17114587327) (lf 999883785980477466) (lf 13221568645)) (node (lf 88255274414894044227608610) (lf 774711504212951080) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 7379562412976084877352) (lf 1564735) (lf 1564735)) (node (lf 59930162520133) (lf 1044956066809086003) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 13892706439) (lf 3490073) (lf 8117459212916736180292) (lf 13892706439)) (node (lf 1342130966965370924) (lf 963877535526600768) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 57729796874311) (lf 8412580091001303466042) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 639588118269378572) (lf 7047258185) (lf 7047258185))) (node (node (lf 10671562903) (lf 3260753) (lf 130856782774366) (lf 10671562903)) (node (lf 1482931) (lf 9371756720948718764056) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 846775146168942612) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696787118) (lf 8559955861018387841038) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 103914386137229) (lf 3359103) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622825) (lf 9150422815860589019164) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 891820490371940420) (lf 53332555767837) (lf 53332555767837)) (node (lf 2040055) (lf 103364025614356) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9597689991) (lf 139654889996480) (lf 8781713113267584204826) (lf 9597689991)) (node (lf 125906229502117) (lf 1144021519011135528) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 9298194933431208296488) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 7231790284410349322248) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1812127763) (lf 3309861) (lf 8560280149878373056580) (lf 1812127763)) (node (lf 7315234853) (lf 1008922877850550356) (lf 7315234853) (lf 7315234853)) (node (lf 127556839325832) (lf 9372081023002843512934) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 693631313797922828) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 828746454143238280) (lf 3244381) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 134702859460773) (lf 6346436651858344083484) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 846775146571595802) (lf 117112149942421) (lf 117112149942421)) (node (lf 958515) (lf 8560136005003482988558) (lf 958515) (lf 958515))) (node (node (lf 6375596047) (lf 954870333587488792) (lf 6375596047) (lf 6375596047)) (node (lf 1126004372998078618) (lf 8265105201110486532124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520916) (lf 1112516664463523908) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615675) (lf 8707754996888236507156) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1138821) (lf 14020088509751603462204) (lf 7305649328194964455450) (lf 1138821)) (node (lf 4362330137) (lf 954870333855924252) (lf 4362330137) (lf 4362330137)) (node (lf 95507501207548606221221916) (lf 8264916051025648255006) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025162911) (lf 1466448) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 13490004101) (lf 3227913) (lf 120957285662756) (lf 13490004101)) (node (lf 15503581351) (lf 954870335063883822) (lf 15503581351) (lf 15503581351)) (node (lf 11953940559313576148996) (lf 9371810775139363586092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029942616135) (lf 107761266884616) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980840616371656237074) (lf 3391803) (lf 8560280150977884684358) (lf 83418980840616371656237074)) (node (lf 385039) (lf 1135032463510175844) (lf 385039) (lf 385039)) (node (lf 5436465223) (lf 1112470481216372748) (lf 5436465223) (lf 5436465223)) (node (lf 16846282987) (lf 8117450174931155845132) (lf 16846282987) (lf 16846282987))) (node (node (lf 8043618172539877081226) (lf 3309933) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564851) (lf 8264916049926136627228) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 891811143516471332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1728691) (lf 122055320911886) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1409359877) (lf 139104127525053) (lf 8560172040397571784730) (lf 1409359877)) (node (lf 319523) (lf 878304192522305566) (lf 319523) (lf 319523)) (node (lf 106115557073053) (lf 7822194198753371848744) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510321745) (lf 14765416540) (lf 6510321745) (lf 6510321745))) (node (node (lf 11610988677) (lf 3391763) (lf 8781541995173441486908) (lf 11610988677)) (node (lf 128105521160357) (lf 1144021519816441908) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 7084360467899201519662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1071931485487497224) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309074) (lf 3227975) (lf 1071977664975962192) (lf 7822230220957885309074)) (node (lf 385065) (lf 8486258962213521129496) (lf 385065) (lf 385065)) (node (lf 5436465225) (lf 806234502782550030) (lf 5436465225) (lf 5436465225)) (node (lf 138554371768492) (lf 8560280119092047478796) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 6241361933) (lf 3449251) (lf 6241361933) (lf 6241361933)) (node (lf 8120705081) (lf 9297942725255005323292) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 1112497972228702268) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 8117261028144852451348) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 11074183301) (lf 17114833145) (lf 120956614574106) (lf 11074183301)) (node (lf 95119098552483) (lf 878297596123529256) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341791) (lf 8486403086197690269736) (lf 4228341791) (lf 4228341791)) (node (lf 57731139018789) (lf 1044957171353976926) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7600842271574514024582) (lf 3277083) (lf 13153992772) (lf 7600842271574514024582)) (node (lf 368677) (lf 1035935129564659776) (lf 368677) (lf 368677)) (node (lf 44535120437257) (lf 9298194943326812946490) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139051561) (lf 8707502790911056789516) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14429642899) (lf 3342675) (lf 8560289170271767347292) (lf 14429642899)) (node (lf 1482805) (lf 6198817663272125448220) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 81369229582356) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449976913) (lf 693632413309550606) (lf 7449976913) (lf 7449976913))) (node (node (lf 846763051944411276) (lf 3506559) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228358203) (lf 7896071240443822080028) (lf 4228358203) (lf 4228358203)) (node (lf 12839366271999406669852) (lf 135802840023108) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2039929) (lf 7305793440084505690132) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 7305793448880598712356) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 837764098019508268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575613) (lf 7084333445201925619756) (lf 12953575613) (lf 12953575613)) (node (lf 130307766132933) (lf 8559955857719852957704) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403094675) (lf 3195179) (lf 8707863109667572662340) (lf 10403094675)) (node (lf 33538124849165) (lf 1135023663659057236) (lf 33538124849165) (lf 33538124849165)) (node (lf 876623) (lf 806229004821676040) (lf 876623) (lf 876623)) (node (lf 1117020816129425576) (lf 8781343810401557757964) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 101165338624136) (lf 3162463) (lf 101165338624136) (lf 101165338624136)) (node (lf 9002857885867424759972) (lf 7084306414808068325404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 98416626106394) (lf 134704470204565) (lf 134704470204565)) (node (lf 811091) (lf 8117450176030667472910) (lf 811091) (lf 811091))) (node (node (lf 87421577519247) (lf 1035935126880305176) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026781) (lf 9371954881531346681884) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232471708) (lf 1112519962998456388) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599019) (lf 1044916484390387732) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204359) (lf 139105067180253) (lf 7231970438291049119770) (lf 1204359)) (node (lf 6509797401) (lf 1026927927893983260) (lf 6509797401) (lf 6509797401)) (node (lf 106115557187757) (lf 8264925058224903012382) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610245099679) (lf 120958292295760) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 13490266249) (lf 3178765) (lf 130852890460196) (lf 13490266249)) (node (lf 2751782949) (lf 1135014320159031342) (lf 2751782949) (lf 2751782949)) (node (lf 954873085387358340) (lf 8265096202707324796972) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407277777123) (lf 8781532959386884407304) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117108257235091) (lf 3309885) (lf 8781650087062056714310) (lf 117108257235091)) (node (lf 7449468943) (lf 1144040762276560998) (lf 7449468943) (lf 7449468943)) (node (lf 6375989319) (lf 98415686582284) (lf 6375989319) (lf 6375989319)) (node (lf 8389501029) (lf 108861046964236) (lf 8389501029) (lf 8389501029))) (node (node (lf 4093878299) (lf 3457393) (lf 4093878299) (lf 4093878299)) (node (lf 1564823) (lf 9297933718055750565916) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 135800692539428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 8560280120191559106574) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2483134469) (lf 14093884496544902529086) (lf 108861986488346) (lf 2483134469)) (node (lf 15235080355) (lf 954870333990141982) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971885) (lf 6862999535715749363752) (lf 139100905971885) (lf 139100905971885)) (node (lf 7181475939) (lf 15570231400) (lf 7181475939) (lf 7181475939))) (node (node (lf 1171471) (lf 3227925) (lf 127555966140476) (lf 1171471)) (node (lf 1044936279962468516) (lf 1008913531397734458) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7896134315035445444742) (lf 9298194936729743179822) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 129751499767816) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1237015) (lf 3195211) (lf 1071984262045827152) (lf 1237015)) (node (lf 532525) (lf 6862963498122637312024) (lf 532525) (lf 532525)) (node (lf 5839167571) (lf 1112497969141694478) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 8781695091172493295628) (lf 7449927727) (lf 7449927727))) (node (node (lf 51131384569877) (lf 3187075) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526453) (lf 8264952078723155656732) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 990895284127760444) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 7231862348601457147924) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1006706695) (lf 17114800321) (lf 130852219371546) (lf 1006706695)) (node (lf 125905692565667) (lf 900827139132686376) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575611) (lf 8486457129393218813992) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280644) (lf 1071984262045827123) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9530605704) (lf 3490079) (lf 1062957271447371844) (lf 9530605704)) (node (lf 4094009381) (lf 954873085252239432) (lf 4094009381) (lf 4094009381)) (node (lf 128106595147973) (lf 9372081006510169096264) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 7305577262904345001996) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7895918115861830975622) (lf 3490133) (lf 8781713149551467921500) (lf 7895918115861830975622)) (node (lf 64325524299797) (lf 6862900449926877265948) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 990890334245060628) (lf 51132995510293) (lf 51132995510293)) (node (lf 909393) (lf 8707556835206096961550) (lf 909393) (lf 909393))) (node (node (lf 990895282651824268) (lf 756688304778575896) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 94905178124558541550665754) (lf 8265042150715703230492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 16577495108) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872496543863466164280) (lf 8191237155624174780436) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8707745998485074772004) (lf 1122313)) (node (lf 1368103) (lf 954870334929666092) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 6862999537914772619308) (lf 581699) (lf 581699)) (node (lf 128108474179749) (lf 8559982879317617229832) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161240211) (lf 3326251) (lf 8781713136357328388164) (lf 14161240211)) (node (lf 130304812884133) (lf 1026938375871692886) (lf 130304812884133) (lf 130304812884133)) (node (lf 1486246157188972610) (lf 882803942382665736) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1117020815994978472) (lf 90169349013516) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 32437673615379) (lf 3342687) (lf 32437673615379) (lf 32437673615379)) (node (lf 466995) (lf 8412471988117571960860) (lf 466995) (lf 466995)) (node (lf 1098995421161226388) (lf 1044919782925033498) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056437) (lf 8781532962685419290638) (lf 2056437) (lf 2056437))) (node (node (lf 122608365592731) (lf 756690503801831452) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860085) (lf 9150620974244193681436) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 16577511494) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 127553281785876) (lf 17114816699) (lf 17114816699)))))))
set_option maxRecDepth 524288 in
private def p40488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c38a8798a53f029c94f52c988ea08a2963c311059d4b161df847aa587447c88485252209447e28d8519223d4b060168512a57f058409a485390a618a295ec84b0e9d4aee3fd83e8a573122c3cc52b7838603dc09952b582ca020248dc9c112354ace1e4847aa56305b41d4524789ea491a8f2c19f20793bb61ec84189dbf029c76f81fd1dd93b7e0cc81b51dda06c42e091e51dbd24764cd891ca55f0bcc1788f22a55b248c45452a5909616d40e886390be24a9431152ab908a1d3a954c99b11c93bb60da819f1dd94a9e4e0896ca54b15b42cd52a380fe0392950c7d50b354a7e06b929d80de039294cc5b510964a6294dc5b5253318e4314529785b20b7485a5295890a015433f84a0a52702a4948c0f718894a3e0da80b0a51b03dc2e08190a51700d405752898faa1f4431652878faa1f443115285856a028a941c35704f14a0601a8084a4ff04d42198138a4fb067493180eb2485235e4cd88d6a4f718dc8a45279809e028a93bc81d10521e6293ac07509c21302939c35506a600c2938c2a5049949be31b9142a4db001c0c1526b8d46137c260490792fa241a934c95312ea14f427a85d6a477010491d5267857605b4051526580b215cc24f5263807a06bc0565261809e128292fc28304c918ae4be89968c4f18ac2818626a4bb1414286862487cf055c2cc437786a210941bc837707ce015c12e80f700610f3e1e782c2a4b71fac3e48741107d49661a7812707860de2505c3511415495e1199182a4ab0e4c1c7820e928f251c27f521d9252252a568c04114ef02bc29e8a439152248c4a94a0b88d20f9a44bc9af112d280e5218a0b0806280a521c405082a29da51cc325052e1d224f4c50f0a0e18a44f4862293e348744e74995938226524f4c0a9014e118c0ad820493b7276c5688a4313e1276e51c89db13d128e61118a3887bf0d240bd83dea4a70d241ef525187260e3c102524f93a2273a926c0a52497029c07052498b5e07cc0c1524781d6060a922c8ad125327044945243830649068c4889ea47748ec056523f82b648f62a3859aa477125491cc8a9124624c291bc937135e22ba91ac10f06c524564e8891493b7086c4ed4a43842e088c521523385160c941c782bea46311b4192522f83563ec2916c28f0d65489e2309226a45719a43cc522984160d8a913c28b064948463e383b324210cbe145832ea44b11bc3a652238f8e1e848c087df12c348744b0490f837e3bca444c889121d0d8e1a3836292b7271c4ad5217a42e05a2910c1af243f066c0d98ef2804b0d3c21a83bf0f7a0de200bc0a9014a009400b8135027211040ee521d93a226c2479c9a111e5486e1c88324919f186c46752198222173c0bd8fb6936b26dc4da4a39843228e290bc88713750df61a7837ca42b0d3c1df8378a4270eec3e383470f460914908c7df06c2082e48489b2840f081c1cf820aa41f089c450920d9382238a7d7cfaf03563f42905d061033a3cda4d1c6430d1123364db88cc92cb25944c8c9a11321223644689a30ef5232e48488caa413190c3594909938e24224c5c9d11315466e29f919b2301267e4d0899ea40f1fd43cc52058d4a0ea2901c7c106f548062648d00919f057c1d4469d8f9a1cfc255869c910f221c46751ff86a21f443ff8798a3fb0d3c1bb437b869e0dea195c9d112c10ca6194839d065547ee24a91f9a3ea04525a9cb450e422d4a8fbc23b053547d649688c193362302622c5bb03210dd61a7837498832ddc62083fd188947ce1a887fb07d947c61db83b3188147be3ea81530a8e16628f6c7cf0f6647728f5c35107cd479e3e791e6a3d31eec41c51d98f9e4762349c7d30526191c358468d8efe1e3c2be41778d1a1e04349417182ee0e4c0b851e7879e1ed43f351e581ee06428f1c7bf0d1147861e682c2925726bc495458380aa1282260c487098115ee2bd87830b05477e3bf878f0af10b160a9817485830b041c882c4a3bb0f3c3f351db825e15fa8ecc3d10fcd475e14b86430d61475626991a2a3a726fc47a51d1833217d247bc47d0ca600ec24b487b90f623dc16651cf914a47364cd8970a39711f432d8496a39311f432d8047092d471e38791c5005e006c12086b30d0a1d24252872f0ffa1eec2a48798a38b0a4c148874c91fb00e415480849107220c47e51c38e1e144a8e0c64d0e5d46fe24b887f90fe24aa8dec04708fa125c12991bb925e23be4be88eea37316f43cc51b78c9a46d63878730a36703148d8d185059946be4e088f6a35b019c8d5c31d018923a645588e8a35303148c2d18511ed469e2e08512a30700fc8c180aea34b011c15284cd234701940424877913e21dc47a91a18e120c64166519f808e0a9c32b8250a33b162c8cdc77b12c646664e389a490ff21fc45180ae926726fc499519791d6270444a5195866e02128c9c8f5137e227a8c8c0670189463e45680c4a31b031427b82cca317227c455c9bf115546264df88d0a30f234c8c2c9c11159460e12888a311db26bc47651818a7e162a8bfc7d3051e0ea28bec53501ad09ae12d826b006145ee1e48172a2f30f240ba51778fa21d1c8bac2970d6945ce35c86d118d945c614786b0a2df1ae431e8660a2db02e40ef430f81720c3a8b5c3ad068e092c2038360a2d3054c2cc4ce58f961f3467242658c7a1a6a12bc25704ca00c23ecc7c70fb1) (ReplayFast.packedGroup 6 0x1f4442a4191815206422a9c4890aa502f605280bc8fcf1f3c3f3410186aa04021bcc34f06f11ace3e986b2a2eb1f4c8ba46b58fa61ad2357c7d30d5d45ae3d6916aa2e31f4c8b846b18fa61ac2261c487098512fe24384be8c97122c325449d890a1272252c4850949128e24284a289431214250424186a609028b4c7d522d1165e3ea85968b3f1f542cf45998faa16622cec7d50b3949962429296a3db12149324ce58dde47b24cdc7c719c9160e242858292f7266c4bd5243834603ac92180b2a55f24a444a529780b615c434384a4a52314b428948e58b722392947c5030be14a06335867b0f31498624284ef0941483602b8276a3f7010417c865b237d46660389198a3cb1a5437c519980e60ea289dc8070b4217ba44ec923113942d64a59055a66a02b2823c4f5207b20342ed4eb780ca4a021f4c3e91d6e42e276fc38b0ef646644884eb78a2e1d9485a4eab856e0ea264bc35704fb0c2c13ac27d003609d2645c6e30e912e563dc8838939f0efc1e4813292db07dc1d448e58b6e1e621f4c3e911ca4c141f488e52201244e961851f0a4244ea472c5170a321d9488e48a9a5961d2241ec2bb0751166e44188d8896b0c441a144a98716249448943e9896a029c454851707d24c3c0fe8c9687d3166c31788a905b212d427a83e901b212a423a88e503c220f411489970bb5239623a88e491a7270446948e58a2e029c27a883d0bb625cc4b6897d1382247c4718419045a0f5475681651fe20f6482585c10386064a3edc22d010e4c0447244a98a2e20f4406912c87d3166c45482d9096a03941f4861703fa03440ee830b17122e5419b84a916de027c5c843e98b3622a499e82d91096148425a85f9017e029c28a929f06460c2c3ed847507d22e7c4338b8e8fb70c2c2fc80bf014e11d41f48b5917422e3c3e4845d108621a423d89cf173a0eac1e389d10f3a2dbc4d886db0fb5166e99e884b096a145497d859b040203443a787510a1a1c5c3e993250c45166e28a84b5267a4bec42586290c4e14342de85bf0faa4cb441c87b110e211ec1c9859a982b0f1c23d49db845a265e906896c91a31bfc37e86430d6922a688087652221228627486f8896b12d406c85b5014e145431c88a910964a6497d862303c207f4100880710361f5495288d10a2e0b6445093412095234694b88d123ca067c3b2904691a340f43b290471d563fbc23a92d6915312d4053933b0a2e14848a082f3115206640cf81b120aa07f494848a98a2e148423a80d91d6e1454454880711a207840fe931320a9234641386392536216c4688b8f182a32440e8821902e22d02468c5b50c72189405b80b90be2151c4ed48a98a42145c31c85b50a2a17bc2f9855503a2072c7fd905501d64b5c8fd81e12606438225ad33d1916145c16c85b5014e145431c884b25324bec99f862303c207f410080d1100e209c40d875106161a5445084b508ea4c4c82948a18faa06642f8931f260d12d63b1851701ca11d425a928f26263bba25ac50b0a2e13dc45388a9113e22844be8923137e27044cb891f1272234447187250832106c112864d06ae058425a926107b240bc828865b203213ce02682b904f912d63ea85850a2e13d427984c7012e48f425a85f1000e075c0c181391aee03e49654c8ba67a3b7c957830b0c72145494c81fd03c24bec403881b07d640f43b28539208e0f64645503da07a4d0623a9312a67f212c94c80d10e9d4cf699d85210a2e44ba99dd33b220e146c892533b8eb21d94884449f890a127a99cd3391dd206847865339833a06dc8125337912a4cd64e088a0a667099c16053318912144a997c48500b6128296ec03526294a36054928c92e325c44cd892c91eb4b7447a532d909a0c8c3a7532188c64c8410643eb86a211a41f5532b88f60e4c1045329836a067c0dc8ef2a64f294c53d833514e5486e90d847aa64b20e43c1859aa6470d441f55321872611ea98fc5470aea166c1cd931d8f324b2c24585129177234408a89bf11754c0e2da9302a63701fc06d498f936e263a98cc187001a0b4298bc5470f314c5615591d4934b26943bd531387b2246627a8918a62301440e180f702754c3e0cf81b920994c361ec8e7c992f06640cf81b1037241349468ff291bf1a5437b483d8a2e449a1f4c1dd03be05e42e080f7251218b40cb835107d21e3c3f4859b027e0e4c23d8c15192e11743e4883d03ea275c4c088dea52341549488ffa923310640c2918912314c2e0cf8eeca61312142729264a60f067c0d88fb2a60b147c894530380aa15c42b589daa3f701142798165099a47ea97dc84b25f54c064cd8898a5ff010432991bea5fb4a9c4a552fb90de21ac1e5847b04060c8c314850d0e9d4be608a88bd912a02264e088bc810f02240008086a5ef0e7c23d52e9890a4ba42f752f58ae215ac96552f3829e45e2978c7c50f314bbe1ea8416a5db2294975d2a904594ba62b8856b259d48fe3ea923e93b74a24312859b02a6055c4ed52e790de21ac1e5847aa5cb1f540ad859a93b74a2431286290b36211c4278393073605743cc847b0916276c289864900614b8e08c88bf935e22fa970c0eb030d4b7e46892dd937e249a96dc28b064d4b661a883e8a5af059492392d5844a4b4e46889bf11c14b461e883a891cf248c47352cfa596144a91ec7d524794b368f58804a597)) (q (ReplayFast.packedGroup 6 0xc8419183a8a84f15b49e35425913e24cc4538883254a00248d0542383d208a2a10c201283f080c1d4541d8a9e4a829b5c63326d5506e0e3941981ee0652a0bc513032a200496c45918b22154aa0ac0f90b1e154aa09c261006150460f4940f8b5e060a952c521254925b60fd896c8b6316c42d9856512be25024aec53f0c7a1594330897712b9258e29f858b0aca256c4b1540da5a6089aa05c5a903ca4d540c15409804209e2a03d2cb234d50162548968a807461406353df890e4f7aa00d3f5044e4ffe95488b0a7fb05ac1d453fb80fa0ea29fac52727e94fe60f2924701854fde0758114a7eb07bc06153f388d24b629f8c0670a4607940ce918b8186462c0564831906215d42fa53ef8e1e469e05491a6a7db17d40ca93eb88d226028eac2a923a94fa61e18174a7974f2c05653e782ca020a4e3c52d138d463633b85829dbf4b7c24a43dd862e08cc8c643db87b60f7476f53e584660b5c126810510f94f8e18093e180a602f29efc70f25214f7691c8586a7b71a9c26153d985da02ba9ebc677252d4f5629381f3018d4f4e12c8030a7a304cc3e18134a79f01041768657279b02bc9e5d239092d4f264569335015d4f1e38987110f314f1609981350f8647f29e1c7c106f94f0613982770d060de29dfc4b306221a543a653bd900e175298fc70904664c7a9ddc8e50f321c4c28953a7814e14d43878679274d4ee638488b8a76f1b4c5c153b58c9a125a9d9c4850a254ec614e8084a75f1c3c92f53ad81f2154a9d5c02b04ed4ea6342932ea66f0bb415293371d6d48369068378827b12cc91b9190826f04f400c8136a74f19b499853a58cde1a0424d88e50bea1c9e3938512931b170c3cc4945931a251433053318e5e207e418881f11ca4cc43cc53a388ce260296ed2dd266f4cdc94553a1837a157c91d539f912e020a9cec89f273722ac9bb53998abe04529cbc4cb27154e5699a80b2a72720943cc539190561cba9c7c00901894e362708685252d21de01f823310ee02ca9c5c657092d4e262af8494a70f4ddc456933501614e1643a9380a707201c3975381913e02ca9bfc05b0d0a12929bec46b0ffe2152915c67524554dee32186b0a6f319844bb893ca6ef0c5c8c8537591da228c0595373900e17729b8c5470b314dbe15584d9010a4abc24a536d8b52061a9b5c5a30bad4da695680aca6cf195c26c8496a6cb091c24b53638d021cd43dd84a4a6c324cc449535f8e6a17b4252534fa69e4d629aec05102754d6e4258622a6b303ac0d38182a6af22ac061535591ae22c40615353915a030a9a8c57f0be946c68d880c8a69f4b7c2c3534d84660b328d3c531234d4d2e24f93498f7e1a2a9a3c55509494d1603a8030a6871934128518f862e463c9a0d1af0e0a0c5c45c8011059922163828233110a251a99fd2af092d4cf61e191fca3530c5c8d491c6a65b4cb4166533b92d6175a996c8ff128d19b611e866ca64b255c4c6531f863e0b32989c5a3128d4c1629780790622035a981c23b00614c062d48184a5ff15bc3cc52fb837a00f405952d780b21292961c6730d0e1e622c3c55f093115162ac858701da151295dc5550bad4aae2d492e0a54b1a5c259529981ee0642935c0590ae61292933c4df23d9497e29686a30e99490e2d789aca423017c06151fb8a5a12fa336c66d0d3e192a8edc52f00f2035a8e3c705062e0b3a8dfc7ff08d64b628c0c31d2321447e0f9924913a3001c06149c78d4613024e2c07912f9270628191c6937f14c495249b783364b5a4d7c041237d26b601e9242935711f497f49a98f46484234ec6c30d39269e23e91fa934b14d499649a18e2e4aaa4c4c04b24cd261e29892bc90a714c442947cb8f96497a4c2c7c323b509963e582648d371f2c34d449588fa125224cc47d0931124e23e8492892f11f424b458b8f9a162a4c1c7cd23011f763e387dc8fc31f1c3f047df8f8e1f7a2c6c7cd0b1921063e4884090871f24421483f8f9220fa257c47f095d12ce23f84b286c30d1c1b04365868e0d92258c47f096126061a892ba9227244c28b911e92fb14b493549258a624a62440c925110124fe4db893e911f26dc4474923936e261a442c92311092486491892091ff248c47f48f1924623c246dc92311b5231649188c4916b248c45a48b9938222e243cc9c110f123ae4e088ea81e7260407949679302259a4afc98112bd25de4d0898892af271c4d2488b938e222a4aac9c7138925164e38984922f271c48b406d93a201b2320c97d0c81247e4be891e922326bc488414b935e052a43ec9af10f924de4d78936912326fc4484875937e21d24a1c9bf12ed1dee4d6877a928326ac3bd493f934e1dea49ec9a90ef519064c186408a8b255c2a2491192aa151227fc94309fd231e4a084fe917324fc27f48b7928a13fa448c93d09fd0e2e488838a8297231c0a540f3917203ca445c8b701e501b6445806c911f223c0364881912201b2009c881002521e643c8012910b2214009487d90fa004a43ac875002546462919190a52f013c250525b88b6496a916c7d324590f9e2a783e6a4131f4c9044c45815231128f8c3bb23e147763e791dca3af1f4c8eb41938152064a0c7c0a9031d06560548194832f02a40cb48f789b223da262c487098912f624384bca2fb029c8be40d7814e035a1f7c35107dd0fb61a883ec90ab) (q (ReplayFast.packedGroup 6 0x4d5c04255ad8d461d3419280790b32131263fcb8d18fe10246434c95a22243a4264912c990b56b464a8c8507e63232ad6d5ad190e0ffc64055ad87f2102c63f55abab56440426b90ccab57133426890d6ab5300ec99f95a4ab1704bcac555a78956443a0a8c151029a00c2ad2c4d70076020aad1c041015d568628e80c4a6bb0d3c1aa935cab0b00ec01c8d909d273a4cac28e94ab3f196c32a8f18a23f46244558527223d5676153835d04a9566e477824cab3323b446a5597813e0b02acac66911c94e569ea9249115a000c9ca53cb80824f2aac9c1570061564628685030d3e1d32ac7c6a9098956363e987d10ea5562e3e1837a9e073c0c32d8f3cab13209c3df85f691131faca89881312aa274a3bdc8890ef5561e28e80c68193019c29180c8ab0b136426990ca9d27135426784db1d25558e022849496bb07cc5ae4c55aac631525a5cb990e3e2e7a5a3cb4b0e3e2d1aa2bc7a328ad560e3d4841306c6205c4e6c8891399560648a89c2aaff1b6c3628cdcaafb1b0c36c86dd18d955ee020887f092955e628685032aef1f4c3e88748aaeb133c26590d6aae700e4ab8c05f010955be02b8132a6df00ec9b749af88fa26baab6d245232155ae2688ebcaad355a4ab584d31d5955ae8809569899e136c75155678dce1f9a5aecb6b16ba0ffc5af5249a7aa461c924556589aa133c86655638db21b743678c6aaac346640514c5598aa1b4436d8cda98ab31643668c54aabf0784312555d93a2060aaadc1ab0b52060aaacc1bd2a66555e8e785d6aaab54ec2649553929624a49c455518b46146445c554f91464cd4495894b092a14f42aa954d8c5e17daaa5c067096550f60cd943caa930104a735547a39a177aaa2c0670961550e955811907fe17729acc5a926b155064b885dc924324844ba553f91b625d2a9ec49512e2175aa9dc4c9298954e64a4853c86d305b41b48132aa6f0b6c16555358e0a0b42a99c03d037a02b2a98c065096154be0d5952d808202b2465c365119605a2a95c6f323b954a63cf87d8aa4f13242668eacaa4b17040c95523806249cc14883a88ff31fdc3fc8512aa43116c41f551f802a008413d551d86320b3aa8dc4e300ea271aa8cc4c90a79479e67291e70945545e3f89252a647117c99155158f4e174c40955138fd620faa88c7a7076a102c91a550f8efa1e2c2bf46c9888249621f5c18b07d51aee3648c5918ae1aec62a46c9aa1e1b543648cd8aa1f337435f8cdaaa1b1c3c399549983e616bca4c80c2aa1716d42988512a97f016ca5f5509800202b2a83c655230542d60db90b5298954163809503900e1ccaa80c3d5059d53fe11b8287059953f6387872e8b4f225c2d345a580ca168c2d254fb91e6242aa24d449253153e62868730a9ef16ec2f854f58a1a17c2a79c63926b553c602881d101794f9e01b93e6a9df15dc97f54ed8b8253ae0e19298a9d353a452194c4a9d300d4a73c1b701595396a61853ca9c70f54a70c5bb03294d6e298935aa6af4d5c44954df8f9e1bdaa6ec67724d54e1617082332709536e43e88a2a9b319dc8da54d78a1a1cbaa6ac05b0cfe1292a69c7130e2215c42b58798a9a308cc43c54cd8c6e079428e94cd0a79533e45a8952a99b25244559210a99703ac2d48884a99303ac9a954c783ca030aa62c6370a7923c64788998a98722744a9488b91160e2a92bc2e124ad530641585eea97f1a1493054bd84660942a5dc93712994bf697e85dea97314cc31254b7a75a4b2aa5ac5a9117152ce4558900a963121c32286430062130c260852b07cd4a160b69284a95f18e42f954ad8a5647baa33c48728cd52ae35383a891eb011c47a91caa953011c32b919f2376125aa53c52b098152961e18172a947170410654a18c9a4a0aa4fc26f026d527644188b3018146a616e85232351526e387874ea93322d44a354978076148c2669211248a125a946c1fd2519525628180d3253151ce3e0947284af0ad4157825701ea0ea2a49c497125e24c4477889d04a252460048084a91f13bc2c1548da5b22004289548b8ff64c8aa44c64d0b05521e8dd8250a77314849dc5485913a0212a41d3c70e6152063218798a8ff0a94599547d8b7e16f4a21547b895226f2a3cc0470cb61262a3bc7051121467603385230185169e01d849528ea020a2d2c5a70b4a00ec26684b10106050c8ce54758aaa4afa8cec495092e12c4259855d0c7a4672a39c26f23f951c638288b8a8df190c149825f04814f5e27293d6a8db212c3a4546b89de47b2a34c60d0b0a12faa33c52d259d519618e80c6a8c71c1416e82cca8c30c5ca2fc70505994fae0ca93eb0321517615c8278a8b3516424a51ab8a5246aaa2dc55f271251664b8936aa8af0ecc3ef545587460c9aa29c92d1262230444e944fa89e0452a25c04500ca1334a2554518be617c43dd87f70f31513e0038082a89b03aca08544ba7ce4abe9579388a89311a40ca5389808a4e22a23c955102151162e285c3288719bc3408798a6c3019401b84d3254a4d849f35441a6d64fd4a1fc8b512e950f601b805f27ce225444988d311564fe29a9c47f00ce079443c9352a8770a4c3238240a87313848f6543782b6167241ec2b310794cee2d494110c66462499d54358f721a2aa19c525112150c61e18378a85f123c56a542d845e4682a15c02b01ce09e41ab8112a853) (ReplayFast.packedGroup 6 0x48943a451718c861b948b852e380820d341a395330abe4b8ab0dc0572c354f7602093dd2a655bce1a58347007e094a72fc64d06960d1c02084d504a6397c33c8daeaa6f0d241a583172a6d4b8e0de92e3114548ee23e923aade3015405e5293838e4a4ab77c4e1252d49c61a5834724e15bb61a58347007e0932b47c349068e06d4b4755a580ca5692aa9d55329895bae28b84d12bf55ba62dd81cd0be9516e0d9945aa46f1c3c3a651ad80ce148c91b91acadcf19e413b56e5a4724bea923c19b248d5b8e2958512adc3047401856df8a3218c429e56c78a325b1ab6ec05f27e95b6e2d185daadb322344e18812a573122495c53ed83a203dc2dd93ed29d551360cd944ca89f0c0439a48c58c6e135c01d855f02ca06cc934889d118a513ab6bc1c325194fde0cd93f6a59f0024128490591da24122f0c4850ad61784967532f8cfe4cbab6ac47f0b46147c448526180b24982b69c13104e9574e2eb8519239a574ab68c52728d15b3e0b28b28ad9b013c270849ea32b249c49888ab113a465406256cba32e0932a43d487092d5b2615282d700be00e41ee8084ad8f18d429e561f83de149c31985a32c3d5b1628e94c4ad87014405e43dd912622ac44a91af07b95216a428930a803151c2cb53a383de50023a8c42d27451d2e3a885050e955b0607b818ea607121c03e9302ad7f054c0b956bd8fde204a99cc7a50fde1c7c40847ad8f5a0d8a994d32926715aee30095e4ad731f0c0979430ad6f0a1c39f8264ad6b1e7c36a96b387761f7aad8c3bd2b611f861dd86db0fc15ac62888507014e28e651c8328ad5f544cb56c75910215aae3da952aad531e7436d87dead4f1ea41b156a58f460d82b51c3bf2d431ef48fe569f824e05cab4ec12703ad4fee3d193faad371fac420569988ce0fbab4bc4670e9d5a5605280e0a997010ca65569385c63bfab48c1a1018128c60f98a30ad1f11d420b568da3a6462416782cb09fa00340c3568b8fba204cb44c95513655a1e2949403263d5a161b6968385c20ba484e5681ac024904b23567f8b52555ab3ec555093159ee3f88840acf307bc82c5677881a1c8c860567587821f04134837aace719349e556718da24f2ab37c8ab2312002400681e52cbd59a63db9668acbf597c0c1566d8ece42fab35c3c506f159a61e287e6accf0f143db91fcaccb148c9df5663887e17d2b30c91d1149597e27a80c2acbb1f0c0989214acb706740db9056acb3225c0405657849a465c040565583ca07a47cb565387460c92b28c8370e654e1e16d9386942b28542e785d115ed285650a85cd144d593e24384892b9559362c28622a54b1ed48ec5237a46e4a92b25c39f0b31587eb0f860cac9316a41ec926d0b365472b23c1b7016159160ea9210ac87072c05e564185e20704058563f84664682b1ec03f27b120d641a8798ac770d8c3d787a90bb958e603c8030ac6b17cc2f88513106a208c2b692b8936f06940f2847502ca26da908c0532c6926de4db822527fe4842b1bc1fb01ee505ab1ac2fd01795476384951ca27703ac04488d3123604540c384190aaa44eab19c3cd057958c61d182bcac5f0f0c1ba5285809a4a12b16c241006158ae0b0822cac53142c01856278f6e49629abd357010558969e885790269588e01086930981475601c91d4ac4301d4260561f92fe22d406144fba986021227cc4f9001e13ec93683d911b2220c168526d87b206b40c340c183ca08a447188e111a622ac06380c109ea49b2b0ec1b92591586e1b68272ac3301e44e35617838a4a32b0ac2af047609cab09c0f502d604e2b08c3170189583e34186710f31583602784a2ac170ecc1b244a98692115c25455af83de56bab04c53500f21aa426052c1815217141f192c0aa8b148caa2560785b602bab02c6792c070c048da53bf80ce22ac49993bf018922de13b8275047a0dbc3cc44ff8e0a0b9c1ec84ff116e235c4418187001a54d28e5c047239624bc441862b0cb608cc1718705237a54d4392835707aa201c22556018b5206840c1503d837218cc2d1903cabff00ec26b8494abfb010424a555f89ca4a5aa34c5a3128622ac31993f503de0174a345545926622ac033954501861614aaf54ffa9fe0992afdc065096557e617a80aeabef12544b885d4abeb056c2cc55f38cf21cda9b4c5db26d225d2af8c7bb0af957be92080acabdb20b439b54c18b6a18e4a6055eb836e555eaab80b0abd3137c99755e7867208a2af2c147130515a62e687a70ad14fee1d987dca7b701f49ed407b80f64feaaf1d5e107464782a7bc1cb29ed578604d83cd02dd577e16c90c090a7214c35a55dd813a05c25dfcbc917b20fcc5df55db80aa1292a72d4e50105006e015801b0271576605c830aabaf02740ba55d58a7e1592ae9c94f0a79573689695cd21d14a462439290aba30674a9655cf80f214bc25f55cd89ae3afaae5c153254157261cf838f02e9571e123824908354b069608194ab8b135c29e55c3802a5022ae0c20b06c94fce0ca93f3032156fe02b81392b7b00ac13c55bb8c6a5462a3dc45128f556e602784a4ab6f148caa255b58a3a14f217bc2f7016556ce0e98136ab631e843ee557f83aa02f2a53d2a1294e1662096c12d023e00c263fd2c318b3016c2524b8f98fe31645c583f3171d316663f83f707fa320262bd57f18b21b0462b55af80be)))) (q (q (ReplayFast.packedGroup 6 0x5bee0f485af0c1913fe0cf84feaddb1d64b765637836658dab76c4c72c3244bab72c0f7038604d2b30c0f7038a55bab1bc55f26d554de0e594db8b76064aa19d3ab2837036479254138b825c329ecc36d02e54eae971848d0eca57329bad4510a254b8e06c92df8eca3cca936c1cd0bed4906264910ea39f118c23d51c183865b028c9c1b90c6640f44cb92c89c9f393c06c8e5f8ef2135c72ac4d51d79393e79284d51e61387641388e49b7b16ec6de4dc78b76506a6e0c0a700de01349394dafa09a51347f94da9835e06740db8fb69b4b09c4a094da180324eaa6cdc19706aa03fc9e34d9583be5c340ee41ab808206ac6c591cf0165362e2d481ab0bb535fe00f81969af714343994d758fa61f5403c84c49ad7151c2bc4d5d816648e424a4d57a7124b7c9ac4d439c6e157c6ae4cf9adca4e22678c233290d271e3e984c492d306dc9b548dd8e5e14342f7488fadea5b1a440c5af11211de689584d91d591dd62d1870928651dbe0b293e7000e044a308c5af03d206122c6c34f06a2112a1bfc35506a206521a3c51b200505560aa814f2add01b6a9b8d43068e385403682d5008202bc453891f11060dfc05596fb060a1d9c72a834519e2371c9d38dc0868f0dfc41b806d05fe0b541a68349008202bc44f9189232613f43808347030e18446b591c127b10d1e1a4806d05aa010405788a711060d2c1bf88370596464c38084f711de0d1c0cc86110ede553c26a83370e5e09340ce858c8edf06746ba461180da0b5402080af114624ac41b96e90aaa470424c437f8c221dbc1bf90b88edf2374b81804108fa0d2c1a6806d05aa02bc44f887500ba229495488a7123e220c72a834906960b2cb8c863703c2579a308c06d05aa0bfc3b7806d05fe0b5402080af114e220c477834906961dd43088d9a8eeb010405788a711de1dd49368da08eeb0104057933512960d2c453888311de0d241a391a105960cdc3ba824d19f11dd61a583470ece0cdc1268da91b5e4e84a8d8d948edf010405788a7110623bc1a4834b1b4a184616583372dd90dfe020837e80db54dc0368d42870f1efc2bf438580820bb49ba919e870703dc0e2805706da04ea0fac5c5131901b6b1b804100da5c6c326804127b202b426a837f1b1619e46e040ad808207d424b406d815a58dc70a85c90c9a54dc3bc8387069a0e143b783490696010423e93d907065c5c44f88a3231221d44958499092e135c26a84c900da16344ac85650346061c27e91928b1b35ac33c8d7e8707193441b80412dd2155424c81f592624ab4b0340adac6e07d446e966111ba1934a9b80412e2a552445388a3123e24ac24c85d31caa02b20fad63707e20e0c6bd80ad1c3a49046ba40ad8c9a010405688a3125612649e5847d29b64f64a9b8387070a1c6c26b84d50992223c03689c912b207d49718e4e83eb1de43ba876f0aca20440fa4383ac6e19341a383831c3a4f6497181b71b36355c1b681c505b62e2a1c1c64d2a6e1de41c3834d0eea0e141c183490696010423e9717114e227c45188ef1106250c43a892b00ba125c26384d709aa1324447888113aa25a42c682db2326468416584f709fa397c188853501ae07840fe89c7107e1842b8cc3490696468416597191b8d5c6e1bf90b8acc342e4aa496611ca95c66188917cae2f0104b03519386920d2c0209192ae2b07d446e563786920d2c02087310e02464e16d91929b7b029c94981c72c6d23760208dbd06ff0bc472a9661015d07d6aa481b70c6e07d445284d729d2473427a85da83eb4b8c920838706fe0e141c1847d2a9206dc31b88a5266a536c95491cd1296176c9d085a3111e01b446e88c903ea05a4113571389e21302b88c01d005e09cab87c53301ad5c3607b8196ae17141439a57098f8247f2b83c77f0f1a1a3ab82c70105a5537e3e994deae0706d40db8dbc9af706dc0ce8d7aae0321d444956b78f721a3a727cda50cf2393ab43c497243b4874b6f5649829e05caad7c64d100e1cdaad4c36d04e94db60ab936ca90f011ca43559d80865672465c3b1119552c63c494b0a70b00fc9c254998a4e5262a64c52329914fe60cd93f8a8170684a05534f808a4d3a9a9c52326a54d0616e934087bb0b5c1ee557d863e5a1aab5c2d92c9154ee29395aea743145ca9d533b89ae56a28d4c067235149c60d0933a90ef0b6c43b454588fe1512936c03924e113e62d4926c8023004427c5397899e55aa62bd57d18ad0da60258368a6cf011c9cb491180724d9a320c47d2741120e241864081e70d340794481890224428e3c2dd238d161e022858693530d1c4d4469d850e1a72b52c6b92d6d584e0259612acf70eccb525615809a5852aa5c5232a95582e22c967aab1f1e8cb0555678a5a563aa8bc7b52acd4aae22c95168f97069c95546bf8d7e1f2ab7fc533040611bc06b565d88665972b51c4352d455bf602a849eab170f0cac546c98f7a1b22336c7150cd90f9e3ea83e6adf70d241a5870905a14f6602093d8adf321d44498084a41b483413a56f7815216ec9485193815e464c16856f5a43a125ab79c14f041954de02095372326581ab47c46106594f669ec82ed114e23bcb7956258b461832a97c87d115d4db60a985932c493956178968e9c0b1f0434449c79c0a271c72a5241835654bc920834d06924db2a6dc34d06960104a6d952ca44b) (q (ReplayFast.packedGroup 6 0xec23e88f7092a125c32c864f22020194a288895112646bc499953109661f3429f90b905e61c14b8f83d92a6a16cca8e834b264951460329419a7ce3fc29ccc03b2392196c17782a51262521c44e9490a3eb00ec0b293890abe06cca29513b892e12543268555283144769c491f527312486490841a84fb507c1b595b304f90d9e9718e4f06ce5daa845c5852a613fbe9c4855f0366551c49649bf90020fb246bc4bf098a1a8c27848a98d5a1312428c19f0c230f64308476f81ee08221b3c3670eca39221b3d77306ce1dbc3b288a92d8e453445489bf213a1d7c428892f11065d548aa84f70ece4544351884b0e960c44bab4851937e1d7c84e91552eaa13dc29c974f20020a94aff8555007608cc16b8851112a226447591af255209349a6835706220ce48ed81e1045608a40b08199026d214616b82332e9e2444152803b010e02140b0800722a21a8c425874b06224d3447c88fb11da235c42849bfaea25d52084c109049922a601d894b129a234c4758929112e42741528087010a05840b28009000e214615295ff0aaa00ec16b824d06ae451c80081372622073c82e84f921811dbe3b2876e858b0f9c09d813507860b123b7c3672ee6029c428875f2d8e22a43b7914d22aa3914a28476f82ca00ec3b78087112a23ac4df909d04660b5c126835d218126fe0ea96c7223a4532454c8a91262227484e91a5222122a642889bf2d8e1d7c01d847d2bfe125c2aa87ab1152225444988eb12663fbc845830729e24002845c1d5227608cc16b824d06ae075480080510276039c845513ba142447641794ae915322a42da90a1234a44724dfc75f007611f40b289bf112a224c4758929126657fc24b87ab1fde44eaafdc35d049944ee84e823305ae0934084908b90ea01948884fef85560a94150908b0c7a145cafd48a9937e05840b288a929e20744bb68307087e04da4dfd5a5010e0a9484548518076252c49495ff0aaa214480094f1060e53c40ea82d5129a225c4a588eb0ede021c0428161001204dc1ab824d213922a67e491a51fdd21464a6889702ca021c3b7c2a521390d9e3b2975300a65dcc05385350ede1d9c4df96c72eaa145c8a6836707d2121c03c927322a21a8c262858f0a6a5e1c425867d11510d9e17e853500a6029c8a8866d2222121c03c97270d4649cc26285950b1e3aaca0f836704ea19f4965879910a21d224dfc7670e72014c121803b129625244a68953137e24a4499889711ce57fc24b85550c9a1eacbc1900128324304bc3972f08ea451c89d9784af0f14d4722911122a201e4b9386a3109613143a485950b1e3aac96587e30ded44ee0dc81c301ee4afc11649bf929624a4ba7476f80a65dccb22876f2d8e44ec8a680a7137e57141f4848700f249cca28573387b2067c5e154518c7251424dfc0a70c5e39148008925040251444df513bad8e4534b2290c1036211d40b2803b2276571411688e311a65cca89dc1b108ea18bc16c892503c207f4112905d11c60f6489d5451890e16d4a858715200207449ad858f28a15cce49281e103fa5cca3b7d645129625344a980891252225c47395ff0aaa1dbc860900127da5dfcbc2d05d229a18d4a7f57838a2e0194afd80852f030a8431e577f83a216d4bbec6390be138760cf822c8edf00ec24b864d2bfe1554b22805302ca021c14e8341218206c43b7822d06ae18bc13a827901720d4c11e85f71c3a17c2bbdc1cf242152be2da94aeaef310fc09d57778ebe3b02bbac4870a5e36f2bb9c7651d7d5dc631c85eeaedf2144402576d83a217d2a0cc05305fa073c1b6813b005609ea035c4b1095e01ac31e49458386506231ec63d128a1a6a4c8c99113715dae97180e492bf257c4c95769929a5b1aad9c1d306da125424b85550c9a56cc09d83cd2b795d9e41c886ca5c703649715765a712449abb1d721125d23d647a973aaec3196cb90556f82da55ba971d2e31e495d7e02682b900de028c942816b283f50a48be96ed283d51561cf9454aebb118c21b847aaeb7102c4d45759869e0d4c13c575785ae4d32baad4c5228d5d4e3af9154aea3145c888574fa712451aba6c04727155d2e025816b01ea04d22c4c2b5055e0ea20a5c313062a0e2a074c0e900d2058c2c4814aae931c144405747838a0652ba2c27704f20db4185574392ce260aba0c14f075155be1b5956eae7f05ac07a815ea9ff07a4b945325a64a53fab9ec1b125915cee38282e326995ce64b69292ae6f082c9fd44ff8b5213fab9ac75f0ece459ab99d24720b95cc63b39150ae5f18d493754ab89c62624a5584c0ae5b119c193572b8ebe3cd2b86c04d056a5c32982c1e1260956ce1b695b2ae53067c964572784065c9619191da9aeb14bc6ba572185de1c149d55399834200ec0b280eb2731598e1f38030a86737e42658e2aa757220c47794bd066e4d32750c5a92e41393e2468e4f275650ccad595271d4123c638294bd11e21c929f6d311038616eca78966327d95c8e0068118ae4306842eb571fa1720fa427f571d803e072c0658c44a3ef25b435291f6ae370c8c101917ca3ef25b406891f6ae3311d41ae841a9d570ac475540fb81f6065ab8bc4c91e3d5c560e585bb0be95bb635291f69c9f393c9d594332dd95c361b58272addb1234b7695cc91770594a26819b01d622eab81c2d9033e0f64a8e859b0c21) (ReplayFast.packedGroup 6 0x513428f904b0b6618bc11683390e0a1c9444885ad2db208e4a2f45ab8206058433685351c2e386c05586ff0df250ac3f187e511ca05cc0a9814f0aa64a7c3cc92cb06221d1c40d88050e0a54021e7c06f009a131c15c80a32c32440429a8e171c3611f4326848f0e3a1bfc37c87e50d4a16ac7f8975f225225a489f83cf224d16ae2478161008202ac08181af022a05cc006814f2a8e4a7a1e7d739209500860358021225e1d648964021810601ac89682f5135e02ac38e871f00420392100c6332db500860358083225a0bd4abd8555134e42344d7864f0cb219344d5912b008257e4453891f113e385470c80ab08fa546c15c9101004244a4b6a851f227e449c448904b0b5a16ac44689590aca06bc100882f2dd1080685c8475192e106a010c08300d644b417a957b0aaa269c84689af0c9a26ac89580412bf2228c495889f12664624453891f1c2e386c01091272eca06dc7f883cf06ae0db42d840219096546c88082b900de14d470b8e1b010616d449286390042188c0f0820103fa3fc42c2941f2096491c25787e511bd16ce417926c8b6342e423a841a879f0ae403795bf2c2605b4a0f427d87b25a32101c28b079d01ae3b2806b098e5534a9f96192ea501ae04182db2a9a01ac1018083008202bc99a894b2d8e55ec451892b092e1eac3af88a7110611f47218e47213a45548a686510a6a212c2d98ad12eaa09f449285b103fa41722d9c4f70a2e4d3488883110d461d2a13ed33512965b1c8a6889f126618bc29c9755112216d438086230e92161434a86a3095e4442101c083008202bc99a894b2d8e55ec451892b092e1eac3af889f231202acba781af0ab6390c723909d22aa4534328884b124a07840fe830920ba03ac4d681810b660f644ab893f2182274c4e4882f2c16204465a406b81060b6caa68083008202bcabd88a31256125c3d5806a8043015c02084970c9a02ac492820104063aacba2802104f901ae32680af266a252c3af889f12661adc72491552d8e453403597870a2e5d52035c5b522aa14d4724864d04865e1c42586390a2e5934035554d8eca5cc2a9fc48d192916c62d485b08edf03d43b7442388be108c4c040f381e6250289fc51f11014426884913ea9231d643b1913ea8eb0674af79324a85706bca155459891608f40185451869e04e2a0cc16704594e6628f9748a213132c88447078e0e16b4448534f8b76065a992c19d28214b8e3dc8690a5ab27c441f52d3877e0ea295fc657290d4a0e49491c8a27755e4944503d8b524d3a76fc0f90af1393e1ec951c99e31d1c37b4b5192be54fc9ac4b2ba71225c44af49db8b0a0784b12495f8b52157c0d385d691ef4a84316474586321c24119932c8c23195c16b8cf08c1357544af86be8c0b5ae41bc87bd0bed0d9e14582be8457118419340839c9e4b8c1b380832ed5060e117928281071d14756912d27324234041912904565dec85c84750076060c0289127209606e446c80f7038651d4a2c418383d2464c8934083a25208acbbd90b908ea014401d81d10106225444c88d312524aa424a855527da276c825408384560744894977b217211d4028848d010605840c1904b0c0a4a4c07b9495094e07ec0998dbd09d20dac23d8aca83070bcc01d819f030618442aa8ede810708ac894977b217211d401d808322760194302d1012eea412a115d399211a23dc0b8903d217244a423a9453007611f459588951126226449492a9092a155448c904b0b76072ca7b85f50c5e2164433822b16a21c143048605112124660f48918965742e4894847528a600eca0c945100ba44ec82585bb0396440429790b908ea514c24680a70eb2121c85c8ff1225e06c446b8b2b07ce065422f9416a277067c89d503dac8a23da7f3c19f0c224b4ca7f49db83d2067c7f3941091b318cc81e81b913b5060e23a81e90b5e067c89d8161026e04d41ab80e7030623648c4891f11c2106c96488072a9944ee0f48083044a001c47188d328213f9e11280e7257d2f560f492d5289924c63df85788e8b44b4756874512625b5c8254931a732423447b94530a6600ec05385b52c8a42e45ea8555092a24bc49689311106230444e94512832002402e80071dda3ecc7f381fd090e54dc06b851307aa0c44b824eed836204525ead04b0c7253da3a2cead225a4e643a2908c9233067c11247459d5a44b43a28bd5123224bc48f8eeca08f1b8c2624eeda24e0684bbd90b905e611d47764919807644ec85c82f308ea067c48c88951236449c776c80d1dd9246601d913b2172067c23a82f3092e449c406949107b24c9420c89190106247c10c8973208d524623e84fe97ab3ab4896874500a214cc24680a70b6a0744b2290b908ea067ca48892f11062f5424380791aea144c93990b929e20b541ec977f2a3a15b42ba92cb225d2f562da853309d22f5431c94af0be2216c2b6929b0c46080495054919d5a00ec24a85552efd1d169cc88f70e8a423247bd12723ea3fc23a2d4530a66029c2da9645217211d40cf88f7090e144ca4888992552089411681e10c5e476c31487452b671d648975491ac8a42e40cf847505e6514c01d941900125244497892d11064aa411281e123b6551e188945ea9234c9424b545382ca3fc2992c009033e11d417983d92a6a23ec48e871f083123de47b8931113a514488048f787d2))) (q (ReplayFast.packedGroup 6 0x29403c8db50a2e1344042875f0ece225c6e48dc3129a1c3c29a8677298a4eccaed872f0bc636fa640d3d70ece370a5edc47517b65f3c6d14bdb85b25f3cbe58399072e0e341cd8351069e32f415e8c8118820a9c1528d0f0cee33246498ccf07fa02e45ed4c4186a20d3c6204c8185b20d441a780e301963204620cc3301723102640c2d906a20d3c1aa82a50492320466280b907b2063c67b4cbdaf9612140528399072e01bc9eb8325197a193404b8582997b0b645e183170ece351a5e1c351069e31dc65c8cbd196e02e439683fd17855f3e02a83011bc95f361ff9534af8f0294be357cb814a121402a9272a69f0d441aa934eaf9308ccbbac0432ee95f1e0249344af8b08ccbe1c0432991528e1cb839b06a20d540c794a306fd5f06bab8dda9bcb0d4c1a7868504f52f761a8835503c207940f78d7117ba3792900d20119fe13446e7520189ae480282ac0a706a60d54ae780790b0a00c4b12803320aa25e29a2c35306aa121c9a257a983965ea2bdfc48706a60d540259344af7b07449ae57bb80de5e0a5eec5c1032d2f0e5ee83ff17855ee60e697a8af6f0e341cd8174af6b5e0cb7e806f01c1025e047809724e55ece3d496bcaf6305d409957af860602f2bd6c0eb28155eae0458174af5316ec1bf458d83aa20dc181858caf4f1d7c68a562d8ebe392a241c0790a5e121c053848309820f9c353962caf4b19d49dd579989ae5e6272ace551d2d598e03c852f090e029c24196232cc55e8e8b484c4ae8f03dc1f19746909f21cc43787e5109e0ea2bd0c4df265d5e6ebcd9128a6e34dc42fa579f8f821e62bcece170f315e6e3199126af33136c8734b438af62d0abcbc1d30be9565633a9594914309dc11d86b511415e562648e96af2716142a953a5890a074c41b91ed0ae649ac9d297918a0617d2bc7d1ed24d619fc277460587861812bc6c1fd01ad52e62e081fd2971237632688dcaf1720ac39b538581d64e1248cc1e9289a16bc48c539fa73e23e2bc4c9550cbe1dc4407524383d2490a6bfc2332e7654d418883d51afe035a445c14511155e1e2e081fd0321571e40395c681e70514079541383fa504abc2c0f72e8d5d7ebaf944caf071214027927285ef00fc17b575fadf6236c4bf4cab94ea092454241d783ae5d7a641cc8318720924655577f82a61672bbac35d04a55dc6bb88edd00863beabb8c03f007a3efabb5c8eb11c55d9e17194bc8303166c0c04d659aca358c1d45123899213548915107aece44f42659106aecf132426a9120ad6f3c7c2658f30a04b122c28587332d6e1cc248cc8d312f2183a46fc8df09aa24620d1c1a3204957e60db95f89f6f053c9e24fafa69a427a0d4cfaf035207047db5705808224a4b824a4394864e829ccc8a327321cbabb2c68f0f821efc00d4835904620d2bb0c1b71fe55d7e8f58b8eaeaf13246fd4be397c61b045f25755836e369aba8c181030a003427e82d0ae9f1ae4aa55029833a06d48145749a9460652ba2c43d02715c9e188971f87aa0b2ab00c55f228d27460f289d12c015c1624b864d0e6d5bb628b9518ac9b1cdc6bd964d0be54cf609d933d02695b6e27a84f726315b66025974b02760d541d44d3f83d23d5a69ecd3d1a7e1e62b39c50d0be93e9628d8fa4a3cb19348f255bf808202bc451892b092e4cd44a5889f126622acabd95bf2b6959862938d5cac9b0664b3955f9833a418aaf7c1e52c01575627184beab7f4b4ca28554d90321e62aa3c8370e6954fe3c58578aa0307bc8ce547787a205caa28d54b2b6e46748c8828704ca2594b5d543388ca1d3a9dfc5230a624efaa15c35528a1508e0e29298a83f1f4c3e786fca79b0d3c1a982729487290caa452d3a3221cfcaa54963832a03fc3cc43d78286258a1c5c34f25a5059e981896c82c7058c0b383d707154e6649593b4a71f01dcb765381a29e07f482f535787b254d40068180a5f750cc26a84c91c154a7e2f688389ac313247f447878efa1e1c3e8976699f333e46b0526d8b8e144a923c5c525b2063a920c4c9222548e689484c9221944fea93848d2b563a8a723c39d0d69390e97d92390b0d36266c48e4309963a8a721cebd1b131364266910e9b0f361c6c483a89a2301d42614d0f9a22343c1d44d5d80be4d5a64bc7d10e9517562d185d49357196c329909a93275d0c4c949598c9a4f3248cd24111bf44ac26591008e3b1f3c3e888708cb3449c2af8ff08c9f07d40cb45fd9f1213247c045b3815e229c44f888311564e3ca2f45b1930246fc43745ad8b5a1ee437f45ad8dfe1bf432186908b570f640d4968d2701120e03c84be879f01042f785f30aaa06646ae438386da5982041c239090501ae0ce94228043020c05580e500d644b4ad98083008201ac89695f9114e0084bb0908c804301bc01084c701060104035912d2bf222948e692a9114624ac45f88a71106227c17a8e171c3601343b1912b2c320ae40518161079e12642aa85ab1fe25d7c8948383217206d423a8919044a412c0f0929311b2449a1c1d10108fa0e0c9cc904a8b57020c020806b225a57e4451892b093215540b08021098e1d8c8959619220219b445292a9117e229c441862b113e0bd470b8e1b08fa06bc2c3855b0ac2449c2d5867d11ca16b485c83e908ea08b411281e1124a44a42fe94768b5b449c8c48e151c320fc441797712252) (q (ReplayFast.packedGroup 6 0xe6c1a8834f294608140be8475197232dc1fe8ba682fb0d446da8d6f03ca4d4c60d817d16b525061cb838d05ae051400980cf02fe0d1423d97c70f2a1e443c287971a7a34e426484750a8202e41a894a32e6634d22a0c0a5191e29ec04b434587320e5c19280cf2f8e012405287950f221e143cb839b118e0c0c2c68205017a073c1a28d3d1a6a351469984c90c6e2caa1a2c31714e6304404b81e518f213246b9417f85ae5f1c1cc83970736373c06c8d3b064a0c5c5ee91911166241c0bf88c706060814608417f872e0e341a7847b1b6611d41a18cb704922f0a0a2c0cf2f8e004c0a28df11b9e1c1428b817f01b234ea0bfc2d704660c5c5ee80672361051616b8233068a11f402380210eca33cc7078d4900ce13249bb8317115a22bc45591af125221e449b8949269a125424b85412b6e5b1c386870b0f5625040a29742820f1cb434840cf802602941cb838d06a2038c06780b7017204140838cf719fe0084181847b1a9633f2083c01317b6038c06780b9014a02dc082810705aa0e341cc82bd072e0a944ef830308f605fc6b78475188105fe0098bdb01c6033c05c80a5016e041408382a505aa0e341cc82bd072e0d4c1aa847b02fe29445008031019a2dc419c8b7694a30e341cd834f06aa066cbd88d4e82ff0d441a783d918822dd42048c3e820f0e5c1c683511b2235b4010830308f6352c6c6410586a20d540c7837f0196142493940cf81c60e341cc8bdb057a004c052835306aa041c08280bd166a00c402e8079019a033c065920119ea05fc52882d91b1a55fc0e481cf199129466048337072e0e343af83411b62294463b4c09872e0e34616875f067236c46198a51aa1a10ec23d417f80262f6c08380a506a60d5405e8b350062017403c8cf52b0a48041c68399057a0a9404288951126225c475894d05ae30b460480a506a60d5408380bd166a00c403c8013071a0e645ed82bd06a230c4528805d072e0e6c11994bd063221d4326817f236a37d46c38e112e3a070c9d08c7299eb480467f8d0119f60b5c1198517008e33d424b864d236a5e9a67ac92f124e220c49991a10966345434a9236966b0e341cc8bdb057a004c1cb839b069e121c280850b24022cd467d8cff04660b5c02394a914a629d453e8d0f19560924371888f1a1a51b4bd34b35966a33d416b82d91b1933d659a957f0392073c16b8cc99992364259aca53054a364459a957f0392073c664cda71ada44746a64b35872e0e3423d8d8d08ea29ea082c0e3020e2f6c0198051016a320c0828cfb05ae2cd2641c351069e20b42254b35872e0e341a8834f08f62e3c67e410580262f6c0828397071a0d441a78b35054a35344628da70b1a11ec6c68c2f85b22e3a59ac01317b6041426b839b071a05bc1cc82bd166a353446281651b4e2ca4bd4819b1ad92cd61a8834f166a059411982d7290e30c46178b6f0c9a0ff410f821d1a9e320c619886708952cd65998b35010e092c99f410587360e340b78399057a364467f8d51054a04140b28de116525ea40cd8d70820f004c0834bdb802602941cc838d06a60d3c0298bdb19ea49cc07180cb1aaa09ec1398cc9058535561cb838d08f60d441aa8301017200840c78db31ae2352e23a973299eb2f6c0098cf5060214241cb838d08f602e4071837f004235c46d9819f1a2711d45074cf58026014c1a98399071a0d3c13d82730586038c664c679020d2f6e029834f06a60bf4139827b07320e34161867913bf004c071810780421d946f8401387320e341a9834f2f9601545ed801305fa09ec139867f011a0b0a009cbdb00aa5f2c1cc83970736004c083806f064a231c1028cc913be353469b8d6d062e066c0f28ccf81722d6a664c34f06aa073c045813293bf2f6cbe5810700de231cbe3801306061d941cc8397071a0e6c6b28e0f1a925f146c148c78392528a442d1852e75041e5ed8013060633241c68399057a041c3b28d12820f0e6c1c68bdb118e05bc18197cb054a221401c805d069e059404089df166a02e444a8b29020e5342664c7651b59231e02a838d07360d3c1aa81cf2f6122163b28d62820b06ccb67401399922f6cbe5805d00aa0e641c696f12afe368c0cc81c9039e041415e80e300f20334639839b071a05bc667801319ea355415280390a2e134427d94c4802718dc119804302ca33dc68085a901d611fc28b801310fa22148e688c71a26342ea8285da999f0e341cc82bd16660cdc59d4c7387360e340b78d5f1a160594a3f410597b65bc40e781c903320154abf97cb00ba12140528399072e0e6cbe3806f012e022c10283252dfa155411981051afa357c70097c31a89041631b81051a9634cc0f2831718210416119834f0086333c69a8d73062e11fc9bb8b3b18e622b40828878999f1e543c887850f2e16a407585d712d622ac8c4887527f211fc69e4cc985ae368a65ec4d127cd2f6e5ed8db899030c5c63b4bdb99022f6c1cb838d08f65f2c07180cb0eca11d43c8878506a20d3c16c8cbd01723214643883907b25ea46c14cbd86a20d540c797331b05320623a8bdb072e0e3423d97cb07320d441a7806f064a1d946a482d9062e320465c8cb707fa324e05c8ba699030e5c1c6847b090a02943c8878506a20d3cb788c85012e4a7cbda4bdb872e0e3423d8bdb190233f407197cf1b1a00e415297cb00ba) (ReplayFast.packedGroup 6 0x27444a44d7d80720a940424d738cd25e921a2c0550689324611e86a9192135c65c782a505ae131ca4494bc9adf0a94ab94d6d8076225c49593652ae100564be80150689359628b84d129c9358e91283249abf14143974d558f261e042be4cc98a525192658c749065132be49995b69953332465d8588993732a46588caf2b4e326a196c46d0659194e78186530cae3c12658ccaf19361b1c6584791862e1e44b084d4d8ae64fb26a5c5c52e8d3526b7784e100ea52c467f463f8c7e4de26a3c1af241e498a6a2c1ef0c62168c2eb896b12ea22ac47395e7018d34f632695da9a77576c3978555277916ce17a83170b6534e6298874c9a6f3654a924d358b8202a424396e285a746141694d33860655fa697d72911c623844e8c8d311562742696d4d3276524d6456893525a534960fe86289a3b16f42df850d0a62212ca8687310e922094a404d19814a5bf468ad2f51901343e1818d0d905a5432680c55512d133feb7793492d9933f60e4921099f701bcb874cf98526191c3594cf783ca46723a2c2d70e8933d6085958e99e70f24b5f43658762043c1b24cc98efa54fa65dc7970f0a15e265cc05706da09ea65bcf0d1db6069c7744c918e22192a647d4432ddd320e2da935b247e2492640c4852a1531e663c8f37035e401263cc1b3036e3b9a639c04d2812028a620c68500b609da61fc82b2a1930ce2a78157020130b616d964691ff236c47f93189837234c8d796db117130260098dd497bb01e429784c0971f0a945c7435387320e345bb83530cf20b0a5edc00523412f0eb7a95c486a70d4c1a7830127c602d413d4ba78afe17ba5c7c05f07ba55c2308c2a70c212dde1a9834f00a60c041394b35a99e46024efc5610c7923f6053835306aa121cb1c48c78e1e542a29bc353069e19e4a2e44f3806625021a2c67709be12820ebc4db11f900ce41683048027004c0198b7700421d946f880e502fb029cbdd406b817e0382019c76702fa00cc0eb834500260e5c1cd882d00d65ee4b16870f0e5e13cc10289250a6e19dc6a38d811cae0c5c0ce93948a6f004c01981d700d65ee4b16870f09e617243b3817d0a6e497c4638d711b9e34ec0ce938689e70e5c1cd853514a21d3c425820880d71d7c725876700661c3c03585150a32145c3a7884b1cae497c703406b8e1e01ac99a894b114a4aa40eb882d0ece05f40198013072e0e6c27989df0c6e53142638b3516ee029c29a8a510e9e07844258209031a4eccbe084872c32415472b4b778026038259ac351069e111c239822903c20384528d29d22f9277e0eb882d09e61c3c035933512961d9c0be80331ca2497c4a08e011bc24e1ca8c8d450c6a14d495e8e4c89e71c3c035933512961d9c0be8033033206dc0d7819d1ca2357c6be925f1282528c9468e011bc256ec726406b82fa075c1a280b12c7a0664baa82ff190500ce1cc81d7072e0c9c3878767006613cc416806b1ca225046f0406b83ae0e641cb83270e1e1d9c019882d064a14d405383450026594439782ff0c9a277c69785371b5612149d9963d0466542c2dd88a52306395c6c092a9068218d403549df83ae0e641cb83270e1e13cc41689411bb513ce0eb8399072e0c9c38787670066123429b83250a6a13cc71b88c783ae20b4387834500260e34b28872f05fe19344638517099202bc68c8047111e34b442589250c7252bcbae886e815f01049e580af0332553a463c0131a3a365c020963d114624acbab84968a6f1e543c28e51105a594439782ff0d1d00ce1a280130066231c4a593352c8e3492019c7670732075c1cb8325014e0c441a2801309ee145c29b882d14a234bc7059647090e01e4453927311de220c019934d13be36ac6f5805719f129461cc8397064e1c3c19285351bf613ce1cc83970f2e0e6c27948c78c6e14f43b388c71c79277e1cc8397064e1c3c19280a7071a0e6c06797830e5e36ac687864d054a52f24a0c6770e5d231e1cc8397064a0c9c26396191bf6134468493d72f811e46a5983428b1b06340ee41d7872e0e3423d801303ae0c146dc858d01c2121c1828dc101c9163600980e101ca004c23a924b06a60d441a7804d00de3704bc18aa515720ffc56d872d04f20ae404f87671bd64bec56541d783ae36e2279c6a328da56b20ebc013068a0e5c1c6847b06a60d441a7835508ea2e3c642924b14f60394070806f0062012c0eb81df269e16ec2f580d101a607f46488c770a2618d418c870f229d0d1616d817d802634920a2c637008a554c2af84f52a79033e02d82ff1bc9025e17f867909e5004e00980cf028a0364be3804902fa025c46383030b1a02f40e783451b9e34ec6b88de11aa2145c2a0c0672f590d161cc8397064a5f1c2a0851d062e0d146cb8da72aaa35322a0c7950f221e143cb8d3d1a8a34cc0bfc5172aa9025e0be8399072e004c067814501b20c94be387950f221e141c6879708f605fc04b83171a6e34f469c830109920b6423a8540812f5f1c05283451b2e363426484751526025c65d4345af8e01240528353069e0c0413d82730cf2023404f92fb152a49ca0bfc399072e0c946c88db31a760c0416c8475190105f63b28e44828b033c06c8399072e0c9400980cf028a05fc02382d704665f1c052838d068a11ec4a0831702fa02e463b8a7308ea025c6da84c918f105f61cb838d08f6))))) (q (q (q (ReplayFast.packedGroup 6 0x524685481a1203d52360528199294a5ae41e196a1291a53c436a825d051a022c8bc548d83320f0cb5094a50256523413180bca91b52940cc812b017a21941e18bf128fe118c0cc94a52d8251cc6348c550dfe409aa44c0092659520685c81bf035a3eca62ecc5d0ba6319aa3fc3c308f551a61e1946588c211ea3c0c3c32c5e47f41468781048116ae1e1828d006258bc026816e85cb0b942d5545d88c60822a28c461052a0e2a365c3c3023a1b2aa24ca0705022802454c07d0a5a22a2814d26319d53d56a6f8e40996f08ec13b46d58a1217c20ddd0290da906a60d08f54834706ec65b81a9037a068a65bc1bb196d511e08e8172a83b181caf25415891e43ea3bcce4b0ef14a7681b90ab1ef64a74a0a46939a2212fc2968692a82f219443485f6a81b19e437f41478776051c3039222a04f503481381a1218950560f28b5ea81b06e40cf9060a4bb49741e195d6a4bb04ac35b96b918aa315c321849f0d1145ee98186b09deb1ab4387852d19d61d3a545ca8b0db61b045c04a8b97061b145ff4a2788c631b2501c62716ca42f2200ca0315162b1c2008a26979b024c0ba46c7978a1b1c5e64ed98aa620143cc4ceb8fa211941c54cdd823a516414684870d65336e23087d3052e0e2a636d40d040912e6321926309721aca635c6b90d9e1b3466e4c69813a45e25f2c64d0d9a4972487c12722f51b560cf8ef4837706ec36a8ed9035a3b9236ac1a5121d06ee0dd81a88d7b2de436a8be48d771af435d46cb86f21e0c08046bd8d961af436b86d318d91b2e63486c70d9631aa634cc690dbe33aa66cccd90d861b646754cd999b61b0466c540dae92063a9fccbfb1796100c5cc526385264fe292eca6b0da22c528b9d25d22e6498c67554098ba6174457753f985320a325f8c3c308be11ea5f7c45f25b12d965b28bf117de181c5fb4bf18c0618045f84b6596ce2d942ff8b6c806b3dac85780351d1d43863b2875921c14fb65cb8b9f0b9a2e4a9e4cda52e110a3609596e085130a3414453bf8fde1164a8989d305ba511a196c28b01a20cb29dec3cd2bc2026cb1853b98fe2493c9d5c3192a414e56a5d95b6a71f1c5c2895379860e5bc29b2c5b503a215ccbbe4db18a4e36c29adc1ef2cc14d5e02093c927e904f603385230279331e1318cc6a6a70fc44084289851200c2421c5e70af51e7e3cf86cd0fbd116e3a0845b0fbe27c4421534f88fa1dd299fc55f2ab1470e053853523854c664158940a5fb18dc97e94c49eb35954b3c8f58a5eb1e8ca2b92d3a88e26ca95ed2bd278e209433a8736a57b1cc439986750cd2553212ac0390101093e12a8005049d3a2e1c795c927890aae95e82ab1d154af615382a51d854a7e32d865521dd461646991af26ad0326064918505954a761ec9036a51b15dcaed526d8c8a090230bc617286d30ae3c9878d0b8d308661087411855192601782410f261e34324926ca4c71b14635525f83de0794832525d8db61b043668c68a4971fc441f52498dd248b22cecd8921cd12ee1f38031097605742ce4fd1839e3f4291fd1eb25b203dc2e28dc8a46f0e741c782bc91d300e447441ff8b8253ac4a281ff19fa5232914c51d13a25b12845c6251266422a907d19d299e5bb2900c70f0a624eca2d3c9290b4d46c602c94430941468e0f4819d241e57428c7c0671a7144ee18180b92cce04da6b2c0651ac932069658c80a23b18ccaac505580ce532a812c32322f93f4618196c2922355c444a892912213c0e3f788112b02494a663c3c12d41205640a876b102d2f06366952897770d3c1e083a8882b098cb33440f882a0fec208840f17a110565e08bbb082a331a5e0c40308022f02662c41108063312776c1651dd93ade2818505100935be19b8bb894e31e8c52ad22928ad293e527833d06662952527ca4f066e29c26a4c3f5081a101c6634d39ad8e533c9fa4caf890a19bc9dd4935809e352244ec47f00ca1344b7c4035806a22bc9bb4035806a3c2c26888971ade41cc3af87650ece430c8609605217d00d62688035113e24d46574035806a13449458eb7113a34e275bc4d1112e0cf475b4d3980ca134428b84b10b0a5bac34a88af129a46448ce853d0622078439f862f0c02430c85e925d1a7124d62c284d10a2e227c99a88ab129624d48ce853d218607843178601217a49749df4ee980720a948d14e83809e138403a80a29cab395472bc2a505570aac84d4e559d220a9c7414e51836e06bc7e84d9583d23652082c0a9020939361ff97b29c975e6472a4e3d890a409271bc2b1271d38be3b2949083db1d94b9a40e983da03a245dc0371175384623f93b88a8b168c2a24e0f85ae58fa648c6711921382e07b944886cb1ebc1b24537809a14da703c5bd2829020e38580829c0314c489d407180e25cfa6fdc3bb2d51055e0ab941c9bcb004c7174de18a5a56b26e7c1d32c693726054941687b70d241ed48b7aeb222da6b8c2dd231d23a69bb88e91ae1370e07581a7249136fe15280352c7a460c45180092cb136d6027867f0572128c13a96b924f136c6a34961f113e54226d6c8450e9136ae16b93aa9b4f22ac67b4d97915624cca28493980ce212c298813d8e9e1d2418886950279227602f8939113a22d404283372b413656a26863503360594a064d8d80ea52aa6c3c4c92b7d360e33f96ee9b03139494a49d19296) (ReplayFast.packedGroup 6 0x2846245834f0716466411f803090a70a2415f478d8f1a122c3c9804d116e214c4f4c50f0be927564728ed893470abc65b490f812610cc21a86d50bed214e026809127a51b7e02480bc851b0db4120828c8daf038404580d68dab0f0c09781728da7482c0d0905a8d97157c7da45ab85ae3c0222bd21f1dc51006049843508621cda1efcbfb17d217345f940938786024c0ddc39d08f5051e22b83de81331014b5e409381261adcb34809319b2051cb4e86cb0376100435b83c3057e478404c8091014209a412c844f09721b4c5128a23006112e650f924d0061113e5088a13006110060498cd9028e5a740dd94692d720f0c22787c12e1210041bc444f812631a462a440182561adc13082691516482432186b11dea268c243924d19ba12e424f409381262194049886719b2051cb4e81bb28fe118c22783a128d233ac5f885ab0dae10022d5c3c302ea5ae404e808b013616ac0708cfb14a2476c06b88d1251e49bc89c45ab97921b545fb4093812633ac2d5886a880317e4bbf8b64812716ac1e1840128e633640a3969d037651fc23183a128d233ac5f896b90f6e599c1bc825d04c659a40ba86d701265dfc5b286de8127118c1d089e90c4e52ccae580930f26153442986f88dbf17dc8a194cb142a286a36bd1db01c116ae1e1840128e633640a3969d037651fc231844f28d233ac5f896b910d21b5c2d58bab16b62ee45da8bb10f56243c5b896b31362493cb4d95130bf2181c39c873d175a2ecc8b4977f0f2612dc37f86b08b570f0cb5c844f28e61b5c36f8bfd17d22fe492d86050b551b7e1e1844f28e61b5c36f890f066e2e1a487c263013648da36fd25b13aa26d419b95291706026c07246d797a2301c5db8bfb18061fc43a0883f13aa26d4a94440197e251a40dd8cd9028e5a7467584010dbe0b642008bf1037633640a3969d19d651a436f86d707860cdc5b78841813605d236fc64d0dbe2e7c5d08b8d17124ee44e193388dbf0b7439b90c0880333640a3969d037651a46758bf108021b7cb33890f04d221045c4833716dd1b7eb5c83c30dbe243e5e58bb1058e2e6236fd70904d21b7c420c2dd218219e416d8f0e8dbf2e7c5c98ba1171a2e245ce8b6f0f4e4ee44d896b2880333640a3969d03762fc49fc8bf119b2051cb4e840128fe0e8467596b907861f041bc970904c2532c0ba46d7974a2edc2018b888c0b1e843d38c028b5727c43ec4147921e051cb5c94170786051ca3481bb19b21b2ca5294f128e60b5430296b929220294a3f844f19d62fc41ab86d710ce05d463496732f2217d404d808b18aa1bfc3a785090b565234117825d2c46426c89590e722a2443c264865b23791b5e2fb8bc917ee331c36ac7f1108118160a380a52d720f0c31786050bee1b54a7896a104ba5eac1464147837651fc227946919d65ae41e181470f7a1b24b5093e31072219c43287e90dbe210436b8bab066e2dea420cbf7175e2f9c5fa8b7d0f421d0496a87818db65aca36bc1470f7a1b241e196a127c620e43f4878f10ca219ca3f80250376118c227946919d62fc436b86df24ba21045b187a10f012d8e5da833717052d7e03f80e2908317e48b48b648f031f644d8924f2c1635bc5c346df8d920f0cb508053198e02f236bcb5f17a62f3c301884113aa26d45e087e1179609a45ba414799b206eca3f846328d233acb5c93e10dae4fa40a38b6316b62dac3d386df0fb22da4b33966905720cdc5ab46df96da26c4927925a828f33649f093e928d21b5c1e196b92922029436581bb19d6051c36f8bab140e2edc04e808b17524f245d8848f21c643a440690a68dbf33ac0dd8cd928fe0e849f094a50dae4fa40a38bf128d2118c36593b701b20f0cb5c9491014a026c04e808b29524f242d5878104ba0b1c5cc8b911726123c94e86df27da539643486fea95304ac05296b9005e52cc671c3070179051eb5c93e32cce026c0458ce32c9e285c5128a2b1402051c50c53b7941a2e949db808b19c54ede9db8b8d01360cc45ba53b7ad720294a7283068dbf40cc1ec90a88daf0f0c36f81748d7b1b5c35e46df8d6e0f0c66c93e1037659a4a549709057e1b5c04e86bc8daf1b7c36b93b68dbf2fe436f8b7ea9535294a3f83a12d7202946758bf129ca3364a8293e1824e076a66cc3c32d3e336277bc5bb0bdd2f863ec89f12c151af635e8be099b32fc4a3f8463078633620ddd47f08c62fc41e1819903763366b60817298d731ac66c41bb87865ae467594691dee219c0dd94a903324f84a82962ea9533bdc43494a928fd542638d8306a9530f0ca3995c9013a026c37f8c5520b6067c85f41bb83324ca4b3997910e9e06eca46d3911e2351cc3994ef7833251fc231946919d62fc4b5c94a52d82523499485f729ea4a3c415874f037706ec788819f0eb206d477b4f118eb240ac0ce8f10837706ec8604ce9a95206e48604ce3814a4f8c3c04ce199c2173c2e88ce299c333842e98ce8a95343040cf9062a923576ca3996f0a91b0664a468bf128fe52941d08ceb292252a4a82c12b017953ae11e8798a9535ae405294a929cb0974a65c08b29670dcc08e812b069e0a34a2c85090a16593c76c549183325ae4a468bf128fe118ca5296c1025633ac1e19490a95700840715491833217dc05e80e328e6576ca48802127c652a6b33886aa92352440dc819f2065)) (q (ReplayFast.packedGroup 6 0x10d420e878115922b1c23b809507860d3c8bf82692cea028466b812b023a334c144838b057a1f546888a1119a91e06430809308ee10c421a83c30f0232d4487838b0faa1f4c6738cef13d20db448b80a1057a337c6888a11895637fa4f4c093086a10c465a80952cea245e19e8c70921f0f0c0b983a5012610d45928b27086232d41e1812b023a2d6c1638cc28f031b1c3458861012611dc1f884590fe21e044d8890f107e274c48b81a12555243e4448093086a1d0439e89e9121e330466d8cec93d302540498435078627a465f8c6f04d20a2c04d82bc93d30d3c66d917f18791e0648a924f13d11b1e1a783c301260fc421a841d086610c444486d508ee21843638a11173a2e7c5d0879d0fde11643c089b1249e20fc92d873d1712336c5cd4781973a1e0450a8b6e942328441a783c301260fc421a841d086610c444486d508ee21843638b6918062fb4603860516e226c45b68b85142b45fc0508a1496e31fc422c924f058e20fc5db873d19b630025b4c7ef0e462044302879d17d528460498435086610c444489c9136a284419e8b6896db024c36a8889086610d4601890f17d92da65ce8dfb173d28464e1924f069e0f0c04983f1086a1074219843111121b5423b88610d8e2da45088ba116de1164a89917f0e7a2e6a5b4cb85180e45fc22c87f1107e1cf46004a119386493c1a783c301260fc421a841d086610c444486d508ee21843638b69170e284422c951319b61cf45c04b699386493c1a783c301260fc421a841d086610c444486d508ee2184363917f01422da45ff8c0508b21cf4a894b69939226d43ce8a158fb21b645f146c7971a2f445e98bc7179e1c8c3f58605102227244da8dfb16ea45fc05086c70fb128461638b708f1b1c8c3c649e9812610d41f884590fe2051c955960b107e05e42fc945d1842336c39e8c28921f1e843c040a1814205d23c6d68910291a2e1e18173121e024c1b6886108ee1b5404a87c1086210cc21a83c32ce618e40ba96510f1a1e2434593090d211e360498435086627a4bc8967306da047409580950f820f0c1a78a1111ca1e3434549d5893e1a3a487c3c32bae243c4c6c3c31081243e049886108ee22241e1834f02ea38ec8cc890f0dfa315c8a2488990d2024ca52836d023a04bc09580950f821f3c2188433083a10d41f883c3069e17dc8bc8ce508ee217c4ea8a11131a2d8c50a85ab1e5a425cb2d8b93173e2e345d088770f4e116444445ab85b616aa50aca15067a288a5b1cfd12de21a425adc46128a2548a4d1c0bd01b5115e6d484568f173bac78b81a71db9025636a80948d771e2c2be4653809a268a251c3172d2110060d081b31f61025604984310866529409580bd01290f7e2ce8d891d25025604a8c69294a04ac251809306da1aec2008431086610d41e1834f1082194c1ef847710d2315450d8f3d21363c641778b631942174c5cc465387865294095809306da210404a8c6909461aec2008431086610d43298efb1e362d6cacf465388021aec04994a506da31a41e18841012a194c5b494e5086210cc21a969314292da62008093294a0db435d865318d20f0c4208095086210cc21a8f0516b7539450a8247144502565b6840100422da404994a506da047435d8095080210c4219841d144e5b045bd8f011da63bcc0f28b5b18312dee04994a5025610c421980bc96db31a4a52812b094602548714b6998d2529409584a301260db404a840121c6451c32d909696c73274652848f19652d2e16b90928d7b5a24b5e46bb878605cc5b48b6318d202542008093086210cc20e83c3025604741b6884116961bfc25186bd2bf25b04bc28a270196191ca1d86bb036e456a35ecb9117322e4c35e9414969731a409584a301262da45b18095086210cc21a8b4b036e2db437f809306e20db408e812b015610cc20e83c302c20d3c729909b0da64a7c6df80a92d822634761846314212db66348b6318a92dae01080e096d31004049968529492d8e8bc8c6901260f0cb34817308ee217c04d808b121e1be25adc2e31e71293e3e994df22e6394a1efcce107bd28569f68a4f142a32b2527c5d30ba2327a511ca4f144617442e68b7a949f318c63385cf17092636bc28d4b1319288e62e8b7c942b173c65249d5ad62293a487c09306e204740958431083a10d41a787d319b60e2c14986470a22201495c8a4f24c5144628896288c8f143c2848030812b024c219841d086a0f0c1a7890f0daa59cc9f489e9012a285428485b70b6a45a443094a5025604741b8941708ee286c0508bcd0dee537c018864713a9286e37f917f0de9285604984350daa10cc2fa49a7ad065a4c799478d81260dc408e812b083a10d41e1834f14223634bbf8ed8812b0f0ca2383c3012610d4219890f0daa27a43c687d52c9e33cc095841d1b8e10c49f497910c725174bbf807508ee548c04a478d8786024c3c687cf074a1f4c0b9836d057e45cc7aa478d921e21843c6485391be439a3c6c0930786214c3c64095812a55fc36b485386e205ca3c6c093086a10cc48786d513d24fa4adc97912ce618bc2008431083a0f0c0b0834f13aa122c3c6837b0256371ca78941710a6144c2da808b091600c432384c522e6426c50a8a1b098e439c4d38a229437439c84d8a1b144741ac8d1916094370ba432d8c9a942b3cf478c96b72395) (q (ReplayFast.packedGroup 6 0x300a287d6cd0ad615c4b77807509c2013c281850f0b7212f49a294b10f3131762b58c5791ca4dd225ec7d50fa612f23c7c78f0efe200c9a84c4d91ca15ac96593b298930e4c1c7820c987b04441b14c3b8b9a39325f0c7a10bfe2f8261bc38f0726062c104468b906e1a2a614d745026930862db850f0a0635ca60cd47d2401301e2858303180b2fdc3994c0385fe32e2538c3b314e13006285848b0912140433e86e31b5a1e625ffc7bb0af12ff640c8bfb904a4ae25fbc82110664ae25ecc4750c6e2f625fac4d717e300eca494beda46e30525f5c7bd06f12fa607585a90abe4e24493892d231223048e6954297cf145c26894c497c70e741c782c297bf1d9c7cc4b598ebe3e72505cb5914162e324acc041106e594439782d512b12f6e32b94bc8e870a1c3a1826497a7049cb174b5b92b625545ad856297a3147406194cf2d8922e69538d0b11712f3631885a32ba52f1e8e6894f2dbd2e3e05289348ec34cd4b23451592964cd461644fb89920b6cadf403580ea138c0514015acda00d400a9072806b1d8485d86370a2a429c5e38f0b00fe36ec6dc867f252a576caf484c7215e00d428b80650a7a252c4a4894d112e4f9c7e7856f251a13ec860847f28e21c14b6a85a9217a5b5c81144fb8602520a00ac761217618dc28a90a700720a9400a90af0a2e019426884fb0a791d865e890bf1b7236ec5e38f0b0a2a429c3b090c1164a41cc01c84db179a02942428b8f0eba3dac861870f2386231cb7b85b90b6e42f481194431b2a49ac7e7476197a21d8485f4bd1979a2f1c7858515214e0d1486080a51b76137cb7e85830f7e36e42b5866b11ca519c3ab90c2979b01fc01a8bd1217e2f345e38f0b0a2a429c5e9876521812f4e24286770e1e470caed85e38bc61cba5e8cbc71e161454853807f006a42bc0528dbb1b721adc27785832dfa47b43df856b1f9e4d8486185350eca32bc8604bcf89a24cda5e3c0ab254500563b2875f0ece43048618015217d169e27896088a2b4a8c5e38f6b014e01fc0108bcf2176169c28a88c5090e14bc03c90231f9e5b5c02881c301ee4f8c0188e8b2876372491f84c50a9a57d40c74bcf978e3dac01080a709ae123403f8dbb1b722f3c839805327c60c04b2181d120463f3c0b88d9502ca42f43af90c3274e231c27889ec979f2f1c7b5802109ae0a9411982d7290e19345e58bcd8ebe430a5e5c70f27212f264a488ab2c212f1e01d84d717921d943af87672182430c85f9605178d2f2605f931a8a2b135c28a94cd1ed52f1e5c79072976f017c28e803b09ae465246bc84b2179145624685148b4f123403f80350b4e408c28ac5150041169e85785a714863c2a2d3c4d7215e019446293a11f9e252c4a680f7038601442d34515a546429c26b851511ae2edc38490c3178e41ccb02966c978f0a9411982d7236e521a46bd0a709ae14545db8709218614d4380807f0b9205e405282d5060241cc30882a5046642fca43864d0e5e2f1c857848725221fe446b4bc789ae469444b8bb9929a531246bc53500f21a8c46b87490a37153430e85c68a2b429c26b807f014a36ec6dc85150a32146c28b90bd218642bc38793df00f2235c31b81a10c26187468e80b90e9212dc5ef4bb78b5211f444889492989051e3f78146976b0f1c14582bc9767034406d47cb87fe494c408836108aa23d2164c87505921f2a5d8c4c9124e24acaa2894d0c5e5bb2418c50d1062509a5d7c4d700be35b445795a0975b029402484ba80fb01f435684c08bcb14d42f24bab8ebe18f4b754ba98f7615242be4ba58c9a4e425d0c15102e52e76272932e8bcb17a42f285ed25d117862b885e097370b6c5ed9606973313c4ae74b938e1e261c31d4b91877a1e74b4549618f4250744b087dc8daf1b5c0724b8988da5d025c3c3c50f6e4834b334289809e0a2493c476b8ed61dcc2b24b81879a4ef404d95e104860e8c4d486b70585275e21e916c92cf181c22e941d2d36259c4eb4b7b8f6e59aa5b8c0d1040d2dbe0c58a0a86f71edc1e2837a82bb0574ac94b6d828605a25b4c547294d10be217948a96b71dcc4094b25a7c61a149bf94d30bda513a57bc5551a792b1e4039368942b17a42bc45e78bce15e24a3c7090a42251a508d24528f127a62d1863126d1275603c852f2e2526363199624922f383c44188b32301243e010817d1bb522260269758910b004c70b487fa35e4d3221ac02102fa3752095c47f0a46415204ac317110a4dda049c3171a81024602f933a811745e404983c327b2024c04a87c1086210d408e924d0116024208ec48b0a161b1a048c0950786480c08e812b00621914ac587c11082027404889d48f13596c796409181222224049843510d640a437e4499808221fc24c4511891212142f9858084e309c413087c1069e369428886470f03201495c46d5873a0afa363c4850e661a42345d6732ca10a36b788fd102ed0286b4480988123263434586c70122174c43080930daa2224218841d07e2028419e833318c231946248c3b0f3a336c9df873d18bd028661b8ca7194632246fd87eb0f3a11644d889b3249e2554b574091812611dc36a8095086a0f0c0508af715f21e0463182692cea04ac08e828907160af43c4809105191e0604984350daa0284218833d194902860498431083a10d43c08c8d01420cf462640a18126) (ReplayFast.packedGroup 6 0x1e943ce8691162951a65748abb154e0ffc538545d946e0ffc51a4b078c022c1aa28c73f163d2a6e39e8a9aa88f102c1fc8aa2a8670fe4561542f94b2102c52e54278d8a2c4a8ccc48b090a4662125c6db0495505e36d8a249ddb00dc776478188ca1e029a8c7b326a150560ce966e8b671c4c2d94e4f85b2393a61ec7af187948d61d89234928f11fc4a34b25af9e2c92527c7cf149d1a4e03a8692998b103466253e58082125a66ac3bd19a9051e2028146a3ef0144b724e37864238da03ec52d00f9169627a85a4a247032c8fb49c1aaf22702427c71d109d35fe47693e49273148c49c42e385c635fa468d41f11a136d62728db4990718e4641414583660512322c6452ec91e1e3e787868e0f14943835109a24644225eac19b17a9366e2868d9aa7f30bacace52498916121c92453f3832a115a8cac09d09d12b16010832494672b148ca8a88858f28bc51982c7146d092e24584870d6e3d043598b1a848f091c5338a590496294a9f6ca61152e0cc453f4b0996122bba9f4c5c90b0109c620e82708f03142c28483a108be1e029f0c485091226129eccaf9091e2c5a9e9c34114d92a6654c833514cd4f265768b19091e2bea9dfca99091e2a5a9dcca47091e28fa7f5c42b237d3d2e2438feb003a5ebc908900700423f1c04a8f4a9613123c58453b7955a04445774ca399462aa408589eea74f142424284890bea1ed42bf5399961e0854525503389562c2a80fc37b24222dea772cab903321424242848902f6407c81984470bea08444c289ea8f170664284848509121e2c77285f4a71f1eec24284890af14dd651a8111147d381624584851c09482e244848724154d863e08690a6b3122c24287b30d214aae39092aaa6a3122c24286890d221bbcb885339890a00bc00e8df31e364ae4176907f0cfa09ea786c02f003a1ee47865337a37e1f1a98ec50b0a024c6e2309432a5ab121487552ab849641fa94fc71f150934962428d249deb12148744be597ca3bd21b7c48b090a00bc00e81770d120dbc1394d2585ba43a23c5cd250f154a76099857ea51f028c072526f8a16142424483a108ca117c402922aa4c700bc00e96e6995742e41ec902e848f32ac1228247155d49768df8ac4a46f142c24584850e661cbc17f9198a45f00bc00e867904f1179e3dd85e6a43f142c377872ea42f1b94397520d8a161cca905c6150b2d472e58d86cd162546f63628a5ca36f1f443fa92b8a367173450e4697890a121c6e986971bed33be18c8ceea3331ecc3475195858e2a728c5cae90db6297a8bcc51714ed45cead58e96a2d32a9c5388ae8a0ab07bc8c54fb585b63ed2602c50b180940a6284801d005a5e140e284250275408e4af93f704324d627f7c1fd1b853ed69ce95a29b8714246e14fb18a121404b27862c9f5b28842558a189eab019c9ab4f418d821b145354f178dba59c2787c28f0d693c363de82789e0b0f548d44f01954a0ffc55c4efba85e2b3277aca670db62c525e9cbd307ea0fe45464bd394f6100c56d4281850229ec1fd8aa485030fd41f98a748283100c5398a5314ea28bc140966717a62a240a089e2937b1f1c53a8ab508062a8a3e3c7c714f2104456447c787f60ffc54641418f8e0eec6fd814113793bce19e8a7a9dcb1f0c2bf4edf890e12142734edb95b62ad41f98ac89db31e843ec4be9834a01145f44ed38082066428582d508864e6405949118a66029c2df938e91e30b8c478426d85521364488425d84ba09b40184e9382860ef490b87dc9d175cbcbcd4e5180ea57526ffc0a90b764f7a6e1c02d032210ac0cb4dbf81fe4fca6d4c02d27d5365628f806703de030c9ff92c89adf17bc09885f2826f04dc76f81329adb19e47984d3d8076135cb4340ff86aa03fcb074d3587220de4b0a4d2b8b3234d49504d25835e48bc7ee4d179a563fbc68b4d0b8332068c2e193ea98e331c40da81b903623b9267ccc8d24121d2232cc65921ad33ce2de960e8ef31de486b4cef862e3dfa676c3a7041933ae60c84a08ed7149c2d18d708cc300dc2af84d92a790dd64d9895512b626e44bb871f0d9a21cc40b880f077e0fc43b8876b0cc2040c121837499cf043c6524ce18fd65452669c461256532b61de810b0f4632b23c6c5d10f1a334a66fc2fd2de133763fd883899b75c34015956e98e339446388f0c99b317042998d2487d710841f54cd782a6053c3164cd58f421f7a1b2c3b9055a53ec1b24cd38f3a1f72663c17924a5330e2e68814998302e41824cb387224dea5cac3cd196510be3968b94861302e4184418b831611a42174cbf887e331a65bc6db242532d61df843108f532ce0a78840995f16d42f94cadae6e0d8a653c07b098932961d896a69947044408689e499431254ab180471f823eb467b8f40993f028c0714c9d8bfa3dd24c8ca011412092450f440188ae0c0c01084011fba066c81944a993221a6a0a0c141095129563d1810b14a90a5e3e982970751326e92891ce991b1d2414b874e99131a143984c71836606e476d4c6f99f21acc24580308edb1c3c3a446678ada15d498e45b390321cba002c2f5062e16cc3828005000246ca331c6630eda199a634c3171b85319e02394bc98cb011c5ed4c638fde4bd25c5c3ff17153186027849e98bf1c3c29a9577257223948e14831906259ca601c82110664dfc342856f29d6)))) (q (q (ReplayFast.packedGroup 6 0x1dcc40743eb85062bac2cd885f15d20eec3ce86c10fb226cc4aa8909136224544c5811d15c600bc00e8023005a053c0458aa70d7e1dc43f7869b15761cfc1f58a95089e334c209878d083e29f235fcaa703c22bac2cd885f15d21e7408e8ae3005e0074011802d0d7e0fac22785d10826204a35fcaa715d21e7455d94691c9a355c3e5459b823a142428094cf0c462b842cd8ae715da2b8c2ff850b0a021d2439e914e8b372bb457194cf15c217fc28485010c462bac285886b2b421b84572872f0e3e453208ec6bf2c4a2ba408e8aed079a0edc1de83b3159627b4553886727c2022c5758adf02a6053c570896714790f365748aed06ce00bc00e8023005a0f345658867078e2bac3ce87eb0fbe26c44d98915249e255492d8a9508c211ec1f8881310221c8c53e8cb5083e10dc55d9469089e11640d39252879b2ba4576836709161224239886d2bce26c44d9898b122a493c48483cd07e20fd455d83510ff6166c55387bd0f320e844c0459b87ea2aec3fd83f115da142c017801d004614040168409080e113c53e85eb0ea210bc3a78a9515ca3c3c3a18ae687eb0fcc1fa8aa7197e29f21e6c45306720cfc54a8a7d197e1d445538abb0f4659ec1b187f12c16494c41f8e0f0b36513208ec6bf2c4a2ba41b3802f003a008c016885910c22bac565879d076e1f7c4d889b3122a242408e8393071e0f041e68aa713da102c6528217021628f4227861b186e082455d81790fde114492943678916121c35b86c1245a2b9a08ec6bf10c22b2c08e809b06ce2d448f043678d7e047404d962510c22b2cb1683670cf20af45a8c28b2c510d9e35f962515d22164575886115961e741db86b70fbe26cc484962d06ce0cfc53e436784ce56149de8aa70206102c1b1411dac4a2ba435f886115960edc42c89ed023a2b7c1b3962d2c4a2ba442c8aeb0f3a218456583b70d6e1f7c4d9895513622454317848b09121efc8ff8abb0fde0fe4b5e845124a6204410b833f16a21c6c53e958528d10d9e575879d0a16122c2428487245a2b9c36087df136226e44c5897706ce2b943df91e30d1e099c3994367890e122c9168ae70e3e5a948b78a9504860d9a08ec9ed15962bac574850b0aaa56c44d989092a222a9c08e8ae50e5e1c7cb1686cd22a158b624584870dea45dcb14c3391529047600e802d0f8209a4b3a970918520472b12d62510ba2bb2b12d62510c62baab12c5010a161afc924883b0e922b9c39e880723322b94397871f22a91afe52f86bf15d257e643496288d7f297c3eb95f90dfe2b94b128aeb10b25ad457695a113621afc573562595ca1b6c28588070e3e1cbcb1288612c530d04565562595da5684aa28ae70e7a459aafcca5f0fae57a4565886710c22bac576879d1bf61fac4d889b3249e255492d95f91529587e22e86072d3557e62308aeb005e0074011802d2bf2204438d872300422dac53e80b92c32113c3df951515bd586624584850d121bf419286a5065157e6575850b005e0074011802d07e24acc23d80a3077e038c0728aa70042104c39980b9089d57a61a08a5e99bb0fc43dc95e9154e561466e8a7d07ea2aeaafac50b0a021f4cabb941f1cc21cf457355e987e21ee41f98407157629f43968cdcabcf1f7c3d085e715bd285624284890f7e2852af0caf515d2123c58a55d793da123c4fa54eb8916121ca7555d5869e1ef43cc55d18fe211642458487275620fcae88a92aba7101c53c524b9632492c5604a8195122a3c53f8a2f15020edc4b055ad826256b2ae8c7390e7a45d456b49cf803a00b44e75593871a564aae4c395074211ea2f3c4850912179aae0c7bb2b5956fe3dd91b6ab77133475855ad890a12242f68580a76f4edc50e55a789161224aa78be50fa656843dc9206ab43122c24395450d5d51463a09450ab3f118c0a78c6cab3b0e941cc8bfc9c5f07b4717913cab270e5c23d54b38bf2180c2ff8a4b29662c1235fc98b0e7a1afaac5c48509121f0c2bc558584de4d82788c50b1e221cba9f4c50b090a122438d872f0cea4fa440a55818a16142424584890a0200b40ca92c1083e52343cc55738f46532aaaac4372aa5505ea0b8a00aaa7142c399836ea85f50bc536554f9e8229a436d8b1a9db73c0476d424b84963d04534554daa9a092438f8ab4aa9b1c7c53655458a16007401480230a0200b42438c8d18de1d22aa1c48b090e1c7c58a8aaf13521adc91691caaa7f29d44d48a88897300bc00e8023005a1c7c25c5361891612149b05529891612241a7979eaa4b114478154cd93d62a9456c8acf299a2b3261bc61b186d54868df8f00a88f29ec2058a749e03511c780548d8f9e1f44436426384864a7c131871f291954663918a04a397472ca82c6b90d822c5286fc02121bd46663779198a9f714ec3b44f0f8916121c78754eb851e1bac35954e587260e8c16154cf8a12122428084870b2e4a840ad8628a99b043c74954cb876657049fd54b38912121c0ad859ea953122c242879b0f3a1e943448b14a94f17cc2bc54a5877a1f721dac3bd076a2b62a49c7a90f3a2aca429c485090e214aa48c28b2d1d48860168509032a00bc00e802328d2488422752e58912121c972548d962e2b5458a975b155d432eaba90caa333142c245848523321ecc13387330d114a7ea45929f1519522e3918721162d51fe24584850f36) (q (ReplayFast.packedGroup 6 0x1594514813302163fc22b2d2b3003a008c34e440390e611940bd8107003a008c2018b0d0db20ecca2b89b31212174455f92b313e61594209869d1439159616a87a906ae193424390b906c6339c2648565093202e47844abf8a161ccc5418723082243022e8d457136624241d987a906ae0fc41b18565086e10845418abf0e46318a2b2c10308aa4eda201c17b0c9a041c29d84030aca42e41ff925c8acb14ec43985090aca10dc2f98a250ba2449a2b2c50b003a1ccc544802116d61c8cabf80bd039e072489a90531f223fe40f2903c8807041c29d88730a1600742018565083e1084560456582f61ea408386d928ae26cc48483b30a76100c1f8836302060d84121895510e6119409586bf0aca10dc22a8b51157a285c2e88e4c96a30ecc61e8c3b141915961f8850b0916121c36395530f7e1bf48bb93ed198630ec3918a78825721cc1f881070a16121400e84870a2210dc399802116d655fc0e491272096440464a812b19391446081835708aa328c50b923513b111562848510880721cc232817b003a008c85c841307fe4cdc95984030d3a2832201d0b910e61f44083848b090a122424383510ffe47fc99187bf1dee237c893922b101a32520bdc1070a16122c2448487180e05ec232886108aa524c5568ab30a761b643ec89b312aa159485c8b510e6629d43918403220e2a8c17591ff0cfa424a5a8c01d00464acc4f2821f14121a7605c8c15251d15962b28437083e282455185d1013115961f8850b003a1ccc53a8b6b0e4602f440884210fde2a8a22ac17b0fa2142c00e9529108a2d441df87c1020e122c242801d0046121c8fe8f1104d21a2446883a301160faa0bdc7d102f611542b28aa488ab05ec34e8ab302f61a7408386d908a91a763e885658916121424395290f82211434e826f28e61594347469d994a32b22b2c3910782234222acc0702f61594a90845504ce46fc55187ef2a12355a2b2c50b0e6659dc53a417b980e041c0bd9493154a2acc78184550db20edc3ef89b312aa256c24584890d3a1fbc55191ff0f7e2aa48b787230aca099c53a516f87e2142c40a85d3141210ac39991509e07041c55986d929260edc3ef89b312aa256c1f8848b0912115434e87ef154647fc3df867d1552159440a85d3141210ac4c7c33f14e9159655487ef15461dcc391880914ea1594215810314124ef4651469d87e2122c2428d570e361c8c53a82670d221efc55495150612282222ac34114b105ee1f887d1020e122c24295290f821fa43ff8849108a3294656843d2b0a09bc38d868f0d6e1bf496d817b1526355c54e417b86722b6455c8ad7141e1e7422a88111e0627240bd898f14761a749728ace9aaf1e741db92d30fbd32963e89529108a3c3c243848b22ee329452bca930682295a652c7d12a5221147878339066e2972603c7d10916121c55a9529180e2b6c4248845194a327e3e0848b090a32b4137868f0dfa4b6c64f4cad8f82142c24584850e661b1c34482690df932968bb8c9f86722a7a603c7c1077e301c1f891fd28e609a461bca8d067a29b2603c1070a1600744308b0f0a7642e45a8c43108662b0639987428a231efc288498b81722daa3e5c43d2bb11dc655e848f15811d0650b848f143d11be11189d887d7028c89f432f820e0cb624388de823b1ee48db410787d62b2c08e8ae30a161404083887106820ce452f8a9524921d24196821b1479041e083874107d60474565887315d61c74285848b09120d0419c8a5f152a49248cc846f15ce2b94397871f0d72008419788450f321f8c8a8474187d60474565887315d6142c1a08a5f23322b94397871f1bc9041e08383eb1596047438e848b091246dc5fe92770f7a2a9c3e583f30b3743043b290b8820f0fac565885715d2122c2428487069e0d441c683990f0a2a9c55d834106720cfc1f98a5f152a29f41b391771352090c15f81070de90fae1f5885b07d61e34ac983eb15da2194574850b0a02166c54a874f0e820cdc1998a5f14fa0d9c7878cbf15ce2a9c14394571362262c927869b0ee24eaa2cdc3eb0f1a166c1e394648f1b007421d8439105a1d0e05e8b6a8b370fac432848b003a1224011918b2bea2ff493b802119a6327a227c48b090e1ce439e917515cd0fae1f5859b0912121c227884b0b2d113e575811d0b360fac2278a950e86217c5748487091645dc57386c108ca1f442858489064e0e8c1cc828b0b3e1bf44238e2f0f321cbc3998c070f825554ac4841f24411d0e2438465091211ec1c983910b3e212c193444f8b361194227847b078e1e32227c59b10be2ba4232874313da113c1998a7c8e87166c2328b5087d7166c08e84650916121c1f58ae722ee2a543a18b518d7e1e323e5d1bf15751d0e243848b22ee2a544f687430f1b0cdc52f474395d6217c574879d294a26cc4aa846515c60f1c3a143eb95d6166c42f811d15c62ba43ce84650d821f644d9895507d60f1c35f89ed0e872bac285847b07e2113c3998a7d0e46205431b912c889f0fc4017801d004600b465a8437154e32b422746bf8a16026c95980e301ca0084181873287d7166c42f8ae90d821a5408e8ae30dfa0fac2c5c63522550fae34a8aeb0b36217c37e8a5f15d21e7408e8ae30d821f644d9895513620cac57085010a12452c4258625108e0fac4f691532256050c31b87570b16) (ReplayFast.packedGroup 6 0x3d2a050c41f086e051c5548ab51546282476c85d30141051e21b801d005a04ec28485f5083e06541f8848514e2515c1d989b1136624544848955077630f46518401157a2be4acf814726e90eee5068a171452157cb5e427f825624c4436847908ee0fc40bd81070a16122c00e84892aa64af435b86fd04e24d84363879b0f7e09fc21080bd134e0ab653f8a8914ea28140888a7084ff1adc24492bd0a16122c280848704fe0e8c35a8ac50e9d09fe24383a9052e09fc5198a4707765acc4dc88f314b20ab416b833714e5296626682a52109291e5368a6f14a62964508c7eb0e464bd2138c029004600b41389710926305ec3dc848b090a20b4344879f8d2220b40108b6b01c6484417e82b908825c42303c4871b11098e123909a82f7041c243913f065e05ec13186070fa61bec15c809b072a121400e802d271e543c2f6882f2789181e498817b04c61eec24584890f32206c9c7432d95b22ae4552828114e1098e08382630659180e3018b11160e2932301c603148a17fc52046038c06181c57e477196322bfc3038a4688a7073c2bd42638256142c28084530e5e1bfc1318021244e1d3a3a8c4210179114e095886c856729ac5388a588447450426491248443490484a421b820e2c240838efb005e0074111822104362e043a093b90d92062c5ca877104f20c1c140824720e505ee09593c92bc2041c28585010db205ec5088efb076e114c15987392aee1d3c589848f0f3e26c44d9924f121220fc3f487f10b021dc4554875122d629fa589c45315e23b644d8924f24961d4419f8a84856704ac13195a1020e4f2424382b32212123c5e04a1182564f2408384871422123c58982632b4244245e0c73d15e52c4e08395e102f604ac4338a11178226cc48489b9133e123c58485010db2142c39c95450e9e4c74a7d86ff0e42196c3c68a7f19a632fc2b28b81155233d43a04a1182f604ac9e482b32a8a4c7437f83c70f1a11ea159c12b020e121c13195a122121cf458942638dfe3c3c37a417b82564f24af081070db2142c280872f27b205ec3a486f522a21c7c589873d22a505eeaf0810727b21e7409593c90fd621b4ad086ff078e3c3c39c931d08f60fc40bd8af10e3e20444e489c3136a493c3cf83812a2505ee9ec879d0fd61b6476c89b11366493c4aa95131022338422e929f0e825d749dc412b820e04ac0bd82b32bc2284461493d910c23bec131848b090e45dc60342638a161cbc36c91510e3e11cc3e8848b0912140461d874d108a0d04533826305160afc1c683c125e130ee285872f1c5d30a6508812b0566041c24584870dea45dc4308efb180f0ce49df4b81abae27ba508c12b0566041c0bd850914220cbc2f78b090dea3c3c50dc84b1d1528460958107090e286a159c1070256122c24382b3073a213435a86f511bd0ace0838487227e04ac08382b3090e284450dc6ff11bd284608384870576237a159c107025605ec2e885550a161cbc2458023005a121c01088df227e17f437f86f514360ae4159809b0d6a212ca00815f03c22d445c084c9233a28448464b81890e1d948804b51890a121c64a4a7b9642532c55a4511901a550a0bdc85902f604ac3e881070916122428889312b7e49dc584853b21720fcc8df87709263041c2e8c485090e5f0470b451182f61f443fa85810256041c2458487155e123c55495bf25f60ce437a9177152105ee3e887f50b0214440bd885b1549160624584892ba9144642d8ad882f704ac083817b2b7e216c77d417b820e1b64095848b090e0d441cc878510b2216ca2b8ad315723bec56a89b913664bec29d817b133e242437a81030d6a563c39c865b0ed104ae0958885023905ee24284890b0257044178a0f07fa42e2095c48b091205ec1ab812b10c214442e8893115ea1efc8ff8a15088d24c62e8851107e2041c0bd848509121b64538893102060e1c57c4931820e05ec09588610a220fc42e8893128ae26a453889b3048625545a8833914f52d461f8864d0a1612140bb871b0e660c0c40a93dd1e6129eea2b89b312aa29c408189a90486122c242848714f61a443df8a9722ee1bf41458b8113de085c51f8ac181a248c253dc48b09121c6c33a93e91aae47fc3f78abc9263122c2428adb159a1b643df9457135229c44d982430206255434893e90d1d174628883f1020e05ec09588610f5e17444988ad90db24fec53889b30abe04444aa96bd102a283c55c8723085629ea498c10702f604ac43085110ba2122c243833906820cfc35f8a89153a29ac8bb828b04ce2c6c4988abf813658ca498c555003a00b42438c2913f2043c10b8a4925ca2c0c2558fe88d7f1ebc1f886d927f629c44d981030abe043c08889552d7a1afc5c089e313b210ac4f346bf94a628042158a5a8ba30fc45908adb0db229c4081810f13f60d045c08a6c8a23041c0bd812b10c2174456d851107e646fc56445d190c2174234ec485091224c22e8c3572a42144624390b9099242ba208c7231511100e1ab8411288d0d8616e9326825705ec0838509090a00b4439846508062c84587853b0db21e8c1d99457136624242e883f106c6040c0958437083e28a42f98511032a4e64200959e82572c843d181070db2515c4d9890907660fc41b1836110e62c3c29d8a8d196e29b435f812a8ba3119485c933706ae007401692b313f6))) (q (ReplayFast.packedGroup 6 0x115c9608c70825f04bc083812b0116121c0108b510fc61f3c284848b09121404442879904421ffc3b290b907c2533c31192390c064c8443743e190d211d41e2cadb154a104c5074221820e121c2fe808b0256142c284802d032a201442e8847108a17cc91c820704421d5c9204221a172412c37e8b5c825f121c083812b011600845a88509003a14040168b6b017a0bf49ac812f032a111c42f8869044104be09587e30f9e142c24584890a020d448ff841f0f324b041f0812e8443533c102c6232472081c301412f8a16140451c810702561f8c0458485003a1224280802d134204bc099857f1df61d0410e8b80825f121c083913f0916026cb2786f90d6a0e8c1028fb124721dc432d87590441022e0838487227e022c0978b6a86f75464514412f82561f3c1a7848b09121edc3cc83c50a1604bc1bd91fd082a09a440c8734882b007401180a324c647621bdc12b0f9e0d3c602412f811604ac3e7834f091612243db8799020e142c2848485003a008c2808487025e2fdc960842505fe20141bd885d108e21242f9872f2332028cb278985247205ac10484151432287430089fc882b4e64a048788842b28045328215145904be3e7834f091612243db8799078a51cc2d9408b8256007405e808b27c60c0cb33408b803a02f4095901f0f9e0d3c24584890f6e1e642858509090a008c016808b014604d420a8cbf084a201442e94a68117007405e95850256407c083809b02d604bc0458b511df61d449ec871f131f0d045334751820e1d0409587cf069e122c24487b70f321424016927710361fec4318195161214ec37ed30f217116b60bb8e052e2115960e497ae865b107c3a84223890e05ec893855f066905ee6b08ff0825704ac285801d00460284111832f065a1bf40bd886d0e6611dc05194aa82f70cb41978223014205ec3dc8565281a16b4b88496186823bca498ca010682283a2d6c107003a008c243913f014649643a14565865e0cb437e941f044605ec095850b0916121428084870b5a20ac40c8a2f17fa54a41cc80130d6a1d3c19280d107361224243869d25421594433884112620cec54045658a12140431686031c490cb619786b7044602840bd812b020e122c24289610aca0aecb84898f0f721a44415869d145e0cb423d8870865b026c00e802d027220ac433832d17fa350c566833f14fd0cb65178867103220ac2438a1125b20cb423a8a04945f0e841cb8bfc931f0284285812b0446041c284802d10da1ccc4c78021073e118c22f819711ee2d447ac8a2f0e46292a508ce210992380a502cdb91b762ff2178d0af05e23c7a4c7cc1510d92586197817b0cf20ae4a55432d959a157c19648d1931e26a41f995d287d70e5c3c04223825605ec24582230f721214396869104ce1a242858501090e25841cf839d11a21d3c23683eb11ef14242448501090e23da1f5c17b04461cb44b0812b0f72122c24286890d22099ca0f8489072e1e6440d83eb0c7621c2498c93114c1210656c8acd159e2b744208a3a92c304ac1f5817b04461ee424584850e5a1a2434882670dfa507c050850b003a008c2808565014600844b096190e9d258643880210916122401684870d6a0e8c1cc879910361fec18580b918da3ec431d493194d6298c5378a2d108347c44b046d5866e0d04549433594c22b3419a8a968acb041c243913e87d705ec24582230f721214396869104ce1a24050812b0a161404243802107d623443a7931d2c310fae083801d0046121c1ce92b307d5088e050817b025621b41118565182a099c1cb926f060d1596050812b10da06ec11195c902f6142c280848711a21d3c98e847b071a159424886078a161424245848923d620143cc922b0cfa0c1a248c509005a2b040c841bb872206ea23bc50b091614042438cd325661d3c7234223825621b4050817b020e0074011860704fe028c669822314d60cdc54e427f878e305413386d484471b64aa2886d0a120074011802d01464acc231845f1f62065c85f915320b65c0c8a540a182f604ac083850b0a12122c242802d126221b423b827f0446099c21b8cb5083e17440ca88050142281434740a1886e00741338477196a124420f802d0a12065423c84890d6e48ac1d388410266028435fc4852a1d124620f802d0a1210dc0ca848b090a1a440bb87bf0d6e028605088f284470a7443683f10c9a142c24285010e66291c3e087bf14b205dc372874904462a2435b83f109222c7458f8ab114222a1a248c50b0a021d2435b873307e21afc57c8b27156a124439e89a911e2455235fc5010a161d2457f873d22aa1c8c53f86bf14e92bfe5508333151d2a2601094908447140428587490e66121c5918b1b08221cf41114a598f82090c33e95a114b21b643618b1a94b3142c399953f22a210444d48723156910462088b20948f142c399848b090a140424386c70d12090c13486b705721b94a9f874914b226a45908b23163610445234a598a02142c3a48487156a2adc5588723148f1cf489284cd1d9909fe498817b020e291c2e8827e814302843ce87a115f1291e24584850efa507c347868905fe554a13fc12b126221b423b817b020e142c284848b091200b413f8437196a107c0ca88050f3228163cd87bf11e61b6405048f3803a00b409d85090bea2c845128ab315ea115c200c1110ba6) (q (ReplayFast.packedGroup 6 0x11d46e242178116121424384e9042e17ac04583e5065e131c28585090916121400e8501005a121c04f84e7271e18ec09c88630812076c0ef916d2e220b8406c8197251223dc1a88bfd07460ec437b82470d6a421409e8f6685c3085c0c585eb10ce00b404583e5003a4e3c09c8485090e139c04f82e108132074221882d10525c441d894df2572091c6d142e183c218ec317848703b645b40fe82811ed642e490790ae842f022c1f28485003a00b4243886705c204cc20a87fb1086285c5048a0f13b21ebc20483ad246a043c4868887080201fc10b8b6d13fa185c50c4415890a00b400e81331086328c170842d082a207440d94811fe51056242802d003a04cc4218ca305c210b43b2881d1032206c7dd90c1035a401a170c08b090a007401682e10d7e04cc42186d71946105236bc02d003a04cc50b8a0913b2004c0878d588d7f0274bdb46078eca3562170c867065e022c285848b003a1224280802d05c255dcaa28749257249dc37587bb104e04ec200809d0b6624c2170c60705c20e8c1d2839d25722ff4413832f005a10be0108c6d11ee18ea170c48701161214274848b090e1ad419a88670116121400e802d013a027c09983d304961d043dc875105c220b43cf42e1805a0074045809d02661ee495c86bf07421f5404f83350c0e219c19782e10e5a10bc01086d71082109c85c8dcb0eae4302170c01d017a0a04b888d1b055a0b846c747518f72122c242802f003a1a24347882d0e5a4f023a0c6ef0115181e21686068ddf121424384e709d2027c37b460786a2122c24483ef07da0e8493b442d8a1200b40ca8607085a4faa36bc8270c7233b495c445b88b62a4236aca01066e281a303c01d017a14240168b6b105a4faa212c5091b510cd63e787b125710a061408ab92ba62a8a197c08b066a027c19794aa866b10941f883350fa21fd42c0832f2e220ec4123821b0d6e122c244885724ee54fc16e8de4884b0cd43e887f50b020cbcb8883b1048e086c35b848b090e215c37b9177237e1094860885b050228cc4688ab8884b0cd4243848b065e215c10d87d10fea1604b8883b10dee45dc42d83608763122c24292e286cb2a0c5568a6524262c3219ac335065e0ec4aec43358762215c42d821b0d6e1f443fa85810116122c242801d005a121c21287bb0f72209c09d84e900fe027404f86f722ee0cd42d9899114022824a24836513b116ce6518fcf03723ff2213c40914120fdc551440988120fcc506442590b20cbc3e887f50b02022c2848485003a122401688390be20f9494e43b190ae086c35b87d10fea1604045848b090a122424383f124ee20bc22184e9013a32ec00e802d0276350c55489ef142e2bd41d88a54882b004c6ac432f81161214243832f013e13a2197c32f110a56fa200c487090a13a21f2c485090e4652197c08b090a121c8ca87d10fea160400e802d02720cbc1f2811d0e5a004c6ac82d714fe29d408789e287cb1f441f2801317f90f96197882b0fa21fd42c08247005a007409c83e51322328c6ac8bfc87cb110c8b6432f8fa2086c3fa8581245e2fec111c0131b39086e76f808a825f142428088470c45041e08384c909ae3a9a083d5bb2209022e243810702560cbc89f801d004622141f284890f9e4af45a8821b0146008424587e30f321f94045848516d604bc200885d10be211c422929f26a20ca4b138127130a07540e496491eb2088c29d8a44880304ac1978487020e44fc00e8023110a0f9424487cf257a2d4410d80a309161f8c3cc808b0a161424402929f26a2109cb13412f890e041c095832f227e0074011888507ca12243e792bd16a2086c051848b0fc61e643f2808b0a1200b442b88630ff604bc0cb81c32c91086e244812b0f9e4af424587e30f321bbc94f886510c649dc40d938f04350f9609587cf090e041c442832f227e022c00e802301720f9418684010146038490f802088031054095832f0f9e221424584890fc61e6404580b907ca0c342858509080210ac402884710921f9428086d72c92053c094902904111056243848902560cbc3e78107110a122c3f18799011602e41f2830d0a161424200842b100a211c2cb923910ba10dc5b580e1243e0344203834115a62b3c3008a3a880f299453186011459100e9e98ada8803022c05c83e506090c36245848917fa49dc18643e5811602e409587cf110a122c244832f0fc61e645b582158cf216ca102c20515b6100c5524205840a2ad42038a8c840b1034a23408b82561f3c083850909161224016808b0f62215c43188850f322ff43fd8195025f14242808487299e0084102408b825e041c2858509090e1ccc39782d50c9a08542fa85550932022cb8b8f24811704ac28482150be6217428587cf020e121c46f87e3091612242e88799100a04bc39786e10a021db4a578869227e0074011921f01464e9c0b581030b921f9438d808b005e0364194829b075211a41f28f59149627f451d8a35075a560a10ac107090e237c095850b025e1cbc370864d0e660b5489f801d0046487c051964f0fc61f9404587cf0a12122c2428489005a15e409d81732c920e6c1cf83a303221e6420080d9060611ec192860710ba1b5410a4401890e08847d68f1f2216390c7f4412f820e121c09788de87c3007405e802d02760bf44d58af108022aba110c50b0a02) (ReplayFast.packedGroup 6 0x553c359839108f6555420f813b27e6505a0a0c485090e0cb4434812b0282139a0ddcc7927963cdc79481451dcd0506196802510d204ac1f28425056652ac5b58021013e05040dd863b058e02e451484b90dc610a465a842c858f0f94434850b0a0210bc94f86e3196106ee1f288690a16142428085f503aa02e40dd842f253e322cb474141865a21a409584252956027c0108b6b05660f940a08461058e02e41d5843f0716075490d443f94fe0cf453043ab803a00b409c840925890b1e0128509003a00b409a85f50716285a0a0c32d10d204ac21294ab013e2dac159814101721b520a0c025065a21a409584252956027c0108b6b0d6e0f9400e80bd028218ec163840927da0e2eb009000858f10a42fc850b005e14043a788690916007424381bb21821ad4377847b07260eac1df88f704e62dbc36387c714661e6c22d8ab68283007405e850b0a021d3c6f283e510d2122c24484870c7207540e593210b2e57240dd90c10d6a1bbc163845f0f021f1c33e87c1156a050455142c7805a008c0af91eb07161f1c1638331156e2aa44b38aaa885f1044198842f0e4629ca217c723151e29fc4f187eb275627c4ad8433194da2a7c1988a8c8567142401281990bea1094196801d16d602f431d82b3196a10a61cf846311ed0ace012832d10d204ac21294ab013e2dac28481990bea00b41f2801d026a00bc65182b304f24844371843f1fe61d9480342b3865a0094434812b07ca328c28481990bea1094a55801d16d602f404f802d026a1adc21482b328fe2be42ae8f4a885300746718b6a85670cb4012886902560f9465181990a1200b41f8841f0566065447996b314e226cc55b8ab5155225546704425865a0094434812b07ca142c284801d0a0200b439787330cea1b8c1f58749196a04e4212842f0bea10b46518429087e5ebc20f93f2887f009428585010e9206ec63880d92d1e400ca288a9f0ba62a5a217c679086e3302216c02d003a04e428585010e92276450b8a2b14122884087873d200510a6016801d027200942848199194617d47f9875f201110961968869080204aa196c08b07ca0094196886a87630e4c97b432d890a121c19687e309cd0cb60128401013e0ec4016801d02720f2c3e7850b0a1200bc1f5847b084a0d845b58279065a201495c8de500264a7c3038d9d086e328c4c8432d803a0cb2212c50b246e1bb439743b18f9e142c284834f0f6e4ae4402841d07622dea20ad42714cd102600e802d24fd0ec61e5801d005a50ac09c87b70f0211ea1bfc48b090e472c9168be4865f2b4c1a08a64843b20b4502418b813e0b0a012c02503161c7410e830d910a2ff210ec18b065e0094438821d0116100404f830d003a00bc3d8836104ee1f2c13c4361891612143768688861b062c197802510e20cac186821d2cce166c187828086570d443fd8334861b00940c5871d043a022c2458489088620b493b83970732379401094ab064a027c1b04025804a087421d808b013e0f1ca558a2f08f5009610e843b2b920094517821717f9009610e843b2b92062c197848b090a2dac01080b9061a0cac3dc86912e2200941df81c3239e16042848501299e188c40d8f591d162912195c509005e00742808277299e188c990860321310c3612183b12d46091a10ec18b065e0874438878d2b92022c18694ab013e027400e8b6b017a00841bf848b090a121c204839d08be4c7423084250d6a553c1838f0d2572206c36a902706564e3c09b85b28813022c18694ab013e02740c5832f043a21c43c6802108f60e442048a1d13b2280419b8a070922086464d89fc8813062c197821d10e21e3423d89cf07260c3401084230a121224280802d090e065463686290b3e180c85e81b1033e3ee21bfc18b065e087443883970f1a085a10ec30d0316022c284802d10ca10241a8839b072e0dfc0098d772956008404e809f1a8231b410e893103ca087c4ee44098f9e0c34284848b091200b419a92770ff6206c0ca840919d21d9437e440990ca0c340c5808b143a283ca55809d08dd0cae04e8509005a065400e85010d6e4e3ca6781350c462fac92a8f59147e29145248a4d146e2f84520421d943a27cc10e8ad2861b0c343e78509105620b44328bfd06fe004c37e8d1321710c360c5832f10e20b864168a2f042e57245fe4217871a11ea0c5c02d05c2085c0458863031610fc3de85e707ca007409a8379072a16043fd881b069e2ff41c78393065e10ba170c21710c6062c1a785eb13ae02e4170839506d60c32170c21710c6062c05c85eb087e32fc1a7848728e62f941708bfd16d50b8652794df1c5a38345218d308317022c10b818b005a0f9400e85e7026a009405e87bd0a120b841bc8395078216043fd881b032a068c49842e1842e00b40c5808b07ca00742f38135017a0d3c31784c7100e14242458489085220bc93b81950fa61bbc32684572796345a0c5c2170f7a022c1f2832f2b5a219c43182e115ba2b3456c89eb2b6226c4927832b2ba22ae40c587fb14761604a0e87d5159d0b864318867042e17ac220808b065e1214244848705c21e1c27384e90c76027c0108b6b08124a841cf83a3064a1052204c02f069e142400e85010c5a102413b8c010652105619f9326881311043de837d2d42070c92842e1869e142c5fe8731072a5c2433c82692b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x434b53957307e25764123410d956e2794b4d838902d10286012809910d204ac242848709d2027c53680a12cba17a450a8ab50af62c5c12481032ae50286012886902560f94242848710c213a404f8a6d0fc226c492789fb164e14240168a2901420654564960b0fe208442fc93ab14962dc454f40a1804a0264434812b07ca121424384e710c213a404f801d091200b422f80a1021a1efc2bf89cf0266050620e847a821b29b424584870dee45d406dc337153d028622f88690256121424384e7004a142c2808749191a1d3c371872f158902660a088610496028435b8141004a036c1b78147021a2be457a8a170f3a1f644d9895501322af420e91be821b0504050824b004a14242f7817508ca0eac06d836f028e3ff435b848b091215840868a29144a3b644d9837512aa287c3e091ff242a0fc41dd410d821a27e476c89fb136625544fc848b09121e9c1ba89f501321f048ff89e6828f036c0a0846502ea0eac01285090bde051c1f88ffd0b66082e1058a1684431cbc422922a8417328c4ec810f1411051e050824b004a14242f7817501b6082c0a0846507561adc7fe90bb1946285c5128605028e2822105c6b7004a142c00e8733017a0ab479682e9228d036e0a0846502ea0eac12580db0622009428485ef0256131c05086b70a160b1c399822107e210cc105914711ea0b74a9f420b804a14242f7814108ca05d41d582c7005e088421983f10142092c09580db0d6e0074131832d04161bc413d8bb4865b009457c8b21156a157c53842638256009428587330a1217bc35b8021013e0ca450d83648443092c012850b0a1217bc0a0846502ea0eac163873308f60efc1e3821f041630da10fd1470eca449a105c0250a161ccc28485ef087e0e2c406820a82eb036c125812b028211943e8801d005a0f24959809d044205d41cd821f02760dc495c884528a9087e125812b013a0f2405080250a16050423292b30442098c399817507360fc406d85090bde131c35b87d10332073c2199455108a4ae43e2867d0c9a1bc44d393cb06ca2a3453f85cd1e59036e125812b0282119400e80230a02087c959809d0442098c97980d71346073c06d4263803a00b465a84370275088612595dd0255087e24581410912028410f850b004a1cbc33a91ff049604ac37882210a1217bc232802d075632d41638195003a1b5422b97af0b65087e110824b004a14242f7812b014205042328263075632d410f82c7886e45b210fc0250a1217bc163842d161e27ec10f8a28858f3ff46518a2909721bc436a42b38e3e27d2131c221049604ac263814108ca0eac16a80250a1217bc1c5914715f255ec21680b91e65088601285090bde0504232850b0e660eac110838b14fe0ccc54b42218566050423280250a1217bc1258263075604ac05086b70fa2007494f84110de20cc43ce87d91366255416384332a5202f4110837a858f092c01284110f3a0284095929f0de21adc9f6820b05ba5af4156842114f10ace01285090bde092c0a0850b04c61ccc09580a108ca1404860847b253e0efc1e386e306624fb4105874d0eb2431a131c46507e246fc96289bc8497217c0a04177890a16b2050c02502820acc050885f08ca11ec1df83c70a1221842f7801d005a008c0148487072231bc12592b3075605dc8b683930a16140401091bf064a289c3a6842f058d05de242971102ee098a050c141090a121c050840910be04ac04e84ec8143050443083f105660504012850b0a1214042f7885f08f202841968437084210cc1f0844316422a3455a8425196e29b4a75818b05161d32221c433084210dc42f85090bde0fc423994a90886116c559841122b6401c1bf810f2aaa27e404f95e288b714242f783f1090a116c53a8aa3084a1c8c3f7884b22b645648038b9106fe2f5416d817720c633f479c445b890a4fec4d9890912aa59ec40a824302ee4a7a221caf515522af435e93fa87c30f84a54820b15ea29fc5548abd0e464fec3f792d2841717342af8b0d155a4fec1d9820b2d4d0f860128af916422a3455a855f196e55cc53682432b2d0cb6012832d06df10b457c8a290b9e2c3a196c1410566217c01285090bde12141968af914522c841b78e0502ee2ad412181112ae50dbe0128a2906fe2c5c63c915b242226aa196c1410566217c05084c7004a14242f7832d144a0dbc25c837f22b50dbe1f884850c9a38140bb93cb1412090c9088f390ec626a2196c32d02820acc42f80a1004a14242f7850b090a140401683e102ee484422b81950322107c1b794eb013e2ecc3a643e182820acc42f80250a1217bc232801d06fe31e48ad80bd196a0f82196c1410566217c01285090bde0cb4217c425085b50248d98a16884b10948ad875d22bd10963ac876322b90cb624584870d5e14242f78af914522c3c5908b1d0b9e1b048ae875922b50b1e284802d032217bc57c8a2915922c3c525921915690ace0a08465004a142c42f812b058e0acc399885f08ca142400e8029004600b42438cb510c20c0c05c85ef256611ec8df813b07220654637954f204e28a450489d9142e287408785cd20090b1e285809f078e0b0439982ff08f50ace0a0885f0256131c23280250a16142400e802d0e5e1ccc65a88610bde0acc16381390276555495942c78c9a06ea159ccb50a12122c00e802d090e) (ReplayFast.packedGroup 6 0x52342448487228e391495c88470b2e2c142e68afc84c7078412580250132142c06d872f0a1214042c282630c4a4534300832e84c7098c2e4858503c204ac284850110ba18b431d42638b0a15540f0824b004a04ac28580db0e5e1424280826310ba0ace3168021229a07bc7cd42638496009428580db0e5e14242f791468497009404c84030e3e036c04c898f15a904ae10d80db004a0264245848710da1bdc8bb812b15322b52095c2630e3e086c06d86f70d2a04ac012809910e618bc263824b05660ab4033850b01b6009439782e980423e6a159c0250a16036c397912c855b145cb7694bb0965092e012850b01b61cbc2439110842f44847d39161231e44f2108c4150d721b4453440db842e1efc244824b090a15fc081821b004a0264243808b07ca13a437886ed00fe21cc905826304220d045358a6301b62782108c09904222b62131c099004a100a125c21b004a026443686ed0115091e1a08acc842f009404c948d0436122c244808b0de21bb4371887310da0f9490582170f8254a48ff87e9108e091c125826315b20d045354263ab0a1c6c10d808b0de21adc04c826314ba296c1fc8d5684c71e74ac2871b04361adcb5989b312aa203c2e4863a8497266c012809915b62be44fd8a6d16422c1458e8ac9076e1e84a52814305060d24a3d4247804a026410d808b0dda21b4a4682172a52211c24584890f8247fc263864d0a161b1c125836d089206649e58025013221cc436883b0c5e0074243863b2dd255fc123424b8916009404c821b01161bb44368489042e1f048ff824b291a54a44238487108a244c43983e50c5e131c326801d005a42e429e894b12524f9424b80451f9e04d431d81d11e15092e04c802517a62ae4564840d14f1085e012808b0132086c376886d0dc6122c244821723fe19d412582b3237d092e0128099291a086c04586f10dc61bb4439886d07ca482c1e9821705d2122c24491ff0cea00b400e81390c36098c10282ad0116092c85c42638ffe098c8df42e988d60d44285802f00461404016874d0536233c9be42b388d61ffc285850110aa1d3415980d12ca60832159c0250132098c22683ef03922daa156c48b004a026410d808b0dda21b4244821723fe1e6c23587ff06a221cc1f286f107a6482c371948d090a00bc011802d090e186c274815f00fe0ea4a66829b04c6258419f8a5284c7370cb4c4217805a0094045809907ca007409c8249042e0ab413190b8855b092401280990116092c131c4451316111a125c0250132086c37688730c5e21b4263948d0c9a4304131894b1252125c12580451a9e30043ab8fd484c7121c3ab853d2dda146446b90b68497125c8e480451f79085e124802d004a022c04c821b0dda21cc1f2801d027218bc43686f1098e52343268489090e48bc10b90b9002648ac4238845122614f44a58929092e01140238fbc849302640128eda842f009428587330436022c01680990dda21cc1f2801d027221b441d862f098e121c18184471da6038410b94c12dd2091e78f8ee31e4a3cbc77885171231085e0ec8fef0c7508463ce8acf1d2627aa0e9cf6f039e3d3a0a3d34f1291042e57a85cd1641036e3ce8e928143142c245843106da1b1a04cc0250142022c04c8509090a0074016810b01b617cc2bd810d87ca04ca06dc50b004a026406d87bf0e5e0284085808b021a21ac23284c70aaa066491d8141253e05040a38f3302eb121400e957f08a5051e00e802f04f611ec1e382472139050621b95d881b7009404c80a10216036c045810d10d611943e884c70aaa14242458485091247fc2bc857f1b8e17cc0e981d10332085c91d92b9108e3c2c7978ef103d24caca2e410d81420264012850b0a12121424487cf0f6a217c1f585790afe17cc0e981c7042e4b3495c40db81420264012850b0a1200bc00e8501161e036c59087b50796022ca8b96ab10be1f9c0858b1d14da533c59386230e921bb455a827929661cf458b82492145036e012809901422c3c3eb812b10d6042c55a87a30fae122c2428489090e139c1f284e913f601fc04f8a6d0432292c0868b051d26040c2bf87bf0dee45dc06d410d8912121c310859682171424b2e85f32b15028604c88690256121424384e9013e01fc1f284c70c5e0094285802f003a21840508b23164229ac4fc83b9021604340a38ab3142a1cbc13c8b1504921c7c84e410d90d2042c590801d0912121c3e1958b07d618e42cb8b03028605a4464924f24b6587c54e8a4901a2081c0708cb52c85042e2428489020615fc2bd87c30bd22acc0858a248143009404c886902560f94242848709ce1adc43084e9013e01fc263862f0a160074244802d01421e743ec89b1136626ec927890912aa221c08681410266051c2bf857b0f7e1724397817509720acc085871f155d05d6017801d04f2205484e81b113210506012809910d204ac1f28485090e13a403f809f09ce1adc43080a10f3a1f644d8924f136624244dd8887021a255444287c3077e562c2e4814102ea205440783f10fd23c44724952882eb007438d95850e8505061f583bf0a161424a6f92b9028220120a3c0250a161214017801d091200b424381330afe3fa47f887bf2dda1cbc13c894b20024a0c7e2410d8a161214b2e85e9142a15ec31d872f020617e40868381077a0eccb4d8b4e821b)) (q (ReplayFast.packedGroup 6 0x1d2439e90fe81b71e143bf80db066a1ecc0ad40db95d2036c1d98aa70f7a1f040ad40db827e2ba43bf879b0492022c56f8025090a1f744d889b3122a439c09d8fdb02562bac0ad95290cea19f455390e920f604441ae8a1316b6172440480da82b72bac012850b090a1cbc572871f21d104ee0128ae90f361f74242813f21ce26cc4ad89b912ee09240458adf003a122401684870206159c3bb853f02762b8457585972b9615a409c8ae30f8218541e686fe827704fc3bf879b0f0a0094245801d091200b43dc8bfd24ee1604572813b0cbe19943908243061e29f209fcae906ce462a095c77f0f0a00942458485005e007424488270f722ff493b858115ca2a9c0888a1322da29f413d92aa81b74bd43918a7d22da0b1c05c842b1596076455d8451198d026629d8b0c81170094242812b0ba2377c09f808b01b64ae440d824b091212142bf80990a16142400e8029004614046e785f30252028c8cc88730f02305209fc08b01b64ae440d87e904961224242857f0206026403f85c9091600740168a1502b6466404d8133078209a48fe868f0d220fc405086b70dca1c6c4368845109220f409f816d102a2724466816913f2355c4f54169876a05a20b6cc9f15b5056e1258a150116036c95c815b004a206c3f4812b091212142bf810301321724285801d00461404051816d130a05ac131828f0f0221841d48c8d21ae0ace3af90ea851f00942458485091221b48ff844708063c048534263804a142c2428501090e21a442e92a50dc21d241598263160a2c9c1478b1c84c71ea413142b3804a12142438ab115562adc147c4ab0e7a4352131c263051e102c1e2428f90262734b534263875a0ebc52e412b8496122424280db0afe02640458509003a008c124812b02824ae4672881b0146297c09495f90be5092e04580250a1612149c882630492092a131c08b004a142c9c88b510437121410d415b8912140424385972542056c423929a81b7022c012850b090a1efc9c880db16a2086e3b290d681b71ed43e187bf0f761e6c3be85c9004a2bac57280db154e2ba43669457137226cc4bb97888133086c3df87b50131086e045817504920094285848504364e44125c0db21d1086e0458175043609240a092b9103604ac42f91992bd22b2a10dc1750492050495c821b2b421adc12586e10255092e0458175004a206c57587e90492172428584852722026457280db1d3a49243d28a5f101e272449182a50cc5086e045817515da0924012850b090a140457387490e7a3a7c10d939101b643fa10dc73d004a022c12481412572206c242812b2332297c36290fd043643fc33c82a52101086e012848521c104ae124808b02824ae4095821a8493009428584850a021f4c3e8957715ce2bb4123c73d1bed086e57485c90fd2206c575879d101e27244da8dfb14be0d9c3ef9457077a2a9c9f089ec82eb0094242848722e504ae3df808b004a12140a0812b1036377c95c412b95d21214245871b23c61adc24487bf0afe040c0458aeb02561c8c50a8a7d14265614553841314e105060128485181104ae081850909161224575886b1ade47fca344099811600942428487013204ac1bf83df1bde036a095c0990116009424284870dea1f4c8b980db804a1214572871f15d61eec40d8c092571026604580250a164e4477a408b804a142c2428489271e1a742bc857b2b161cbc3da808b21d2026494f80db0486040c3cd8025090a29ec28890e281b7142c397801d005a0b0437a828f157e0c249e840998a161cbc0128485005e0074243827918aa1bfc84d859d21f65534572408b890a12242bc87b50d3a00940458c550dfe439a045c485091215e43da850b271e1a74397857b004a0074016809b27a2022c4398141253e43a2045c555271e1a74242857b2b1612242bc87b5003a00b404d93d10332040c285872f004a121c31d808b0dea31ac86e90fb10a6434c877851725fa20348b4408b890a15ec2448579003a00b404d93d10c5e06643da850b271e1a74397958b23be32ec2aa80250a12122c243922d1e1e0aec425886d085211ec0a0842102ea5e1494f903926723c6cb3f90f0804b009404c809f01150266200808a804b086c1238025013204ac3f1886f0496142c06d872f291a142472292b90492211c2f7914d228e18cc19742498916009404c821b02561f8c244824710de47fc125850b01b61cbca468509090a00a428085790afe35bc6e782492181091e243850b01b60094397824b222218bc1238021225a483c7cd42478496086c012809902561f8c28580db0e5e5234284848b090a12240148501090e078413182b310de47fc19685970662091c5368a5b080e29841fc8e590af215fc6e790c086630cc419682b30496009404c850b01b61cbc56986012299091e198832d0566022c26382630496086c012809902561f8c28580db0e5e142424284890676091c197957b0af215fc30085f303a23cea198c0990912121c1968597159e0d04531432d81320094159886f03c2086c09587e3291a14242448501090e189442392a107364ae2159c025025621740f0824b0a16036c39785090a020cc42c282b284c7098c19683318c5e121c28580db004a1cbc125911116a200848968f9b272a5bb2196c2630aaa009428485ef013221bc125821b02561f8c28580db0e5e) (q (ReplayFast.packedGroup 6 0x43c57a8af90f46515c4d98955049245b416381d907e210ac56681792a4a2af2124c5c9102e203c20587eb159a218457d410f81160f9401287af021e27ec4fc94571366256c4aa82490497172440787730ac5092604583e5017245b416381d907e210ac4f581792a4a279a123c21b2b820914416882b0216022c0ef80b914ea29fc08795dd13c50916012848502ea43a210dc10d043504aea8286b7011604ac7a08221813e4cca086c08b003a00b4086421b82ea042c34a8025090a062c1108fe31fb2086c2438025090a3f5c28b850b1aa2354c5fe872f0cf23efc04584c70a1217d47ee836f0c5e14f44a488ab048a39bc123977114ee3b72123c487004a12147eb80d926ee3d12122c08b098e121c01284851fae145c2848d511aa62ff42fa8fdd06de18bc29e894d112e3ba2110c48502ea009410290e88437022c24284890afe1efc3774205890a1224102820b0afe085628587bb0f7e1cba105cca304150816aee808a8317121424384e7011505de04f84ec82eb009410d416d8a1217bc1d582c682b7009428584850a0255dc6fb413d804a12146eb410b85aa042c08e813d2916009477a413d82160b5408e80250916121424482dd1be237cc93b95de823b142c398410b85aa142c0ad873302b6042c14e82d5004a121400e8489103204747a093cd0cf237bcb07411d843a0094416881905aa142c24284890a0238f409e922b023a0e54abb8df71b265a84122873d156d05a6245848923fe1074436410b8216056e0128d24827f0b9c856410b82160b5404580250a161214399813f0de237ac6f78bfc827f142c16a8733043a007409f93cd027904fe34a80250a161214280811d17fa1d241238a6e827b009424282df1b21042e16a810b02571adc012850b0916121424485011e821ccc71e87b9105a09a409595772a8a2ff442d91ff050236ca095c0252b3a1adc045869717fa0e340c5410b8d6e0b54045848502ee027c27840db839e039204cc1b720a9022e04580250132042c431885d090a036c285801d004614040ba812b10a6028c924921f0e9204ee87090e88117009404c810b10c6217409f8485090e376c6ef80db0116142c284850107a205d409e8f1501b204ac86b8853193a1f8c0ad92b90c5a335c40284690ebe0ea4646813a827b1214012816110ba376c6ef862f0a12140409e90a7036a05a431c862d21c604ac42981e10fc6089c95c88e3266a0bdcb23907b05f608545a84169890a009485381b502c2218c434862f0a1218ec2fa9627040a0b54058847525d904f6242802502c2218c42e862f0a12140409e8fdb28ee335c872863b2dd240c40f48d46827b1214012816110c621746ed8ddf0c5e142c2848501027a438c0db863b0c5a04ac42981e10fc6089c95c88e3100a352c46983d5260240c209ec5092f2d042e242802521ae1214012810b090e433406d84cf02ea214c04d86ff090a121c01290cd099e214c6ed8ddf0279056e2428487004a433403381610c5e1424872863b23a24e8a09ec50b0a1212243af876502762d445fe922b108a2014436845f0279042e01284851bb6377c04c80db0a160074244802302b6439c0b481750146042c3af876510b204ec1108b5082d3121401290d682b7122c24386b70db21b0c36e8b1b245a29aa09fc485090e00946ed8ddf0132036c00e84890046165cae5861502ea435c051810b8256214c28585010ebe1d9409d8b510e922ff490b409981b6121401290d7013217446ef8bfd0eca2d4204cc0db0256214c2e8808b004a142424284890bde042c439886b01321f4486b90e30a760dbc5778b0f0f423b644d9895b027e2bf429f856702060b1c95e8a830e462d4209fc485004a042c86b886b0912121c2cb884b0ebe04ea085c0db0256214c3f1810a8257009424284872aca432a085c7cf01b617440ba850b003a122401184872572042c42388450b2e04ec0958b510e5e339405191d90dc20094242848721ae433429d903315f904ae01284850eae435a085c50101b617443e792b90a161424437880507961e043f3810b027a2d44095813b13421d2466986e1083e4a7a09ec489257a107c959412b90de0f2c3f3810b01b605d404d850b0a1217443e792b9100a2d4409586e1253e107c23b412b8916121437c81110d2204ac669413b804a4b52095c41f04e1042e28080db02ea00942858485003a008c0519249243e435c3a48b510eae43aa04cc025090a0264586810b21b10446a288a9b1541036e045824901b604440a092b915c62b7c0128509090a04aa088c08b15be044457487a1027e036c12480250a16122c24284890a02121c6ed90cd0fb24ae44d889b30fd2493c4aa813b15d6056c55d91ff15da4eac54a844f21d6544c09e845d1eea034451e415b95d61fa4012850b0a1212141ea880510c2211456590eb07f25ab209dc0db0492009424281111bb64ae409f90e7091612245fe92770ff6206c43390a715762b2c66e83f50dfd04be012850b0916121486e90f521de1a2434796df0e660c046b6894b05aa1d82088c0db0492022c56f80250a1212140888ae302824ae4095c12b0fea2bac2f785cd21c504ae5718025090a2bb4a678ae1025e17fc872411190d22b2c0888ce52bd104464318aeb10ba21a4565850b0e5e2b9438f8111249257a2088caed004a142c242850115ce) (ReplayFast.packedGroup 6 0x53642774141847a09ea09fc34b069a21d209ec82b2c9a0b541e780af0a1a2e9209dd34b252d04d600a8e8e825f04bc6078337183904be1a08339181504ae05485c528cd04762a6854f27be45ea08dc7bf262d045e2d4927c82230744a7880a50b76022a087c4df021b2f74350848281430d74b9197748117007407b8051128a0644705820d1892053c0ac93d106ee04ca001c11b0006045a017c01d038e16ec07b93eb1c164a4c0288dc90be6525430c8c491f6e0832016c01d05260a64018402989a23ba2012c0730535008e27095ce803b02840128485003a008c42b8865021e2b7456a812b2b42551456b873d0d7243f2011c0a10f9e022c012850b090a008c37687e30dce1cbc6ed90e9005a4ae2011c0a100460f2c42f95a101421f9c3bf8028804700740458025090a13c48738023013e46f456b401d88e602840458025090a043442b810f02565684aa2801d1bd604446fa401d821a122405087cf004a122c93b8bfd08e60474095810f0f620cac242802f003a59a48ee90a704f20c3c213412b804a028442b87cf0116142c24285010dce376c3a48bfd0275047608780a1065600943e7808b091612140178489028249dc08e86f3170e0a04853411d804a0284285810f0e62215c04584852b42551408e90fb21fe04461088111013e080a08ec0a1004a215caa295a1021e022c242802f003a04ac13b809f0406044408e90fd150e1ae4542412b8142009442b954506561214b338281215a1d54855410f81421ec419587cf01160d8440c821d0e5a1604140410d821a0d3c05087cf0f6e4ae404580250a16121408786ed0dce1cbc874802d805a4382087d6690141043608780a1011604ac8cc87b306c248dc086412b81161214243817700460094242821121cd043e050808b004a142c242802f003a1bb4379872f04f243a483d954d131d04362398025090a429c1a0942e805b142c2808dac805302843e7808b004a121427890e71bb6027c10887b32571008e05087cf004a142c2458485003a00a4011802d090e568463786af0732211495c87b321ce1cbc3b190e88143022c2858485090e091408780a10e5e1b8c27340a181422c6c0868ad7076e043c58e879d048a1c6c285872f291a21b43ee89b312aa04aca9487e90ffe50cc408412b821a043c045886d0a1609143978485090e04ac273410f821a0914050821d021e2b5c097834f06a22ac41f98ac2825f0284087812f1616091401288250a1212142808bfd236e1f549438b1f160217fc6f3412f8142043c58d810d15ae0edc12280251056022c2638485090e18bc1f285e710b227dc6048af3163e2ff43ea8dd302b604f46f18b010a421cec3ad814324465b54a9c410f848a1f4c186410d821a0b84122410d848a022c285810f0e661cbc097812b026a0434110954e821b043c2858245004a1cbc097812b0e66119443087d1011614242458485003a00a4011802d090e53ac3578c6f108a0e8c1cc8391257208542f7813f06de04347ee820b013a05ba09ac10f0a160914012872f025e04ac399846510c21f440458509091612142438deb026a53ac3578845257208542f790ef06de04feaaa92b302d904d6122810f025e142c399846510c202842458489163a2ac409a83f108260ffc9598a21158647fc10a816c826b028458d8025048a043c0978ab128ae26cc4aa890907662c743ce88611616142c397812b0e661c6c2428cc321560d8c579843702061152095c2450e360284045848b09121adc33a86e323fe2c6c58e8ab115861fbc1ff92f4821f022c1f282450e36142c095810303161adc399872f10d604bc087820482570914095812f877e142c39984311e2104ae122850b090a0074244802d02561cbc4358215142a4a72095c01d005a04e424280251fb5047628585010e9200942428111027d042e21c847a8143091408e850b0e66042c285811d0e5e09bc0509529004a04ac78883bf10da211424587c101160e3c1c884850d1e1bc496a832703b104ae085850b023a1cbc13780a12a521fa404587c10916121434786f102560d3c0128509003a00b41f88169086210f4bd79581100a21141f2812f02ea04d43c54175825604bc0858025090a562c2e480e121d6047401281d901a205d41098ee483b31cfc52b417594760d04516412f823a05d45128a0f1aae28a2050c50b0e5e1f041ca948d1e220284901411d82160d3c34a8025090a0914095882d17fa0e546f796a10cf2047465f86f682170914085812f03b220b40a08bfd0437572438e41d98116007401685e7049504be10d81d9048a04ac085808b098e0094285848b090a0074016872f049237ac6f78263013a04e43df8a150d1e4ae443582ff1fd6211442390ab21fa43d4b8190371b8e04ba131c485090e13b4045424981160074016824904970f9409c42498a161cbc50a850b0e5e19e405c8873048f10dc18241d9a41a0912085c2450256086c085808b098e009428584850912121c0ec8d511fc2354c7eb8bfd257a1cbc05c86791dba5dc4123862f22f23f62123c50b0e5e19d42848485091221cc5d382c683b30914095821b02ea142c28484850912091c3978733021e21cc16383870bdd043e50a808b07ca00940878ab515662794554949319aa26cc4ad8955049602e48b682c703b20fc42158aa502f25494551410f8172)))) (q (q (ReplayFast.packedGroup 6 0xf5a205c3af081303647cd44078ade352c94044039ed2008483f43f587ea451c04a90968803022cb7842e199ee079417040a180860bac05043f5875e03647ca43f3817e038a1ebcfc9203653b485043af8eca087c75f8765075e4272050c1b101410f4e94083c0878b52e40ed43c1abb64a3497f43b988ea3872048d497043202421c5c1990aaa131c1dc431389924e8402396f482d318dc28b847f02fe4e8473c8d691ace252c4a4894d125205a445c42658a620cbc1de4205807601942648517129625244a689291266225caff84972a6256949f3865d07ad05de0bb820506260e2c1da8264876f0d942d080a727ae30641a695b90da64aea1dacf1527ae3cc21c5c01307160ed487383b71a1e42fa1dbce410092029431b81b9076e131c06c8ceb1f3236548a543b7837218dc06c8f991b2a48a48a5834d20b50ed69eb86371a1e03648538f7503723654872834d206233dc0f288b1255258721c5c0a50c6e145c1c5909b09de4e5c1e083c50b065bf41fa94c50d0215542a4894b129a15f495388971fa2175c0dc80291d210e2e38785170716015433b94d9128212942c18303100e1554263813503724bf21c5ce97075e41ea189c20502ee3cb40e291450e1e0edc4a0867729b2201c2c182d50606131c1899096862b0c44ac843138a2e38e471a8eb9026a00e401482a5046611d444a889b11262274475891b120e24cc126930b068654c41ae8359062a0c4c2a1888a840b05dc1e7820507160ed49eb875f1e7d0ed60bb83cf040a1d7c78e438b879e099677f83af1ccd081610282b327ae0fca102c3b5040a131c268918d1d2d081628b94c507c2252c8d783af1c1e3b020e2d0e327ae45120bbc3d302ee081407293a112a6239c4a88907129624a448d863702fe1c3c39c84c900263bfc6938d231a523b8c023804b092e125432e86510aaa155c1328ed1014e01bc29a838b07e210040e28ef088034a9c31b871b0a2e11fc0d085a9296a176c1fcc7ed07cb22344e188108717193477f8f0b037211d4b0e82eb03c2294418883050686571c39b4205a74205fc2648517040a3f441f28fc5075e39ca1bfc0d91f31081610280d92742252c49492a7129218dc0bf870f0e7213241bf8047092e125432685550e5e09941c5437f9ece019c69c96650a624262102d3a1129624a4953870f09920fd42d08637026a0dfc0dc820487eb0d94071437f8076011c744417787a605dc79641c581ee0714018974b06d24714a14896d14a105de8a280a50e1e132400981771fa20c0ca8691b5106620843268669077a5cbcb76894b1252125c02380451f8d05de38784c9212e05dc06c8f9500ce34e4134914282ef42ec23a82eb1d724694152817711365bb4483972f06fe0d0a1e9c3d307e71d7c8a943eb8ebe45721f2c9491156252c4948fd100920c0c05e80d90392328436589d11e910f4e1e983cf2e560f8406c93a1129624a42648047092e12548d78e0f04ca3e721f0c75f213d0f4e1e793a12eee05de4a6889709921234032803b276205da1e7c75f22910f368778fe11ef6150481b43c78c6a36521e2c5a10b4648041d78ec6878343bc1d78e9a877b14c4abb91b906190eee0dc892104010ee640392fc876f1c3c74c907d09a200a444d8893120e24ccb758695076e343c85443b780720a9423a82eb06860c443a689870a6a43b4a9d8f76876b426c1d783b38ebe3b2a1d7cbe7298600a21d5c497092a1eac2ab863e8717201c05281a9061e0e247a68f43037208020d4c1a90bb616842d4830d0a6208047ad41a9837206a21c4d1f726220f0cb504265a742252449988ab0992019c69c8bd12322552c13295b68507132403296eb010a0a0c3af863c870f1d7c762438189aa4e2a1bfc311130d0dee41b872e86ef0bfc601873484bb0cbc2e3401d803a09721bac01d12210dc600e872686df007462b4289803a0a220aec01d02b90db600e8ba086cf00745d641ff803a07fa0a8c01d02a10d9600e91c286c7007425d4361803a48fa1a6c01d27dd0d2e00e88c6869300746b9433f803a369219dc01d1b810cd600e93ba825b00740964331803a49ca197c01d0ff10cb600e950a86570074a914257803a095a18dc01d280d0c3e00e91a684d70074135430d803a144a018c01d00610c26425863a85c3461445640af8a2e0b8416a957b15a202bc17bc5550c5e2372170d70512965bb4317964c85770bfcaf9409786da025a150c2df263d05b600e91c3184205b2069c01d1b7a034c949429baa82124a14cc7e925b10a4e18b8188851f15c433d95da8497320c2f8418987b216bc0f993d5115a234c8d7824b03110996af2831b12ca0992140c55f0bad09c69cd894884d31c3c49c401185e60042131c4c9008e521c24b83372ad9092e00682ca84934d549804245898e15545e64221ab3625ca10ec01d2386082c2db85b92886523a10ac80307d9084e2d186310bb5004600884fe84231544b07420d803a499429a80a70942127c33985e50bc23172105c01d0e1e470c6109390840b125c2ed864d2705080e38485a907b223fc4a341d98fa6325a0e3c84b0c59062e326926082ef00ec268807f129625244948933092e5bac27491e482eb16d4a79416fa9e215cc0e8949f24d505b618294f882d324cc44b85a482b70a845d54159a9865b7a0a7c7252f9a094a0a1c3012752) (q (ReplayFast.packedGroup 6 0x3a8465e905d03fe400220ac4d10a2e0c049f18199079e4bf41f5c8072be50e1e1c3875f21fd0e1e03284d10a66029c28b847f060219e43988701070e53144a5894d296a225c65e83eb03fe3f6a1f5c75f20750e1e3af90f285634a9c9f18199296a16a438085db100e513a0b4c16907d618dc06c82432dda05dc4a58ecb1d8605fc73b96d70e120dea0b4c0d9002605a4317863700423ae406c84c9091a145c01d806500a614cc18086790e6253e4388928711420a7415b82b1010a5084845889282d3036429980a704865bb44a592a702ee008418093e30cf206641da837b03fe0e1c3af8168876b4f8c0cc84fd0e02513c40385db0e123b121bdc51708fe0e1ca5a875f1d0105deb76894d112e2524499894b1252132401d83132bfe125c2ae828282db05dc13182870eca05b40098eff06f63cc479985171da2105478a8f2f076a53740f784d1007235740b28ee2882b3b441a68f15076a3bc4a6e84d1287a3b8a1bdcf311e6607ae29a870f06ca55dc1bd416d8eca3cc4264816d0c6a3cbc0f58ed104d23cca0f5c0a706963cca0b6c0131dfe011c26487392dda07ac4a58929092e1934768853500421c3cabb872f106e05b21f1c0a7069600821bdc16d2b2a0dea1dac3b51ccd0a1eb95826382ee0a1c102c76504c6081420a842d086e02940098439229a45447249501051e22b4457808911a623ac44b80291d7e1394984955f2dfa4004326866b0aaa15aca2688e50f324b2c82e830d0142430441a83e3108a3ada21cc055017e1094699914b217e18d4a8088b125523654a7f81b120b604447ff4437817e4394874863503de540445788b1112e4aa40148e97009234cc85392c929fe06c481881111fb510b684d907b213a1096009842127ae038a20ac20504c6004c21c842d082a3e648a88e4101b2087220ac42d0026109420a842127ae39aa212c4d1084a453421b8028884b01fc0098424885b004c8748f750842439a131c76504c602941968701085a0f5e1eb937684c71d94052834b040a004c216826321f63e9c72e8d190863036427742638026098c21844459efa10f606c8e9c886302941a585b50a2e11fc724900121d2010c1198d19051e131c2728c811d7e15ac0328cbd112a224c43c893301ce5e4ca984263814a0d2c9b290e8840b08142188765087a13240338d39229a1c3c9c88c3f0c9a0b54119826288870b5405f914d1eb241647e8919d217a22b41ec819f087f234c8d79750887b13240338d39213110c610287650a6216d45d884c9085a011c24a8555014a0d2c39c8431087a53dc31781ea887b011c82e900104665322218c0130c720dfa216c0a506964272102c76504090dfe29885b5250e0294196871703a2199ca7a4205887a10fc2e4873908860814264843308623f441bf80d302210dfe1bf842c840b081431a914a8887011c264801308863e5c447864d17963e6a221c421004110fe052834b05d110f60098439a13642742108f6685c3067c1704437912e5da2219c0211f4d10c602380a5069610bc0248d3301b23e8c7a78f6f2d8e0bac23a835d0362252c469891b1252513420d84951eba201c2aa9714885f39dc7368ec706ca5b1c2dd894b1cfe234ca26442d9d9239fc7638fd10c6a3f9c748442b802652ac212c0e308431c3c10585352aed0a1e3b28286855b1554050428782ee10841439155122e4272048c4c900ce02449f38bb71126365caff428782ee1084143875f21d60fcc9eb9152850f05dc210875f02ee427c02384c900ce34e4415914f298252bc2aa81cb092a417c6d3892683d713240338d39008e483cb7682ad03d6252c4a48929115624cc24a8497232256dc32882871306259434d4421857a5d4a20acf9b05ef036475f42bd87c2105417b8425002610844158ebd057a3a5a20ac2f7084a004c20a42bd857a250220ac07f0ebe43ac8a982bd26310bde17b84152eed10a631a8fe685ef20ac17b44278c6a453a212c4152eee20ac17b8029112a46bc70790eb22a619dcbc542f7807213440148895112e24a44a695ff092e0bdcb76442181b2107e7ba93d71f310af639482bd291d1076403930a882b03645ac43af882614cc2da83ae88270294208c5b50a660c32205c72b10610af6aed94d3072a0e9415e94de87eb015433b935f2de10ebe33b96f12bb6534c2f49286840b00e403284d10a2e359415696ed02ca252c4a4894d040a24a44998897111e57fca9880850cba1822189c06509a2145c01d96ed055a35944a5894902ca24a449995ff092e12c43d5895c82ef1d940bb83131e650c6e42582cb0c5a0f540ab819686271d941fa83af08160c4c84e831b22a10f5e16b831710fe22b218dc75f017e18dc28b801309ca557cb7e855507ae0c6c2d181ef2a02351445881b3037225ec20890c10c1e20ec20987d307420e94192874a8827101c800431b80261394aaf83d72dfa15543af831b008606cc326863726ee22b445992a70bae13f46d5431baabe19ec27296fd082240042b78e4906364532208ce63202a070c203937887af18dcb7e855520ba33dca1f8ea086270fd420583d721d2019c31b84c90626011c9d0920f055a34e44a5894903d624a44558933092a4644adb89932d491036033863721fe13240bf920f1a7248a480a81e122ca53b483743d780ce18dc83f84c902fe483c69c922903c2) (ReplayFast.packedGroup 6 0x2ac193c76702d90c2e052870f0a6a0d94abb85a102d216f491593730e5d0b9e9f183010d0a4ea49bf9261013e5b4a146c1cf05190b860558001894e1d9c00042b187ba469214cd28d04d314c4132869f28d905a62988168843716fc1864203835a080a001c2690cfe49ac0b8964518b2155499784c70486086c071926b091a1d9400142838a665e32001d0c11d7e0a0c0e5800303624002001d0c11d7e455414185bb00ca145c23f9001006e059465e8b2f112a224c3318089126604fc4bb8eed000612c425980e701da0d7c3e68699188a065449e81fb05310a0e3af828284e30194138428380ca40548378271806e05941418cbc84374994b22867f00a649ac0098b250602086c1d3839507420e94b2183f5075e0de419382090a0a547c06b4269810a074e0718765070d03768188e4f21d5021633c83012f1500060b680dd010a09a40008b9d1e6105fe9eb830b1b69000613481d302da037404280011e61025e17f95a8800301ac00093a11e2900063b280971ada00042648f14812f3b5c0108f1a8003025c76889491266252c121851702fe00041388695095e1f3478a892908fe3cbc69195510e1a0eaa138c53505721c3c138417f857214d415840979da2025c78a817f1dc5025e04b895311ce2524499894b235e234c03f863704860b840048001000e01a41738f0705b2587427c81e11dd633ecb93941285cf040c4a988e7129624a448d88d30c6e1254785855d05b211d40dc84f9045a3bc446592ef28250b8615c853105631c3c28b84b30d2a09c637b876d10ae1cba134c16d01ba0214072422981ee07844b68229033255ba10bc31114a1074e0b680dd010a3cb20d4c2e705c102163b28517010a074c13882170352454210bc271010a074c31b80bf04d243ec264817f042e483c914901103c253b4835426984e202140e98637017e145c9f1819904d2132415883cd069a33f487a8d9521550ac69f18fd1038642ac81b8475094509c604282711b020fca138d605010a074c13484c921d109a628b82712989074e158915b0e1e0c040e98c8921dd074e03384c91a7209a48ab41698b7e1c5c18640858a2e004c0b4837b010a0ed47d381a98e1e4f8c34293a926fe0e2ca27408586f6004c0b48637014a1ce412183b51f4e3dec38793e302fe4e84042819903a63d3c4a5895307e2070c953891b11ce3d740d482d907b20ee4b9481e3101611d44658416876b58147cd4085a742253444b89491266252c49484c900ca00ecaff96eb092e02142ae978086f7004c0b4837b076a454438783c5860232221dac5352c0a360475f867f2bb6155431b8517252a131ca62894b254e3a844a688970cda58140328cbd076a430466f81cf03923eea1dad5db0aaa18dc75080a50372175c5e685a1061a1c5c80080a50782396c0ff8d8486f7004c0b4837b01b20f7c28b94c512964a9c31b83870e1e0d9418093e30b420664a8185da86f758141c3416982d23e84b028f9e82d303640b482b10286456a158d605228d0a0e45e93f682d30a0c06c816885070084878416984860d94b0283011d86394c87783130c6a34748ab40dd8eca03720a3c5552bb503760a3816d0a2e05a414180dd1e7a3cdc79f8ed52752131c59a94c481bb3ccc9eb80dc850705b40a381691e5a3b443af80670a2e3c745e493a082d305a4158821b050618dc9f193a926fe0664263855524d222d41bd91811f310dee9bb8fa8856305a48a2821b9b02038a0b4c3cf02d2086c141c75f22cd086e9f1875f21fa3ea4264817f2452404c0e1906c82d305a43af840d1f5505a6029830101c619e415c865304ee08f435a875f060219e413a93e30c6e145c23f81691efe33bc8c888ad11560ac44a4903b298a070c67e84c716f61bea0b4d3e30c6e145c23f817f2742252c4a482b111564ddc7a981c31ec1051e0b68169028e5caa0bbc2ff2bd9051e3b2875f02ee051c10d843122cd086e6c08ec082ef051c1e7875f00ca2f9c4a68897197a01fc0bb94bf22cd05de268863b22aa19fc62c855500264f8c10d8199179a403a0a3c3cf050605dc1bd842d01b24e840a38ec686f70a0c1bd8387804243a21bdc63727c619e420a80d902fe4e844a58949254e0ed41bd81c3269e39d20bbc637048611fc5f38949078a0e1c3ba817721e90f1623f80210eea43da1c3c51717ce01944a68897197a252c9538637048611fc18093e30cf20664158838707d608021c3c177206a070c7ef4283850610dc1c380d91d950e1e31b851708fe4f8c33c841501b205fc9d08e791296070c1588e80850718dc121838717ce2524499894d112e252c9538243086e4f8c0cc936b04020f143d390fd00760a0c69e43c580ca2f9c4a68897197a19e41e29002886f008487f43c597ce252c31b851708fe4f8c15881c320bd0e1e0bb90f884370c0433f8c59251a5dec2b7821b290505a60b6972b0eca05a41c383c5085a4544218c431275110b606c8e9a878b019403f83c5228a2f9c4a5894d235e225c65e94bf22ce4044bbd96d72182393c83543c580ca14cc05390fd21de2f9c4a5894d1c22225c2d48cbd206e07fc7f04387870e18dc317801321c619fc62c91471c760c049f192bd2bda15bc2a383c4870f0e1c06c9776882b03643af8e9e870f01942688533014e145c1c3867f18b2155420a9147298a252c4a692a7112e))) (q (ReplayFast.packedGroup 6 0x78e001909b03c6074c11241e383c64f5c112c7652139078e28b8e89212e1344a74408582b60214112841f03c508967b38bcf1cd5074e00981ea8297209439740e9ac7a227cb6a870b114a47340db82010fda25a43d392a9114e220c47792ad11460bb42a280e901be255c19c94190295037e119803f05964d343f984fd0e164da42eb87a70ab224fc49e89c912ee204432f97c881bb0a741a0962b0145021604280df010a000c7984085810a03740e9420587aa54d20e9c08500063c5400193d725bd04fe387898681bf037c84d40dd81ba037c83d40dda7ae037484e80dfa73a58f206ec5170009034e2de92812abd024627994d8810b000c05f80de8007000c264809101a6021409f876505c2000c26784a7015605b4b2280d3012213240e981cb26ee22b48d780dd214d074e9f190e8827f03643af8f7e81a7024400184cf05c202ac25380d302da0eac12540d3898e133c05584a7272e4a5414340918006133c26484c705c2034c05280ab094e0214009816d2c8a024406c813f069658149f18f7b215643d40cc83c6827f034c1708003098e133c04284a7002602ac0b680910eca3252048d645014a5bf46c08e411ffe42fc68a80d90362452c7cc858b1b29021600184d12f2a133c26380ab094e4e5c94a816c805314d409f820c80070b8404281cb06f6000c06c82048007000c1708085039608949f181d280071d9c1708085039608949f1809101b200a400181ec844b00a4112409185c202140e580290122129c13893e30ece0af2138c02901c60894125cd8103d9089625380ab0ece0a1a014c2e10052021406c81cb06be4f8c102c09103c71d947cd402985c2021407181cb06be4f8c010802903531d94874415b894e05b2014c091005203640ad8d8117bd056e25382e10ece0812014c0d301220b8404281cb02b64f8c2dd836500aa34cc7a48e6b1ece00a409a415b85c2021402a97a9014a038c29a815b0eca1d9c0d4413f827e13ba0d4d1511c9204fa0adc2e1010a16ec05281cb01c614d418687152de2129c10283070d6e523c9a481e281231d9c1708085039602449f1815a81231d9c3b2975305c20fcc1af876503524ddc4578937012256da0d4c0d305c2463c04281cb009202f416a85bb22c240346c09377062e43dc45681a9235e039c006971f0329079e31c824a83c750d4b74415b894e02ac0b6413fa4ca19b433f8c4d094902462c28174810b1d94170838b010a0d7cb2283ab218211d43b382e12c8a4304032807f06fe059465e81b111324aa4116863522a2015400980a5000619fc8a68e491a2a1292042c76705c20d7cb2282430716172406980852182056c09f8fbb20723d7c3af80910625056e1c5835f010a0e1a09fc24300ca11fc09f80eb006e05941388cbd136e22544498f7d10f224cc99d8561046e2eaa09fc24301a6056a042c2e12c8a034c9f18199072a021409f875f20d904fe09f875f219104fe032851708fe11d41d780eb006e05941388cbd112a224c44c808910f224cc09f92a9022654c4b7583b9044a0d6c3e6828503ce078ca0296ba875f1d7c809438b85c20e2c1d7835f075641721d7c76705c20d7cb22838b01a602941d78fbb207243040108f5f231e1d7c833906f065a1c049bb831705b206a4456800d10f50ebe17083af01b20b841d9875f060241b41dac6792f150ece052834b2c0a3d748c79064875f39fcb02800287170b841c5835f07561d9c75f8d8122a10eae9f1937f0d0a0c042f6873687171d9c1c543a788ea0b64985438b85c20e2c1af83a70756008421e43ab8026034c06c83ab00060eca1d5c0a508420d2c21743a787160d7c7cd82e116b20e561808c3e8717129c17080a501560e543b3816d2c8a33dc45688d30ebe513407591af071606a486090ad069642f21cac4a719ee22ac4a488ad235e234c17080d3014a02ac3b3816d2c8a0e2c86096c70ebe42f41a58fd487170b641ca415b82b63f8a014c2d9006e08cc014437f81a64002014c2a500520d74b654327808653420adc15b1ea1098e0d280eb04660f6443e88d525c106a6022875f00ce11fc9bb88ad115e24a443c89372ac6125c11982372a961d9c4ef416fa6ee08cca9740d38156129c170816f098e132426791ed04c65dec19381a901a6371c7828f7483530b840b784c70992134426784a70156098c193977b23da5e5481890a701b206a47ba432783a24f8c8f690e885ef22b446991af072905be3b282e102de35341bf838b21d105be3b2816f00fe0dfc1c582e1094e038c17b977b2f1e43040e89039033e0f6421490f7082613a44df8bc485ef129c0b7807f06fe0e2c17080ab02da1adca3590e882df1d94170838b06fe0c9c1d382f701b205bc7be42f785ee038a1d3c4a706fe0e2c17080ab02da11148f684090d6e129c27743278eca019c05f837f07160b84a7882d50156145c9bb88ad115e234c8d789372a96038c193977b218211d43c886c5072a40e4984906a872b07941ec819f2ea10c9e253832682df47b404e816e82b71d9c01d8bb726ee57fc24b88af0f56225c49b815b2ae10dfe1c582e100420744052835f2ef60dfc2dd811101ee4a4c0ff93eb0c3217ca1bfc38b06fe1d94174437f85c2004c1c580670ebe34e49bb876511562524b76862f072a0dfc8aa4395888653c21c5c2e103a20dee9f1835f894e) (q (ReplayFast.packedGroup 6 0x1bf416443f7820a51121face57054e3a1a1f5c5350e1e55dc1b296f10e62076ca2283992f96050e90480cd0e9903a618080e902850f1e000847f21363acc7fb9051054a010c032823302ca03acb80825482170d943878001094e343c85c83eb01b213ac1ef82c1079a0fd41e38e57134a45b45bc86fd0b8a4b6462383f707fa10146278c4318b60efc08543f5a26643741d58eb287d70d9429a830101b20d4c1d743c7878e3a521f0c649079f00c42a88100879b0b0461a8e571d2a3acc1e3c6111d0d007e00f818e87672ea439742c9970a2dd41ff8b72838b0004792415b82b60ecc16a8001038a0b244d396f1039e4304175909285930714164977b2bbd0b2679981c585aa000417081c505910ece0ad82d507660f1c76b8051017a073caef43c782b60ecc00081c51d9d0ece00083b321bd07167e881c487730e341cc82c327990ece00082d505b2343485c439586ca0dd4679415b82b60e540008b4a872b0b2400082d90717343c85c42c985aa543416b82d9105a3be211ec03b290a125a0adc2d502b60e2c11e82e11f3508f6032807f000211fc253823d02863fe489e9135006e0b6426993e7217222544498cfd11a6414c07582c8847b0b5429a80a700b634847958d1f0d0a4dfc387936327660b6439a854921720cbc45b879929ca2f8c11e864b0d562eec13d438b82b6019400083951f1e3e2c7b9838b1e8d0e560328001072a437c03f82d50a6a029c1a9870f061a0ebe38793e32a1a206468795770e62583c2e181da875747d47fb43959e523c4c7708f270717157c9b742e18d0a46d2074c0e901b23caa074c05b26fe1c3c9b180e882b70004170815b03890b8600082d5038a0b847328d0f1d690b8606c8d0d1e55071616c90b882b73b3c6878f908007036477040018002000c07240afa852448c52840018eca1d7c0004085836e06bc8044001815e02145ce8013015e5cc49eb815b06fe00040428685179500060e293d7072a1d9c8a28001038242fa0adc08502b61a149bf82e127ae4dfc34287671cc20e1ea69939085c3000c38785e305c10dde9bf85770ade4f1c342837682b74f5c0ad837f8ece454a0adc0850002145c387937f0aaa4ea426393d70d0a0dfc397880702b61d9c7cf437f8e1e4dfc342853506ca152419c94fd2aee095e9bf806f0a6a029c3878685009a0cbca7789a5047a51646448257024a09e219cc57d05d31eec39741c58e1e021417f8c8881d315f42a48364815f02bc87480af038a03a404290eb0cf22f2a057c33905d2132405781c5894e071464a8386838b03a41bf838b010a1adc1bd81c500020d7c853438786fe0e1a1cad38700010e2e0428001094e0e1c35b837b038a131c15c804d036e18dc64e90a700de11d461680a3114a058497543878002145c871851529890dfe19c82e906720dfc0008a43079d0dfe074837f0992000428b8a431f2a010485d82db15a218bcb97813f10960c4466c82e520ad0dfe042837b8cf205da074c0e9042f1d9c87340e9867203a41bd8767042d0dee26480af815e00021afc1c1270d0d6e0de9386867300043b384fa81d31d9c0744217886643ea074c0e921cd0526b0e847503c2085c1a140e98002290c8a240018ebe03a4000876502910c4e2b988e5296e4eca000c001010a000c3b38d6d17950b861b280e0857b53bc24f42878c621752142c8972629086e2da8d2c83530064ade416d8e26086a016c02d18dd02163b3808482b706dc97e414980063cca09ec83b29350216253816d010a000c09e8149148616aa0a4c085027a052428b84c915a218dc84b41498a2e13243b282ed1b0e58f499a894b15a218bcabd82e900da26bc32e8651113e24cc45388830c6e5b1cb9783cf1f2a38e4298884b027e1db466c83110d2a596c82b934d096612bcb4687f30292466a09ec085099204f40ad80af905602ba0adc765091a3ed4201413d810a1d941768d8705d2021428b84c915a218bc09e408582b606a404281e3ac7a229c4418e0e810b078c04290ea844b206443641e382b606a4b1e88a71106383c0ad81a9010a454c5e78ec127ae455401f8bcf2c7a229c76084e5252e1934b9041d3a66a46bc5cd41a9810a0f820adc0850ebe03a60018f34810b056c001808503c603a487381d3035103a6042815b03c608945e782ed1d2e01bcb1e9335129622948e688a7110623bc29a80a70a2e439c8718ddb1bbe37746ec876521d203a4872884b027e1db418894c50c6e06dca1d80df098e3f6c0258989006203d4a1440e982b602140f182252c7a4cd44a5876521d237646ee806f114a4734954889f114e23bc176803f000618c4b6f96d5098e1c3438581b712d203a410087a71fb6201c02580dd297a193432f873712ee0c144e59352844b056c042907b03c7078c112828502fa58f4453803f050e390415e870f06ca16e42db94430bc656e215ec76522a10a1e0be804f27ae1394aaf824b0c9a5c847244285979e000c75e81d32ee5092e29a80a7093e12842b8866b189908960f18bcf007e000c112817d2c7a4cd44a588a5239a092c8a28e410eca4544138914b0c6e0eda138c04f2dbe131c680849e849701bc027963d114a4aa445388ef05da00fc9eb84e50eca451c31b81b701ba52f4326955e844b029c75e8eb91a121d9475f870f1282201c41688251d1e09a40e089e91d75) (ReplayFast.packedGroup 6 0x1341bd94df281a1be45bd86a518e609d413c816107a200ac08a916d01d6412c07080af12da0e7c92381908007000c067409182d20ef2001c00301220fca050c2a5010335fc0404091800600b40e2835f0122019c29180012f5a412a048c04927ae00041a68565217206fc048840d21b5024600080672c0a0d340248565217206fc2af80910e36157c0df80670d6e1ce4a2081bf00ce148c000847f1c46389cb0883d70e161c3445684fd0ed24a9c193899d0bba03b4405893e812351048484003805a1c3c00080031fe63c9c7c5960506ca423c0ad804321b2036475784cd234a0a9444a88eb12524ed4021873105aa0c0c11995fb2171000e00081f30122000c0e2810901423e24016870f000211fc1b281490086056c74a902f00ca03ac1528327112a4ad2050c109000202847b282e71cd10286016800106ee0b9c38785352aee0d942af8d051cfa069c07592711d620dd42de830b245625ac3989189060602821bbc00128963a1a084c02d0e1e00047a38e711f660d940848fd902b719dcaed8549077104260008fc3054a019426691a5047a2254326891b0e5e1cc44038303074e42e2001c02d0002129c9eb8003038a042406c8f72821303642fe815a814313e485c409183e600b4050835f012200047c4834d005a1c3c000847f0a6a0d94abb85a10b8617141bb814907723a546ea90db00ca0a94915872f0e62201c16a8233008606cc0b286330102225495388eb0bb2042419343b98cee2504af895da86ef00040d9944b1a0a3a1c758922b2c6e1cbc3988973100e0b54181891f2e3242e2173c4cd255e4692048c0011cca1c3ca2580911e2502860f9802d0e1e00049eb800305ce3b3c7b28f73009215942af834d21723e341ae847505d658dc1dd897312de201c47788bf0e5e193405042e78002506a12bc53503c2034409e860e8007000c7a3424997524dfa0f9c02d0002581479240cf8002449a056c3d903e6092203bc06700024fd467b904e80670f640f28248805b00048938033005a019c291800100ee0ddc0e28055015a033c85c84a727c60b9c12b81da86ef00047158e2d00ce148cb089387115a07040de933521723fdcb1e83772135033e067909a84af06641a6840d2271033e000852300ce01540568257217101de0678077005a0ee40008fd121720b640a482a700023f4485c80670a460f1623a87908773033c03b802d0002052468790b905b20e2e1e6835f80023fc2067c02d00ee033c0e2414980024232067c0670a460004b0888ad266a58f4846407780661c3c1e2802d0002071403b835f217101de019802d038a00040678e1b06ee4e1c0de8ff0806700048938001225600b40008033038a3ed486b40338002435c016800100ee42e4aba803280ef01dcaba802d00ce148c0008fd12c2249140a4425785d6584418b8233115a22c48d792a905960f64828834d227207bc319961c81e70bac02380670a4611fcb08831707ae08cc45688af0e161c3443c91af125224dc1658495271256dc1ec855d0aae03ca0a4c61127123f0a056cfd10aca3fdcbd6905080ef00b400080ad21b2132c03b40ad86021c3c39886710d0654349f18199014a00b400080ad0996375413290db0c6636541c540ad805a01de0008d0f217200ce23a83b8805b000489580011f1200b438d8077094e02b420f84a70e3601dc01680ad01561c3c019817d00de013c1b280a70cde05244e08402815b1c3c29a957706ca4ea4342937f09de1cbc2a4817d0f76095c2be402d800244ac0008f890e3601dc01682db0002105a016c71b00ee00b4aba800121ae4f3c846402d8002449c38d807705b6013403795750002435c38d807701561c3c0008641015a568c32688a7114a06dc0bb8907255242e478b802c883f1c3c00082db25ba3a1cb1e88a711de3a1c01f82e1015652f432680338e6200cc39741498e1e14d41b2817d2aee33e43fe947d288a171a016c9a50a6a029c00084a7029211d4319834306221d344c380d7005a1dbc7fa4417a5ba3ab220ac0ab01c90ffeb8383fe87730b641dc440d8c663652204c5c70c92100e2a8803087ff30ac2e387830d1d023e025808f013a191401843f781f203dc2e343f5815203dc01843cd80860a9c03385232c2222b445788eb126e52f4367974e8773019c29196110f2222bc49b86c52a950b266b1874c80ef01dc0c5c0011f11056e9c4892d239a230449391890abe0114a2d90231f1a0d347ab41438152511418640e98c663f9a03bc077000244b203bc15b00ee03a2065c001094e39947948efd0552475401c889511d63194a5e818b1e2501de0e2836500a21c3c29a84a701b2032c930957719f2212c03b81c307ed01de25385350e1e33e41b287fd0cde01442e3879701f2270432380770285032e00082c9038a036417082c11fa201443878535014e129c27583df079a02e45bc86fd01ee26941b091c101960344016874c85c3395c1fa8eb285931c3c29a84a700ae071418080d905c20ee427583df2aee1cc4a868cf9072a21647458c9882170bfc68640e982b6071400084a70216343c07480d9000242e4164909b1d663fdc152803900ca08cc1ae81652cad0b261b280d90582000438783f505920ece1d995da87d72dfc3668b828593129c1f585350e1e55dc00090b900aa0d94340872d19f20df48df80b907ee))))) (q (q (q (ReplayFast.packedGroup 6 0x42e40528033005a033c38780c9015a19dc4a080cb25ae14d41b2856f04b902b600090b9031202b475888e9212103ce0e180e3020a14d41b295770b8a170c915872f07121eec4d2879906c203a6ac880d12381032603b8003019e00cc03480011fa242e4253870f0dfa0b640648eb12122436c083904f00ca0a948d28475047a2254326891b083a1cba064c00105b203cc06480e9205d03ce07490188193000406482a5099a46945f888950c9a4a9c08140c981d239f2056c001217202b400084a72122388c71390db020e03ca056c001217204240d680670a4602b2019c077005a4f5c001870f00d202947e8803301b2070c1a694a30dbe022c2e285c32af248ac3978bff071100ce03b800300d23f4406780010dfa0324000904b00ce148c00080332171032e7ab80e91f1901a603481c480ef01dc06585bb06ca062a065c07700d20004253870f0292032c052832d04163a1c6ce8d9f1eca424480c8421043a426c83c803b262a2254469944d10a23f0c7e890b884171c3c03480770292032c052832d000244a42538001029201a403b80cb03160a8c14f82a506ca16e41f690b90416074402882b108420b04142904a85630d541a7839b071a5ec2151c83706065432142c3d904c7067c5ba420b894e00040a4806900ee032c071829f054a42e417582631af235dc10e820b260e0b041ef84eb16f202e461a4263894e00040a4806900ee032c07190b9053e019401c83650b4211fc1318d591ab6214410588d5050a0f1a14fc3650b720fb485c8d071a0a39f410e820b07b20b04170825387be13ac62340cb800211fc7678efd1cca347c7778065007207ac7949315112a08cc16b8879019603ac770414980ee01a400081c5019303647c4407780d201dc1a680c900ce148c05f800108fe3c94088908d1d5a05247f840c98002071484680492c860b5400081cb017e0d3408880c9071644aa064d3d7019101de05f807701c50626000818903830b640e041898312092616b82928313000473e88e902130004084902e80ef01a400081c5009234cc85c807705b20c5c0c4904a80ef000403481c5009234cc85c870f014a0cb4848904f05d60bdc03b416fa3764fe2064c0010192011c0218fd88193019c23f816f233a22b4119831710f20324100c0e729c505be033847f03c23114073816e83830a4c80c41bd860659420a4c0390101042603380011cfa0ac480c40698156038420a80690292000420a80690212423417681bd01560d942dc85bb0b6e1684053870f21ae221470d904b0382013ca21819d03d242e418283d926be282a0e0d0d7110a386c82593a503d226b47f841bd86ca16e42db870f014e0cb400090db1c4a38a40d3d4431795042605580e1021210540348001211a052619d83650b722f2c338868318bd042620a806901560004253824305da04240a488df110a3d540f58f8882931054034963d114624ac02084970c9a090c055870f236a25641824109ac7a228c49593670486105403480ab0002042489c8e2503d63ed47c641098082105403480010e1e0f8c187904b27e23e22057ce1b2f39025e05792d680d300b4067800300d20524000818b27ae4e1c7da81c1021241e485c82b9012d0526034963d113e22ac00093771f1101a601693d70002435c0168003019e01a416d806f0a6a000402095a3114e229444192a9239a423433c82b9012e42e40a4949b01ae078450d961c8293025c85c81b70096029c037870f06220b9482580f7006208bc16583d5282644a4081d383040101a6025806f27ae000403490d681df58f44538883007e0b6c9a682e50e160fe2034c24305b614d4053870f000201a43a680d72876078401880e701ee5a048254069836e0004b1e8e1900da22948e688a7110608cc12182db014e02ac08186b70e361ce4188832105960f54034904b01ee504c018912924da0804403873729ae5e14182406985b658f44538883269a1c3438584fd04660b2c0db88ef120e228c44f803f00020b940a4865d00d209341a183ad0f5a1da44cf890a80d308cc01f847f053e0a8c034887501e203bc1ed40699256001c03483db0aae120425695fc829358f445291cd114e23bc01f84992306094c2ae855705461decb1d40ed80b219dc4a084a5015f0cbca774081854a58441ee8081115d02862ad856112ad000e00091270142000c01680af06b600047ec94d927ae0b54738939d251502be0018fb501430d7c00080af01da02847c480032a6622948e688a3112e06f4016870f0002029c29a8149049206f423f8e95205e01949c241498a6a029c38781a721ad028607680af06be00047c480a9000654cc45291cd1146225c0de802d0e1e000429a81490142092633b89412766201c2d085dd0aaa127475681f3898e3ba2050d5331146225c01e800108fe3a5403280a0829314d4054802d0e1e00040a481a792824ecc124908c8293000486b41098cf219dc83c40ed815e000c1af95270c8102be016800127ae435c001835f2a66228c45f803d037a02ac01680010c824f7432680af211a03b4000803d2a66227c8c488a3117e22948e6855f2046412a076c6410abe54cc45291cd094e03b44b4923881db0bb4a9988a71106000425385310b823e2403781fd0466035c188934d059613f41ea9559032e18bc0ab94b8815f131c2af85370572) (q (ReplayFast.packedGroup 6 0x220c4a191cd098e588412b943b14a20c2c18880df1fc103ce046853500061c3c3b380f3020f4f5c86640f38026383479091172236434c1768637036e168c0278143268e555a060c4d50c21023e08380c1011e37fc07080a5009234cc1a590b901e63d940e0909081e703cc06080e1011e041c6ff951b02de09fc052834b009234cc85c8f8f049244e213fc1072a3603040478dff01c202941a580f302de011c0248d332172195c13f8f8d05d60a9ca5e959910a109fe07981072a3603040478dff01c202941a5816f040e4f7c2dc80491a66079432b90b907da0bac23a82a707b2308c6068c2504fe304a0fcc2a717b505be02380491a6642e47ab905105d611d432b82a7062e52f44828342811f030489381070182546c89581f90092030404782f702de423217bc1992f5e1bf20b7c0f30cae041c0b7808f0e1e07e405292912f8e0304a8d80751f12386c82581e5207a0a9c7f88fd121720bac17b84c723f6187c09f8d1d017248cc5ab42f7ae9a4afc4938009001a22ac8c4965e82df023c083870f03f2029494885a1009203cc24680c12a3601d417b83ff21720cac80c8f6502de4242195c63b040e195c7458f59184d023e060908d018207e410590b9069a041c38780a525221684079951b0a5a195c04740c38cae030c7fa408f83720294246863b22523a2c7c481ef02064b247f888e1038603dcb68808f17e507e606091270182041ca8d912b03f203cc0608333211a06dc0208f8929ce227c8259415070907e606091270182041ca8d912b01820cdc0fc832b211907e62e080a90182041c29680750e1e06640db81b90366348485c8ee12846012c07b81f906150cae0798657020e0304296807506664f749e584c72c4201f47f886a904820c2a0fcc3691c1650ec0fc84c5065618843a94337818242340608f8901820cdc0db8f24866f03cc32b80470182041c296833329ce4f2c44f84c72da244a2199c0c11e4903ce060810701c25f1c07990d682df06840f285270c660c14a7f413d815201d4bc183552765030e0b7858681830304083951b17bd03061bb81070e1e038405292910b42546c0608dff06961d9c84d925f018604f2182c8e311c2234c455955c827b02941a5951b2295030e023851d002614b403a870f027a131cb1091fb097a1aa42c2835f12f225fc47588b52b0e030c0048333066e4d0c998413d911e19345e540c186ee0384083951b00ea1d9c09e80c1228a1c3c0529291002618dc82d8e4103ca48a40d084c723f6184c30f8d1d01722d9a060d51b091a1c3c05292910b42012403a83ff24be0bdc81380c1218a455c1bd906085ef02941b040c18c6e409c17b90bd20ca11d418b80c085ef416c31b911f12d64e0c2ed413d820e546c3b3870f01c2029494885a100ea0d34182915703de18d409e95b5098e47ec2c282f6827b03841a681072a361d9c18291570c6a1c3c05292910a5a2524455894302790c1608387672a360d348a58637020e03841bb87672a36082c296807503de0e2cb6284c72c425b44470896b2c3a58dc1828fd287170e2c4a4436186060d821c5c637128622ac07081070e1e0294948852d02790dde08380e106ee004c0798f7486ef041c38780e1014a4a44024951b06ee37fc699834b0a1e1d9c81b90ab21ea497c0cf837b8c6a447c470972885ef0d7c4bf88b505ed0dde28e80e10026041ca8d80f30ece43bc31b8377206e07946878d2f21550dde31b951b1bde004c296870f02f2082c1a6823d215607bc0dc92c911c24aa4b68894f098e5b121b0c70f252214b41ff8735065e04221afc51d03de18d4306413d8a3a16840f795870c1e0c4409e40f3814a0124079835b8a5a138425e8cea81e71c3c05292912a3601d4b6684e10a9203cc8fd4355adde138425e94448673146431a96c72df6131c2c291fa8617012c1fa430580960c1211ed0f5047a4192182d43b07e90b9e85e84d5243a0e02142d51b00ea5b3427091fb00fa151c067423d82865bba083c0cb00063e04001908501c201240528013047a000c38782851fa20c0c105957f236a543433a866904ca041a142c0e1047a4f5c0018285219a011c85780a50696000c8868635000607bc1738305033e40fa182c1ef2592238445582f7862e561a173c003005e072c2dd82e703623fa2173d2c9179620ac471864d0bea24a4b3e4285814a004c001870f050a14c40b49577057f0c3414fc5bd050f48ac134c72f104a09a2142d0af2216443418b81b903de0a1488681ef0c6a4b22142d3ff2b0d09761c8847a80d3157c03493dc847b000c0c4c1892201082e0248564838b0b5c16c907083171d9c84d418980061d9c88741498e1e4a4429683ff0e5e2064084c4090b8e15344544107a2163e0481f8fe918d24432081c58712e20a02079c07d019f47bc74182bf07261662065c003220102b638795772766306405640c992964a9c14340ad8b7a0ce4252408d8b760d92034d5af0bbd00b601f803d1f85000e00180692c0a0c0461f802c80ef014c0528b7706a602341984033908a21aa001c077000601a47e880a5006600b4000870f015a05a418783ed0196032484640cb814a1c3c33b8941251a385c13440c98002129c27490d7217211d4a938ead20960a941ec8c4717da3332056c077000601a47e88051006600b438780f3000201dc00180691fa2) (ReplayFast.packedGroup 6 0x1c3c425876d0d520244412872f0f6621ac3098b98820f01e40528148817b01440e180bc818b35d403c852d0296170c2e285c107ee01449e8864728765e8a040c0c10026020c296870f2aee02949ef85c30b8a01b404080c50c9a48ac160813d02b21ee43e087bf0e664c4416a813f1cae041c26d816f2d923dda0b7c4f118b6174c6284159827a030405293df0a5a1c3cabb8013018a07d432180a527be1704296870f0b860b241d18599115104f606080a527be1714296870f2aee004c2e180c524561934041808102b21ee43e087bf0e664c4416a813f02790566060806d014a4f7c2e2852d0e1e55dc00985c3018a48ac041814b8b4e07d2062c0c10026020c040852d0e1e55dc05293df0e5e03140be413d8ece041e85590ef037e3f82062c70f01821cbc0cc80a527be004c0b740838a5a1c3cabb80a527be170c02a8143094a1cbc3dd80f10afa05ec0e18158810314b43879577018202949ef85c30b8a17042d0801300da02043988d7b0c9a48ac3dc880703ea190c3a683110b4e031409e813f175e0bac7b640818a5a1c3cabb80c1014a4f7c2e185c1002601b416a8083033a1934083933303821aa40fa87c10f7e4c4409f80b91cae052c28c89ff0ece00e47bd8fe100be02020e0c52d05920e8c69588a8833b020c060852d0e1e55dc05293df0026063e397817d82f620940fa417b8a5a1aa4325823f0591020e06080a527be004c38780b9010605e6396816f904a0566296957703ea2694354864b13021d3401580d1031d020e06080a527be02e416a852d0e1e55dc009806d0e5e19340839333027e020c3b390ee8107193409f85a7010607d426d87c10f7e42ac98882a51fc20d745b940838b82193409f80390b4e07d43e087bf2622052cb6f894b11d6056415492cf0105056685597c91fc1052e3b390f4827f395c5fa40c58e1e55dc00981430b8607d491586430e9a0c4409f851d00be031445688af254e225c0eb90f5042643ba09fcf771ef63de426d8bc7042504f601c84d7092e24b48e688070536084c2aa855f0712402c1368f4c820f14b438795770cea19a4079c1f527bd025e04b872e81e3050c0a581f481df136430840df8e1e55dc18695951795030603680e4811f0c4409f910c8107075c26d815880db023c06c806d211a037c0778041011e029c060834b0106546c03682ed2c7a229c47780f103f244e2078c0df01de023c06080832a3601b4895963d113e462445388ef05da02348cf800d264a412a077c0df0182020c04780a727be143c1a5808d2a3601b481790db20f243740ce81e9007e0bb415380b3114e227c4779189281e00349a18bca818301b484680c101be01b4041963d114e23bca8d912b05da01040fc40df80da3c92060c08300da023c05380c101be03c4111908f203241e42d480ef2d9a03cc8488555223a3f0a078c08300da023c05380f121ae03cebdf80f281e30304176803f01be020c036808f08ae02cc44f88a523124734078810721ae029c0be80ee81e303c46d74107811e020c03680a71c4a03cc86d40f192d21554b66902f289a3f6206fc08300da023c3878535027a435a060c08f010601b40538d1f01e63c4a041c0cb00db01b4041951b0315020e001908500db023c06c808f0106037c0608107007e546c03780a72c7a227c4519335128624ac4a5838102de0d2c369905b228a00fcb1e88a312560e0445291cd114e220c176806d0e3618dc6c585a92aae15742ab8e3f01e105be82d83392295041e04780df2a36004c053821701e703bc14240c181e6037ca8d80c11e6103ce06f8013011e029c07980ef1e2903ce06f951b0ece0a1478c40ef809e0d6a06fc08f0006037c07783e32216037c02380f30006020c077963d114a4734453888305da01b431b903f03563a842ae855705da1c6c6fe80f1827e08cc18882cb05ca0b343f9870b07c903be04780f301be011c00980032c7a228c495838102de443c0f5910a81bf023c053800301be0d2c88580031e3e58f445291cd002618dc3b38107014e0d2c8698e0d076d037e001808f01063c7cb1e88a5239a227c4a1803f0e36004c06f93d703d640b48688dd11b9a433c0ce85a90a3218d4a3a896913d205e407887a7062203ba06fd63d266a252c44f9189002614d4053870f01be1d9c86990451c1a446c88b93b3289a5b1c2dc85b71fda131c8d840dfac7a4cd44a588a5239a1d9c86982712235020e0478003011a037c023808303fa2944188817b2a3607040f885ab2b46228c4958381228907c6023863729ce229c451888312560e041768233059a0b2c27e83d5267e504c7ff41c18ece3cc20bdc2d71e3e58f44538883062207f429a85c104660c6a041c0df011e02340bd951b0ece4514a8d8047038201b4b1e88a7113e229499a91cd1296452c4a181b70c6e11f403785350e7214642d189e912d25b1c44887ed0aba155c24784c72c4247ec34a8585131a182c0f887c9107e274c04189568383546c798417b811e023406f80f3000605bc885417984ae29420b7c00300de18dc0db963d266a252c45291cd25520bb488696372d8e25a4119817b098e123c8c1804b01b903ce0018f1e81bf1c3c187808f011a05e438d801300de14d438780f32a3635d409e87671e3208f48778de91bda00fcb1e82ed0a3218d42d181b7114e227c45290b511de))) (q (ReplayFast.packedGroup 6 0x18440304081a1b644c4061913880c30eac899401f80c2000c040801f011a01b4078842b20ed0186036808100063a8c0018081003e0304046806d01e256ac03040f1803e10940464061807202941a5801308420184152842b2a763dc2046c18b0182007c38781bd010201b4001808d0ece3aa2046c17b0ece03041b2801f011a0854036800301020b040098e0d2166411410e83d9054a094a040c0c1014a007c009870f0a5a4f7c2db80812aee0d245e540c985b20a4a040c081031502d661880b904c50206060801f0546030400f806d0102029438796f706961d9c7488ec7085239fa040c0c1003e0a8c0bd80c1014a4f7c387801f1aea004c2db85b901020154a2185e309490206060801f0ece029438796f70696020485590f5085240da040cc3f05aa2f2c326813e803f0304687801f00260304052806d00061c3c06490871b323a1404080b51ec603c4844853102d20afa078c05f0a3a2f2431896df2b8a131c8c69076816b366400980a50e1e0d9405a8169053d02d61b28535210e41c43879089016a10a480b40b58c6216848388d99002617142e180b5245641dc0dc88c50e5e135c01d953d02b23f02074c80325b102b66ba80c1014a4f7c2de81690a5a1c3c425813d0e920154a2186a9078202b2064c0c100260204047c08f031e052a047c0a527be01e40bc81488103062c00fc0c11a1e007c0bd406381925b7a030d0d109ae5b247c1401f81820d9400f834d042a16f405281690006020400981c500da1c3c0308ea51a063a3473d83d9035a0a1c1608ea9054e03b2030c01f01820d9400980a50e1e0184031815b128219dc14c406380c2007c04080c10026029403680030ece383460c948e80c3030400f80030102004c0e280a50e1e0a9403090cf09ae2fd4308864d04d2445a030c2a5000603040408013038a007c03083650b7a02940b485a10a6a01b438780632aee48ac3978807054a17e40dc84750c6e176c4b98907011e0d0a031c2c107be13ac61a80b903722de2030c013014a1c3c85284d7054a08cc308948721661934134401f80c2030429a808100da000c387801f1d4a3a9c6818e8d00c602d600981430169007e03080c10102000c00f801306ca30ac0a380f101d1051e1b28535014a1c3c0ad86772aee025a078c767208a10a488d40ed96ea02e461840e986ca30ac0098535014a1c3c6db80e901da056a074c7672165007e03080030102004c06081c506ca14d438785c5054a05bc00f8e030ece06fc88b80f101d2056a00fc3650b8a168429a870f0372051ca6c8941037e201c00f414780261c3c0a384c709b6160c7068142828f004c38787672aee446c0a18147179905be06083650b4214d400980030e1e42c485e8db70c6e050c2c184c72dbe252c9538d3a816b06e4aed82450b050186001808100da02d40308ea71d1a018e2148e7a80c302d40018081018207141b285350e1e0a940b78061208210a488a4061810256ac38780030182020429a8365038a02d4152816f0b42018486884292059018631b81b908ea0a9401c8bf52a7a193432e86510aae1cbc40385db12e625bc8e6891f112e253c20d84191afa5b1c1ac806100c6410c70483da82df168405290b1214a42f481084d717ea18c4b6f864d1656252c3978fcd254e201c02885db033205ba05ac003010201b4751808101820d942e185c50006004c0e285a10a6a1c3c01c80b52aee06fc91591b50e5e201c0eb82a508ea007c867911509ae5b1c4a88907104a0d0c18a81f4803f11d40dc86370bb625cc4ba890711ce0d0c964831103c245f405c801e83af201c85890a50c6e135c0a295f71f9a05662aa8388816b00e404080c106ca171400181c500da1c3c16083df09d602d41528475186a313c4d280b9196a2fbc5bc8c4307fa311a05ad0b1214a0b9c859408182b2030405a808100da0d340a587671d79056606080a527be02d46ba816900261c3c0eb8c1902b20f041d94159814a4f7c03c852d0e1e05620ebc0c1016a02949ef834d00f20524009813c829702949ef852d0e1e052c9d7418f814a4f7c2e185c50a5a1c3cabb922b031d02d605a817a837f46fcb4b92d8816b030403c80a527be14b400980b5037e0154084c1090ffa0cbc31d81c18e1e269497341bf818202949ef8079029235d4296806d07fe13c403e95cf17ba19242a683630b8e1dfc05b9482816b030405293df002601b43878179010602d20bcc0a527be170c2e28d750e1e48aca7c81790e5d02d6b97863b0b8602941608e4b09e201f4b0495cf17ba314c1208d2b06c60aac72a83b1016a06760dc8bd882f302949ef80b90e1e05e2062c1c3018905f61ec8c46810302040bdc06d01c505be19785c707ee20942a4933c82971a8c0a482950591020606080a50a5a004c0a58055010202b40a580c1014a14b40098d75010230641ba93df00f21c3c1e081598d52559c30e87488103052c0ac80c1014a4f7c040807900aa0424296832f0ffa1c3c646874f07c20c8c1c9847b0c7621ba0acc0c10102052c31d80a500aa14b49ef807902120cbc3fe877f185605246ba80130e1e025c64687490e6619241b195cf093621ac8ec913a821314b4084414b818202949ef808100f20524009813d014a4f7c03c814907fe041c05b94f8829314b4351876d098a1ff428d413d818202949ef852d00da) (q (ReplayFast.packedGroup 6 0x324406f87e7072602346bd827300f616c405a806d01065cbc85c408d809a1a0c648825f011a032a076c52d00ea009402680a323f6096c0ae8588815b02b400f80ed0a5a0dac387931b08f503b6056852d01ca007c02680170d061a14648870f26364acc076804d026d02b600f801701ca01d4056852d004a0d3c026826101de2064b0780f9249a00c2077c26f2a19009e03a804d0d061a1407c81390a9235ac1b884bf004e027c13940ad803e0394056804d002e1a0c64880ed811a0772056c01701ca007c34280ed2c2a336c0568351002630bc85c40ad803e02b42968075004a1c3c1d4808101c103b62968075004a007c02686830d0a097c09b809d01c25884ae780a706760e541b140df90e60c24436408d8a5a01d401280a9268a0232065c0a700f20f3c1b2408d815203ca00bc08d002e007c648852d0e1e55dca7e8825103250c4072804d00ea026c04e975904f258848fd8799004e0472060c01f192203940268090816f21bc439884d25a1023600b81df011a53f400f8c910a5a1c3c412881901ca01d404f962123f6038415a852d2aee0cec04087990b2645fa048c52d01524d1405b408d802e007c072938d00ea013405184c729fa222406081a301222dec0464091803e0394444852d0e1e55dca7e8825192220643cc804d018247cc00b81a300ea028c263938d04f2009c11d929101221534065885710ca218c3f3874f071e0c940688a0316ca2efcb9791288197068c046c08d018b416c7ff9145217e2fa487340c1992214b405bc70f2aee209440c81f5037e258a04bcc330061020629680bb2e4901ee387863b1726212c068808080e3064c0ca81f70b1206a202fc5bf2edd015e0fd9024804b1f544e3401b844a4e4c436401781ca14b4387801700ea02ec0604017803e0094296870f2aee324400d834f06e60dac0908131024e1cbc4c0805703ba005c07081670c9d006e00f805701ca01d4012852d0e1e55dc0ee80a901ee0c2cbdf9303003601c40ee80a92f7e03dc9c6852d0e1e55dc64891df037e017a038c02503ba02a40c693de80bf0ba4327402b90e621149c940258a5a1c3c01280bb2e4a0382012c0e1003e02dc1a780e506d614b4387957700be00ac07a83a928521624356802480bf029c00f80b706d60d3c296870f2aee025c03d8057192200c400e930300e2096402f80d128424ca45c98e8b016b2e5c19e8b7c812f14b4387957719224dfc04b872f0ade02d4b58874e816f0314387852d016d031600f852d0e1e55dc072938d018a0abc15a96d9195202b603a80570159031602b975904f200ac11d81332ade4ff205bc0bb071e0e741cf801f016e01d4060d02501c102ee238846d0e9d02de02b82c304f200acbd840b58f76481a056c0f526da05ac0aa815e811f103c5cf8b8b171902361f586db0da22fe2041c70f004e0242040c52d0e9212dc316407180ae4c0c1d4807b26da12fc03884f080db01b46428cc519960fec668401b8036584c958406d88e63524642405f81ee02a41b9836b03ea382c9f5807b067e1cda00fc01f01960304052870f0a5a4f7c02f834b0b6e01b435192250102037a036c0c100be02949ef85b90e1e5bdc0368fd10606075441b954701060fbc041838f08be480c2264083889611241df920280db007c85c806d01063a1c060805f05d61c3cb7b8e7d05c20b0405293df042a4c3405a4083810605ec060805500be02949ef85b70b7235d447e81a68107007c03680c100be1c3cb7b80a506964f7c0418215011a0b8484d90791eca424401d84d92a75023685c82e1058213c43bc817d2d923d5a041c01f217201b4060805f05c20b0438796f7014a4f7c10a808320320b641ec80b48107017c61f8039018202949ef870f00be5bdc10a801f217201b417082c10b420b5404680830f0a1e547158d770d1e195c1ec8c4a811b42e48178cab046602347ec835d01d606941269599030d02360e8826281070304052870f00be5bdc03c8083011a131c03e96092b9e090461980b70061023606080a527be1c3c02f96f7042a007c85c806d05c20b0404680c100be1c3cb7b801f00da0b8416084f100f2029403e96092b9e2de41208c33017600c2041c06d1cbe017c06081d1014a4f7c38796f7042a007c85c806d05c20b04041808d89e235d429680a50e1e5824623881f080a316a041c4f116f1017e0608d0f0182017c05293df0106052403c814a810714b438786a3244a02949ef85c10b86023c040c39b07323782030c2d718cd017e036801f1d5a0304687801f00c2423c85c806d05c20b0406080a527be017c80c81ad203242e410a82d907b203b202fc01f00c2030405293df0b8242440408f650a4e017c85c806d05c20b641e24081803e018406080a527be423c11190b900da06e404185c12122423c319909b0b4241e406286611f85018603680e30102018403c80c12f96015405680c100f202949ef852d02110186077801f011a42e403682e1015a0182077c01f011a02b404080c100a2041a046cc0901de38aa040c17b018202949ef801f217201b403c80812f96020a040c5c105c2018402880c503860412030c0390102018404690d905b23f640dc863308ea08cc1ae8165018708b4bb5824c811b00e426c91331fee58dc11982df06ba0882030c08100c243647ec81b90c6611d40b287da80c3) (ReplayFast.packedGroup 6 0xbbc35b864d0dc61bb43788251049e2cdc59c8231046a515c3ac84a88177160c326945300720a94880806504aa02de44a88eb2ecd023e8468ead224e027c01c82a505de18ec05b80bb0ade15dc04784c70b46440423f851f00ca35f4a388894811f02942c1866b0eb2023c7c48e1b1c2e44bc05785352596211419787490dc221aa05dd5db2dfa19343788c390172288c40388f0816f449c0b8809f211a514c1778b4501722cb40d98ff0814702e4596409b800a0392039d4531d59001603684e5000a160cb7e809b2f8e0364a8d80730b92027c31d80a3016e1d6471981ef232642e42038329040e0c5c60f40b78b92027ca8d85550cd6139434680931a221b9474181610eb23fec0f781b3044e265c9b54073aa3601cc9338759226d01ce05b84e5009e3604a8d80d90b0601cc9ed8d110dca3a0c05281ef065249b41b68c49079204ba039c4e52dfa01d42c18d8100e502dea8d80d901471d647c94073814a013c1f391ef006201cc936408f8a4e168c0f791932172023c16a80a321061dac3828233062e002c99640a380ce1daa04dc00500da360406c8f890a4e00b484181ef062e500cb9d402d812a4232002cb9d1e4a028cad984e50136507c00280e1009e139421a824a800b01b4002955f09ca013c051809b2b6601bc06b8535086a507c335802d131250a452880b70e2e0af205bc74d01764812016c4e5009e56cc06b8435283e00b40b98391079218ec036821f016e3a2c2d181b7158d035e05383a302a249b4a1d86f8814701b400280d7009e139421a806f01460a74ad980df252e092c32680ee81bf03c42aa80de81e3139463040efa4ae367a002cf890a4e001206fd1271e4a3a2c2d195ea81af0bbc17a8efc81a721ec48140cba58601d43df91fb0256031603a91ef186600ce1358e8280470384270804f014e008c297803317b9030617a82a72a0d02c62ba856d06dd020e02a84df11fa160cb7e95cf0cd61a3404940718a5e137c03c84c10d425e8402a848280db01b48a6406389ca013c031406d8eca44a2031cd83021900ceb118362805720e48f486870949007e6ba8e12803b000c7ce401781d247ac054830c80071c3c00f801700da000c336802b0106029c00e8033104a099200ec06d0106005c001802b0e1e14d4abb8421003e19b4b028679003a4c6c0bb806310b6209440c88670f320ec41b285c30a9a0774994820916ca4432031c06d003e005c001802b0106581433c817705e21c3c29a801d263611ccabb84211c6e57cca6b847b0762305465a83cb2b8618ec0e091bf19e2035c072820900e20664163806311c608a4b97809f2209018e99a80b11e3d00760368083002e000c015870f0a6a55dc210801f014e19b4b0286790066209440c8177037e1e64060806f057218ec062885719e2035c03183650b8615442c69329003a42bc7458bbe80c701b40418017000600ac38785352aee108400f8033100e19e433680c100de0ae4062885719e2035ca1b940d098e209440c879929f236842a9855500c503160368083002e000c015870f0a6a55dc210801f01820ae433c863b009a00cc412866d10321e640bb81bf134a38dcb02876d293621c43f286e72ac20a5c5c4977f02d60534a1881df1a16280c5df8b652e5e4412019c01f00da1c3c01940c180da007cb0280e4816b16fc06940ad9b0205fa04fc5f91d15024e3ea811a80bf1c5c02f407b8b7a01ea048c0452045023e0e78b6280e701cc144408d815207fa040c3a50101020e00f806d2c0a0382040c3a1064a076203dc0fd0b2101b600180170311018e885910100c64432015c0131bf1005e00f801700da2214296870f0d4648943b695770cf24ebc648885910ae216c678802b056e3aac2c98ca680db005c387801f006719e43974017802e00cc926834a8067007c019804d002e37fc036839b072e0e64009833b268a38946bb8d410126083c1928a3080db49340364077813e5882036c52d006601d4012801f002e3244387881f252216e42db960f0e5d00ce00f803306a60392019c017003e3244296870f00da00cc926881e8067007c00b870f0066513c0724033803e01b4648868311ca00ca036c3a10a5a1c3c1d28d75064a5632019d3df06ca5a52013c1ef1a7d005e00f810b002e007c03697c7014a4f7c180852d075e007cbe380a50602580ca86852d00ea00949ef832f0066583c13080270a9a02748fd406d803e01b400b807701c6007c6ba8685014a4f7c180852d0e1e1ccc197960f0a9a2e62036c0172c06007a019c52d00ea00940269345006208449ef401780da1c3c296931b256602b400f80170d0648540728075009a1a143268c9118e2077c1d8847b01c202341c682b5079609cc05184c7006647ac041863b0412476c03d885b0e9212dc5b280c50ece44a203dc1df18e2023c4358747151606ec8554033803e03842968075004a1a0c64880c103ea36fc03d803280db007c05680e5002e01b4026868306f20e4c1308b7b01c2077c06f80c1019501b629680e500ea009400f804d002e1a0c38780e1014e0cec040806d2c4247ec07691d9003e324406f8819023a583a036c0e5013e007c070833b014e02b40ef8c71009a005c3418c910e1e01b4396809123e60994617863b21725cbc05a406d815a039400b809f0e1e0384040801f0676077c638804d0d06)))) (q (q (ReplayFast.packedGroup 6 0x1a3a01dc135002a1234058803b00a60c04b2183b500f214bc053800309e2025a01dc0150ebe04d426b80130006123401d9075054a0b5c09c8bf1217a193428c8146807702c400a875f026a00ec0098003091a052c28c8539068e000c09c90a3054a0bac1ae82330362059423a80c28297005409a87670076135c00981470c9a125c49788ef02a204dc72b8061213504de03c852f1aea029c1a48547026d051e41593910a1a05442aa95ff12562534ae2862f029a17ca09cc82b1aea104ca5794c10e2202e439b81390f7e1a3a058c135002a029c29780131aea052c18685b708261d9c3af800301624e4428c834922c50056001875f22921d7c0a38014826b1d7c0aa4015802a0b6409a4015802a038a0aac41502910056001875f22921d7c00a8147882a000c0a38f351fa223141a34147882a057c3268149028b0c0caf640158ebe0054095c003229100563af841500063cd40958519229e000c26b853909ee13d40a283470006105479a80152dae1d9c01d84d7037211d4a9e85551c0e35d4009800308fa454c82f92bd07b20c0460d909f11c6240c1528159260a0d0a095c4d70006057c3268155298a252c4a8894912a64a9c494890711ce4e2400a863700f2135c0018475037258740f091db06220d0c152812b29fe084c403872f0e6e143418080b91f964a6480e412b8622051c13e812b20d1055626b8637298a25244a988e7028a059c0aa801482cf5b5c801415583724b240f091db062205520afc03b09ae125c4958bb882b7000c88941598c6e4b220aac27d20bd00261ec81e5087e22b4a638009000e0604168415190560544415803b09ae59cc2fb93910c5e19345e141518076135c0a6864d092e24ac4a695c50c5e17bc05c8d7a829b02e439b40b183a220ac052803b09ae12346ba852f02960c349c8864d2b2a125c495894d2b8a18bc2fb80b10c8627520a5c1d1081653c20a4c0031e69051e0a2900e8203104c02a8079014e137c93385832dfa2f74ae7866b0ad650ec049859500621fdc09e810082870b7cabe413f87aa4b1a09ec1cb295d04e62978079014e0d242c78137a08e573a099cd47200101b63ea806c825f48f463f412b80a247041fa82912e5904860018ec0802f4b644008016823b15bc703411b8002000c888410d9f0e000c7c2410381d601142d481a10206161c81e821923f1042e6498c768213170469b410789c201d46888b692d99041615c8da0813f146404f40fd86323ea2079c0310f260902078c75f0ece3ea2062c4d522a5025e25f9623012d011e02380c481bf000488940cf809e4f5c27096cd2dde01d4340857d0a8e028c28384be815f0e8c067409f8a3a3e92047c75f0ece43f2040c0a5015d01b63e984c2804f141c3219274800b0014013806d21d100b60e685bb005901b63b2800521ae009ea558081004e01b406f802700da00ca040c0272e6201b63b28026805b00b49494027804e44b2031d4a10231009e01394aa805b382cb798382804f01b40028081013e00845b5802d011e009c03140ef8a4e16bc0cf80ee80c7149c82585af00c5023eb228049022203c40798c492c92023c07cc2b9006903ce0e590b92a6e07bc23a87630eb203cc0d88b6117de108c3c740f39fee546c7fd40f18222072c85c80f1264250dc0f784750a4e44047f8806303622f5c2fd8d9481e354dc1ea91a9220103be1829728805b023c016951b2b65031632d976328f10206002808121d202048a380210102001403680c501e2573407796de81e30314040803301af037cb9840c5a25a02063b2800521ae0204893409f80423e22040c0211f1201b423e85270b461c1416e8317265a00243b5407189c63944b10943b06cd018e9a08317004722b406340058046035c002803380024442011c0d71bca0014011806301be138494b96cd0f7e01d402a80a5006650e45c794b12c8a01c40e580b9018a34d468891fb0d6101c605280552d9a1384051929701b201d4b78825f04ce02040188e8307ce0db46598d108067029402a96cd09c2028c94b87bf00ea2e3c2be80332de2097c133812d1d0500ce03a8123025200ca031c02300e2035cb98800480470394011806301c1008e04f80e501ae379401196cd0ad6138494b87bf0a1e14b425e80e1014e519a077c94911563afcb6e8f9a813f039404f800501ae037ea8d9752813f035c79980d7228e001407284e100ea013c06b806d0c621d9c0f6852d23f606dc93a85851b623e9c053863b07ce0d8c04f893481971df435d4081ad9a5bbc27080810195035e3b280048177573c4ed91da815f070c0fa8400814701d42a585470d2600c204fc2db185a00a445285552552583406e826b04be30e2002d12d000a023a016c02d2201026eab4912a811f1d8c89540298b4606dc3199556800b001404d802900e301c4071402981360014036808f0cfe4a542638055014a3ab404f978f28a6386c70b8ff1006e4d6c7c480292b65027e756863b00aa449c04f80a32ef642e4179919308ea20340f488d90776412c0b08357256d028e0b894531fe22d4c0d980a2811f026c002806d211a023c1478ead00aa02ec935857303a219ac16297bd1c362394bb693ad103602ba05dc039054a0bbc0b894530176131c043889511d6035caed855522023fc423f80651176412c0e591af04660c9c100953481af) (q (ReplayFast.packedGroup 6 0x138c5ee86a1014e573c2c783350b2a1a9c055802680f3476cb96819680eb16fc4024027804e005406482b900661f8ca06402780660324009882b0c724af44278247295d00963af801d0066000c0408f34803b1d7c012801d00650096038875f002a009402680330006009c00080c90cf20ae403c93e3060209d403a94f1017a049c07c90d524824464914904880eb1d7c01280330006444c00a82b9006619e413a804d01f20f0c03a403b80661d7c01d40758d9205ccb8581531ca100960128071817e025a017cccf182100963af8033000600bc03881ef213e02fc31b80250b9218ec04f8329062e0b5c60f8c7d060602e48619321033901c6012875f0066000c8a7402f8ebe00cc00180df22921d7c01280af006601d406b80bf000600544158079009234cc038914f218607bc077905f005e072c9e1900303620d741948317174501c601980151abe01c203cc75f013d01d63af802501ae00cc047851d017e000c062853d129222ac3b3916303de01e4ac340258ebe00cc0098003002a032406780750a56138c0128e510982163c35080ed1e6a49340b6922b0f3208cc18b80330026000c95e82d5060620943f180d3218503b63af80ae81bf1d7c06740c98ebe00cc001837e811f1d7c000851d017e00cc0018027002a01fc78e90810ece023c07690f90c6a07bc06490f30b46037c26e893b19de493c11982d72b0e22b445891af12f64d34165860f0e1a116441f40df8ebe009c0198003019243cc05f9081011e03b487c81ef0c6a0054024851d298a48a406f40c98066000c3af8027017e420404780ed21f207bc00a804900024354699882b215a33bc0388d5f0192561c326903b115a00bcb8a808911d60ab47f240ed802a009c0198003000243542718075014a37dc009852b1ca213040b68cef0b1e1a84915823305ae4af43cc83030fc6209485680d38dfe1cbc23a829d0e02034c1a140e1825600ca06fc9532076239c2b2961d21590376019800324f5035e0198003084d00ee001803a819f00040ad8032815f00cc001909e806b005427180750026012c4c493fd0069027e0a480328013067c004403380661d9406b801480671d94019409781560382040c0d9002901f62af810280db0a0c0e681fd027e536a01dd0eb004f00ec00180050eca0054009803b000614c40138081013e138403a951b00fa47ec03692750b2a1aa4057863701be5c6c1d48589012e4a147418161019e430409981e123b61d1c07640af8ece020401381b70c6e005404f803b2a36004c03a84e123f61654036807d000202bcb8d83a9012e14c493a86a90eca000c027909b2c7a0bb445388a5120e4aa442580ed218211d496481e101ba12d48ed40ed8b1e49dc23c886c81031d9400a803b00060004040810101d9020600080808203036479940278eca0054009803b00060404055809f01c2009c8a341018eca0054009803b0006000404080ed013e03640138f3881db1d940768015002600ec00187391dae028c08640818eca00ec0018015015e020406c8f22815f1d94076803b0e7202bc086409789c2013c8f38096804f01d4270806d2a36013c106802681e314d40fe81c681db02fc06fc015013e02bc01d801301460382067c1b708ea4bb4b2040a38a5a49d4354807509c247eca8d804f014a160cb7e8093014605a48f7964b01d9027e3b2809e815f00ec00a852d24ea1aa4a8d84e10006013c09d409f823600ea04bc3d11d050206a8d8026807700ec3af876522a900ee01d875f01bd00ee009801527ae020402784e100ea50e4b6696ef271a00ec036856b0cde323c0708097013e3a0c8b88d11015e041a04fc4e1009e027c06796bf02a60e443588106819f01d468884bf26f6141c0804097814a14ac197813d012d00ee053852f0076598a04fd623295a1a4a013d6ef126a009c67f40818ebe037c087801527ae02043af876722b90206067801509c2013c08793d72cc6005427092970d0219bcb66855527ae033c009807500da013c070875f013e0684040409f813e03c43b38d4522c502060cc81b303725ebc81580811fa9043e00280cf8eca033cba940fd997245c4b0d40cf802a138403a852b097e163c00980fd00da033c8d880e1014e05b2080c39106d903f627080750a5612fc2c79275014a160cb7e87bf22e215f493c8129025a51bcb7840878c52189c2de85bf025d020e01b92f9010d00ee5ee809723ae0a0a00ac765002a00cc000803b002b00540714079862e03f200ac10f000a00540418101002635d403c80a724ca32042c7817480f3043c00a80e5010601e4080897d0a5e35d400280a70026104c2da8d150e2a576ca1a863925d1040600a810f023a00540728083021e004c08081ec8107043c0028015021e020cbd09730823b5e840f6408381ca00540878079010625f4b98408383da015403c852f1aea029c00984df0106160c5ee95cf2dfa047433592810d4e50ec2ca85bf065e00c41868123024a2004b788307088e08ac8ed81212841043e00a80e50ebe000c1a2837e802b0054874801500060aca080c10100aa043a090c01324ee11e43f2884f0c2a21b2061c53128d9005600a94aa816346bc8e3402f83964f8c01740158ebe048400a80010077000c3af9112802b038c00a8013091a00ec09a964503aa0c0c41b81bd0e6e1a2c38887bf026e) (ReplayFast.packedGroup 6 0x116020801301b201040098045004e027c0128e0f0eba23e40348897068a46340f98032808b027c020801301b2009c16b80c5004e00941528e0f063223e48e988ed120201841a1864d08ea051407c4041813e1d64053888501da027c06f8041008e14cc022802727524dfc26382db04360054b238415271a4f5c019942500d1011602080df008a027a023c04101be221407680c9008e1a149bf855505b600a41c38014808f010406f809f004e011643b875d036e06bc034801529ba02ba020c0df014e03b404f80c50082011429981e3004e1c240e9831905b6581c48188a7110654748d083d5045e1054037804d0062011c2da816d061a012407781fd00da03fc6cd80f908ea0d0c14e82790f865302024c0412c0e229c4418e4f01f20bfc09186790209011e02682db013e03140209607114e220c8d0822f001a54741ea88a5239a228c45f889f23124ab429980ab002a06dc0238001015e126408c80910c9a0d5c077827b03fa0bfc0844047809a01bc16d809f234208bc1fa80ef1c9e16a407c894705fe586c07e80770065011606280df013e03240228027082a01bc091804d0a4a010423e808f010a19e415c870905b6581c453889f1146220c3838881117e54748d080ef001a08bc11c8237061609e413b80af06ae0bfc0d78119022603e40508162808b078c04f400980e2011438d80090026009c38280a507e6028c1eb8032808b004c05f80e30012360409e403b83420202004c009005b000c06f4009817e038c004951b02790026062803300123ed40094009805a00cc03385230006037c062847d00120114077804700760052023c1d10259011600480670006037ca7685c103c225141ea813280771c1402d402d8066019c291800301be031400480bf019200ec009804127e24d5c04c80ef05f20bec00a8027005a03e201dc00301be031400480c9007604d400a403b819211f405f94f102220b5409780ee806b11f498940098006002405f8b5e801300940628009027e3ed40194009827e004c00480df015e04fc0228049006a011c01d4049808a025401340458066012404b80f9036211d402282f300ce148c3b1870526ee1e4406788ad053a20344ca91af12361c94a30841b0c9a060a022c09701f206c402482b901f20bcc022831726ee22b404491af1252517c006822f002a157c0318586812f019c291804905fa33f43b18d710252025c2d480ce82530ae418b82dd26ee22b48d7892928be08bc13b864d0b0e0052004c0df0012009c04a80328013004cb2280f900660bcc291800502721c04004812901dd011e2af8046827f0094a8d80df027b1d8c034413b937e08541864139814a0cb2097c705062e04ba054c0a90b760c3209bc8bf27ed04d618b81ef0a4e168c0639341115904ce18b949d238d04be29385af29125262096c5b503cd04ae07c82d9001104a631c8c8329ed028e051951b126900ae197802a816302c445640e9838603dc0c880e92381043e0d7810e80b752d445694c68057016c015408b8386022a051d7c7014504863c28120824f15c4626408b8152022a048c55f012104863be87830efe15dc63f410b85f602ca00cc01301c6009c090810b00324a4a085c31d004e1ce4057810b041604a2085c1cb01f2042c0d8835d08ea2ef40938ba28033078400c41218092048469981298eb2037a090c02701f20bac0904019839655f409282d507aa590c00c94e0824f5a3c230825c824b14a4384831f04660b4c063410b86fa1ef43e19714805f0fc40f2819f005e326c08541238eba01a2090c52901de1c2400440018002196204dc001013501ce0008072823b0004170411b80021bf2087c0012ec104360009452820f00046bc4103800238c2080c0011c4103e600090b881df000482540ed8002386a070c0012125037e000912c81bb000479340d7800244d2069c0011c3d033e00091328193000489440c58002435a05dc0011fe502be0008ff0813f0004897409780024142047c0011c2902160008e18810300047d94079800235da03ac001209901a6000912a8077000484140358002440a019c0012201009e000908c804b0004756401f8002425200ec0011b3d006e0008f88802b000489340139e4a000600a801d004a009c3af80c90066000c06e8001003e00ec02080df09c62f74ae786a70b0a01a403c81b72a92227c4a180130c76453c28c85a313d202ec3058807107621ac43786e908c200d2009c025007601e40648015003a01bc06f84e300d226245ee86a70d42573c297875f0066000c000801f004e037400985950b1e50846c691db05b65bfc23384612826417c00d8075035501a606480df002a138c00e8bdd0d4e009401d80270ebe037403780ab0066000c042952d114e229444191cd00f2400c2af9637267e257c2ef914f09fa417c9c08807050601a418882d52e5a042415d8fae80f3009c3af80e080eb1f8c4038799278e01d2013c03b0ebe00cc00180250002007400f801500de032400980df09c62f7435086a7004e035c03c804b1312120cb9c80f902c2453c8d1905e80f3007400a80c901be138cae7802707ce1d7c06b858517ba1a9c012803b008200cc0019003229e581c28c88a52ebe4aa482f85bb105601e40f081f72e7a4dc40e690c2804f037c0198013003a14bc3af8003004a000400f80c9002a))) (q (ReplayFast.packedGroup 6 0x15bc007c005094e011c012800b2ef6012407c812100860064001807f011a014408d80110f32040c0808107001e00b2008c0d300f200446f2401dab921e1a00cc0032546011c001807f094e5e3c00f8739006a0744023857326ba53c4005926b003a0c1c3ae909b051e19ac47285f5000a208c38c8018803f00d40e880470ae64d74a78800b23da49ac02c800300fe129cbc784ef003a007c183828f0cd6010c02988e502ae5de42fa4035a9e20b5402391ed098e49ac326800300ca00e4152803480af00e401ad4bd232e35f200cc035003100be926802e805749340154053a49a0c4a028c3750031013e4e28018809749340ae402180420062024c3e9003101160668018808714d400c40418642006201fc0d1003100b62d4802c807b2cbc38f8b30806f00f44d48036807b2d543908b48806f2cf43908b4c805b203438283d911fe26644ba872515ee1772014c02d0045005e00c834d004203142e081fd0a6603c40128055005227140ab9787032e072400b91bf073e0c8c91e803180365bf2014c069069a0102012c0e500fe000a00dc74b0dc61292009c5330031003603f8170800f0a940134003804a00640538037001a004c01180030a6a008448780c50062001c0768028800f02bc00a8003021e001c45291cd114e220c01b80310aaa037c4b482f5006e032c3468d55003201bc02b800300420314027890f0a6a03242e081fd01e20a0c2a3809306220b8c2be80270f86006a018c0370aaa03b40188015015e03bca9985a9022e00f40224007803200fca998006806300640018021018a243c05380371a2a02bc01680c901de0bd49214029824e1c540544013804a004c00c401b8e0a0b3ca3183d5045e03ec2c48278801b009400c800d00270364009400d85b6006402180290c5e009400c806f014e012c19880370aaa006c07c85730ade15dc01180151d1600b407681b72c8e585c96588a7113e229407788832312473442585a90bba201c018802700920784aad8185001a0f54060805f00d253bc026c69f018501260768019004614d431480b5000100c600c961701de01bc01b857300465c6c076802d002a14d42bb856f014e012c198803101ce047c07a96810b12078474180868053008c012801900de029c0258331006e155400d80f9000614d401080c50ae615bc2bb80292c2e0124965804d01ae0c3405a8763019d013601b801900060084062857700de029c02583310ade15542b98049259614d4af585a10619012608081070b5257aa014c025006e155400c8003004203142b980150052032200dc0250036009c023801900de0fc40568000808f010c00c403f8166591c01e80ba8037009400c80d9003500d605384108037006417580130036037c0018034803706d401f810b114e18ac4778883008e00fc00d404780321c6c01080c50c9a1954aaf8068808b55644518219026d00c6a2c80310f3208bc102805e806f006401b80438046000c01080c480831d8c06f403b9096001201bcc6109ca00060008041027a00b2017c15701e64a82011c0370031006e3828233029d0066000801a801f0b5417980452de1002e00080030081002601d8075033602ea003c0d705ea036406e4001808e1d640038001002a002404f80bf048601c400c4007800e037c035800100a60c0400a96452c8603e407780bf00120ca423a831705b200ba003d09d0006000403880bf212e006484f400180d6011c0008529000e002c02d80c9026a002e06f80bf000e000400580e30386011c7e880bd27c6022c013850301f2070c07b80510e120a840a183d71106078445980e923560e3c02e93c507ea0274a1d96210065002e0e180f7008e1704a7680df032a07849f1804c800f00040238529000e037c0778fd10e1204aa003c0470e060c74294800f01dd0006011806101f2011c00485c9017e0c7400380270602038c194804905b215ec0008c7a800f018407c8047015e001c46188830541001e23a81b9008e010c1ae82eb0a520a8447d8883123a22cc20d91ab000e002c08c85cb0e89008e01180de80c3008c02380bf01be02bc03080ef01d60794af791871991018610580e280471d64023400f8046002c007940a80b70c5c2e094ed128a07841ea80b1018d008e0f294b5004501361ea8125004d01269eb80690012027c9d4938d098e46b40194047813e0026004802c808b036c07c403b836600ea020c01b006f00d406f8759013d00d60208013014e027c01a804500a64f8c18096452c8603640e880f9063203bc0b8807307b20b6459d8b3f01aa04ea01ac0410026027c0228301006a1a1401b82d92bda03e201bd3a9098e4dfc34280d9004a03b418c93e303320c040538885008e14cc0b68049015e01cc01b804d001a001c9cf91a0809b00dc9bf85552752131c08a808311860a74441942d1881012602983c102620502023c0d9019218ec7458c7d01a2305c0f480ef017a05c40398b44806b0104009804506020054062803505b203e47e88cfd015e03bc03e864d2bd900d600a80c5013e0104009804506324f8c0cc80d90602014c05380350a660124b6b977b008d01260b8807300022d0a023c0ef013e0c6407c813b08ea0f64ab5820318ea321c0738033260608aa01ac01508fa1c240648e8b0a4a168c3ba932d006a25ac00688db0502504405780bd01dd) (q (ReplayFast.packedGroup 4 0x44003801c802300b4027884b00aa007c061874b0a1a0a2c1208045007e0044025802e803f1bac37284a0802b013c4258055124a320c01f8030801f008c00d80130032001400b80030002395c00a801f0c72003c183800d1665007e00180151cae0004004800d0039006600d8023002600143b18018803b2ccc05c8b28803301a400b8043004203140018001252a19fcbd094d5001a320c004801903b600ac01e401984860fc417e8cdf168e10ec4148441003254ac01b40138026000a00dc2dd005100665a083411665005603f82c080130004004401380020432008c0130c59003e0ea882f195d00060078033001600840628001009e008a007c023003603e416c804700b20044253800300fe13bc24f856f24c2002c00a8673001d005600d8011004a006425380148037129c008800300fe026c023802524c2193400580652ef60a3408e82d50036009c01c80b71af9006e02b80e0802b03e4001807f023a0b04277809b186a02e45bc81b900290046023802500460164001807f094e007c00881cf0562002c002803b005a006c700803f03b1004600f8019008e0094011800b094e03e402483072de2070c00880050076007400d802d8e2a013200dc05100b253bc1e996fd003616f403d93ad008a0104017401f808e008c00594d50cda) (ReplayFast.packedGroup 1 0x32546002c014801b004203140118019000a003c00b80030026000400680150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40488 : (runProg 6 (evenMask 217) (s40488,get4 s40488 0) p40488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h56 h72 h80 h85 h102 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3149 121),(R (R Z7275 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z768,Z4128,Z768,Z768⟩,⟨Z1508,Z5185,Z1508,Z1508⟩,⟨Z2389,Z6578,Z2389,Z2389⟩⟩,⟨⟨(R Z162 u8 8),Z3323,Z7529,(R Z162 u8 8)⟩,⟨(R u27 Z941 27),Z4340,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5432,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2584,Z6777,Z2584,Z2584⟩⟩,⟨⟨Z455,Z3545,(R (R (R Z7769 u44 44) u104 104) u108 108),Z455⟩,⟨Z1140,Z4632,Z1140,Z1140⟩,⟨(R u101 Z1894 101),Z5994,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2700,Z6953,Z2700,Z2700⟩⟩,⟨⟨(R Z639 u5 5),Z3763,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1363 27),Z5083,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2168,Z6278,Z2168,Z2168⟩,⟨(R u121 Z2932 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3193,Z7344,(R u65 Z26 65)⟩,⟨(R u16 Z793 16),Z4172,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1529,Z5233,Z1529,Z1529⟩,⟨Z2427,(R Z6608 u104 104),Z2427,Z2427⟩⟩,⟨⟨Z187,Z3373,Z7558,Z187⟩,⟨(R u24 Z995 24),Z4420,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1761 u102 102),Z5475,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2623,(R Z6848 u104 104),Z2623,Z2623⟩⟩,⟨⟨Z491,Z3604,Z7791,Z491⟩,⟨Z1193,Z4724,Z1193,Z1193⟩,⟨(R u37 Z1970 37),(R Z6072 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2766 56),Z7005,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u16 Z675 16),Z3830,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1389 91),Z5101,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R (R Z6373 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u57 Z2949 57),Z7160,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3234 u64 64),Z7364,(R u1 Z42 1)⟩,⟨(R Z878 u85 85),Z4224,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1545,Z5341,Z1545,Z1545⟩,⟨Z2511,(R (R Z6640 u44 44) u108 108),Z2511,Z2511⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3417,(R (R Z7715 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1038 u88 88),Z4492,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1814,Z5584,Z1814,Z1814⟩,⟨(R u56 Z2652 56),(R (R Z6867 u44 44) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3665,(R Z7815 u104 104),(R u27 Z518 27)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4955,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u57 Z2074 57),(R Z6138 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u56 Z2815 56),Z7039,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z691,Z3868,Z691,Z691⟩,⟨(R u91 Z1422 91),Z5125,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2317 101),Z6517,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),Z7206,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 Z3300 128),Z7384,(R u1 Z90 1)⟩,⟨Z918,Z4280,Z918,Z918⟩,⟨(R u91 Z1584 91),Z5387,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2563,Z6696,Z2563,Z2563⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3469,(R Z7746 u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u21 Z1101 21),Z4560,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1848,Z5796,Z1848,Z1848⟩,⟨Z2675,(R Z6909 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z565,Z3716,Z7843,Z565⟩,⟨Z1329,Z5062,Z1329,Z1329⟩,⟨Z2137,Z6218,Z2137,Z2137⟩,⟨(R u56 Z2871 56),Z7066,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z724,Z4060,Z724,Z724⟩,⟨Z1477,Z5151,Z1477,Z1477⟩,⟨Z2356,Z6546,Z2356,Z2356⟩,⟨(R (R Z3077 u44 44) u64 64),Z7253,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3166,Z7281,(R u1 Z10 1)⟩,⟨(R Z773 u80 80),Z4140,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1512,Z5193,Z1512,Z1512⟩,⟨Z2402,Z6583,Z2402,Z2402⟩⟩,⟨⟨(R Z167 u8 8),Z3339,Z7534,(R Z167 u8 8)⟩,⟨(R u91 Z964 91),Z4360,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5445,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2588,(R (R Z6799 u44 44) u108 108),Z2588,Z2588⟩⟩,⟨⟨Z469,Z3564,(R Z7774 u104 104),Z469⟩,⟨(R (R Z1144 u85 85) u88 88),Z4652,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1898 101),(R (R Z6002 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6983,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z644 u5 5),Z3780,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1372 27),Z5088,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2188,Z6288,Z2188,Z2188⟩,⟨(R u121 Z2936 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3197 128),Z7350,(R u65 Z30 65)⟩,⟨(R u16 (R Z801 u8 8) 16),Z4184,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1533,Z5305,Z1533,Z1533⟩,⟨Z2432,(R Z6612 u104 104),Z2432,Z2432⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3380,Z7691,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1005,Z4436,Z1005,Z1005⟩,⟨Z1770,Z5482,Z1770,Z1770⟩,⟨Z2632,Z6852,Z2632,Z2632⟩⟩,⟨⟨Z498,Z3633,(R (R (R Z7798 u44 44) u104 104) u108 108),Z498⟩,⟨(R (R Z1197 u85 85) u88 88),Z4905,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2786,(R Z7012 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z679,Z3839,Z679,Z679⟩,⟨(R u91 Z1393 91),Z5105,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),Z6385,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),Z7168,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3241 128),Z7368,(R u65 Z62 65)⟩,⟨Z898,Z4244,Z898,Z898⟩,⟨Z1550,Z5354,Z1550,Z1550⟩,⟨(R u121 Z2532 121),(R (R Z6644 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z326 u5 5),Z3432,Z7728,(R Z326 u5 5)⟩,⟨(R u21 Z1047 21),Z4508,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨Z2656,Z6878,Z2656,Z2656⟩⟩,⟨⟨(R u27 Z532 27),Z3689,(R (R Z7821 u44 44) u108 108),(R u27 Z532 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4963,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2096 121),Z6158,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2853 u120 120),(R (R Z7046 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z705,Z3876,Z705,Z705⟩,⟨(R u91 Z1426 91),Z5131,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,Z6526,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7212,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 Z3309 128),Z7390,(R u1 Z103 1)⟩,⟨Z924,Z4296,Z924,Z924⟩,⟨(R u91 Z1591 91),Z5403,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,(R Z6740 u104 104),Z2568,Z2568⟩⟩,⟨⟨(R u1 Z408 1),Z3488,(R (R Z7751 u44 44) u108 108),(R u1 Z408 1)⟩,⟨(R u21 Z1105 21),Z4580,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5841,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2682,Z6921,Z2682,Z2682⟩⟩,⟨⟨(R Z589 u44 44),Z3724,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1345,Z5070,Z1345,Z1345⟩,⟨(R Z2143 u44 44),Z6227,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R u56 Z2880 56) u64 64),Z7092,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u16 Z728 16),Z4078,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1495 u85 85),Z5159,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2368,Z6553,Z2368,Z2368⟩,⟨Z3105,(R (R Z7258 u44 44) u108 108),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3180 u64 64),Z7287,(R u1 Z17 1)⟩,⟨(R u16 Z778 16),Z4150,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1518,Z5208,Z1518,Z1518⟩,⟨Z2408,Z6594,Z2408,Z2408⟩⟩,⟨⟨Z175,Z3349,(R Z7541 u104 104),Z175⟩,⟨(R u91 Z973 91),Z4372,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1727,Z5457,Z1727,Z1727⟩,⟨Z2592,Z6835,Z2592,Z2592⟩⟩,⟨⟨Z478,Z3574,(R (R Z7779 u44 44) u108 108),Z478⟩,⟨Z1148,Z4672,Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z6016,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2732 101),Z6990,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z666,Z3789,Z666,Z666⟩,⟨(R u91 Z1380 91),Z5092,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R u121 Z2941 121),(R Z7149 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3201,(R (R Z7355 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u1 Z833 1),Z4198,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1537,Z5315,Z1537,Z1537⟩,⟨Z2437,(R Z6620 u104 104),Z2437,Z2437⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3386,Z7699,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1019,Z4452,Z1019,Z1019⟩,⟨Z1787,Z5496,Z1787,Z1787⟩,⟨Z2642,(R Z6858 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z504,Z3641,(R Z7803 u104 104),Z504⟩,⟨(R u24 Z1202 24),Z4919,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z1998 101),Z6088,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7018 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z683 16),Z3858,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u27 Z1397 27),Z5109,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2294 37),Z6394,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2973 121),Z7178,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3251,(R Z7373 u104 104),(R u65 Z66 65)⟩,⟨Z906,Z4255,Z906,Z906⟩,⟨(R u27 Z1554 27),Z5373,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2551,Z6658,Z2551,Z2551⟩⟩,⟨⟨(R u72 Z334 72),Z3441,Z7736,(R u72 Z334 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4526,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1825,Z5661,Z1825,Z1825⟩,⟨(R u56 Z2660 56),(R (R Z6894 u44 44) u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3694,(R (R Z7827 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5011,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2109 121),Z6194,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2857 u120 120),Z7050,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z715,Z3881,Z715,Z715⟩,⟨(R u91 Z1430 91),Z5136,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,Z6535,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7242,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 (R Z3315 u120 120) 128),Z7513,(R u65 Z116 65)⟩,⟨Z929,Z4314,Z929,Z929⟩,⟨(R u91 Z1598 91),Z5417,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,(R Z6756 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z424 1),Z3496,Z7756,(R u1 Z424 1)⟩,⟨(R u24 Z1109 24),Z4600,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5910,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2689,(R (R Z6925 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3746,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1352,Z5074,Z1352,Z1352⟩,⟨Z2160,Z6254,Z2160,Z2160⟩,⟨(R u57 Z2923 57),Z7128,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u16 Z734 16),Z4094,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1500,Z5171,Z1500,Z1500⟩,⟨(R Z2377 u102 102),Z6558,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z3118 57),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3186 128),(R Z7312 u104 104),(R u65 Z21 65)⟩,⟨(R u16 Z784 16),Z4160,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1524,Z5216,Z1524,Z1524⟩,⟨Z2417,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2417,Z2417⟩⟩,⟨⟨Z181,Z3355,(R (R Z7547 u44 44) u108 108),Z181⟩,⟨(R u91 Z982 91),Z4400,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1737 u38 38),Z5466,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2606,Z6842,Z2606,Z2606⟩⟩,⟨⟨Z484,Z3598,Z7785,Z484⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4692,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z1960 37),Z6046,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2748 u85 85),Z6997,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z671,Z3817,Z671,Z671⟩,⟨(R u91 Z1384 91),Z5096,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2219 u108 108),Z6368,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3209,Z7359,(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4210,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1541,Z5320,Z1541,Z1541⟩,⟨(R u128 Z2464 128),(R (R Z6631 u44 44) u108 108),(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨(R u72 Z287 72),Z3408,(R (R (R Z7705 u44 44) u104 104) u108 108),(R u72 Z287 72)⟩,⟨Z1031,Z4472,Z1031,Z1031⟩,⟨Z1801,Z5521,Z1801,Z1801⟩,⟨(R u56 Z2648 56),(R (R Z6863 u44 44) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z509,Z3651,(R Z7808 u104 104),Z509⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4949,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2019 56),Z6126,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨Z2806,Z7024,Z2806,Z2806⟩⟩,⟨⟨(R u16 Z687 16),Z3862,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1402 27),Z5114,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),(R (R Z6506 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),Z7183,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3293 128),(R (R Z7378 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z911,Z4264,Z911,Z911⟩,⟨(R u27 Z1566 27),Z5379,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2558,Z6678,Z2558,Z2558⟩⟩,⟨⟨(R u72 Z380 72),Z3447,(R Z7742 u104 104),(R u72 Z380 72)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4544,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨(R u56 Z2664 56),Z6901,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3707,Z7834,(R u91 Z555 91)⟩,⟨Z1318,Z5058,Z1318,Z1318⟩,⟨Z2124,(R Z6202 u104 104),Z2124,Z2124⟩,⟨(R u56 (R u24 Z2863 24) 56),(R (R Z7061 u44 44) u108 108),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R Z719 u80 80),Z4052,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u21 Z1455 21),Z5141,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2352,(R (R Z6541 u44 44) u108 108),Z2352,Z2352⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7249 u104 104),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3319,(R Z7523 u104 104),(R u65 Z127 65)⟩,⟨Z933,Z4324,Z933,Z933⟩,⟨(R u128 Z1645 128),Z5421,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2580,Z6762,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z441 65),Z3521,Z7761,(R u65 Z441 65)⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨(R u37 Z1882 37),Z5973,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2696 u120 120),Z6948,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z618,Z3752,Z618,Z618⟩,⟨Z1356,Z5078,Z1356,Z1356⟩,⟨(R Z2164 u108 108),(R Z6264 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2928 57),Z7132,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z763,Z4112,Z763,Z763⟩,⟨Z1504,Z5180,Z1504,Z1504⟩,⟨Z2382,(R Z6570 u104 104),Z2382,Z2382⟩,⟨(R u121 Z3137 121),(R Z7269 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3150 121),(R (R Z7276 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z770,Z4130,Z770,Z770⟩,⟨Z1509,Z5190,Z1509,Z1509⟩,⟨Z2392,Z6580,Z2392,Z2392⟩⟩,⟨⟨(R Z163 u8 8),Z3326,(R Z7531 u104 104),(R Z163 u8 8)⟩,⟨(R u27 Z945 27),Z4344,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5436,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2585,Z6795,Z2585,Z2585⟩⟩,⟨⟨Z459,Z3546,(R Z7770 u104 104),Z459⟩,⟨Z1141,Z4640,Z1141,Z1141⟩,⟨(R u101 Z1895 101),Z5996,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2703 37),Z6955,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z640 u5 5),Z3773,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1367 27),Z5085,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2169 u108 108),Z6282,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2933 121),Z7140,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3194,(R (R Z7346 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u16 Z796 16),Z4178,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1530,Z5247,Z1530,Z1530⟩,⟨Z2429,(R Z6609 u104 104),Z2429,Z2429⟩⟩,⟨⟨Z191,Z3375,Z7559,Z191⟩,⟨(R u24 Z1000 24),Z4424,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1762,Z5478,Z1762,Z1762⟩,⟨Z2626,(R (R Z6849 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z492,Z3613,Z7792,Z492⟩,⟨Z1194,Z4728,Z1194,Z1194⟩,⟨(R u37 Z1971 37),(R (R Z6073 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2768 56),Z7006,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z676,Z3833,Z676,Z676⟩,⟨(R u91 Z1390 91),Z5102,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z6374 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),Z7163,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3236 u64 64),Z7365,(R u1 Z43 1)⟩,⟨Z883,Z4226,Z883,Z883⟩,⟨Z1546,Z5342,Z1546,Z1546⟩,⟨(R u121 Z2516 121),(R (R Z6641 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3418,(R (R Z7716 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1040 u88 88),Z4496,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1815,Z5586,Z1815,Z1815⟩,⟨(R u56 Z2653 56),Z6870,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3666,(R (R Z7818 u44 44) u108 108),(R u27 Z522 27)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4957,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u57 Z2080 57),(R (R Z6141 u44 44) u108 108),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2824,Z7042,Z2824,Z2824⟩⟩,⟨⟨Z702,Z3873,Z702,Z702⟩,⟨(R u91 Z1423 91),Z5127,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),Z6518,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),(R Z7207 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3302 128),Z7385,(R u1 Z91 1)⟩,⟨Z920,Z4284,Z920,Z920⟩,⟨(R u91 Z1585 91),Z5388,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2564,Z6704,Z2564,Z2564⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3470,(R (R Z7748 u44 44) u108 108),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u21 Z1102 21),Z4564,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1854,Z5805,Z1854,Z1854⟩,⟨Z2676,(R (R Z6910 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u16 Z566 16),Z3718,Z7844,(R u16 Z566 16)⟩,⟨Z1330,Z5064,Z1330,Z1330⟩,⟨(R Z2138 u44 44),Z6222,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7086,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R u16 Z725 16),Z4064,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1483,Z5152,Z1483,Z1483⟩,⟨Z2361,Z6548,Z2361,Z2361⟩,⟨(R u128 Z3089 128),Z7254,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3177,Z7283,(R u1 Z11 1)⟩,⟨(R Z774 u80 80),Z4142,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1513,Z5194,Z1513,Z1513⟩,⟨Z2403,Z6586,Z2403,Z2403⟩⟩,⟨⟨(R u72 Z172 72),Z3340,Z7536,(R u72 Z172 72)⟩,⟨(R u91 Z967 91),Z4362,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5447,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2589,Z6800,Z2589,Z2589⟩⟩,⟨⟨Z471,Z3568,(R (R Z7776 u44 44) u108 108),Z471⟩,⟨(R (R Z1145 u85 85) u88 88),Z4656,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1899 101),Z6006,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6985 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z647,Z3784,Z647,Z647⟩,⟨(R u27 Z1377 27),Z5089,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),Z6357,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2937 121),(R Z7146 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3198 128),Z7351,(R u65 Z31 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4188,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1534,Z5312,Z1534,Z1534⟩,⟨Z2433,(R Z6614 u104 104),Z2433,Z2433⟩⟩,⟨⟨Z247,Z3382,Z7693,Z247⟩,⟨(R u24 Z1008 24),Z4440,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1773,Z5488,Z1773,Z1773⟩,⟨Z2633,Z6853,Z2633,Z2633⟩⟩,⟨⟨Z499,Z3635,(R (R (R Z7799 u44 44) u104 104) u108 108),Z499⟩,⟨(R (R Z1198 u85 85) u88 88),Z4910,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),Z6080,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2788,(R Z7013 u104 104),Z2788,Z2788⟩⟩,⟨⟨Z680,Z3840,Z680,Z680⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨(R u37 Z2287 37),Z6386,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2954 57),Z7170,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3245 128),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u65 Z63 65)⟩,⟨Z901,Z4248,Z901,Z901⟩,⟨Z1551,Z5357,Z1551,Z1551⟩,⟨Z2537,(R (R Z6646 u44 44) u108 108),Z2537,Z2537⟩⟩,⟨⟨(R u72 Z331 72),Z3433,(R Z7733 u104 104),(R u72 Z331 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4516,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨Z2657,Z6879,Z2657,Z2657⟩⟩,⟨⟨Z534,Z3690,(R (R Z7823 u44 44) u108 108),Z534⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4964,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2100 121),Z6170,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2854 u120 120),Z7047,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z706,Z3877,Z706,Z706⟩,⟨(R u91 Z1427 91),Z5132,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2335,Z6528,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7213,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u128 (R Z3311 u120 120) 128),Z7392,(R u1 Z104 1)⟩,⟨Z925,Z4304,Z925,Z925⟩,⟨(R u91 Z1592 91),Z5405,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2570,(R (R Z6741 u44 44) u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u1 Z411 1),Z3489,(R (R Z7752 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u24 Z1106 24),Z4584,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1867 u104 104),Z5854,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2683,Z6922,Z2683,Z2683⟩⟩,⟨⟨Z593,Z3742,Z593,Z593⟩,⟨Z1347,Z5071,Z1347,Z1347⟩,⟨Z2148,Z6237,Z2148,Z2148⟩,⟨(R u57 Z2915 57),(R (R Z7121 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4080,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1496,Z5162,Z1496,Z1496⟩,⟨Z2371,Z6554,Z2371,Z2371⟩,⟨(R u57 Z3106 57),Z7259,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3181 u64 64),Z7288,(R (R u1 Z18 1) u5 5)⟩,⟨(R u16 Z780 16),Z4152,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1519,Z5210,Z1519,Z1519⟩,⟨Z2409,Z6596,Z2409,Z2409⟩⟩,⟨⟨Z176,Z3351,(R Z7543 u104 104),Z176⟩,⟨(R u91 Z977 91),Z4380,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1733 u38 38),Z5458,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2593,Z6839,Z2593,Z2593⟩⟩,⟨⟨Z480,Z3579,(R (R Z7780 u44 44) u108 108),Z480⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4676,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6018,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u101 Z2734 101),(R Z6993 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z668,Z3791,Z668,Z668⟩,⟨(R u91 Z1381 91),Z5093,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2211,Z6364,Z2211,Z2211⟩,⟨(R u121 Z2942 121),(R Z7150 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z35,Z3202,Z7356,Z35⟩,⟨(R u21 (R u1 Z836 1) 21),Z4200,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1538,Z5316,Z1538,Z1538⟩,⟨(R u16 Z2439 16),(R Z6624 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3388,Z7701,(R (R Z272 u5 5) u38 38)⟩,⟨Z1025,Z4460,Z1025,Z1025⟩,⟨Z1788,Z5497,Z1788,Z1788⟩,⟨Z2644,(R Z6859 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z506,Z3642,(R Z7804 u104 104),Z506⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4937,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u101 Z1999 101),Z6102,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7019 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z684 16),Z3859,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u27 Z1398 27),Z5110,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2296 37),Z6494,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2974 121),(R Z7180 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3257,(R Z7374 u104 104),(R u65 Z67 65)⟩,⟨Z908,Z4256,Z908,Z908⟩,⟨(R u27 Z1560 27),Z5375,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2553,Z6660,Z2553,Z2553⟩⟩,⟨⟨(R u72 Z335 72),Z3443,Z7737,(R u72 Z335 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4528,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨Z2661,Z6895,Z2661,Z2661⟩⟩,⟨⟨(R u91 Z548 91),Z3696,(R (R Z7828 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5036,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,Z6196,Z2112,Z2112⟩,⟨Z2858,Z7051,Z2858,Z2858⟩⟩,⟨⟨Z716,Z3882,Z716,Z716⟩,⟨Z1446,Z5137,Z1446,Z1446⟩,⟨Z2348,Z6536,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7244,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 (R Z3316 u120 120) 128),(R (R Z7515 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z930,Z4316,Z930,Z930⟩,⟨Z1606,Z5418,Z1606,Z1606⟩,⟨Z2577,(R (R Z6757 u44 44) u108 108),Z2577,Z2577⟩⟩,⟨⟨Z429,Z3512,Z7757,Z429⟩,⟨(R u24 Z1110 24),Z4604,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u37 Z1878 37),Z5943,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2693,Z6926,Z2693,Z2693⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3747,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1353,Z5075,Z1353,Z1353⟩,⟨Z2161,Z6258,Z2161,Z2161⟩,⟨(R u57 Z2924 57),(R Z7129 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z739,Z4096,Z739,Z739⟩,⟨Z1501,Z5172,Z1501,Z1501⟩,⟨(R Z2379 u102 102),Z6560,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3123 57),(R Z7266 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3187 128),Z7317,(R u65 Z22 65)⟩,⟨(R u16 Z787 16),Z4162,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1526,Z5223,Z1526,Z1526⟩,⟨Z2418,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2418,Z2418⟩⟩,⟨⟨(R u72 Z184 72),Z3357,(R (R Z7548 u44 44) u108 108),(R u72 Z184 72)⟩,⟨Z985,Z4404,Z985,Z985⟩,⟨Z1752,Z5467,Z1752,Z1752⟩,⟨Z2616,Z6844,Z2616,Z2616⟩⟩,⟨⟨Z485,Z3599,Z7787,Z485⟩,⟨(R u24 Z1154 24),Z4700,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z1961 37),Z6060,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2753,Z6998,Z2753,Z2753⟩⟩,⟨⟨(R u16 Z672 16),Z3823,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1385 91),Z5097,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2220 u108 108),(R Z6369 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2946,(R (R Z7155 u44 44) u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3211,Z7360,(R u1 Z39 1)⟩,⟨(R u65 Z859 65),Z4212,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1542,Z5331,Z1542,Z1542⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z6632 u44 44) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z290,Z3412,(R (R Z7712 u44 44) u108 108),Z290⟩,⟨Z1035,Z4476,Z1035,Z1035⟩,⟨Z1811,Z5532,Z1811,Z1811⟩,⟨Z2649,(R (R Z6864 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z510,Z3652,(R Z7810 u104 104),Z510⟩,⟨(R u24 Z1212 24),Z4952,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 Z2028 56),Z6130,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 Z2808 56),Z7028,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z688,Z3863,Z688,Z688⟩,⟨(R u27 Z1403 27),Z5115,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),(R (R Z6508 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),Z7185,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3294 128),(R (R Z7379 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z913,Z4268,Z913,Z913⟩,⟨(R u27 Z1571 27),Z5380,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,Z6680,Z2560,Z2560⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3449,(R Z7743 u104 104),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4548,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨Z1837,Z5776,Z1837,Z1837⟩,⟨(R u56 Z2665 56),Z6906,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3708,Z7837,(R u91 Z557 91)⟩,⟨Z1319,Z5059,Z1319,Z1319⟩,⟨Z2126,(R Z6204 u104 104),Z2126,Z2126⟩,⟨(R u56 Z2865 56),Z7063,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4054,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u21 Z1461 21),Z5142,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2353 u38 38),(R (R Z6542 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3074 u64 64),(R (R Z7250 u44 44) u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3320,(R (R Z7524 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z934,Z4328,Z934,Z934⟩,⟨(R (R Z1653 u80 80) u88 88),Z5422,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2581,Z6770,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z443 65),Z3522,Z7763,(R u65 Z443 65)⟩,⟨Z1115,Z4620,Z1115,Z1115⟩,⟨(R u37 Z1883 37),Z5974,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2697,Z6949,Z2697,Z2697⟩⟩,⟨⟨Z621,Z3754,Z621,Z621⟩,⟨Z1357,Z5079,Z1357,Z1357⟩,⟨(R Z2165 u108 108),Z6269,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2929 57),Z7133,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z764,Z4116,Z764,Z764⟩,⟨Z1505,Z5181,Z1505,Z1505⟩,⟨Z2383,(R (R Z6574 u44 44) u108 108),Z2383,Z2383⟩,⟨(R u121 Z3138 121),(R Z7270 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3155,Z7279,(R u1 Z6 1)⟩,⟨(R Z771 u80 80),Z4132,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1510,Z5191,Z1510,Z1510⟩,⟨Z2398,Z6581,Z2398,Z2398⟩⟩,⟨⟨(R Z164 u8 8),Z3327,(R (R Z7532 u44 44) u108 108),(R Z164 u8 8)⟩,⟨(R u27 Z951 27),Z4348,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5441,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2586,Z6797,Z2586,Z2586⟩⟩,⟨⟨Z462,Z3547,(R Z7771 u104 104),Z462⟩,⟨(R (R Z1142 u85 85) u88 88),Z4644,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1896 101),(R Z5998 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6956,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z642 u5 5),Z3776,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1368 27),Z5086,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2170,Z6284,Z2170,Z2170⟩,⟨(R u121 Z2934 121),Z7142,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3195 128),Z7347,(R u65 Z28 65)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4180,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1531,Z5252,Z1531,Z1531⟩,⟨Z2430,(R Z6610 u104 104),Z2430,Z2430⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3376,Z7688,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1001 24),Z4428,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1763 u102 102),Z5479,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2627,Z6850,Z2627,Z2627⟩⟩,⟨⟨Z495,Z3620,Z7794,Z495⟩,⟨(R (R Z1195 u85 85) u88 88),Z4730,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1972 37),(R (R Z6074 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2778 u38 38),(R (R (R Z7009 u44 44) u104 104) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z677,Z3835,Z677,Z677⟩,⟨(R u91 Z1391 91),Z5103,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),Z6377,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2951 57),Z7165,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3239 128),Z7366,(R u1 Z44 1)⟩,⟨Z894,Z4228,Z894,Z894⟩,⟨Z1548,Z5352,Z1548,Z1548⟩,⟨(R u121 Z2523 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3420,Z7719,(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1041 u88 88),Z4504,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1817,Z5587,Z1817,Z1817⟩,⟨(R u56 Z2654 56),Z6872,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u27 Z528 27),Z3668,(R (R Z7819 u44 44) u108 108),(R u27 Z528 27)⟩,⟨Z1254,Z4959,Z1254,Z1254⟩,⟨Z2086,Z6146,Z2086,Z2086⟩,⟨Z2847,Z7043,Z2847,Z2847⟩⟩,⟨⟨Z703,Z3874,Z703,Z703⟩,⟨(R u91 Z1424 91),Z5128,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),Z6520,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2998,(R (R Z7208 u44 44) u108 108),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3303 128),Z7388,(R u1 Z92 1)⟩,⟨Z921,Z4288,Z921,Z921⟩,⟨(R u91 Z1586 91),Z5389,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2565,(R Z6723 u104 104),Z2565,Z2565⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3472,(R (R Z7749 u44 44) u108 108),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u21 Z1103 21),Z4568,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1860,Z5829,Z1860,Z1860⟩,⟨Z2677,Z6911,Z2677,Z2677⟩⟩,⟨⟨(R u16 Z576 16),Z3721,Z7846,(R u16 Z576 16)⟩,⟨Z1331,Z5065,Z1331,Z1331⟩,⟨(R Z2140 u44 44),Z6224,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R Z7087 u104 104),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R u16 Z726 16),Z4072,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1489,Z5154,Z1489,Z1489⟩,⟨Z2362,Z6550,Z2362,Z2362⟩,⟨(R u128 Z3096 128),Z7255,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3178,Z7284,(R u1 Z15 1)⟩,⟨(R Z775 u80 80),Z4144,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1515,Z5196,Z1515,Z1515⟩,⟨Z2404,Z6588,Z2404,Z2404⟩⟩,⟨⟨(R u72 Z173 72),Z3341,(R (R (R Z7539 u44 44) u104 104) u108 108),(R u72 Z173 72)⟩,⟨(R u91 Z970 91),Z4364,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨Z2590,Z6830,Z2590,Z2590⟩⟩,⟨⟨Z472,Z3569,(R (R Z7777 u44 44) u108 108),Z472⟩,⟨(R Z1146 u85 85),Z4664,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1901 101),Z6010,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6986,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z648,Z3786,Z648,Z648⟩,⟨(R u91 Z1378 91),Z5090,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2194 u44 44),Z6358,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2939 121),(R Z7147 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3199 128),Z7353,(R u65 Z32 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4192,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1535,Z5313,Z1535,Z1535⟩,⟨Z2434,(R Z6616 u104 104),Z2434,Z2434⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3384,Z7695,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1013,Z4444,Z1013,Z1013⟩,⟨Z1774,Z5492,Z1774,Z1774⟩,⟨Z2639,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2639,Z2639⟩⟩,⟨⟨Z500,Z3637,(R (R (R Z7800 u44 44) u104 104) u108 108),Z500⟩,⟨(R Z1199 u88 88),Z4914,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1996 101),Z6082,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2797,(R (R Z7016 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z681,Z3841,Z681,Z681⟩,⟨(R u27 Z1395 27),Z5107,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),Z6390,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),Z7174,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3246 128),(R Z7371 u104 104),(R u65 Z64 65)⟩,⟨Z904,Z4252,Z904,Z904⟩,⟨Z1552,Z5361,Z1552,Z1552⟩,⟨Z2541,Z6654,Z2541,Z2541⟩⟩,⟨⟨(R u72 Z332 72),Z3434,(R (R Z7734 u44 44) u108 108),(R u72 Z332 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4520,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨(R u56 Z2658 56),Z6881,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3691,(R (R Z7824 u44 44) u108 108),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4985,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2102 121),Z6178,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2855 u120 120),Z7048,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z707,Z3879,Z707,Z707⟩,⟨(R u91 Z1428 91),Z5133,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z6533,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7239,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨Z113,(R u128 (R Z3312 u120 120) 128),Z7393,Z113⟩,⟨Z926,Z4308,Z926,Z926⟩,⟨(R u91 Z1596 91),Z5409,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2571,Z6744,Z2571,Z2571⟩⟩,⟨⟨(R u1 Z415 1),Z3491,Z7754,(R u1 Z415 1)⟩,⟨(R u24 Z1107 24),Z4588,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1868 u108 108),Z5866,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2687,Z6923,Z2687,Z2687⟩⟩,⟨⟨Z605,Z3743,Z605,Z605⟩,⟨Z1350,Z5072,Z1350,Z1350⟩,⟨Z2150,Z6238,Z2150,Z2150⟩,⟨(R u57 Z2916 57),Z7122,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z731 16),Z4084,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R Z1498 u85 85),Z5163,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2374,Z6555,Z2374,Z2374⟩,⟨(R u57 Z3110 57),Z7261,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3182 u64 64),Z7290,(R u65 Z19 65)⟩,⟨(R u16 Z781 16),Z4154,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1520,Z5211,Z1520,Z1520⟩,⟨Z2414,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2414,Z2414⟩⟩,⟨⟨(R u72 Z178 72),Z3352,(R Z7544 u104 104),(R u72 Z178 72)⟩,⟨(R u91 Z979 91),Z4384,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1734 u38 38),Z5462,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2594,(R Z6840 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z481,Z3589,Z7782,Z481⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4684,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z1958,Z6022,Z1958,Z1958⟩,⟨(R u101 Z2738 101),(R (R Z6994 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z669,Z3811,Z669,Z669⟩,⟨(R u91 Z1382 91),Z5094,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2214,Z6365,Z2214,Z2214⟩,⟨(R u121 Z2943 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3203,Z7357,(R u1 Z36 1)⟩,⟨(R u1 Z840 1),Z4204,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1539,Z5317,Z1539,Z1539⟩,⟨(R u16 Z2444 16),(R (R Z6629 u44 44) u108 108),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u72 Z284 72),Z3390,Z7702,(R u72 Z284 72)⟩,⟨Z1029,Z4464,Z1029,Z1029⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,⟨Z2646,(R Z6860 u104 104),Z2646,Z2646⟩⟩,⟨⟨Z507,Z3644,(R Z7805 u104 104),Z507⟩,⟨(R u24 Z1206 24),Z4939,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2000 101),Z6106,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2804 u102 102),(R (R Z7020 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u16 Z685 16),Z3860,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1400 27),Z5112,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z6498,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3263,(R Z7375 u104 104),(R u65 Z68 65)⟩,⟨Z909,Z4258,Z909,Z909⟩,⟨(R u27 Z1564 27),Z5376,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2554,Z6673,Z2554,Z2554⟩⟩,⟨⟨(R u72 Z336 72),Z3445,Z7739,(R u72 Z336 72)⟩,⟨Z1095,Z4532,Z1095,Z1095⟩,⟨Z1830,Z5685,Z1830,Z1830⟩,⟨Z2662,Z6897,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z550 91),Z3701,(R (R Z7830 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5044,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z6198,Z2117,Z2117⟩,⟨(R u56 Z2860 56),Z7057,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z717,Z3883,Z717,Z717⟩,⟨Z1447,Z5138,Z1447,Z1447⟩,⟨(R Z2350 u38 38),(R Z6538 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7246,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,Z7520,(R u65 Z118 65)⟩,⟨Z931,Z4320,Z931,Z931⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5419,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2578,Z6759,Z2578,Z2578⟩⟩,⟨⟨(R u65 Z434 65),Z3517,Z7759,(R u65 Z434 65)⟩,⟨(R u24 Z1111 24),Z4612,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u37 Z1879 37),Z5962,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2694 u120 120),Z6929,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3749,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1354,Z5076,Z1354,Z1354⟩,⟨Z2162,(R Z6261 u104 104),Z2162,Z2162⟩,⟨(R u57 Z2925 57),(R (R Z7130 u44 44) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z750,Z4100,Z750,Z750⟩,⟨Z1502,Z5175,Z1502,Z1502⟩,⟨(R Z2380 u102 102),Z6562,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3132 121),(R Z7267 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3188 128),Z7318,(R u65 Z23 65)⟩,⟨(R u16 Z789 16),Z4164,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1527,Z5224,Z1527,Z1527⟩,⟨Z2420,(R Z6605 u104 104),Z2420,Z2420⟩⟩,⟨⟨(R u72 Z185 72),Z3359,(R (R Z7549 u44 44) u108 108),(R u72 Z185 72)⟩,⟨Z989,Z4412,Z989,Z989⟩,⟨(R Z1759 u102 102),Z5471,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2619,Z6845,Z2619,Z2619⟩⟩,⟨⟨Z488,Z3602,Z7788,Z488⟩,⟨(R u24 Z1158 24),Z4704,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1962 37),Z6066,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2754 56),Z6999,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u16 Z673 16),Z3828,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1387 91),Z5099,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2221 u108 108),(R Z6370 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3232 u64 64),(R Z7362 u104 104),(R u1 Z40 1)⟩,⟨(R u65 Z866 65),Z4216,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1543,Z5338,Z1543,Z1543⟩,⟨(R u57 Z2490 57),(R (R Z6638 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z298 u102 102),Z3413,(R (R Z7713 u44 44) u108 108),(R Z298 u102 102)⟩,⟨(R Z1036 u88 88),Z4480,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1812,Z5536,Z1812,Z1812⟩,⟨Z2650,(R (R Z6865 u44 44) u108 108),Z2650,Z2650⟩⟩,⟨⟨Z511,Z3661,(R Z7812 u104 104),Z511⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4953,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6134,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 Z2811 56),Z7031,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z689,Z3864,Z689,Z689⟩,⟨(R u27 Z1404 27),Z5116,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),Z6509,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),Z7204,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3296 128),(R (R Z7380 u44 44) u108 108),Z88⟩,⟨Z914,Z4272,Z914,Z914⟩,⟨(R u27 Z1572 27),Z5383,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2561,Z6692,Z2561,Z2561⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3463,(R Z7744 u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4552,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R Z1842 u44 44),Z5780,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u56 Z2666 56),Z6907,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3712,Z7838,(R u91 Z558 91)⟩,⟨Z1324,Z5060,Z1324,Z1324⟩,⟨Z2134,(R (R Z6206 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u56 (R u24 Z2866 24) 56),Z7064,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4056,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u21 Z1467 21),Z5146,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2354 u38 38),(R (R Z6543 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7251,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,Z7525,(R u65 Z130 65)⟩,⟨Z935,Z4332,Z935,Z935⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5424,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2582,(R Z6771 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z447 65),Z3524,Z7764,(R u65 Z447 65)⟩,⟨Z1138,Z4624,Z1138,Z1138⟩,⟨(R u37 Z1885 37),Z5986,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2698 u120 120),(R Z6951 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z624,Z3756,Z624,Z624⟩,⟨Z1358,Z5081,Z1358,Z1358⟩,⟨(R Z2166 u108 108),Z6270,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2930 121),Z7134,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z765,Z4124,Z765,Z765⟩,⟨Z1506,Z5182,Z1506,Z1506⟩,⟨Z2386,(R (R Z6575 u44 44) u108 108),Z2386,Z2386⟩,⟨(R u121 Z3143 121),(R (R Z7272 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,Z7280,(R u1 Z9 1)⟩,⟨(R Z772 u80 80),Z4136,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1511,Z5192,Z1511,Z1511⟩,⟨Z2401,Z6582,Z2401,Z2401⟩⟩,⟨⟨(R Z166 u8 8),Z3337,Z7533,(R Z166 u8 8)⟩,⟨(R u27 Z954 27),Z4352,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5443,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2587,(R Z6798 u104 104),Z2587,Z2587⟩⟩,⟨⟨Z465,Z3550,(R Z7773 u104 104),Z465⟩,⟨(R (R Z1143 u85 85) u88 88),Z4648,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1897 101),(R Z6000 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2714 37),Z6982,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z643 u5 5),Z3778,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1369 27),Z5087,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2181,Z6286,Z2181,Z2181⟩,⟨(R u121 Z2935 121),Z7143,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3196 128),Z7349,(R u65 Z29 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4182,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1532,Z5292,Z1532,Z1532⟩,⟨Z2431,(R Z6611 u104 104),Z2431,Z2431⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3378,(R (R Z7690 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1002 24),Z4432,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1765,Z5480,Z1765,Z1765⟩,⟨Z2630,Z6851,Z2630,Z2630⟩⟩,⟨⟨Z497,Z3632,(R (R (R Z7797 u44 44) u104 104) u108 108),Z497⟩,⟨(R (R Z1196 u85 85) u88 88),Z4732,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z1973 37),(R (R Z6075 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2784,(R Z7010 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z678,Z3837,Z678,Z678⟩,⟨(R u91 Z1392 91),Z5104,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),Z6378,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2952 57),Z7167,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3240 128),Z7367,(R u1 Z45 1)⟩,⟨Z896,Z4232,Z896,Z896⟩,⟨Z1549,Z5353,Z1549,Z1549⟩,⟨(R u121 Z2529 121),(R (R Z6643 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3425,Z7721,(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1044 21),Z4506,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨Z2655,Z6874,Z2655,Z2655⟩⟩,⟨⟨(R u27 Z531 27),Z3670,(R (R Z7820 u44 44) u108 108),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4960,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2093 121),Z6154,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2850,(R Z7045 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z704,Z3875,Z704,Z704⟩,⟨(R u91 Z1425 91),Z5129,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2325,Z6525,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7209,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3306 128),Z7389,(R u1 Z101 1)⟩,⟨Z922,Z4292,Z922,Z922⟩,⟨(R u91 Z1590 91),Z5401,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2567,(R (R Z6724 u44 44) u108 108),Z2567,Z2567⟩⟩,⟨⟨Z406,Z3475,(R (R Z7750 u44 44) u108 108),Z406⟩,⟨(R u21 Z1104 21),Z4572,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5837,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2681,Z6913,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z577 16),Z3722,Z7849,(R u16 Z577 16)⟩,⟨Z1344,Z5066,Z1344,Z1344⟩,⟨(R Z2141 u44 44),Z6225,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u56 (R u24 Z2878 24) 56),(R (R Z7088 u44 44) u108 108),(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R u16 Z727 16),Z4076,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1494 u85 85),Z5158,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2367,Z6552,Z2367,Z2367⟩,⟨(R Z3102 u108 108),(R Z7257 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3179 u64 64),Z7285,(R u1 Z16 1)⟩,⟨Z776,Z4148,Z776,Z776⟩,⟨Z1517,Z5197,Z1517,Z1517⟩,⟨Z2406,Z6590,Z2406,Z2406⟩⟩,⟨⟨(R u72 Z174 72),Z3343,(R Z7540 u104 104),(R u72 Z174 72)⟩,⟨(R u91 Z971 91),Z4368,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1726,Z5454,Z1726,Z1726⟩,⟨Z2591,(R (R Z6832 u44 44) u108 108),Z2591,Z2591⟩⟩,⟨⟨Z475,Z3570,(R (R Z7778 u44 44) u108 108),Z475⟩,⟨(R Z1147 u88 88),Z4668,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1902 101),Z6014,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2729 101),Z6988,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z665,Z3787,Z665,Z665⟩,⟨(R u91 Z1379 91),Z5091,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,Z6360,Z2207,Z2207⟩,⟨(R u121 Z2940 121),(R Z7148 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3200 128),(R Z7354 u104 104),(R u65 Z33 65)⟩,⟨Z830,Z4196,Z830,Z830⟩,⟨Z1536,Z5314,Z1536,Z1536⟩,⟨Z2435,(R Z6618 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3385,(R (R Z7698 u44 44) u108 108),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1018,Z4448,Z1018,Z1018⟩,⟨Z1786,Z5494,Z1786,Z1786⟩,⟨Z2641,(R Z6857 u104 104),Z2641,Z2641⟩⟩,⟨⟨Z501,Z3639,(R (R (R Z7801 u44 44) u104 104) u108 108),Z501⟩,⟨(R Z1200 u85 85),Z4915,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1997 101),Z6086,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7017 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z682 16),Z3854,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u27 Z1396 27),Z5108,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),Z6393,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),Z7177,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3247 128),(R Z7372 u104 104),(R u65 Z65 65)⟩,⟨Z905,Z4254,Z905,Z905⟩,⟨Z1553,Z5363,Z1553,Z1553⟩,⟨Z2547,Z6657,Z2547,Z2547⟩⟩,⟨⟨(R u72 Z333 72),Z3437,Z7735,(R u72 Z333 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4524,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1824,Z5657,Z1824,Z1824⟩,⟨(R u56 Z2659 56),(R Z6893 u104 104),(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3692,(R (R Z7825 u44 44) u108 108),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4990,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),Z6190,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2856 u120 120),Z7049,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z714,Z3880,Z714,Z714⟩,⟨(R u91 Z1429 91),Z5135,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2342,Z6534,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7241 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R Z3314 u120 120) 128),Z7395,(R u65 Z115 65)⟩,⟨Z927,Z4312,Z927,Z927⟩,⟨(R u91 Z1597 91),Z5410,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z6754,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z417 1),Z3495,Z7755,(R u1 Z417 1)⟩,⟨(R u24 Z1108 24),Z4596,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5868,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2688,(R Z6924 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R Z612 u80 80),Z3745,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1351,Z5073,Z1351,Z1351⟩,⟨Z2152,Z6250,Z2152,Z2152⟩,⟨(R u57 Z2918 57),Z7124,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4088,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1499 u85 85),Z5165,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2376 u102 102),Z6556,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3112 57),Z7262,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3184 u64 64),Z7311,(R u65 Z20 65)⟩,⟨(R u16 Z783 16),Z4156,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1521,Z5215,Z1521,Z1521⟩,⟨Z2415,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2415,Z2415⟩⟩,⟨⟨(R u72 Z180 72),Z3353,(R (R Z7546 u44 44) u108 108),(R u72 Z180 72)⟩,⟨(R u91 Z980 91),Z4388,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1735 u38 38),Z5463,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2600,(R (R Z6841 u44 44) u108 108),Z2600,Z2600⟩⟩,⟨⟨Z482,Z3591,Z7783,Z482⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4688,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z1959 37),Z6036,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2740 101),Z6995,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z670,Z3816,Z670,Z670⟩,⟨(R u91 Z1383 91),Z5095,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2217 u108 108),Z6366,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2944 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3204,Z7358,(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4208,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1540,Z5318,Z1540,Z1540⟩,⟨(R u16 Z2450 16),(R (R Z6630 u44 44) u108 108),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u72 Z285 72),Z3403,Z7703,(R u72 Z285 72)⟩,⟨Z1030,Z4468,Z1030,Z1030⟩,⟨Z1799,Z5510,Z1799,Z1799⟩,⟨Z2647,(R Z6861 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z508,Z3645,(R Z7806 u104 104),Z508⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4947,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 Z2017 56),Z6114,(R u56 Z2017 56),(R u56 Z2017 56)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7023,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z686 16),Z3861,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1401 27),Z5113,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z6500,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),Z7182,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3291 128),(R (R Z7377 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z910,Z4260,Z910,Z910⟩,⟨(R u27 Z1565 27),Z5377,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2557,Z6674,Z2557,Z2557⟩⟩,⟨⟨Z352,Z3446,(R (R (R Z7741 u44 44) u104 104) u108 108),Z352⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4536,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨Z1831,Z5700,Z1831,Z1831⟩,⟨Z2663,Z6898,Z2663,Z2663⟩⟩,⟨⟨(R u91 Z554 91),Z3706,Z7833,(R u91 Z554 91)⟩,⟨Z1307,Z5057,Z1307,Z1307⟩,⟨Z2122,(R Z6201 u104 104),Z2122,Z2122⟩,⟨(R u56 Z2862 56),(R Z7060 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R Z718 u80 80),Z3885,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u21 Z1449 21),Z5140,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2351 u38 38),(R Z6540 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3052,Z7248,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3318,Z7522,(R u65 Z126 65)⟩,⟨Z932,Z4322,Z932,Z932⟩,⟨(R u128 Z1636 128),Z5420,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2579,Z6760,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z437 65),Z3519,Z7760,(R u65 Z437 65)⟩,⟨Z1112,Z4614,Z1112,Z1112⟩,⟨(R u37 Z1880 37),Z5966,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2695 u120 120),Z6930,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3750,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1355,Z5077,Z1355,Z1355⟩,⟨Z2163,(R Z6262 u104 104),Z2163,Z2163⟩,⟨(R u57 Z2926 57),Z7131,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z761,Z4104,Z761,Z761⟩,⟨Z1503,Z5177,Z1503,Z1503⟩,⟨(R Z2381 u102 102),Z6564,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3136 121),(R Z7268 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3192,Z7343,(R u65 Z25 65)⟩,⟨(R u16 Z790 16),Z4168,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1528,Z5228,Z1528,Z1528⟩,⟨Z2421,(R Z6606 u104 104),Z2421,Z2421⟩⟩,⟨⟨(R u72 Z186 72),Z3372,(R (R Z7550 u44 44) u108 108),(R u72 Z186 72)⟩,⟨(R u24 Z990 24),Z4416,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1760 u102 102),Z5474,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2621,Z6846,Z2621,Z2621⟩⟩,⟨⟨Z489,Z3603,Z7789,Z489⟩,⟨(R u21 Z1164 21),Z4708,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1969 37),(R Z6070 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2764 56),(R (R Z7002 u44 44) u108 108),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u16 Z674 16),Z3829,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1388 91),Z5100,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,(R Z6372 u104 104),Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z7159,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3233 u64 64),(R (R Z7363 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z872 65),Z4220,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1544,Z5340,Z1544,Z1544⟩,⟨(R u57 Z2493 57),(R (R Z6639 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z300,Z3415,(R (R Z7714 u44 44) u108 108),Z300⟩,⟨(R Z1037 u88 88),Z4488,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1813,Z5579,Z1813,Z1813⟩,⟨Z2651,(R (R Z6866 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z512,Z3663,(R Z7813 u104 104),Z512⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4954,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u57 Z2067 57),Z6136,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2813 56),Z7032,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z690,Z3866,Z690,Z690⟩,⟨(R u91 Z1421 91),Z5120,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z6510,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),Z7205,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3297 128),(R (R Z7381 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z916,Z4276,Z916,Z916⟩,⟨(R u91 Z1580 91),Z5385,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2562,Z6693,Z2562,Z2562⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3465,(R Z7745 u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u21 Z1100 21),Z4556,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1847,Z5788,Z1847,Z1847⟩,⟨Z2667,Z6908,Z2667,Z2667⟩⟩,⟨⟨Z560,Z3713,Z7840,Z560⟩,⟨Z1326,Z5061,Z1326,Z1326⟩,⟨Z2135,Z6210,Z2135,Z2135⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7065,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨(R Z723 u80 80),Z4059,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1470,Z5150,Z1470,Z1470⟩,⟨(R Z2355 u38 38),(R (R Z6544 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3076 u44 44),Z7252,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨Z141,Z3322,Z7528,Z141⟩,⟨Z936,Z4336,Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5431,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2583,Z6775,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z450 65),Z3525,Z7766,(R u65 Z450 65)⟩,⟨Z1139,Z4628,Z1139,Z1139⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5990,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2699 u120 120),(R (R Z6952 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z630,Z3757,Z630,Z630⟩,⟨(R u27 Z1362 27),Z5082,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2167 u108 108),Z6277,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2931 121),Z7135,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z766,Z4127,Z766,Z766⟩,⟨Z1507,Z5184,Z1507,Z1507⟩,⟨Z2388,(R (R Z6576 u44 44) u108 108),Z2388,Z2388⟩,⟨(R u121 Z3144 121),(R (R Z7274 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40488 ok40488)
