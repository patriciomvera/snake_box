import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654889996480) (lf 7674728336952530599984) (lf 57349)) (node (lf 103914386137229) (lf 1026907585788018718) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 9297996768450533867548) (lf 68723570860061) (lf 68723570860061)) (node (lf 123159665344664) (lf 120955675049996) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 92919001391241) (lf 3375413) (lf 92919001391241) (lf 92919001391241)) (node (lf 123708011454617) (lf 1135014320561684532) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421873) (lf 783720901215895596) (lf 106115691421873) (lf 106115691421873)) (node (lf 8634112179769926238370) (lf 103363622961166) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (node (lf 130304812884109) (lf 13087211632) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399365) (lf 1135023662652325972) (lf 14027399365) (lf 14027399365)) (node (lf 13429788191944845590572) (lf 8781541973183208931348) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893321) (lf 107213659177000) (lf 10268893321) (lf 10268893321)) (node (lf 864788446912512144) (lf 7379409281792660979736) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1513271053890756680) (lf 8117360100739585015816) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443547829) (lf 8117414157129253093408) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204359) (lf 3178765) (lf 8117450201319434911804) (lf 1204359)) (node (lf 10551816850933027127318) (lf 1026927928699289640) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 103916399665325) (lf 1134992876326813724) (lf 103916399665325) (lf 103916399665325)) (node (lf 1126020867820241050) (lf 7674728317161321299980) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 1206988891270258692) (lf 3522875) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11342766243) (lf 963877535526600768) (lf 11342766243) (lf 11342766243)) (node (lf 565315) (lf 8264952088618760306734) (lf 565315) (lf 565315)) (node (lf 61029808136231) (lf 8781713106670514438158) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801187861) (lf 3260781) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243471) (lf 864776900026302492) (lf 4228243471) (lf 4228243471)) (node (lf 1486246157188972610) (lf 5460875831733246869512) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826572574767) (lf 87971265249306) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10404369013426501156891) (lf 13087408240) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 516135) (lf 810731503863889944) (lf 516135) (lf 516135)) (node (lf 14295916691) (lf 8707754990291166740488) (lf 14295916691) (lf 14295916691)) (node (lf 16980599003) (lf 8781587015776552484896) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000343173) (lf 3326229) (lf 8707800059272789360708) (lf 10000343173)) (node (lf 35736342749213) (lf 1026915282369413164) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697964) (lf 7822194198753371848744) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709890928797) (lf 6936642382528994508814) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 6420178585566483398790) (lf 3211591) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1333096279248805896) (lf 109964249989192) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 8412670172896167502018) (lf 7379562419573154644020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15436906696) (lf 7674566191972782178324) (lf 15436906696) (lf 15436906696))) (node (node (lf 7822230218758660702340) (lf 3473779) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715618958) (lf 954857688666898476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432133) (lf 81372987424776) (lf 14027432133) (lf 14027432133)) (node (lf 1657386792662171728) (lf 7305757414586021543962) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 15944730714125) (lf 1026927927625547800) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543129) (lf 7084306414808068325404) (lf 4362543129) (lf 4362543129)) (node (lf 121510330785941) (lf 5682263784414951669772) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020088513050138345532) (lf 108864268189756) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13355786375) (lf 3277089) (lf 130855172161606) (lf 13355786375)) (node (lf 88521357631633) (lf 1035935128356700206) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575599) (lf 9298059825442386935848) (lf 12953575599) (lf 12953575599)) (node (lf 15101304993) (lf 96766553096206) (lf 15101304993) (lf 15101304993))) (node (node (lf 97316510998665) (lf 3490133) (lf 97316510998665) (lf 97316510998665)) (node (lf 1342130966965370924) (lf 1026943873429831776) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8486466154191170060422) (lf 1144016568390189114) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726115) (lf 8117360107336654782484) (lf 15906726115) (lf 15906726115))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678120) (lf 1008916277358231624) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7449731087) (lf 7674566185375712411656) (lf 7449731087) (lf 7449731087)) (node (lf 137455329886418) (lf 103364830920736) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 88521223397525) (lf 963877533110681628) (lf 88521223397525) (lf 88521223397525)) (node (lf 138001394393243) (lf 9297933718055750565916) (lf 138001394393243) (lf 138001394393243)) (node (lf 14430134471) (lf 8707556834106585333772) (lf 14430134471) (lf 14430134471)) (node (lf 9335178535360133824700) (lf 120960238452816) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 286727) (lf 3195139) (lf 8781532981377116962864) (lf 286727)) (node (lf 6936696433977169445004) (lf 1135014319085289502) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221912093) (lf 7822320292945868685340) (lf 35738221912093) (lf 35738221912093)) (node (lf 1794139) (lf 6936768482219049484300) (lf 1794139) (lf 1794139))) (node (node (lf 7379382255801213173892) (lf 3506485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8265006124671624773784) (lf 954870335869190202) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575585) (lf 7084387488397454164012) (lf 12953575585) (lf 12953575585)) (node (lf 1603345246266892386) (lf 8707745986390446866446) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (node (lf 1062952877965025420) (lf 139651063988344) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13490495625) (lf 9372081013107238862932) (lf 13490495625) (lf 13490495625)) (node (lf 130307497500845) (lf 8781587009179482718228) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715094446217) (lf 107214464483380) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363716799950966136852) (lf 8264898033328603856920) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1008921229322191048) (lf 7231970428395444469768) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307144760) (lf 7305793446681575456800) (lf 206716307144760) (lf 206716307144760)))) (node (node (node (lf 1335443) (lf 3293453) (lf 108864268189756) (lf 1335443)) (node (lf 88521357582479) (lf 1135014319756378152) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021021) (lf 8264898036627138740254) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555816989) (lf 108861046964236) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 7527046280383705464964) (lf 3375425) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745419427) (lf 1035935129564659776) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 8265042160611307880494) (lf 1614019) (lf 1614019)) (node (lf 16040911075) (lf 6936669407425293664276) (lf 16040911075) (lf 16040911075))) (node (node (lf 86321931657363) (lf 3211631) (lf 86321931657363) (lf 86321931657363)) (node (lf 61027123585039) (lf 85771571560476) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925325) (lf 6936615357632695353352) (lf 1925325) (lf 1925325)) (node (lf 110620845065368920025317422) (lf 107762474844186) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120407194837147) (lf 138551552508028) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 900803495874592792) (lf 1564857) (lf 1564857)) (node (lf 1744981) (lf 8781587002582412951560) (lf 1744981) (lf 1744981)) (node (lf 17114816699) (lf 129753110380576) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221666949) (lf 3473689) (lf 8781641078763290329156) (lf 13221666949)) (node (lf 53330676293663) (lf 107213927350316) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 8264925063722461151272) (lf 1564735) (lf 1564735)) (node (lf 8265136760400524181660) (lf 81373390077966) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 7600842271574514024582) (lf 3195211) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879653513) (lf 1026937272601968724) (lf 11879653513) (lf 11879653513)) (node (lf 8412670172895966150788) (lf 900822187572265018) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15302459560) (lf 8781370836397368541204) (lf 15302459560) (lf 15302459560))) (node (node (lf 5838675991) (lf 3375481) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622125) (lf 94567664648236) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 6493947543058389352456) (lf 14832738501) (lf 14832738501)) (node (lf 1007733) (lf 8117450182627737239578) (lf 1007733) (lf 1007733))) (node (node (lf 51129237069837) (lf 1135014318682636312) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639513) (lf 8486258964412544385052) (lf 8120639513) (lf 8120639513)) (node (lf 14832803989) (lf 7231790286609372577804) (lf 14832803989) (lf 14832803989)) (node (lf 16980598973) (lf 130854501072956) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 130855843250256) (lf 13355901063)) (node (lf 106113677910169) (lf 1135014320159031342) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 9298113868637915480104) (lf 12819325087) (lf 12819325087)) (node (lf 1843409) (lf 114358739402766) (lf 1843409) (lf 1843409))) (node (node (lf 114910844559501) (lf 3424599) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288702989) (lf 125353654616164) (lf 3288702989) (lf 3288702989)) (node (lf 40136939708425) (lf 8412616123096857378880) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8117414150532183326740) (lf 1941613) (lf 1941613))) (node (node (lf 18143619751945) (lf 3383707) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524526737) (lf 1135023663994601556) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714439) (lf 8781370829800298774536) (lf 16040714439) (lf 16040714439)) (node (lf 8121131093) (lf 120957017227296) (lf 8121131093) (lf 8121131093))) (node (node (lf 86322065875085) (lf 85769423708188) (lf 86322065875085) (lf 86322065875085)) (node (lf 137451571470490) (lf 7379481341585722294300) (lf 137451571470490) (lf 137451571470490)) (node (lf 15101255893) (lf 7231844329804901122060) (lf 15101255893) (lf 15101255893)) (node (lf 210015244632126) (lf 1802332) (lf 210015244632126) (lf 210015244632126))))) (node (node (node (node (lf 548899) (lf 3326211) (lf 8707800048277673082928) (lf 548899)) (node (lf 8117414155484147122316) (lf 878297596123529256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570810925) (lf 954848890963263516) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107586587) (lf 8707655913298387664908) (lf 6107586587) (lf 6107586587))) (node (node (lf 7379454317793767399556) (lf 3424567) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 319523) (lf 1026927929907249210) (lf 319523) (lf 319523)) (node (lf 12953559217) (lf 864785693971841068) (lf 12953559217) (lf 12953559217)) (node (lf 130307497681093) (lf 8781541969884674048014) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 945840594210685075) (lf 3359079) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3288719375) (lf 810731505474502680) (lf 3288719375) (lf 3288719375)) (node (lf 14027399305) (lf 139646433427568) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930401964) (lf 129752305074196) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10805780617) (lf 109964250185800) (lf 10805780617) (lf 10805780617)) (node (lf 103366442524820) (lf 774702706307989528) (lf 103366442524820) (lf 103366442524820)) (node (lf 1008921229322158224) (lf 8781496930589865377800) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523849851) (lf 8781532972581023940640) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1089541) (lf 3244303) (lf 8781641074365243818044) (lf 1089541)) (node (lf 7010483411371519295630) (lf 878300894926897196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557073053) (lf 7379562407478526738462) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555767837) (lf 120955675049996) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 1215997190170861574) (lf 3522881) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 15503515783) (lf 1144021520621748288) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 1008901981559586862) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 84672327663636) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458762415) (lf 86871083188254) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925327) (lf 8707502788712033533960) (lf 1925327) (lf 1925327)) (node (lf 1144045712696983726) (lf 129752707727386) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8043618172539944263818) (lf 878297595049787416) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564823) (lf 83570937692184) (lf 1564823) (lf 1564823)) (node (lf 51132995510293) (lf 129751499767816) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 107763951239216) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3195163) (lf 8117504250012521594950) (lf 2617319431)) (node (lf 53330676293657) (lf 878300895061114926) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 7379535391378320605224) (lf 8523358271) (lf 8523358271)) (node (lf 9298167940976408625308) (lf 7305604285601620901902) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 114908697059469) (lf 3342667) (lf 114908697059469) (lf 114908697059469)) (node (lf 3959808045) (lf 1135023663659057236) (lf 3959808045) (lf 3959808045)) (node (lf 98530627489893313900199942) (lf 9298113878533520130106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255283307) (lf 108861583835156) (lf 8255283307) (lf 8255283307))) (node (node (lf 10268893319) (lf 3473785) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446959) (lf 95667176210478) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832738445) (lf 84671522357256) (lf 14832738445) (lf 14832738445)) (node (lf 811091) (lf 8117504225823265783834) (lf 811091) (lf 811091))) (node (node (lf 51129505521685) (lf 878297595318222876) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526441) (lf 9371702679952213475356) (lf 12953526441) (lf 12953526441)) (node (lf 134705007206597) (lf 84671790792716) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549853) (lf 1605700) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 9740061028098481635332) (lf 3195179) (lf 8781713149551467921500) (lf 9740061028098481635332)) (node (lf 123708011454623) (lf 900827139937992756) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 1134999473396580392) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 130851414065166) (lf 1859683) (lf 1859683))) (node (node (lf 114910844690577) (lf 3490139) (lf 114910844690577) (lf 114910844690577)) (node (lf 7315234829) (lf 1135032459752079460) (lf 7315234829) (lf 7315234829)) (node (lf 13490512069) (lf 9298059838636526469184) (lf 13490512069) (lf 13490512069)) (node (lf 59930565189677) (lf 7305793440084505690132) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10330428900450345598996) (lf 3506559) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 123154966970464) (lf 106114751766697) (lf 106114751766697)) (node (lf 1712209) (lf 108860778528776) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 6936768493214165762080) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506572230797) (lf 1144021518205829148) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 6862999529118679597084) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101255833) (lf 87970325725196) (lf 15101255833) (lf 15101255833)) (node (lf 140204511707326) (lf 1949806) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 129754184122416) (lf 1204357)) (node (lf 18144022421519) (lf 900827139132686376) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 9298194926834138529820) (lf 106115557187765) (lf 106115557187765)) (node (lf 16846135515) (lf 103363488743436) (lf 16846135515) (lf 16846135515))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 1135014320964337722) (lf 1368103) (lf 1368103)) (node (lf 12953526433) (lf 1008900882047959084) (lf 12953526433) (lf 12953526433)) (node (lf 134706081079493) (lf 8707854072781503954958) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 46731190509587) (lf 3506535) (lf 46731190509587) (lf 46731190509587)) (node (lf 61027123601455) (lf 756690508969213980) (lf 61027123601455) (lf 61027123601455)) (node (lf 876623) (lf 6493884492663606050824) (lf 876623) (lf 876623)) (node (lf 62129856929895) (lf 6936696432321592819738) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269787) (lf 123158389719136) (lf 1269787) (lf 1269787)) (node (lf 134153036538004) (lf 783709906099617816) (lf 134153036538004) (lf 134153036538004)) (node (lf 6107603027) (lf 8707745983091911983112) (lf 6107603027) (lf 6107603027)) (node (lf 8523833435) (lf 8707755003485306273824) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1409392645) (lf 3358995) (lf 8117459212916736180292) (lf 1409392645)) (node (lf 855771900802154638) (lf 954857688331354156) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100905971885) (lf 1008893186003435550) (lf 139100905971885) (lf 139100905971885)) (node (lf 12839492374438441861148) (lf 130851279847436) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 87420906365063) (lf 3227973) (lf 87420906365063) (lf 87420906365063)) (node (lf 1333096279248805926) (lf 1008916280780783688) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 11953868501719538221060) (lf 1135002771931463726) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023753) (lf 6493974571253223391252) (lf 15504023753) (lf 15504023753))) (node (node (lf 117110136348821) (lf 3539313) (lf 117110136348821) (lf 117110136348821)) (node (lf 855780697969049742) (lf 810742500590780460) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 6493920521460625080328) (lf 1925339) (lf 1925339)) (node (lf 62129856946257) (lf 8117360110635189665818) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18143888236565) (lf 900827138058944536) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639465) (lf 711654510547943452) (lf 3825639465) (lf 3825639465)) (node (lf 14832804051) (lf 6936615359831718608908) (lf 14832804051) (lf 14832804051)) (node (lf 68726792364093) (lf 1441840) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4764852231) (lf 3326235) (lf 120959567364166) (lf 4764852231)) (node (lf 10625756967207516225564) (lf 954870335063883822) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 9297996775047603634216) (lf 4228243487) (lf 4228243487)) (node (lf 193520556703776) (lf 6936696425724523053070) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 97317584773263) (lf 3293521) (lf 97317584773263) (lf 97317584773263)) (node (lf 7181131821) (lf 117660831318102) (lf 7181131821) (lf 7181131821)) (node (lf 127008023060679) (lf 102262635364410) (lf 127008023060679) (lf 127008023060679)) (node (lf 909419) (lf 129752305074196) (lf 909419) (lf 909419))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446953) (lf 864793392700719162) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449747535) (lf 6493974564656153624584) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 8781641055673546145818) (lf 2007251) (lf 2007251))) (node (node (lf 33537050976269) (lf 878307490923020316) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228358203) (lf 7084324429206577840156) (lf 4228358203) (lf 4228358203)) (node (lf 9003002017000365523092) (lf 7305604284502109274124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980353213) (lf 120959567364166) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 9740205152083657170948) (lf 3211569) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 123705863938193) (lf 1026927929504596020) (lf 123705863938193) (lf 123705863938193)) (node (lf 11806208975238779568160) (lf 7084333445201925619756) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15504023779) (lf 8707655914397899292686) (lf 15504023779) (lf 15504023779))) (node (node (lf 7674638256168252850316) (lf 3342685) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 59927477723149) (lf 126456924340326) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455614601) (lf 109959216758856) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792429613) (lf 8781532965983954173972) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 84122774184073) (lf 85771571781660) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084346957107568115856) (lf 6346382606463792283672) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12396716473473078771784) (lf 129751499767816) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16980549861) (lf 96767761055776) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682645) (lf 878307491057238046) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504349) (lf 7084387479601361141788) (lf 33539064504349) (lf 33539064504349)) (node (lf 14295834777) (lf 103363488743436) (lf 14295834777) (lf 14295834777)) (node (lf 16980385985) (lf 103365904662576) (lf 16980385985) (lf 16980385985)))))) (node (node (node (node (node (lf 155653) (lf 17047486656) (lf 8117450194722365145136) (lf 155653)) (node (lf 121506572181645) (lf 1026927928028200990) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221977645) (lf 9371783744745506291740) (lf 35738221977645) (lf 35738221977645)) (node (lf 117661972889752) (lf 1146892) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 110511187435657) (lf 3391797) (lf 110511187435657) (lf 110511187435657)) (node (lf 123708011454609) (lf 1144021519816441908) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575613) (lf 6862999537914772619308) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 8707709957593427836942) (lf 1876069) (lf 1876069))) (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 103365905588364) (lf 138551552344176) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027399365) (lf 1144030862041284692) (lf 14027399365) (lf 14027399365)) (node (lf 13429788193594314358828) (lf 8117504222524730900500) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 88520954912905) (lf 94567664803884) (lf 88520954912905) (lf 88520954912905)) (node (lf 864788446778294416) (lf 711652311524687896) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912724066449) (lf 96766150443016) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443416757) (lf 103364830920736) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335431) (lf 3195149) (lf 107764756545596) (lf 1335431)) (node (lf 88521357615255) (lf 92368305782824) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 1144000075715772444) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 8117450174931155845132) (lf 1810525) (lf 1810525))) (node (node (lf 95118293082253) (lf 3178813) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745435815) (lf 1008913531800387648) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 810743597954924590) (lf 581699) (lf 581699)) (node (lf 1612349146651181094) (lf 5903651739295679725588) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 83417800140907063963435012) (lf 3309933) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 900805697045331996) (lf 7449600047) (lf 7449600047)) (node (lf 1695949) (lf 5682236760618164142088) (lf 1695949) (lf 1695949)) (node (lf 62129856700463) (lf 8707583863400931000346) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10404369013426366930962) (lf 9664815224) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 516119) (lf 7379562404179991855128) (lf 516119) (lf 516119)) (node (lf 14698602707) (lf 8117504215927661133832) (lf 14698602707) (lf 14698602707)) (node (lf 16980598971) (lf 120957017227296) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221568645) (lf 3375385) (lf 8781587035567761784900) (lf 13221568645)) (node (lf 53328528793629) (lf 1026927928967725100) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697948) (lf 774711502401011752) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139103322218653) (lf 7305577264003856629774) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 7600770206283894702214) (lf 3227975) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879653543) (lf 1135017070347386952) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 900818889037381684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15436906664) (lf 8117288049742616723476) (lf 15436906664) (lf 15436906664))) (node (node (lf 7822230220957683957892) (lf 3506547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1071961176664227982) (lf 1008900884195442732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832771277) (lf 8707529810309797806088) (lf 14832771277) (lf 14832771277)) (node (lf 1657386792662171696) (lf 8117414153830718210074) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 33537051025429) (lf 83570400452632) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120705081) (lf 7379454319987958022172) (lf 8120705081) (lf 8120705081)) (node (lf 117112149942421) (lf 5903624713299868942348) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088509751603462204) (lf 120958896275516) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 10134610055) (lf 3326241) (lf 8781713137456840015942) (lf 10134610055)) (node (lf 106113677910173) (lf 95666840666158) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 8486457129393218813992) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 103363622961166) (lf 15101305041) (lf 15101305041))) (node (node (lf 114908697043081) (lf 3539285) (lf 114908697043081) (lf 114908697043081)) (node (lf 1342130966965354530) (lf 123158389456992) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8486466157489704943750) (lf 9372080998813587701818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 96766955749396) (lf 16846266603) (lf 16846266603))) (node (node (lf 18143619768341) (lf 3473789) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124835161333661736) (lf 109960827371592) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027448519) (lf 8117288043145546956808) (lf 14027448519) (lf 14027448519)) (node (lf 2007157) (lf 107762877497376) (lf 2007157) (lf 2007157))) (node (node (lf 88521223397517) (lf 1008913529384468508) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222637210) (lf 9371720694350722990108) (lf 104466222637210) (lf 104466222637210)) (node (lf 14430036119) (lf 87970325725196) (lf 14430036119) (lf 14430036119)) (node (lf 2089087) (lf 1704016) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 108863462883376) (lf 548871)) (node (lf 8117288054694580748428) (lf 774711504212951080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311917) (lf 900805694897848348) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241869907) (lf 7305703363693911605260) (lf 6241869907) (lf 6241869907))) (node (node (lf 7379454313395251101828) (lf 3522869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8265006124671624773776) (lf 963877535123947578) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557171361) (lf 7822257251347178405932) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603345245797105732) (lf 8781532962685419290638) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 14161191059) (lf 3424613) (lf 14161191059) (lf 14161191059)) (node (lf 129754989961356) (lf 1144052853146370172) (lf 129754989961356) (lf 129754989961356)) (node (lf 13490495625) (lf 123153356292192) (lf 13490495625) (lf 13490495625)) (node (lf 1135037413930598604) (lf 120956211920916) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268876937) (lf 102264246198330) (lf 10268876937) (lf 10268876937)) (node (lf 1387172460663054356) (lf 756688307798474776) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 8265082710607389065360) (lf 8117414143935113560072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307144760) (lf 8117450185926272122912) (lf 206716307144760) (lf 206716307144760)))) (node (node (node (lf 1597587) (lf 3326221) (lf 114361826410556) (lf 1597587)) (node (lf 105014166282383) (lf 1144021519011135528) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138605) (lf 756691606870229022) (lf 106115557138605) (lf 106115557138605)) (node (lf 68725718605909) (lf 8707754992490189996044) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7527046286980976582794) (lf 3408193) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15503515811) (lf 107215269527616) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 900815590502498350) (lf 1630403) (lf 1630403)) (node (lf 15504007367) (lf 7231817312605183361044) (lf 15504007367) (lf 15504007367))) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524477583) (lf 1134992877669023772) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679499) (lf 7231763262812585050120) (lf 1679499) (lf 1679499)) (node (lf 110621361578709332567638062) (lf 108861986488346) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 102815008776339) (lf 139651064135806) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 954846691403137048) (lf 1515687) (lf 1515687)) (node (lf 51132995625029) (lf 120955406614536) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250171) (lf 130852622024736) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1105927) (lf 3490073) (lf 129755526299716) (lf 1105927)) (node (lf 35736342732825) (lf 107213927415852) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 783718701655769128) (lf 4362592315) (lf 4362592315)) (node (lf 9298167940976811344028) (lf 8707529813608332689422) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 79724190736521) (lf 3244363) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524425) (lf 1026937276360065108) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 9298059835337991585850) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 96766955749396) (lf 1925227) (lf 1925227))) (node (node (lf 5838659603) (lf 3408249) (lf 5838659603) (lf 5838659603)) (node (lf 62125695688749) (lf 1135001673762045996) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906480325) (lf 6936669400828223897608) (lf 15906480325) (lf 15906480325)) (node (lf 958547) (lf 107762474844186) (lf 958547) (lf 958547))) (node (node (lf 51131384569883) (lf 878288799225069596) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 756690506821730332) (lf 12953526453) (lf 12953526453)) (node (lf 16443416773) (lf 8117234002149041668108) (lf 16443416773) (lf 16443416773)) (node (lf 139105067180253) (lf 108864805060676) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 8781713142954398154832) (lf 13356032135)) (node (lf 123705863954585) (lf 1144021519413788718) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 9371900844932887904296) (lf 17114325179) (lf 17114325179)) (node (lf 15101206689) (lf 120955809267726) (lf 15101206689) (lf 15101206689))) (node (node (lf 97317584773257) (lf 3473751) (lf 97317584773257) (lf 97317584773257)) (node (lf 7315267629) (lf 125357412712548) (lf 7315267629) (lf 7315267629)) (node (lf 44535120453641) (lf 8486403099391829803072) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722712165) (lf 103364025614356) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 31338296188949) (lf 3408255) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751783081) (lf 1008923973939626070) (lf 106114751783081) (lf 106114751783081)) (node (lf 13893165199) (lf 96766150443016) (lf 13893165199) (lf 13893165199)) (node (lf 8121131061) (lf 1310752) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386186389) (lf 107212853608476) (lf 103914386186389) (lf 103914386186389)) (node (lf 137451705688218) (lf 783712104586002460) (lf 137451705688218) (lf 137451705688218)) (node (lf 14430150857) (lf 7305631306099873546252) (lf 14430150857) (lf 14430150857)) (node (lf 17114816751) (lf 129757136912476) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 120958090969136) (lf 9518817198302440767492)) (node (lf 8117414157133615890572) (lf 878300894658461736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570810909) (lf 9298113862040845713436) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255135771) (lf 7231970430594467725324) (lf 8255135771) (lf 8255135771))) (node (node (lf 1155211) (lf 3473719) (lf 1155211) (lf 1155211)) (node (lf 811043) (lf 107214866874426) (lf 811043) (lf 811043)) (node (lf 12953559201) (lf 900814490990870572) (lf 12953559201) (lf 12953559201)) (node (lf 16443613413) (lf 114358739402766) (lf 16443613413) (lf 16443613413))) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 864774701003046936) (lf 7449485359) (lf 7449485359)) (node (lf 1646729) (lf 1144052852273938544) (lf 1646729) (lf 1646729)) (node (lf 9298226494919463764140) (lf 130851816718356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416458905) (lf 116561319952468) (lf 12416458905) (lf 12416458905)) (node (lf 134153036562613) (lf 6641611576436974796824) (lf 134153036562613) (lf 134153036562613)) (node (lf 1008921229187940496) (lf 7305793433487435923464) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389615723) (lf 7674737335355692335136) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 872488965) (lf 3260687) (lf 129754989428796) (lf 872488965)) (node (lf 720663361889681550) (lf 878304193461829676) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139101174472877) (lf 8265042151815214858270) (lf 139101174472877) (lf 139101174472877)) (node (lf 68725987057693) (lf 8707854071681992327180) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1216014782356905990) (lf 3547567) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1384489) (lf 954873081494143048) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 1008901982096457774) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 8707556838504631844884) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108525703317) (lf 3441009) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403519221903) (lf 900812294115098664) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695883) (lf 5682263782215928414216) (lf 1695883) (lf 1695883)) (node (lf 1076488969238724782) (lf 130852219371546) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 8043618171440365453450) (lf 878300893584719896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1368215) (lf 6198817663272125448220) (lf 1368215) (lf 1368215)) (node (lf 64327135043605) (lf 130851011411976) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732019293) (lf 108863462883376) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4764803079) (lf 3244315) (lf 114362497499206) (lf 4764803079)) (node (lf 10625612834976808796184) (lf 878304193596047406) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341807) (lf 7822257249148155150376) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 84671925010446) (lf 1843297) (lf 1843297))) (node (node (lf 88520417992841) (lf 3178833) (lf 88520417992841) (lf 88520417992841)) (node (lf 7181033517) (lf 1135023667417153620) (lf 7181033517) (lf 7181033517)) (node (lf 98531217785703672605851654) (lf 9371900854828492554298) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893035) (lf 114359142055956) (lf 893035) (lf 893035))) (node (node (lf 14429659287) (lf 3506553) (lf 14429659287) (lf 14429659287)) (node (lf 35737416605737) (lf 837768496401563700) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480269) (lf 8707556831907562078216) (lf 15906480269) (lf 15906480269)) (node (lf 1666398940121808978) (lf 8707800036183045177370) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 33537319477261) (lf 878300893853155356) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 6420241642551826022428) (lf 12953526425) (lf 12953526425)) (node (lf 121510330671253) (lf 6493947545257412608012) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549821) (lf 129755526299716) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9740205143286557491204) (lf 3309867) (lf 130857722298476) (lf 9740205143286557491204)) (node (lf 88521223381137) (lf 954870335466537012) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581121) (lf 1144006672785539112) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 7231916388498450808846) (lf 6913040483) (lf 6913040483))) (node (node (lf 6493974569610265067656) (lf 3195229) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 33538393350157) (lf 1135032463510175844) (lf 33538393350157) (lf 33538393350157)) (node (lf 110514274869385) (lf 954873079682203720) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930661) (lf 8117450179329202356244) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318390276241) (lf 1135030261064368224) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412361) (lf 114358336749576) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564565) (lf 7231916398394055458848) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719730843) (lf 878296495940796446) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 7084360458003596869660) (lf 35738222026781) (lf 35738222026781)) (node (lf 14430052505) (lf 8707583855704349605900) (lf 14430052505) (lf 14430052505)) (node (lf 17114833121) (lf 130857722298476) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 130853695766576) (lf 1335429)) (node (lf 34636831121423) (lf 954870334661230632) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187757) (lf 85769960947740) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832853147) (lf 8707709956493916209164) (lf 14832853147) (lf 14832853147))) (node (node (lf 147336437276676) (lf 3391803) (lf 147336437276676) (lf 147336437276676)) (node (lf 3154452519) (lf 1144021520219095098) (lf 3154452519) (lf 3154452519)) (node (lf 12953460897) (lf 94566053969964) (lf 12953460897) (lf 12953460897)) (node (lf 1099008066820260036) (lf 8781641049076476379150) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 29139004497941) (lf 3178861) (lf 29139004497941) (lf 29139004497941)) (node (lf 61026184060943) (lf 774704907478728732) (lf 61026184060943) (lf 61026184060943)) (node (lf 745539) (lf 8117197971152999383048) (lf 745539) (lf 745539)) (node (lf 62129856929839) (lf 7231844337501482516506) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 32437673631771) (lf 125353990381668) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 7379508360984463310872) (lf 516153) (lf 516153)) (node (lf 6107619411) (lf 8781532959386884407304) (lf 6107619411) (lf 6107619411)) (node (lf 8523833403) (lf 8781541979780278698016) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3195157) (lf 108864805060676) (lf 4630618117)) (node (lf 855771350710796430) (lf 954870334929666092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971869) (lf 6420241649148895789096) (lf 139100905971869) (lf 139100905971869)) (node (lf 12839492372788973043740) (lf 8781713105571002810380) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 96216999387271) (lf 3260741) (lf 96216999387271) (lf 96216999387271)) (node (lf 1333091880732508168) (lf 1026930679290298440) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 11953940559313576148996) (lf 9372080992216517935150) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504023721) (lf 6936696429023057936404) (lf 15504023721) (lf 15504023721))) (node (node (lf 6641530511650192507012) (lf 3359091) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1071961176731410598) (lf 837764098355052588) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794187) (lf 6936642379230459625480) (lf 1794187) (lf 1794187)) (node (lf 62129856946225) (lf 96767358402586) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18143888236557) (lf 954870333587488792) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639449) (lf 6346436651858344083484) (lf 3825639449) (lf 3825639449)) (node (lf 14295916741) (lf 7305550241306580729868) (lf 14295916741) (lf 14295916741)) (node (lf 14020088513050675347548) (lf 129754184122416) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 8707854103567829532742) (lf 9597689991)) (node (lf 10625756967207516225560) (lf 1008913530592428078) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341871) (lf 7379562412976084877352) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323032608) (lf 8117288046444081840142) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 114909770817679) (lf 3342673) (lf 114909770817679) (lf 114909770817679)) (node (lf 7181131811) (lf 117660831383638) (lf 7181131811) (lf 7181131811)) (node (lf 8486466157489772093634) (lf 1135009369001164858) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876643) (lf 130851816718356) (lf 876643) (lf 876643))) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (node (lf 11215908654132681343016) (lf 900822189719748666) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436465167) (lf 6936696422425988169736) (lf 5436465167) (lf 5436465167)) (node (lf 2056419) (lf 129752707727386) (lf 2056419) (lf 2056419))) (node (node (lf 51129237020685) (lf 900805696709787676) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124059) (lf 8486276978811053899804) (lf 4094124059) (lf 4094124059)) (node (lf 1761367) (lf 7674539165976971395084) (lf 1761367) (lf 1761367)) (node (lf 139104664527069) (lf 1622086) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 92919001325703) (lf 3244337) (lf 92919001325703) (lf 92919001325703)) (node (lf 123708011454621) (lf 1035935128759353396) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806208975238779502624) (lf 7379481350381815316524) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15772459235) (lf 8781442890692871716878) (lf 15772459235) (lf 15772459235))) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915728511117) (lf 126456924405862) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646791) (lf 1135017065582559304) (lf 1646791) (lf 1646791)) (node (lf 13429788193594314408036) (lf 8117459186528457113620) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268893333) (lf 107212853870620) (lf 10268893333) (lf 10268893333)) (node (lf 864788446912544936) (lf 7379400274593406222360) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513262256791076936) (lf 130851011411976) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549845) (lf 8707655924293503942688) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914654638221) (lf 900827138461597726) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 7822257242551085383708) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101141145) (lf 107761535320076) (lf 15101141145) (lf 15101141145)) (node (lf 17047716064) (lf 8707709976285125509168) (lf 17047716064) (lf 17047716064)))))) (node (node (node (node (node (lf 286725) (lf 16913268928) (lf 107763951239216) (lf 286725)) (node (lf 121508719730837) (lf 107212987826206) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221977629) (lf 7379562406379015110684) (lf 35738221977629) (lf 35738221977629)) (node (lf 123159665246360) (lf 129751768203276) (lf 123159665246360) (lf 123159665246360))) (node (node (lf 110512261177481) (lf 3424565) (lf 110512261177481) (lf 110512261177481)) (node (lf 7084274890716363292816) (lf 878307492936286266) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691323553) (lf 7084360466799689891884) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520133) (lf 8117450176030667472910) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 10109185061857406386195) (lf 3309923) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 129754989985965) (lf 139651063988336) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912455598217) (lf 1135023662652391508) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900350637) (lf 114359142055956) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 101715631349909) (lf 107213927612460) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 711652312061558808) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 8707655911099364409352) (lf 123709085556881) (lf 123709085556881)) (node (lf 1135041811574325428) (lf 8707709967489032486944) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1597575) (lf 3244301) (lf 8707746011679214305340) (lf 1597575)) (node (lf 88521357615247) (lf 107213658914856) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399599773) (lf 9372080982320913285148) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555817045) (lf 107761535320076) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 6346382602072256233604) (lf 3195197) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11342766215) (lf 1026926277485690944) (lf 11342766215) (lf 11342766215)) (node (lf 680003) (lf 9297996778346138517550) (lf 680003) (lf 680003)) (node (lf 1612345298024710182) (lf 84672327663636) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 83418980732527781374738436) (lf 3342701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468943) (lf 954848892573876252) (lf 7449468943) (lf 7449468943)) (node (lf 1679555) (lf 78074452492296) (lf 1679555) (lf 1679555)) (node (lf 69826438291503) (lf 96767358402586) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 87421711769747) (lf 13087408248) (lf 87421711769747) (lf 87421711769747)) (node (lf 319511) (lf 8265006119719660945432) (lf 319511) (lf 319511)) (node (lf 14430134419) (lf 114358336749576) (lf 14430134419) (lf 14430134419)) (node (lf 17114816747) (lf 8707854082677108604960) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 120959433146436) (lf 10000375941)) (node (lf 35736342749209) (lf 1035935128222482476) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401632412) (lf 7379481348182792060968) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139103053717661) (lf 7674512145478718750734) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 7600842263877932630150) (lf 3342663) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11342766217) (lf 1144024269602144328) (lf 11342766217) (lf 11342766217)) (node (lf 8412634141899923931268) (lf 1008905280094470196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 126459139653800) (lf 87970862596116) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 7822230220957885309060) (lf 3539315) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 1026915282704957484) (lf 1450033) (lf 1450033)) (node (lf 15906513101) (lf 8781316786604770230280) (lf 15906513101) (lf 15906513101)) (node (lf 1657386792661942320) (lf 8707709964190497603610) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 51129237069845) (lf 107212585173016) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825541145) (lf 7822176177757792567324) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 81373255860236) (lf 14832804037) (lf 14832804037)) (node (lf 16980599021) (lf 1540156) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11208351879) (lf 3375401) (lf 8707854109065387671632) (lf 11208351879)) (node (lf 123705863954589) (lf 107214061568046) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 954855487496159272) (lf 17114341567) (lf 17114341567)) (node (lf 123709890896033) (lf 107761669537806) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 97317584773261) (lf 3359063) (lf 97317584773261) (lf 97317584773261)) (node (lf 1417261) (lf 123158389522528) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 16040943843) (lf 8707655917696434176020) (lf 16040943843) (lf 16040943843))) (node (node (lf 13745439023113) (lf 3539325) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526761) (lf 1135017066924834888) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040730831) (lf 87970057289736) (lf 16040730831) (lf 16040730831)) (node (lf 8389599349) (lf 108862389141536) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914654638235) (lf 1026906486276390940) (lf 103914654638235) (lf 103914654638235)) (node (lf 137451705696443) (lf 6641611578635998052380) (lf 137451705696443) (lf 137451705696443)) (node (lf 118211661586583) (lf 6493974566855176880140) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832075838) (lf 129756331606096) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 8707755012281399296048) (lf 286739)) (node (lf 8117414157133615939732) (lf 878296496611885096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311901) (lf 900805695434719260) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255152219) (lf 8117360102938608271372) (lf 8255152219) (lf 8255152219))) (node (node (lf 7379454317793297612932) (lf 3359031) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8265006124671624741008) (lf 1008913531397734458) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953559225) (lf 9297996777246626889772) (lf 12953559225) (lf 12953559225)) (node (lf 15906676963) (lf 108861181181966) (lf 15906676963) (lf 15906676963))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877965025420) (lf 1144052856904466556) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712329) (lf 1135033558257041510) (lf 1712329) (lf 1712329)) (node (lf 1135037413930598572) (lf 8707854076080038838292) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416393365) (lf 107214867136570) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447573) (lf 6420241640352802766872) (lf 103916265447573) (lf 103916265447573)) (node (lf 941365585509941392) (lf 103363220307976) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25233924152) (lf 107762877497376) (lf 25233924152) (lf 25233924152)))) (node (node (node (lf 1597603) (lf 3162383) (lf 120958896275516) (lf 1597603)) (node (lf 87421577519247) (lf 783720902490964012) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 9297915704756752678942) (lf 106115557138589) (lf 106115557138589)) (node (lf 51133398294557) (lf 8781541968785162420236) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 7527046286980775231620) (lf 3440961) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745419399) (lf 107215269593152) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 900815591039369262) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 7674539170375017906196) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525670547) (lf 3309935) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403519221927) (lf 756691608480841758) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695939) (lf 8117206978352254140424) (lf 1695939) (lf 1695939)) (node (lf 140203773452463) (lf 120956614574106) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6862900449933387776138) (lf 878287699444989976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515671) (lf 1008889886931681304) (lf 1515671) (lf 1515671)) (node (lf 46734814781461) (lf 8707854069482969071624) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 8781713116566119088160) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 130855037943876) (lf 1006706695)) (node (lf 53328528777241) (lf 1135014320024813612) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592303) (lf 9297942731852075089960) (lf 4362592303) (lf 4362592303)) (node (lf 9298167940976811278492) (lf 84671925010446) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 88520417992845) (lf 3260747) (lf 88520417992845) (lf 88520417992845)) (node (lf 828759099802173576) (lf 116561319690324) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 56630687899719) (lf 954865383100809274) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 103364025614356) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838725143) (lf 3424633) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622121) (lf 1144008873016803372) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758931085) (lf 7231817306008113594376) (lf 13758931085) (lf 13758931085)) (node (lf 1007715) (lf 8707745992987516633114) (lf 1007715) (lf 1007715))) (node (node (lf 18143888187405) (lf 878294296783290396) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 756690507358601244) (lf 12416622761) (lf 12416622761)) (node (lf 14295802005) (lf 81373255860236) (lf 14295802005) (lf 14295802005)) (node (lf 139105067180221) (lf 114362363281476) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1122313) (lf 3506473) (lf 129757136912476) (lf 1122313)) (node (lf 106113677910161) (lf 878304193998700596) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819226783) (lf 1008898683024703528) (lf 12819226783) (lf 12819226783)) (node (lf 1843361) (lf 1163278) (lf 1843361) (lf 1843361))) (node (node (lf 114909770817673) (lf 3490135) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094009357) (lf 125353654681700) (lf 4094009357) (lf 4094009357)) (node (lf 44535120437257) (lf 900825486107148352) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 8707709960891962720276) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 31337759285257) (lf 3441023) (lf 31337759285257) (lf 31337759285257)) (node (lf 97318524493969) (lf 1035951069262037088) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040714383) (lf 103363220307976) (lf 16040714383) (lf 16040714383)) (node (lf 8389566565) (lf 129753110380576) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506572230805) (lf 107212853674012) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 783712105122873372) (lf 1548349) (lf 1548349)) (node (lf 14430150809) (lf 7674566187574735667212) (lf 14430150809) (lf 14430150809)) (node (lf 17114816703) (lf 130856648556636) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8707854091473201627184) (lf 1106053)) (node (lf 1302559) (lf 878304193193394216) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 1008892085954936860) (lf 68723570745373) (lf 68723570745373)) (node (lf 12765696388745191374874) (lf 7305757406889440149516) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 1171595) (lf 3506487) (lf 1171595) (lf 1171595)) (node (lf 15235080355) (lf 107214866939962) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 954857687056285740) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676933) (lf 8707800029585975410702) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944596496403) (lf 3424615) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941189316623) (lf 83572548304920) (lf 26941189316623) (lf 26941189316623)) (node (lf 647235) (lf 1144052852273938552) (lf 647235) (lf 647235)) (node (lf 1135037413527748780) (lf 8781713109969049321492) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12416393353) (lf 117660831580246) (lf 12416393353) (lf 12416393353)) (node (lf 1098981675520925844) (lf 7379481339386699038744) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1728595) (lf 8117450172732132589576) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 8117459193125526880288) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 130854501072956) (lf 1409359877)) (node (lf 855771900802187414) (lf 878307491996762156) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472861) (lf 900806794409476126) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718556701) (lf 8781641047976964751372) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1216014783430647814) (lf 3178821) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 26940786663433) (lf 954873085252239432) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042021381) (lf 9298194936729743179822) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143297191) (lf 8781343814799604269076) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190661) (lf 3457393) (lf 99516071190661) (lf 99516071190661)) (node (lf 131403384938639) (lf 1008898685172187176) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794243) (lf 5903624711100845686792) (lf 1794243) (lf 1794243)) (node (lf 1144045712696787118) (lf 6936768489915630878746) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 8043618172539877081226) (lf 878304192119652376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104465954029718) (lf 7379409283991684235292) (lf 104465954029718) (lf 104465954029718)) (node (lf 12544308438262509879364) (lf 8781713103371979554824) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727731888189) (lf 114361021104176) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1543626759) (lf 3277083) (lf 8707800060372300988486) (lf 1543626759)) (node (lf 10625756950164884652056) (lf 878307492130979886) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 837761897184313384) (lf 4228341791) (lf 4228341791)) (node (lf 53332555735073) (lf 8707556835206096961550) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 97316511015049) (lf 3211601) (lf 97316511015049) (lf 97316511015049)) (node (lf 3959791651) (lf 1144030866671910996) (lf 3959791651) (lf 3959791651)) (node (lf 98531217821732469624815622) (lf 1035930176930496570) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960547) (lf 120956211920916) (lf 7449960547) (lf 7449960547))) (node (node (lf 10671546515) (lf 3539321) (lf 10671546515) (lf 10671546515)) (node (lf 62125695672361) (lf 864790094165835828) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 8781343808202534502408) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 120956614574106) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521677) (lf 837755301926486044) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416524441) (lf 6641602571436743295004) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206549) (lf 6936669403027247153164) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980484317) (lf 130855037943876) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 9740205152082650513412) (lf 3326251) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106113677893785) (lf 1008913530995081268) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221944865) (lf 9372080988917983051816) (lf 35738221944865) (lf 35738221944865)) (node (lf 7181475939) (lf 8117360104038119899150) (lf 7181475939) (lf 7181475939))) (node (node (lf 7674566190327676371080) (lf 3277149) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 59927477755949) (lf 1144039659006836836) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027399367) (lf 1008916275210747976) (lf 14027399367) (lf 14027399367)) (node (lf 62129722662957) (lf 107762072190996) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10330428900450345598984) (lf 83572548526104) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766673) (lf 1135033559599251558) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192783) (lf 120955406614536) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852564533) (lf 7305703374689027883040) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521223348365) (lf 878300893987373086) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 7379508363183486566428) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101239497) (lf 8781370831999322030092) (lf 15101239497) (lf 15101239497)) (node (lf 17114833089) (lf 7305757426680649449520) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 8781713125362212110384) (lf 1597573)) (node (lf 17044242358287) (lf 1008913530189774888) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187741) (lf 1134992876326748188) (lf 106115557187741) (lf 106115557187741)) (node (lf 14698569883) (lf 8781496932788888633356) (lf 14698569883) (lf 14698569883))) (node (node (lf 147337511018500) (lf 3440955) (lf 147337511018500) (lf 147337511018500)) (node (lf 6912548903) (lf 900827140743299136) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 9372080991117006307372) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 129751902421006) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 3195245) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154436111) (lf 783712106733486108) (lf 3154436111) (lf 3154436111)) (node (lf 876611) (lf 76974940848136) (lf 876611) (lf 876611)) (node (lf 69826572574823) (lf 7674566195271317061658) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10404224882845128286226) (lf 125357412974692) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 466983) (lf 8264952076524132401176) (lf 466983) (lf 466983)) (node (lf 14430150867) (lf 7674737322161552801800) (lf 14430150867) (lf 14430150867)) (node (lf 17114833147) (lf 8117504229121800667168) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 8707755023276515573828) (lf 4630683653)) (node (lf 1318945) (lf 963877534184423468) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 7084324435803647606824) (lf 139100905906333) (lf 139100905906333)) (node (lf 12839492374438441811996) (lf 5903624714399380570126) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 96217938927759) (lf 3342661) (lf 96217938927759) (lf 96217938927759)) (node (lf 1333096278779019272) (lf 1035937878545055816) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 11953940565910645915652) (lf 7084387492795500675124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503794345) (lf 7231844334202947633172) (lf 15503794345) (lf 15503794345))) (node (node (lf 7822122132367603810436) (lf 3391859) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1071953480082833550) (lf 864785696119324716) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1925259) (lf 7674512142180183867400) (lf 1925259) (lf 1925259)) (node (lf 62129856716849) (lf 8707655920994969059354) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 33537319477275) (lf 1008913529116033048) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639541) (lf 6420223628153316507676) (lf 8120639541) (lf 8120639541)) (node (lf 14295916693) (lf 78074720927756) (lf 14295916693) (lf 14295916693)) (node (lf 14020088513050675347516) (lf 130853695766576) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 8781641079862801956934) (lf 10134560903)) (node (lf 10625756967207516209176) (lf 1026916381881040942) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341855) (lf 8265042157312772997160) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 87970459942926) (lf 15101305041) (lf 15101305041))) (node (node (lf 114910844559503) (lf 3391829) (lf 114910844559503) (lf 114910844559503)) (node (lf 1342104577880981538) (lf 1135024766928781398) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7896134315035445444742) (lf 1144016568390123578) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007723) (lf 6936768486617095995412) (lf 1007723) (lf 1007723))) (node (node (lf 14429642887) (lf 3391869) (lf 14429642887) (lf 14429642887)) (node (lf 11216124826914795126824) (lf 1026922979286351930) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 7449731143) (lf 7231844327605877866504) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 130852219371546) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569877) (lf 900827138327379996) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104751533025091610) (lf 774704905331245084) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 188022327492630) (lf 8117261023746805940236) (lf 188022327492630) (lf 188022327492630)) (node (lf 139104664527037) (lf 129755660517446) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 92919001325701) (lf 3309873) (lf 92919001325701) (lf 92919001325701)) (node (lf 106113677861009) (lf 107214464221236) (lf 106113677861009) (lf 106113677861009)) (node (lf 11806208975238511067168) (lf 8264925065921484406828) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15369789603) (lf 7305757407988951777294) (lf 15369789603) (lf 15369789603))) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130304812916909) (lf 1135033563021803622) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512009) (lf 1035944470581657684) (lf 13490512009) (lf 13490512009)) (node (lf 13429734148749317144620) (lf 108861583835156) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 88520954929289) (lf 86871083409438) (lf 88520954929289) (lf 88520954929289)) (node (lf 797232803100295312) (lf 6198817661073102192664) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1513271052884099144) (lf 7231916385199915925512) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16980549813) (lf 8781442900588476366880) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682637) (lf 954870333990141982) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 837755300114546716) (lf 33539064438813) (lf 33539064438813)) (node (lf 123159665344712) (lf 108861046964236) (lf 123159665344712) (lf 123159665344712)) (node (lf 17047716032) (lf 8781496952580097933360) (lf 17047716032) (lf 17047716032)))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 8707746005082144538672) (lf 155655)) (node (lf 121508719730829) (lf 107212987891742) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 864776897878818844) (lf 68723839311925) (lf 68723839311925)) (node (lf 123159531028632) (lf 130851279847436) (lf 123159531028632) (lf 123159531028632))) (node (node (lf 6198790635083801870468) (lf 3473717) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8264866511433774596240) (lf 900827140340645946) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575601) (lf 810742498443296812) (lf 12953575601) (lf 12953575601)) (node (lf 64328745918533) (lf 107761669537806) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (node (lf 129754184654988) (lf 138551552344184) (lf 129754184654988) (lf 129754184654988)) (node (lf 1646789) (lf 1144030862041350228) (lf 1646789) (lf 1646789)) (node (lf 139104127590573) (lf 8707800032884510294036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780629) (lf 107214061830190) (lf 10805780629) (lf 10805780629)) (node (lf 1387172460931514421) (lf 6346436649659320827928) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 123709085524113) (lf 8781442887394336833544) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924212) (lf 8781496943784004911136) (lf 25233924212) (lf 25233924212)))) (node (node (node (lf 1204363) (lf 3260685) (lf 8117459208518689669180) (lf 1204363)) (node (lf 105014166282395) (lf 107213658980392) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021037) (lf 7379454321087469649950) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057755) (lf 8707745985290935238668) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 7526974222789667537028) (lf 3350935) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15503532199) (lf 1026927930309902400) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 7379562416274619760686) (lf 811075) (lf 811075)) (node (lf 1612349146650951718) (lf 6493947549655459119124) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 83418980840616371454885892) (lf 3162479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 61026049777679) (lf 1008892088102420508) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794253) (lf 6493893499862860808200) (lf 1794253) (lf 1794253)) (node (lf 110621361578709332567834702) (lf 103364428267546) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 102815008792731) (lf 138548129915004) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103722518) (lf 8265042148516679974936) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 8043744303020015894674) (lf 8707800026287440527368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816731) (lf 8781641058972081029152) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 8707854102468317904964) (lf 13221601413)) (node (lf 53328528793625) (lf 94567329038380) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 7822203205952626606120) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298167940976811344076) (lf 8117234003248553295886) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 7600842271574581174410) (lf 3162443) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416589993) (lf 1008922877850550356) (lf 12416589993) (lf 12416589993)) (node (lf 8412670170696942895236) (lf 7379562422871689527354) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15436677288) (lf 8707583860102396117012) (lf 15436677288) (lf 15436677288))) (node (node (lf 2080579607) (lf 3252619) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 94567664582700) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432077) (lf 84671522357256) (lf 14027432077) (lf 14027432077)) (node (lf 1657386792527724592) (lf 8781496940485470027802) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 33537051025421) (lf 107212585238552) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639529) (lf 8264898035527627112476) (lf 8120639529) (lf 8120639529)) (node (lf 16443482325) (lf 6936642381429482881036) (lf 16443482325) (lf 16443482325)) (node (lf 16980599005) (lf 129754989428796) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13355835527) (lf 3408169) (lf 129756331606096) (lf 13355835527)) (node (lf 88521357598865) (lf 107214061633582) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819325103) (lf 954855488033030184) (lf 12819325103) (lf 12819325103)) (node (lf 15101304993) (lf 108861181181966) (lf 15101304993) (lf 15101304993))) (node (node (lf 114909770817677) (lf 3408215) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094042157) (lf 1135030264486920288) (lf 4094042157) (lf 4094042157)) (node (lf 44535120453701) (lf 8265042170506912530496) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846282987) (lf 7305757411287486660628) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143619768329) (lf 3359103) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783085) (lf 1008922874427998292) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448463) (lf 8707583853505326350344) (lf 14027448463) (lf 14027448463)) (node (lf 8121131109) (lf 114359947362336) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506840682651) (lf 1026927927893983260) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004373065261210) (lf 7084333436405832597532) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 118211594469526) (lf 6936696424625011425292) (lf 118211594469526) (lf 118211594469526)) (node (lf 210015244730430) (lf 130855843250256) (lf 210015244730430) (lf 210015244730430))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 8781541988576371720240) (lf 548883)) (node (lf 8117414157133615939724) (lf 783718703467708456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33538661785629) (lf 954848890426392604) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241869851) (lf 96766418878476) (lf 6241869851) (lf 6241869851))) (node (node (lf 7379454317793767399558) (lf 3408183) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8265006124671490523280) (lf 1026922978950807610) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557105825) (lf 7379562415175108132908) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789637) (lf 8707754993589701623822) (lf 15369789637) (lf 15369789637))) (node (node (lf 14161240211) (lf 3539301) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 756688309945958424) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 138546787582064) (lf 14027399305) (lf 14027399305)) (node (lf 1067481769849749676) (lf 8781641052375011262484) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715631349897) (lf 107215269789760) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702859460757) (lf 7084324427007554584600) (lf 134702859460757) (lf 134702859460757)) (node (lf 1008921229322190992) (lf 8707709954294892953608) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 8707745996286051516448) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 8707854098070271393852) (lf 7158066364012550996100)) (node (lf 105014032031887) (lf 878297596391964716) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 8264952079822667284510) (lf 139101174472885) (lf 139101174472885)) (node (lf 68725987057749) (lf 114358605185036) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1171471) (lf 3473729) (lf 1171471) (lf 1171471)) (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 954858786567913518) (lf 1859779) (lf 1859779)) (node (lf 16040911015) (lf 8117261028144852451348) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657349) (lf 3342703) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015240155279) (lf 864777999537930270) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794255) (lf 78074452492296) (lf 1794255) (lf 1794255)) (node (lf 1144045712696983758) (lf 1261594) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 8043492070650799079562) (lf 878296495538143256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564839) (lf 1008889887468552216) (lf 1564839) (lf 1564839)) (node (lf 64327672045637) (lf 8781641045777941495816) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372081034554964132026) (lf 103365904662576) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1543577607) (lf 3162395) (lf 8781713136357328388164) (lf 1543577607)) (node (lf 53330676293661) (lf 1144021519279570988) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 7084360464600666636328) (lf 4362592287) (lf 4362592287)) (node (lf 9298154428528259072156) (lf 7231817309306648477710) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 97316511015053) (lf 3293515) (lf 97316511015053) (lf 97316511015053)) (node (lf 3154485283) (lf 116561319755860) (lf 3154485283) (lf 3154485283)) (node (lf 98531217821735768226848834) (lf 954865383637680186) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742819) (lf 107762072190996) (lf 7315742819) (lf 7315742819))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688745) (lf 900815592649981998) (lf 62125695688745) (lf 62125695688745)) (node (lf 15906611405) (lf 7674539163777948139528) (lf 15906611405) (lf 15906611405)) (node (lf 1007699) (lf 108861986488346) (lf 1007699) (lf 1007699))) (node (node (lf 33537319477269) (lf 878296495806578716) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 9297915703657241051164) (lf 12416622745) (lf 12416622745)) (node (lf 16443416725) (lf 5903651734897633214476) (lf 16443416725) (lf 16443416725)) (node (lf 16980549869) (lf 120959433146436) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 130856648556636) (lf 40134926082057)) (node (lf 123705863954577) (lf 878307492533633076) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325167) (lf 9298194933431208296488) (lf 17114325167) (lf 17114325167)) (node (lf 15101206689) (lf 129751902421006) (lf 15101206689) (lf 15101206689))) (node (node (lf 114910844559497) (lf 3539287) (lf 114910844559497) (lf 114910844559497)) (node (lf 7315365933) (lf 125357412778084) (lf 7315365933) (lf 7315365933)) (node (lf 13490512069) (lf 900825486644019264) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478821) (lf 8781496937186935144468) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 31338296188937) (lf 3473791) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783057) (lf 123154966904928) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071971074416623758) (lf 107761266884616) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566549) (lf 130852622024736) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914386186381) (lf 1135014318951071772) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 9297942725255005323292) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101255881) (lf 8117288045344570212364) (lf 15101255881) (lf 15101255881)) (node (lf 17114718399) (lf 1933420) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8781641067768174051376) (lf 1138821)) (node (lf 18144022454287) (lf 878307491728326696) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919622172) (lf 1035913684256079900) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14832853203) (lf 8117414146134136815628) (lf 14832853203) (lf 14832853203))) (node (node (lf 1269899) (lf 3522871) (lf 1269899) (lf 1269899)) (node (lf 15167963299) (lf 1135009370007896122) (lf 15167963299) (lf 15167963299)) (node (lf 12953526449) (lf 9371900847131911159852) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 120955809267726) (lf 16443547845) (lf 16443547845))) (node (node (lf 46730922074131) (lf 3457383) (lf 46730922074131) (lf 46730922074131)) (node (lf 61026184060967) (lf 83572548370456) (lf 61026184060967) (lf 61026184060967)) (node (lf 745551) (lf 76974940848136) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 87971265249306) (lf 1957999) (lf 1957999))) (node (node (lf 6789122479188201341064) (lf 123154967126112) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134152768102548) (lf 783709905562746904) (lf 134152768102548) (lf 134152768102548)) (node (lf 5839167571) (lf 107761266884616) (lf 5839167571) (lf 5839167571)) (node (lf 8389615675) (lf 108862389141536) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 8781713131959281877052) (lf 4630585349)) (node (lf 855771900802187406) (lf 900827139401121836) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103915996946589) (lf 1008893185466564638) (lf 103915996946589) (lf 103915996946589)) (node (lf 12839366271999406669852) (lf 129751768203276) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 1216014783430770703) (lf 3195205) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 31339370061833) (lf 963880284506996808) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565910847266882) (lf 95665565597742) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1071983720075411622) (lf 87970862596116) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458745999) (lf 783720902826508332) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315)) (node (lf 1144045712428351662) (lf 7231916395095520575514) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1286173) (lf 878307490654584856) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 8264852999531353325596) (lf 4362543157) (lf 4362543157)) (node (lf 12544308438262509879316) (lf 78074720927756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329366109) (lf 120958090969136) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2617368583) (lf 3293467) (lf 8781587036667273412678) (lf 2617368583)) (node (lf 87046201075363972919820312) (lf 900827139535339566) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523341883) (lf 837761897721184296) (lf 8523341883) (lf 8523341883)) (node (lf 193520556802080) (lf 87970459942926) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 114908697059465) (lf 3244369) (lf 114908697059465) (lf 114908697059465)) (node (lf 7181017123) (lf 1026938375871692886) (lf 7181017123) (lf 7181017123)) (node (lf 98531217821735768159698950) (lf 9298194943326812946490) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255299691) (lf 1212436) (lf 8255299691) (lf 8255299691))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446957) (lf 1008905282241953844) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 87970057289736) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 8707854079378573721626) (lf 2007267) (lf 2007267))) (node (node (lf 51131384602653) (lf 878304192388087836) (lf 51131384602653) (lf 51131384602653)) (node (lf 864792845361676440) (lf 6862963500321660567580) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 134704470204565) (lf 7231817308207136849932) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980484285) (lf 114362497499206) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 9740205152083657170950) (lf 3178801) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 106113677893777) (lf 1026919680415924276) (lf 106113677893777) (lf 106113677893777)) (node (lf 11806208975238779568176) (lf 6641611587432091074604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106993846205060452603936802) (lf 96766553096206) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 7674638247921714299016) (lf 3293533) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 59926672416781) (lf 1144039662764933220) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399367) (lf 1035937872975020104) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930605) (lf 8707745989688981749780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88520954929301) (lf 107212585435160) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751733905) (lf 6198808653873847435288) (lf 106114751733905) (lf 106114751733905)) (node (lf 62128917192777) (lf 1114120) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852433461) (lf 8117360113933724549152) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914654638229) (lf 878304192522305566) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504365) (lf 810733702350274588) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101239449) (lf 96766418878476) (lf 15101239449) (lf 15101239449)) (node (lf 17114603713) (lf 8117414165925346115632) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 7305793462074738245692) (lf 1138823)) (node (lf 34636696870927) (lf 1026913083346157608) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472891) (lf 1144000075715706908) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846119067) (lf 7305793435686459179020) (lf 16846119067) (lf 16846119067))) (node (node (lf 147337511141389) (lf 3506491) (lf 147337511141389) (lf 147337511141389)) (node (lf 6912598055) (lf 954870336271843392) (lf 6912598055) (lf 6912598055)) (node (lf 1597507) (lf 7379508373079091216430) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 130851414065166) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46732801155093) (lf 3244397) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 837755302262030364) (lf 7449468967) (lf 7449468967)) (node (lf 876635) (lf 8781280757807751200776) (lf 876635) (lf 876635)) (node (lf 62129856897071) (lf 8117288053041151606810) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10404368998033204142098) (lf 126456924602470) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 466967) (lf 810731503327019032) (lf 466967) (lf 466967)) (node (lf 14698586323) (lf 108860778528776) (lf 14698586323) (lf 14698586323)) (node (lf 16980599019) (lf 8707800039481580060704) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 8781541999571487998020) (lf 9463472261)) (node (lf 18144022470681) (lf 1008913530458210348) (lf 18144022470681) (lf 18144022470681)) (node (lf 7084401006900703232156) (lf 7379472340983537303592) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139103322218709) (lf 81373390077966) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 96217938911367) (lf 3162439) (lf 96217938911367) (lf 96217938911367)) (node (lf 10920724719606218145800) (lf 109964249923656) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125907840311429) (lf 837768494254080052) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369576617) (lf 7305631310497920057364) (lf 15369576617) (lf 15369576617))) (node (node (lf 7822230220957885309074) (lf 3424627) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1071961176731410574) (lf 900814493138354220) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8634058124478226382986) (lf 8117233999950018412552) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129722499121) (lf 7231970438291049119770) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 51129505521691) (lf 1026904287253135384) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543145) (lf 6862945485923151052828) (lf 4362543145) (lf 4362543145)) (node (lf 121510330785989) (lf 8781289767206029213708) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020088513050675216444) (lf 107764756545596) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208302727) (lf 3211553) (lf 129755660517446) (lf 11208302727)) (node (lf 88521357631641) (lf 1026927929101942830) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 900812291967615016) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 8707583856803861233678) (lf 1843421) (lf 1843421))) (node (node (lf 88520417976457) (lf 3473749) (lf 88520417976457) (lf 88520417976457)) (node (lf 1342130966160048162) (lf 1026943869671735392) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8486430125394151096454) (lf 1135009369001230394) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 7674638249566820237332) (lf 16040960235) (lf 16040960235))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333678124) (lf 102264245977146) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5302181903) (lf 7305631303900850290696) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 96767761055776) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569869) (lf 954870333855924252) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 774704905868115996) (lf 105016045559963) (lf 105016045559963)) (node (lf 1540278906820018198) (lf 84671790792716) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 139104127525053) (lf 130855172161606) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 110511187370117) (lf 3326257) (lf 110511187370117) (lf 110511187370117)) (node (lf 123705863905425) (lf 107214464286772) (lf 123705863905425) (lf 123705863905425)) (node (lf 11806208974138999439392) (lf 783720900679024684) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15504007331) (lf 8117414147233648443406) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 1144040762276560998) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 116556286525524) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314407980) (lf 8707754996888236507156) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10805780631) (lf 107212988088350) (lf 10805780631) (lf 10805780631)) (node (lf 864788446912544912) (lf 6641539518842936737816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513271053890756686) (lf 7674638242969750470664) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443547861) (lf 7231970441589584003104) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719763613) (lf 1008913529518686238) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 837755300651417628) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008923978503880856) (lf 114358605185036) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 139654889996480) (lf 7305793455477668479024) (lf 139654889996480) (lf 139654889996480)))))))
set_option maxRecDepth 524288 in
private def p37611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad48cb860723361fac3f78cf30ec20ed43178631031a33ec60587d30425466e8cd83b507a6200a8cdc5290a46466619b8734a32f15346f885290a4e16a42e685cb1d8a1d8401c81db0fd6026c41588a711f218ec3d887b90ffe1ebc7c1845f091a0ed28cac5490a4641bc82c8e9700ce464e35684f1219142a62ab85590ab63a1c826903b0a46019c29284fb2151463e2ab85590ab61494291854b231e3a1c826903b00ce42a28c7c54b0aae463a8c8c8fb10f9463e27d903aa31b236c47c857b0a2e18da8a6c03b2299462e16581890119462602485490ba6130a8c3c039039a026a8c2c22904560ed28c1c29d20e9460632a8580a2ff00e405090990df945f647d8922a2f71534056442188420e4a8bcc7910e421f928bbc131072b0f3c1ca5173830e0a2279cc66d100920b6039882d12ae206279ac187051d374e6f281c91eed27562e4864e84770eb41d4823a91a3234429049a7916e23524d1c03b131702742bd897d9056229c46d49798cc219323c4c46907c509c629d852b012645cc138828304ee19344bc897d0f12262c0e581c91c11262e70681c71fed1e2604b80930f1125f64bc910322e609c413b89d5012e3fe41ed8f3a92f3124c8b949758a1a162a425c09d104a01d440ec94710391e2679a8dd303be3ce2138d1730926440c4d3898b04e2212c131897d13461e248bb484b932e269c29d852b0c9a25e431984011fed1e263b284932206262c3cb915b012e024c0cd897904ea25d40a383c90f12252c4a9895f1206257442581710226084431183db0f7d45de4d3809701263cd41ff8303130509c6881898b012e09ec138897912fa10040cd8f34a2eb0ce4157872ea2e7456c7bc5129812a024c8b380f892cf44a44b351718dfe45be417916d92b224728b5d0fd071145a6099820aa2c3024c04a808301e5456e8b0823d22b6459e29580930a6602542c4858f0a1e03ca8b2c1d51e71458e0cd83dca2c319a48ad515d810203ca8add15d047a025c04a823322b5457e4b48966a2b708f4049809522b5457604b80951e76085c73b515b81f225f28acc101033d455e8a5809ca2ab20bc45bc959116d454e2e284c2a2a3067c8a7d09d1041453604d84b9229720ac45388bca293230c4a38830916322c44598964a28f062c0444885929e22128a2c11f071122664b48898a28711b419c48e5829a23928a0c4612281372675e8dc903763aaa886c36b067943b634687609c4344341c4493b92760e2219fc33f21da38842748fd6a2830a8c1b58338a27f14cc295913d8a1a162289dc1910111443e3b5910ea27316e43b0510f877a443a89bc59d0bcd44d60c3813aa26711bc39948e58ed204bc3c5912911c942ae15c83a721562192898c77d072d448e0ee8ddc911711ac8914815902a222a897c95f11b93c6e0e28f1aa25b446c0b9512b885e0f2c3be83949027212c40989530f1544a64b48948a2330f1c88c5127a22a0afa435c93710d5449604b80950465448e04b87a907d54486090863103363aba88fc8ad129b253c4a6511d82ea446e8798952a207025c8815119857e445e3c5911590d624dc4a8511387960e52888c3c70ed6443e3c58387221b220c4a54237829e11c4118423384660ec411b510b838a373a42fc2551046256442f51099d5207247745107902a22c2882c65d0c91439e8738174908f253c423510388be0f8a880c8eb122f24dc48b493ba1fe05c2422c95f1089205e40b893b0ea543fe4418844a1fb22ac441c95f1105223640b888d074d21a64a78868922325a448850fb82e20e9c8558842a1cf211c4a788ac926b24dc49a4ea383aa3a8a00fc79d0ec1005e00f801721cd43e63c08396a1ef07240dd8ec2a1eb1c7c26686a6a1e7204c42550f19ae643be2738d6ea0831ea43b04e21812638841789040a1db024c27684eb1c3e0bc481e50eb83160232874cfbb05e237da873c51301194396488896910c9438e17886d30dfd43864b488e4867f024c68b82f11af10cf619e83af067d437e330818703f20a3a41fc92b107d437630d81aea1b71e8c1f44c4f87860ef462750d98ef61f8286bc3a7215622a286acdbd1d2e077c74050d383fa011c05350d183ea433e0498045014d433624b84870769247e48f88b9928e22e2865c551008a080c053508b808e422a864c4ab09bd431e04980470a9a02a2862c0950189430e1ae90c19046256443c50bf812a030c062808b0112056c23683d52125425e049909690df255c437480d813a209440688b9097542f64138873925623d2407c80f10e542ee36f853e90e3256443850b9863602d284dd09b10e142de36c831305bd42d6164808aa1671774858c75311ce257c49e48bf92ae22fa857c73b0df942b636986fca15725a444650a98d5a137a853c059016942962a290a38aca1632850c821213f255c416417d82fa0ed284ec957109d426e4ac882ea133248c47d8828a12f151c05445938ace03122c8c5910a46164a84ac62f0ede1efa480c903120104be2cb85dc825304a4097802ea1270a9c1da509188d61ea41f3508f8ee61bd4840508d8ada0322845c54d09894226227824908f9421e3969085855e1ada841c5e702a6181a840c6730d1141fe1b9907d81460c3283dc3b708060e1a83cc2c705860ed283bc3b707de11da83ac6730d4532de1ab8349196d2e861db83c11741) (ReplayFast.packedGroup 6 0x12a42e284c8a48315b4199873290472564411523f823a01ca916c183245948f624a9232a44303ac2899220a4770164251881b105e23040398075016602d4268814908b20a6c9184823904648da91cc81b105e01cc0598161042a0a1a919c05d246548de178809ca46b1a74362522b81be48aa919c05f076948b6916813ca35f024c0728551235d48c68d08073245f0f1485550d38a92024c07290d2a45b008404350e5a1ca0ae248fc91f0df948ae049855103fa00fc05352278066489a40fc8a7103d489e9139222a453176c0b085fea44f2354912c92b0135488e275857ca4430644048c2c9011f023c00a8090a43f014c8d0521b8a1a1812062c09500ca0cd406252138ef21f82904c3cb07a604ea8fec3cd027547de11683b4a3eb185c3b051d5801a068a03cc07923aa3f8a8eed1dd0aba41a28eac5570e7e417a8e2c513011146ee47b87009e3b0b2c1da4ddb9e3a074c6ed4f1d9bda071c78e51b392921e1a44bc3a71166225a428c95910a1466e4a68786a2a71b2436386790d6d3c6625485490a16010c8a9487d89521504261407990fa3f6c2af80791d0123d628a8de71baa06fc70b45158a2a06ec0ea8f428a2b3e040e48f1880f321f48fe8fdb00f240cc70c8923205a145481988f51c31145617b80d71b1a46cc28686690aaa16248fb902309d2145286ac81b1257256441149238a86155428689218cc6162247ac2f7233521f68fe8fdb0abe0d1443e92131d3a23d40db91c5036e36f486a81c703b2150c3328e531c92025c30d810923a923d617a855f0aaa146428b91f51d2e46ec3dc86530dfe248449588f50c7616a44918dbd0a8e486a491c5190dfe248c47d882923660284697803100764824743521b81ce163a8fac66523e94716049854701ce471290cc26d1005485647a892b1175484e8fe887d01b647ce33791faa3b714442c851c78f721bfa8cdc345238d21f68fe8fdb0abe155428c921510fa3a5c74e8e5d0f720bd40eb86ff2376248c32988fb1052027c6de8547227921f690a91fd068a21f40db919b03a6075c9098e30a33706dc7d181df242637c243ed1fd00f247f43348fdb0aba48548fe9219233611d41a28555243638dc8f982f3013e14a441488fb10fa0d7c1878735238e1504825906d1c6e035c2c191db1b621fd4274851519f5486e2aa91fd227a0bd41a2921b238d487602d8041010d486e2aa8fdb0aba48548fe9219233614a48cc82f508ea0d142c191db093a0eb41e98605226e181a8ccc7ef2331466e28c906f20e6466c71c52198aaa3e8c7d482f52376194c9078519233637c290ad1fd0cba4852906c463241a08e290bc46907cd48568fa91fca427151c04980d12389373e6e781d3037a075c6ee4dcfa426077c0e58dcea42737bc0e38f1ea423283451a834d145d46ee28c85170f7246ea907c0d10a8e163a906c3ad0939482e3b086e5095e14fa904c4a90a821414261520788ea0d7a48ac94f122921fe453887ea40b16743b051bba3761bfa49ec93d0ea5480e0d1800d05c5480602281e90212050a8ffc14f08da08c2447c88f074d2176481885c9bb706f46ed51c3837a470a8fecfdb0aae3f8a28ac03b013a452c28a40798cd201e228ac515097218bc5b7858319e925d631b88f311a9247648e895911a920ee4ac883a80f3151c2aa897480ef01e40008076a3f714342c851f78a8247da8fcc3b1093947de2808588a3eb150c8f9c555227947c6413886104b920f64a3883ca3df04040d151ed929a23fa427c84f12ae22d24bac0d112e947ae47f88e9929e23a28f4c2a30675479e04a805b01ae030a8f2c05b019643128f1c05b007e032c0454863914e218a372c6e70dca1d8212cc47504b147861e5849ca3bf12a402185090989477682988dd8ab24182422c84511b9476e1848c90a3b30bac37f51d782c204f24e5c9cb04da27628eac1b3035e19348e9c46923a31e8c1f251cf895e1d828e6c31106bd22964ac88a4a3970f4c24e51598a2e45628e4c1830111471e1848b46a38b0c1405551c387b6105a415c8a7105547062ad8e8ca37f1714324486192562182479c95911e5224644883a6a37b24544a7896ca37724844398638a373024c02d80cb018546de0eb8638a36b025c08490dca36700cc8d551b18aa2025406691af83fa029a8d6c033013946ae28c8574a35314a429191a78d5a1cca8d2c1c122b146860198074a33f04f42168140a2a306ec8c3810122a121564958854a33b1724102864aa32f010c046518f8f921f4c3b050a9855e0cea2bac5730139137e8c785570aea15642ad85190a2e194c854854d0a92137c8cb8021002a4674277806100d6019c0348d2f1d3a3a5c6de8033232a467c8d081b703b639240c391a38b9a04f28d0c525013620a441588fb114e248c47c86fb0c761a0c2d484c6a33f194c8cf519d8a92153482f8e8d20b238a4032806305e246748ca809f105223ec491919f0dfd465e2a4854d0ca6465c82f90591c520bc48ce809f105223ec8cd892320521bfc249919f8f6220128cdc7b9233546760db81db03923bf47a781870b9a0424024813ca3370be40ef86ff2132027a8cbc52323263fc247bd17d11ed46562448499076915ce84c86fe89bf15242a685570aea15cc2ac855b0a2e194c2928523232a19547cb8fab1f523974277806709ba137c2f085e30d66)) (q (ReplayFast.packedGroup 6 0x85405950eb808243aa9b0c06b0769456610b915901654d7e0808124a6bb0424020935b8b92062c09e535980b2157c10b81bb26af02cc850809aa6ab474432753538c9e474c0d95351809a01ca9a7d33701354d360b48072a0ef15a483b534b8d2a422a9a4c03f01be029a9a3c6ad0d89492e36f924aa68b154c07282ff01554d0e8a5926aa6831ac4270532780764c9a99fc5a90c054bd62a592f4a66b4cd4853533d81d6024299dc13b0f0604f292fc56d24bd4ce604e9337a29612ea99ac82f12560272999c6e326631b843b0532f827604f4996c78307254cae3ea8710a653134c187869d0e654c9e980809ca64b47d43b086e30a7d4c8e36c8894a34701248d153218dbe469a98fc76122931aac360414589a64524853413f828a006409f531da35a43548d0531b92564c66174809ca62f064c14753158c3a1d8292bc0d924ae0ccc062822b0452461483c849507014c2e9858820a4f7089493d5313820e4c462f38600a61f1a7426947cb8a9e1a4c34691f50c9a19243e59138a61b119c8e8530b8db220e2984d0d501354c1e0ed85b122994c161e2868902e2213448753039042427c918530192ae208297fd0a1214d4aee02192baa5fb034c02d850b22754bee3e78760a5f3153c97bc7d50e1525664148821101e427c4ac52f58d2a494a979c5b109714bc64a7882f1256027a977c6950a0e422a976c0e525d70bfc86352e990420282973c4f109894b9633692e3900a200c3ce87f0a5c31e843b052dfa18a098406452dd88d61ea43f850ed8d2643b296dc7d510094b663448909119148c62b09230a5af148c298870ea5ab245c40452d3861e0d72966c0490d2a4b32968c32f07694b3e061806307694b362e684c8a50b158494252cb8942014c2748811117a12e2964c6df0e1d4b1e95f92c58dc61b840c7c5bb0b961d820bec18f02f94b0e45e882b01354a8602185cd2541489691288c0a58305842d48124a57f152c34a870ea55b4ab495b52bd8b42044295dc4f300c2022295cc66d0c0d4ade08081c5033d05660aa8159005d4ad684f80b29067215441980b2a5670acc1c05243808e154492152b18efe1762957c77f0d354ab6427926aa557008404452a98efe1764953c75f0d354a9635684daa54722d43078838a5431424261529f8bda137294ec2eb06224a7441780b4a53b21c43698311112a004416f529b9022234294cc6d311294a5e92784baa52b04f4949c78125230f3c1c9528f8a46029a946c83912354a2e16f887511a14a262a68047014d4a1e24d828aa50b013485c528386160e0a940c66d0c0949fe2898606a4fb2414489527b83c2499293cc52f0f5a031c19783e4a4ef15ac033830f0191170e2e18760a4eb22844b9527383b600e4050527180921322937c6ff24db147c31c526b8b6212f23a9d1070ea549a684e860f0346003c41c51ef8c1e47ba933c69d0fc61c9a932c109035d48f6242923ca4c700cc04d52618a9201242e984c8a4bf036419990c4a34f15a48d3525d809a02ca92dc2f72359061619980c682ef05dc0c283b4a4b315a426e525781b20ccc2b680c6a4630134913c3250169488e02680b4916322c43df51dd8ad6019c0645199813a000405a51938f5211ac1f2518b8636429a89ec007016543de366831b0e5542fe27d90c8a0ef1ab4864496980ce22ca4afc56b00ce030a4aec04d1042427c05a4959816a002416f4957a13e253e18890a6928f0c4405a4945806648c24a1c05b217d203601d880c9283155c913493f8aae488a49ec56d233124de334913c924f01048c5490d838243da25cc4a1097112f625084bc896f128425b44bb894212ea26bc4a309ad133e25184ce89ab128c26a44d38946134a268c4a309a1242e22590769207477446ec55711b922ce2b49192914322cc450484d91662132465c94f119522464a78890914f253c4854811914e204243ac8a710e9216645388589083229c4204837914e20da44ac9591129004e4ac80128c2b240c30a48ed920623b2470c90311c1242649b890c920b257c49e48fb92be2572478c95f1211226e4af889a820b25a4082467791f619da405c9471015230e4a388c29073255c41c480792ae201a467c957124d1d4e4a28752919b250c3a948cb927e1d4a464c9410ea519de48286768c2b23c430a4521919a1482463c8cb0a41225646485209127233c2904839918e14821d3c895074d202644983a6820b20e408240139012004a408c8110025202e4058012900f201c009525583c6029c29381aea14f157c8535253808613128bdc09322f545e622d9178a1bb025c86e4c4f878e313a0d8c097036106b604b81ac8367025c0d941b5812e06d2271c4ab09c5136e25584da81830254060508d812a4232064c09501912e861e18ba0835f025c0d745a7895a169a055c093015502b604980ac814b024c05244c38952130a83dc77520f5138625584e089bb12ac26e4681895e1a02260c4a90981132625484c8898f12a426344c589521312063c095018d030e04a80c28b2702542c940a9812602a2053c093014d03162b680c4a31312a48c451e78ace479a865c0932195422e254908aa4a316a4324524f916e206a91fc4a1247e12e2926c661237d492e2b4853ea3eb18648fa51bf8a9246fa924c5230a5e1922923c32b076924b647d892ca48b1a3c34b8760a487) (q (ReplayFast.packedGroup 6 0x93404d914d104a239c45c8773097516b627293091dd5041601b84a109ca4fac0828ff51c123bbc7fd85ad1fee4c1c9b6892b116e026c04e84bb09720b94341862d25924c8c7fe45ad89ca3bbc0298f71006e128498286611dba16b47fd8053006e139440d88c1243e01cc26982b302da1a7443381b70f961b0a082d3eb020a40a2424c625097116b645b923f0971041627285ad109238640898053006e1284777936d125622dc04d809d097612e43b98fc3039218c42d5862d0af6225446986db05ae22fc344801309a2241c0a581049093386401b84a11dde50bc7748eed109224ac45b809b013a12ec25c82e50d0618b438786cb112950be25093071f8516b627285ad1c324c160898053006e3bbc9b6892b116e026c04e84bb097206dc3418773285e234c46b88bf103a134c268807300ea19cc0a49304a85f0b942e4857b0ca6192429c870f1f8d4db601b88489ddf014c01b82f1013a2084412892b117e207446a84d300e601d449f83c50e724db26dcc6611b7116b601b84e50b5a371c75d86611dde3bb4424892b116e026ca17809ca7d314e4387484980a6206c460807300ea134c2688149078a05c414e884927cf21ac15c4eef806e0bc404e93e912561ce491d8eee8b5b014c01b85ad11aa234c46b88b7117e207425d84d326c701d43418e1b8d3a0acc36145ad8b5a014c01b84a10af6194c70d88b7097248fc6fc52db8c36192291fc5a91256026c9f381b7023a046432480730026182440e82d7118d386e2bd8053006e128440d88c100e601d426984d102da059414e8e1b10ce047408a84b9259622d445e882b05724f9c43282d721c220e470ec59b0bb9386e3298de71c3636e624d92da91e31ccc18790a690cf0a74250809b229a20942d988b909760ae4840881791e2219a2d6c053006e12843698db911aa234c46b923f116e225445f881d1bce12ec25c860909a601cc03a86610d0a1a1c2d485ad02da0a7432482b903ce21946ea8613102d36e601b857b127e194c39c8db9125622dc25d86f5013a38626dcc053006e206c41788c100e601d426984d102c205b42ed936d1bce387424d9257100a18046dc864526c60a229b6c29d09420bc49b6880ca85f12ec25c82e5036e1a0c2d4870f285b14e4324523f806e235446b892b116e207491f809aa8571e2c88f8476a853011410180aca84f00d49a645d78b72171c99945c38dc61b842eb85c2a833011c17f8695283150960f49264a84750844be93f8a84300cca0fc1d5013550769fb857aa83707f49a25419815a1324322871490130e9c404885d122e0884351860f0db620e2a0bc19302fe0ed2a0ac7391f0e15b40628333030a431403190cd070241e435e84710e6d3bbe72092571ddd4ad695a8818a82703641128286a6631c54387879f2661504634a92c8a047141c811540f8faa199c32685390e15503618780c6a8171f547c2540989360a3aa03c49b0705501695a88d2a807195410b855b27fa15eaa00c83711b54ffe07290d0a7fb234c84f925ca7f7085c05953f98caa15ea9fbc81f11b54fd6029930980664c229f9c7d50c8d4fc646188d6a7df25f404e53ed8c1e22529f5c55720514fa62be88d5125646b469d93e7807202729f2d09f10ed4f8e00493bea7c321c485b53df804202329eec3ad075208e28aad15509754f6e34a8304a52b011c94a53d98f020e4a8e2c18b23894f5e3d183e6a7ab0114283936aa7a70acc1be53238aba4c8a9e8c81f00e94f3e022854d26d14a3636982eb251a1bf29e6c89712a94f2e02c855f01654f262f184dca3af00dc25c91d700e54f1e306860b006e13a4268807302924f1a8ebc5a923ad4f1e25c84bb09a2134c2d7867321654f16289808ea52b042494a9200a5eb142c97a53698a0e4da29e1c50723114e762e6939ca37346e423691e4a7830c6c05b53bf8da60bac16f53bd8da60b7a8e9c1b323a606ba4a1c4fd0ad60184864894309b94e660309398a173158485c53bb8aa207c405353b996c2255c45a53b7877a1e2a9dac325214d4e0e9c190dca76722ec45e883f103e4ebe9d7812496db00f402984e916d94ec627d9076a75f001c03952f38b5212e2927c04d007a2db69a6924f16c12dae23481b296c300f497944cd96c22dac2668b6ca75b23ec3de53ab81c24ea617f80a88d23187c30e86910d321d820c2c0cf03094e9e41b88f8a74b1ca44968834a7470aac14b5159806a01349a6881b1032214484f9158a743085c92e539f8b8a4e7627784c2a737011c2a685c50a0e130a33fc2ab0cfe0a5a9ccc4ff20ed42be36690aea72f05840464f1d858a3c729cac19503020ed29c9c92b230d491e061924721894e4642088f8a71f12cc553538d8faa19329c5c335066e0ed29c4c5c12665133e2ed84cea48f11b4923538783da4e1608481b2a70708bc9c0c53f03661eac1f2537f903624ac931537d89861314347818ea6f7197c3235309839a4c249a653798d6e1b0a9bbc56d01854dd60318065076947de11791f6a6ab04249aa9264a6e7184430985b726e323844665355836608bc9aa48df8b2e19cc2db86891212237a9b7c29d26db43948c148e78b2e17742db912f11cd48ce044923301194dae2a593698b9a130a419c60f042e20cc0cf5233859203e20c4c18924654d9e0c6817b07694d960b7889711dd492e255924aa6c7) (ReplayFast.packedGroup 6 0x518e10382fb015515ce2b980a0a8c301642684127a3de049c1fd863aa56f183c95b545fa42a18eaa2ec66d28b7124c14748f990b223e2a2cc4b9242a18daa2bc553219d51564be857ea8a700cc0269223016646840398459028e0d1c14d8944a8a3139c9fc544f871a04eaa26c6d305c51b3e01c81db0135087e02984d0843b00dc250860f11aa234c46b88b7112a427c40e84b90d9e1b44059807300ea16bc2d58905043a087c1e2829b111d512e4d384b8a8930724a23c03b01354a3e01f928f23c9511615991a0a88715b486253ab8aa64eaa38ac7670f0d1c3638685290e291e8601782a9076905d60a3824702e91e7e3cf87a10a7d4dae02484ef26d5510613380bd047150fe22d87e4a87b0cdc11580c6a8770c4c170543989ce15eaa1bc4a90a9214faa1ac55103fa1922a19c4a109da2032a18c76b0f1550be3cd83dc87cf117c1f354158ede18d43df540b80ce15ac86253f38f221f929f5c76f0782101c8a253e780c213742f8808890271da44098170a78f114423c5381889e11e29b7c54124a545de21d9176a6db1df48bb534d823e05c290bc1a7242d4c3e1e1878b223e11e2982c66d0c0148fe39f893ea3d7156c2be9401016940de36f8710a05315142c44515904a24ac45c85150975408e9f8893e820b40ac81181051b193fee23887f09ff3026c7fbd0a127693e1e463853925ed3bae2d39330918f197c9f948098dbe4bda091c2e50141041608293eb024640a21cfc6cb0f621c42091c12300a600dc25084e510120e7c4638eeb1fed3a0e0b3883b9076460a463c053006e231c45a88bd1172427c40f88d7284e01cc2bd93f91dd2091c817804524ba0bfc05480cf1cfd231e0298037094212ec25c902d27f2235446988d7117e207426984d100e601d40b3883b23063824991483b923223b4097439f9012048c02980370942139441d88b5117a22e445f881f11ae134c268807300ea24fc0a483c5053a386c36c839f107120ee0298037094212ec25c87731f862d842d5936d118e206440e88bf11ae134c2bd893f0ce6189441c93231075231e3b9805300e601d474188bf118d3a0e1e284d1029205c470c8842918f234c2bd893f0c4a225499186db10771b743a189351191202609184e5101220ec0298037116a22f445c88bf103e134c268807300ea059c0b788c690773a0c41d881d11ae4fe4816483b9f864fe49f88e0890133fe40918053006e1284272883b01ca033c7c08e591f0e22d445e88b7213e22fc40f936d214e02cc269807302da059418e8325101120ee0298037094213947c388b5117a22e484f88bf103e235c26984d100e601d42bd893f02c2052415983c5053a1ce491f8ffb1076429c0598809864220227fdc65309ca22fc26885db09a61a7437484b127fe180495486c29f0f3f0c7b08b6127fe3b32754c5a7266523c641c891b0dfd20eea0a8e5882471394478883b02463fe241dc053006e128445a88bd117222fc40f88d709a613440398075127e059c0b7829d118e386c36c883a9c371d0c4998913922a23a43a8c6a30ea21772463c29d09421b4c41dc8c7073f166c2ee93e711d5048e01b84bb0d06048c1cf414b829601ca1cfd03305fe1f5438a414b82ce239a091c037097612e402986851d06386c30486d30b521dcc31180530af624fc32987390dea192428a81b7040607c441d88711d5205a49a68819117e134c2688f7120ea244c48c888311da04bc1cf814b070e048a7b8c291053e0b7a754d3731d5123c63118053006e128427288f11ee207f43308f87116a22f445c88bf103e235c26880730af6052491f8ffb0f96503a7c3c037097216a432486510c123a0c3ea8ffa9d0700dc25d84a10da6225428a88d50e7224fa478c0370942139474188f127fe3d82741c62300a6139445a88bd117222dc45f881f11ae134c268807300ea15ec34e85db029205841598653247e3a0c36c91ea9d07014c36184e50c023e1c3e58f85206e039492b92391d053e1e0fe86451f0e3e1436f82ff0e2148fe36991eb9072166c32b91eb0bb923c6029803711e2386e46988d7117e207426984d100e601d414e83c5029212e415c88651c33438409748f1806e12e42d484bb0d06014c250857b0ca6386470d930526de48fc40c909f117e4c3c478536f9d76506c776530589424c8c30486470c9207f4a0548f191e20bfc964941b1f0d23c67c2903703fa495c3248e830a5e14e4478523f8ee601cc03a83c5022e004c7fac2930522205a70dc68300a6206c46080751c36134a70cc57b0ca624fc01b84b90b5212ec25086d30e72145444a86090c9207f47b0451580a6206c460807300ea134c1e2936e820b04149f585151c313bbe40e91d69dd74fe446a88d311ae22dc45f881d097612e426980750ee616ac3398e09112a4c8c36e8edda4fa460a704c053278d221e2ed86530c01145628a90288b5b21ac443451589ca508c11e803700a64c242d68ee910ce3bbc49588b7205e026c04e84bb036e14541728683012e042438785310a6e14e49c08b6b96d649922d6c053006e13943118eef0b5a1724433892b116e026c04e84bb097206dc0dd82e50d061dcc70488d311ae22fc40e84d3243e01cc14e867302de205e15c88170d1138262bd86530c9214e430d870f1e89219e0299309006e128440d88c111aa01cc268857b02ce)))) (q (q (ReplayFast.packedGroup 6 0xdc42488a41220656b2ad8ca1f069e09c42489103151e0b44ad851d5a3aa252216cc2d9151d56ce9db8a76a1cf051c1e090e7270156c65208375133556be0a48170ab5b0b4454755ab877e56a63b5942aab4f1d943c555a5847a0edc23c55a38ee20e22ad0c43d0c86567aac7c79b08960254ac787e514ba1c5c1b4833cab3f025c049820f13ca0fcc47a559da20e11e2acdc8a922be563c3f28a5d0e2e0cf2accc3cb2b2f1df41c94939a20e24e2acac0931bc6564c52051ff812e02548ff559385e23db2ac8c19b13c9563e390879b287d0b6604b82d8ab1b1e5c1ee558b8f221f9aac4c46707d5561e04b842721b55616454915f0fc947568af87e685bb21bc84e82e105ba147c8ea55838f1656063df957f91f6252aa9cc5612a714c3e3b2930eaafb1f64326557b8a7614ac04b80930412083c09c8646a6ff00cc026937f00e955e61e690f8aaef1a0c9a755758f361f9aab9c4f720ed224602a805711214ca62af9328aae310e4327556f8a7a14ac04983cd06160e4c3c0877d0e1555b69819262aad71e0c09c9112a5371f5c38842d988ce0f8a16ac2d505b24a6a978c7df0e21266617492f0932f26644cb802ea4ab08940f19255014e008429180c2a8cf11b4a3345ff8b9217fa8a3c041228d55a61b190c1013d4f7e1ea83b4a6b701049ef935aaacf02dc9f2835eaacb075404f556386ba0efc1af4051a6362352027c04f00a155862729526aabf427c4a3555d83d2433aaabd2850636555aaadc3112ab3251caabd3e506b9555632a857ea81b183c1ed81a3001a5032a1dc6d92875554e1ea82ccaa63014c2759530aaa30ecc1665531aa6224faaa7c3cf072155361da93950596023aa9cd5390169552e030808aaa930ccc067940aa4d30f6c36c9268aa8f058412e5545803202b2aa1c537005d550602a8219016554fe0c5808eaa7b0a3c145804d02c2085495ad2b500e554ee0259226a8870ccca214e279c4e0bb48125539906a24b439555378ac613e4a9ac06121910a360b08653051954ce2ad804d0afa54c69fb8074aa5f13ac49f93f7243d164e02d859290af20bc28ec92b0d9d146e28d800f0a3a068c1ed8857101e0b8aa96c1fb05f602920d1c3db0396068aa95c55103e25352111c10d044606baa94c3cd072109660eb8258aa4f019c83b5525a8aa1b3a26fc57d09be1602a91c5592099219e2ab8866a7d3149c9f455218086131a2b9c7b90d9a15caa8fc455112d546e14e951aaa3b11743f4551b8ce61a92a8cc56d00ce1acc86455178ab21ce42bf5229904a207441088bf00a61574039922909a11b5e36686d725b154564b687e6a653016484f88bf265202d2449c6d305de0f6c290889310aa203c0d1800d2899544e2a98301015553ee23a8362a7cf143c01f80e30ac64f9ca7d419f8c1e06fc0cf551183a60282a06d09d10de068416e82152819543e175873f0da615fca86c91d0df9542e01b84ed097147968f291b928cd542601d84b8997b141c2e28cbc8da319cc368927d20e9541e7b890749243150c490550580a6134aa81c2f7013949460db9250a3570bdc8d555018cd216423abc7570bb153fe3348804a9fb19a430354fb8a8e13e4071858aa9f3058414754f781e21642a7ac7d70e1951e6a3c809e918f153c46354f38ab23c4a9a6c3bb269904be0a6812ea9e3151ca6a534180d64d029b0c06926c153be2a684c2a9db00e404d897d29294b6e0f892daa9d702041ea8196a9d3176c0b08600a9cf13b4026855b1042209484f881d016a02cc03a94c129cb051c22c829b078a43ea264c0470991538e026855b283b507403954e18a1e537e0c58606a9bb420c2fe543180a613a4039405180a2223288bd11705710e2e1c588832861165e2cb85b6a863252ca1854db8376511aa6cc0670ad61372952c5692549535e1bb86c8a39b46448e654d5807e029aa69c4ed0af5534627d86c8a99f156439e857ca79b112c9e64b5587e22d52a66c55f28c1532e2ad857aa993076404d4cbd8a921302641c55103fa02aa5ecc7690f152d0e2a882070159103e5a18577167d1026204840f07fa32f25eacc83190a2f541f78bd8990b320c1f983f9190952a608080392952068a644c067217d320e5eb8c83080a3222a63d4a51c2153163e88804a98700dc94b94c0a94f04dca5354c189da00dc03954bf80760272a5ec55b016952ee2ad882d809a20b405a54b983fe52de3ec864aa96b06dc32554b38792047c40954b18d1a47d29a7c03b269d52be45c84baa95b055c01754ab8d521ccaa54c855104e0282a53c783072d3ebe17c8faea94b3eec1798fc68163013405854a38f224fcc3df88fb12d523f68af88fca943156c2be549f807a12e29dbc76b276d52764a68932a93722644ad54998a261812a4bc03b22ae12e2a4ac5570af9524e0268074a92301a4864480d89422032a47d09f214d5236410809ca917179c26cc4d90c0d52262b28588a90f16a4a4054858d9a156441c54838e7e15faa40c5810dfa139434184c6a8ff0bdc39d86fea8fb00fc06f8088a8f7076c3679479a17a18daa3bd45109ce51d646a9473916e2d82a38c825125622e446a84b90af616a4329864aa8df01642694651a8a646b2325c64b0a4e1942a36c46d067545660dc9158a8d7151c2c654698076507aa33c08901160a8c9ca53ab807e4eaaa32c5670b15) (ReplayFast.packedGroup 6 0x4a3e065928ea8c71544a31536980924da2a17c457285d50f62b6943c830b15b40c2539d80924e728f7c1c523dd247e48f84baa8531544a14459381ae164aab5c42d2ad556662179598a9df011ca7744c98a9a1322a53c3cf294d45de3be9176abbf14c438855dd8db20b8aaedc6530c99576617e94f4aba7574c2be52f18a9e4bc2aebc0eb2bab123c1c155d3934e12eaae8c5130d9156560789594ab7f03bcadf55cf8ac624821a0c4610681573639d87288123062c04851c580824712a27c18d289d44ce899872e844f089c242c48505154d0e01d93430d9d4946a849251288d45ee023917aa36b07b48da525389e6494a9b7c50526dd572e31d851f0e01572602994c0a8eb51d49fc55c78aae13aca8254658a861974a3255c58c3607cc32755c3934e15e2ae0c301015129de06b8a76ab7f15142c651c980824722aded14b24e54d6e0c5935aab770bdcadcd55512fa559289dc05b01a644eaadbc22b1e3956d6021850b216956ce01d9318a63700ec98d55b18dd620e2ad6c56309b9569618290c692af255c46955a1a172002485b53e391a6427c46a887106224f8c4a354f181c653c2acfc1af0a5e030aaced29911a9566e1879222ab2b15142c75591a5e6492291cc04d2471563e22c829b028e2512ac3c12b005d55ee83c8382a6174c2ca2355758b52525aab7c06727614ebe25691cea707006400e9382a6a7154410181090c364d4ca124b9b82422e6a8c6c0cf2885210632a84ed006e16c40b481d1231a207c42093aeaa1b1a0ca87535f83724d7a484d50d127d1a2e46489090d15519e2ac87390af94f4e18793d2a8c317a426e53fd8bd2136a9e8c61b03ce49329cfc04725b54db634a8cbca5b7152c2818695098947fe2a584ef23cf1a54260519b808613cc26151298a924e7a892c55b27fa4fe2740c8b5117a22e484f881f11ae02d403a834f0af9373e2a892da95eb2d840b84af189d25182576c0470b8a53ba574c55b27f12b7e02280ac95934f4445e4aa58cd61642547c05b01aa510a53bc05b23ce519c2c94737884e4c32398c7370a621cc252ec5530159290608481ac93cb1e5c3df47758eea0e221fec76d07f923d66e788f4937f0484318859693371e0c09b839492e70a7c38f907491170f1c3c543fd8df21e5c1ff87bc846f025c11b8af111160fb486d8a8f12e629041f883f707fa2a9453b89e5133655ac9b68aed12da2b244df894d143f0f245ec497391160fb44b98aa515da266c4b6894d1402287cab795b294030f1c3c6499b812e08dc578888b07da436c8cd8a8e92e708dc578888b07da025c86d8a8f07de29dc1f989e526da26fc5008adf04a20f04ab78a1f12e62bd422b8ae906b211f4454915f2b1e266a500c097046e2bc444583ed21b62a3c1f989e50cda56824b9c097046e2bc444583ed21b62a3c3fa87f3154a2b7c5768ae907e60fc422583ef224a0f0c4f28a4114ee25549b6956f220e26fc50f825106b211f2445ce81154a25cc5008af5111644a2500c23715e225cc3eb87c91d022a9404b87e314ba2a3cac3842907d627942348a01048256548b3c66d100529767408aa508a225cc52e88a922be55d2894ca8f22ce29724b9ce81154a08dc578809721b62a3c22591ff12e62bd43f99125133644a45768955047a0f0cace4973a3fe3a045528097046e2bc486d8a8f089602543cd8ae912e6566cabd497395d247fc7408aa5012e08dc57890db151e112c049835706b229044cd8a1f0612563cab787d512e629dcacf91072b4947fe7408aa5068a55ec8b3c8ad129a44965768f8387861e32740c23715e202543fa8af523fe2a3c22b91672b22126c8cd912512d6280444d942f1d02085c7c15591846e2bc43fa8af523fe2a3c22b87f92336266c4b5889b285e44a413682772b2228028b3c23715e21fe404980950922124c8b395b8a3ff025c20f90da94bb112cad68adf2b622974ada847894bb08dc578824f23fe279452e843d06922902ad8c23715e2112c48595ad08f629dc56f843b049e2792abdc097046e2bc486d8a8f089656d423b519b846e2bc43fa8af522eb115caba423795da1d9411b917505b3466c4b042378a7a1ec429582d9046e2a9438587f711162a3c04983ed07fe0fec2008a4114ee2794184849b2af545d616c8237154a2bb43b2853d0f6214ac3858ae90fee2b7c4458a8f0f2e025c04987bf0f7a188c31986f713ca290421883090936083a11bc2d911162a3c1fa844b22ea2b7c11b89bf04a24c3c5764237a2ea2b7c16c888b151e112c1fa8097012a2bb4987823d049208dc50051ff847a094412489bf23fe28028bac2d911162a3c22583f52b6a56dcad65103929a1e2a16cd103154a45d452e95b107da0fd416c55b1a2061ec43ff8af522062a9422895ad1152457cac555ad8cda56d43348093012a56ea8bacaf522062a942288093012a45d4ad695b10cd219b4ada95b72b7711dc1a295b981f2266aadbc8ad129a569c57655b587862bb2ad6c40b2b5a2902ad8d1030f621ffaad6c3ed080e55bc53b5175a2ea1d945765175943e440c552834d077e2bb457a9103154a11443d8809701261e2c3ff89550cda197c883847707da103410789e4a20745d48818a5ca2eb1184299836f133514ce29e8533012a45d419e51038f6214f4295809315d21c2cad8910304e20d2c1838a40a207)) (q (ReplayFast.packedGroup 6 0x223c7d44e839c124a62447cd77111e3fbc39f8e8300ce55c4a67918127623fb2ab8c03711aa236446b88b7232224b440e950b09761dcc342957129693a0e6bb888f1fde1cfc741923f23023f62741cd771fde00dc46a88b709761a14a85877311ae207446c892d232255c47ed873f006e235445b84bb2a16235c40e88d3117e155ca9895c9043e3a0ca82488f9aee3fbc447923f299e3f6ca5ac06727623fc2447cfef111e35dc03393b111aa45b439f91d90f6222dca8585a911a6154425094b5040e193c30494851fe1223e6bb8fef0c463f6c01b88d5116e12ec342950b0ee6235c40e88d9125a464439f8557111e59f2b46d68320e55a16b428fdcaae3156444754e9843e53a4ae454b58e7e23548b691d90f6222dca8585a911b6218c46b881d10e21544b4694b52d1e080cab8568f8e7e45b48ec87b10da622dca8585a9094253cc44a860926f552d60b4942700ee00249df830f069a52d48ee568d8e7e235401b88b709761a14a85877311ae207446c892d2322188c03c888f20c259f62ab80532cf95a2e3d891d98da64762a5ac21504b6094c32994b4ac6358c434e90c8ad13533c83956878dba4b62b42c55700a6541403a82b52cf55a0eab7905e8b37166c93e5371a6e2165ab40c6cd0dfd59fe2ac8db2a70b0bd43dc926f83ae49ba7b8c47506260b9c1af4117822e201a76ec1e92709247e7078de31c6e4794b198d17006e247c7b88e06923f1c5c8f296331a2e00dc39f86d305d6247c76e956f1bf91d4e36682eb062650ec41c86ff06be558c395879707ea16643a993c69ee31564a6788d511b2235c45b9191125a2074a8584bb0ee61a144474c898ad63222482c56b28da0abc85f488f8d9a22dca85887122da1cfc25082eb06264efc1709631112a1bfcab1835f1ee200243cb844b0b3253044828167111d3b763428687006e1cfc250923f0aae54c446a88d322da22dc44a88bf0dfe542c2cc87951dba5412b3ec037127e54c446a88d311ae0ad445b88bf103a12e425d9505043e509c3b990750b2e238448c567ba10241d44888906acdf032cb30c05b238947967f196332cc259bc8f256798c1e5212437c86f277d59de2318431093959d6203910eace721c49de566f8a2659bc7dc56718e72406ab37c0cb0e7e2d8ab36c557201547968f29018acd7144c8f151e5ac665984065851323ca15b45b196698e7a41ca0bcc2010149041e0208179020e04f2267c6030d3a133ab33c69d2c615986b308e36accb144c87556619c1e58cc1839660acc707ac0d956618e7e0bac2898c92acbf223443282bcacbb053c1da520785ea481ab16c1552c5946763ec919ca72f0acc9cb4943819600fc4a1565b91b259664969630acaf1b3448f56558c1e072c449563b8c1e58eab29c15b04695946233833aac631b64b185277842a49dab27d64f23ba118c23887feac9f11bc23087feac9b0bd48e350ad85d642b286ec60f21b923c6366873b11e1592e083810b0bcd55c632f864aa6a748040f485510c3650a4ab89352a1bb06fc31b40b9804215440f890dd0172029ab24d05309d23692b19d6331fc5591e16286af0d8d5916a4288d2821b04340da56438c36193ab19d6332c83139c7ed563f83de0c12b19d6331fc558f68b68878ac7706f44495639821207a409e55e78cbe579ab19d6332c6f13b46bb546d92be51b4a0556358b62528ab19c4e50ad64794701563186261ca2b17c1f30c9558b623481ab0469479602d80cb007e4792b15c1e9148158a6af387d123e9579e326864b0b8e47d29c3c6df2bcd3c7e30d93869d47074c0ec8ec0818f0cbc063846306fd24364868ea3039a076c78f4ea3921a3a8c757562783a6077c7ce471384261c4c1075625891e111ab11c5270a721c42b10c0d900ce257c11492469e8f3d1c0e381df1eb13d1e7a381c920613e060e9902c9d773e040ef81db1d753e067c081d91d85587e050914b097158761768fc8ac370364197822b018158663078d50909f2d8442792b6ac2f12541638382a43b060c90e56158aae367ab09c2fd2c231f7c38655bdab7a2d829f7c03b1f2b4fbc2be4ebf9d7e2d847ca55f58a9e1f7cafa92f185fa4bc2992c54f2649583e2a7870b0a72191a7c3c54f1f0d577e29195deac1b157410f560b85da362ab04c161056601da85ac05b01aa010485a56078c7218f428b84b30af53c5e0e48f16ac0b030c1169246ac07139c2be5601a3a206caaffc4e7292957f60f3822521ba008406155fb8cd216221cac781030e0e52afcc61f262957de02d80d3239157d629c864cabe74e2432755f190ea236aaf7d45501351c4e08481b48a63148c2988712abdb117c8e852cfa30a4b3aaf5c15b076957a622081a7088d579e3569240abcb1a0c3d8870cabc751a4ad5c97d2aa949a60e592688ae70be42b9537d8a0e4df2965c037259520ce0df8832a55b00f495649bf8eee26fa8ccc3592b55439e2ad9198990b0914873440988123212a28c55728a1530e27694c2a9530704a54540f8a9e503a409c3c910254a5694a84c8a1ef1cec87b4af18abe2bc20d1c60f0345146e008851aa99300f4a6455e18ece1e2aa88c0332a213ebe17b8faea833154ca0c544188da5102983c4a1260d19de2538676a4d700f493550f5853e43d2ae0c5532b8149560669254aa5b0394a96546f8abe51baa5cc6672971) (q (ReplayFast.packedGroup 6 0x58ba98dc205296d46ae3079372a18719b44005035a32a4b8a5b2c6610b92192a47ec45f083f107c8e848cd830e19840fc864b0512566409f47e789d2487a08bc11700e518568fb91dc8917179c301407980f23f8a18cc4650939058e30d81b480f33ee40b1873f00f21cf4273968c83cf1de434d416b92ce1f920b1c48b00f2139c27684e5007612840b1823d03ce05ac033856b21921a7430a82f72a0620a4410892b22fa24b446a95612cfe15fc6d986cd290a1d4c37f87270f2a0c6431387e711fa195a30ac4e509ce079c2768db083cf016c0698191011e079c2b584dd28da257a115d0c32a05079e159819101a6016c01d8fdd05ee540c414892b232223541ae830f218a03042aa822b0afe194c165969682c7122c03c84ed09ca00ec04c81e72a0620a4496816301fa1854033856b2192502cab7869d061e36cc3a9c5592d4d18560b18079062f139c2768d9e82c7122c0f3807902d63dacab781630ab23fc20b1c03b2a0624ac46a856b09ca016c26e85e10bc64324414917d10420bdc27684a10afe555432994b5290a42bc7f484b30d0e1a140b188cd1dad05aeb20807882c71b34a81882922fa51fc3ca8825107a464417b81cd0c2a0494128816b02c60d7c1b18319062e597a30ac103020218520f3c07909da36c424582e903ce41cc2ac848b00f2079c01d809d0ea641cc272856b00b6432434e9659105123360c585c929151d4e03c84e71fb9079e03c84e72d0501e6245931b00f2079c80c88cd0e72360c5b2866d05e200eca19809d292e1a0c41285a9103a3ff427d87530de2403a7fec6072c121b225b2cb6505e200ec04e87390a2a55bc80548cd891601e480c8ffd05e223349f74ffd85e24fbc5b2d56f2cd920ee8ca866d2cd11bc601d809d292e208441285a929d1079e03c931b0916079c80c967109164c6c03c81e7119a122c98d8079013203f40f39019107600ec2be93ef11aa236417c88b7125a12ec37886f928160c3c2b58067217e13ec34e86ab09ba2d9439485e1231e3ff241dc75305e24fba0f3d0192ade0bc438b803b03ce02722c0c5570a29079e01d966d1b06145480540798916567c39f803b2a0624ac46a858105ee525c2be91ab0c5e1ec432985550a2e5254a678829232216a441d968900f2019c837864b2d0a07e40f392df206a53cc7ae830f29520fd41af407980f25a1482e5689aade1ec4329807920b25a160ff864a9077122cacf803b2a0624ac46a94cf2636026407e9685107636cab42c73f0076540c49588d50b020bdca4b857d235618bca4a85a92ade1ec4329807920b2192c4028431168d59a640288030f3a1fc47fd846f23b9567e245931b007659a4ab782e92b3d59a6b42966900765a2498c56859b620ba438b803b013a525c4108825117e207445c84bb0ee65a12b44c92b11aa52547ee55b787960ed2acfc09d12562354b44405180a215f2a36c5e32b6d4c6e7dc848b2636034c04c959ea63751b498d90192ade59c4245946d263600ec80c956f246e24ac46a88cd0af94c6ea36848b00764c6ca81892b11aa533ca5a531b89165aacb44931b11a95aaeab7946da8da3ee2411c82311a951b6245803b28da1cfca81892b11aa52547ed546da0be122c04c946d2b3f144c18382e9167d51b62ab848b0076144c174809d292e268c41285a90ca622e425d86830c0e062c0c094eb0d9150ee34186c8a55b183c956525580ce15ac864940b055e51b21c6c38d027d44eeacf9254a15300249de448b89163f8a482c3db2875223e39686c28917223c701848b120a139c27684e5019a44ec00a803f2152367a47cc63711f24ada89dc90509ce13b427280cd2276367c03390a98ad6257ca0590c9045642a2b53c6cd0e51241627684e709ca241401f96aa920b44ecb5548f791ee1c0a245c88f1c06122cb5347538ab2155c807448b9f723fbc39f848b006e08f425087531fe120ee41d890520c148565b092150c6d204e0a38812ab3f005400c80cd044a078cacf56ad8c124a6241dc0530e7e00dc2ab893f11aa234c46b88b7117e2074a85883b0975122e066848b2d5918de30785b1038a18dab56c0cd018a50f42b69417259e19b424c956f075a200c402828f0fd607ec3f090d90eb2179c98256a7911e5a9c701490580ce2414a0556abaade35c2b54c62f09715a9eb518d7689170314a1e856d259e505c24556a585ea1ee43814c83871a0f5a245c0cd190619840fe828f09160c12b51c03f0a2644ea57acf1d02fa023a477c8ef109a2bd2b50c053107700dc41d8074a9d3207445f94e8a17f15ac85f483b843e134cae4814910755a7e2ed93048daf592c98246d58daa1b5aaced59d0af95a762509298ab87570c5b0569b8fb22012b4cc75d0fe15a5e16285132bd61812b4ad597027d223e4478fe2ad27058409f5691894222fc7048838ad1f1b342ae8838acfb1b342ae8894ac6723b409753b38b5e16ac85951e5806e05a45b085b103a24eca48fc2f50f7223c2447d1e52c66223c48f48cd8ab2406a30ac6151199223e4478fb8a1cb460c14e816f21c950360e5940caae34fdca69488f9aee55c4447967d09421cfc01b8f6f0ea7533c46a88b709761a14a8588d9125a234c8b68871232215643438752acfb59f4ab78f64acfb1cfc01b923f0aae54c446a88d3056622dc45f84bb2a0a1a0c34e86c2aae3) (ReplayFast.packedGroup 6 0x22d4250855b299645ccb7c862905a620e28b9c8b911ae532c329855b116a427c05b821522e55c1645b96e32e073f942ad96feabe707dcb0892f10fbe153c34985392be55c0634182e529ea5c02a02d4cb042a5012b80d6e31fdd5bfeb578d78adfb5b8c73756fb8d060b94a7a8e6eadf35abc6ba41898082022c0c4808eadef48d4a3756f58d065742b79d46f299a4f2c853829f20ea58cc48c56f180be454ab77c3b5065a0e04b76c4650e6954fe289953eadd750ec25d56e986160df2b6dc0612cc93a8e751902aadb303bcb6d432d865a5b62b73c6530a26537ab72c0d52cc15b8eb6082f12dc3203434196df85925742b6ec1eb24c9595e01d9656adb7143ca9f409181de1444048569b89225a6ab6cc33107695b5e57496d592fa51a2b69c1cd03a634eab68d0a70e3e51bab67cd2d2b7a3482b66c1d303aa362aae7c4f72b9d5b2e34196c98a1a1b22b63c50d12415b1606e96bcad8741e41be56c18a2a35dab5fd0790d915af628695008b1b13dc2b1858c9ffb14347fe568d83aa073476a45158a2a0bc4b44c03b013a209440e850d292e16a440686831ff9534627b8588a96b027449588d51042427c2ad969724ba091ca6545158a2a3f8aa26c8bf1041145628a8d76a8674334401458185e24fba28ac2f100764fbc1a2809d0b0214547ed50578d06534228ac03b05e214549f794b492bb0f6ca26800d033921b6248837a8a2b21b46b9886d068a00ec2508e69009a0bc4b4b91ad101a525c343895d28664c240b390570a2a414a82bc821117e427cb4b83450e2e1b342b090572a0a087c41c92230e3e239c315968ca86746b426a834500763e4cb44851492bb5af4436cd77068a00ec2508e6d0ab601344ae82f128665a5c8d694972cfe268c42583c5104220ac375829b0572427c468886d0166189448082470cad08fe2ad88d511a6235c495909f103a498c92e823f26a15af601d8e69009a0bc48d6880d104a1a0c40e80752d770acca68515585e220324aec03b0ab645544ae809cad7307349a75185887a0c2a142c1e50509135626a925709aa0364b5c849b06fe0e0416182c70cda0264374830b230a0a2c21e8804ad73135419792e589364b92b5bc4f52191445e1e39116ad6b1d4c49688d928cd49ce1d786b6a29749cc8a5926aad6748846bd44e180c21382951d2a316c14a0e941809aa5d319ac79a46658cca150c3264379809a4d448d0816105660a149748378a56b013495a5645ac8a519ab58c8d311ae427c40e9452ad5f206c4179452ad0b1984b4256ab8ca6532ab4ac18703f21724b4a8b64a68f13dc9a34d3d9a7a56f46d1451580761452b00c0192c014cf60c1933cad4f0c2cb0b45158abe1452b4bd1ad21aa4d42b46d1ad105245f48715689a50646b2b41c8d522da597a99cc683267159fe2ad8f94a50715840268821104a427c40e80b3016a4a0c039566d91ae519a26ad22109a958be2b486ad2c825244b179078acd303c4552565f8d9a1ce437f56598d9a1ce437e5077a6c241da26ac4d51aed4bce97994b8acaf1584b21c32512b3256404e558f90062014aa5c79d08de1fc2854c09d10522084407909f2151512ea25857ca15342a405a5305842a0a2a447c4ff2a9515ce0ef857289ab19bc26a93052b1e0bc402684e509361ba401d84b1235a209440e96430cda200c402879d2b620acc03881610c0e4a043bd90d90b3a17640fb888eac8713a427684e509361ba4258866d100a200c3f795b1056601c40b092811fae178c83c55b18bca1de4364558fa60a13b43378e68a60b13543378e6d05e2013401d84a1235a2034a4b8821104a24ac45f881d11aa01cc0b0958f0b5219b4303930509f6176ca668fd6ab1f532cac786251fd1563e2ad95b12941135617884d4a2ab013401d855b23d6488c37a915489ab199c24d94c50cde1ba401d84b1013a209440e84d509ca13b4734804d2b1e201440185e50fde0acc16182c700e2058430392810c8a57ac14456418d5a1b1ab17c3310fde1cc2ac7c04d09ca00ec04e8825103a199c24d94c50dd212c440188050f3a1794159807102c2181c322888f9ff60a222f2c6c90d8e19e434d44d580760274412881d0cce126c3748099101a525c34185a929721794026807505661354447830b06f54ba610a830f01611356412881d0076013403980750b52199c337834509a9136610a828889ab0acc0b0804d104222fc98286c30bb61a7426a84d9009a209440e8821213e415c2ad80b32b1e488a82bc04d104a2074410909f20ae158405992232507051c22c832712891796406868300760274412881d0cce126ca62866f068a4a0c97487171cd2160473385690d5a1b0c159836d00ea1ccc398804b0dca1fbc27185e520f1160601d8580ac3f1ab43615283a92e16a4a5c803b013a209440e849b0dd202649749283056601d43f3804b2762399a447c88f10054ba601d809d125623543378e6928ce39c2928c3db038e0b7497451fb925622dc928466f8cde03c48fd458f8a5a14942c75609831a173c30351398b8e44e2acfc06709b9558601d86470c9a16a40db961ea9d3186c0f9864c94ef35142d88dae8cef010453b4293852619da7fec6691ff94d560f6861b26a952de0f69642a953070404d549592fa498aa45d3991f7951b639c9656a7df1ce42ac8f94a5a70acc96953738fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x39b405b8113245a45cca4b85a9030e4ae427d8d9e8dc739b442280b70076575c99c957501321b8cb3f902b1bb6577c4148821101e427c84e96891a9e35841ed82172baa44f40ce56898a9e1f5438586df246241a2b3fc55b1346525c32996578b5258763ea960eabaf02dc01d93392bad577e01d91ad0142071c6a755d7908a1b8c05b9575292e16a4b4a823b119955d62a782fd040a1f7cb1195750c9d575628b8519240555de17e870d0fba4cc2a7ac1d503be3962378c5570de14e3625d935d8d0657628dac5970292108a78fc84d02e11b8e2a78f1f236a11a4b0983e523a21b8c38553478a72193a932c5591d3d211605b884524ca0b24b6c9346a46b1a0c91a534785925b8c01d809d292e2084412892b0b5222fc45c88d509761a0cb7385132cca0184b7b9054a45b00ec04e8825117212ec41088bf213e525c916967ea5071b64b2b5265908a02dc16496d92dc63a5493282c9007602744108825117e22e425d86830a265994362804b00c21a742698e8ea4cb15642ab8ea127323a3a8b9d1ad007652d4a734845816e2114b4496e31b61362e0a3845921f52116b7e80b72dc621146d881132dc600ec8d68d8b296a419a6c5d4e71ecd2116b718db102265b8c01d91ad1fca08f4a734423908a05c205bc2ed016e45cc172842301de0b2428883832b7e16443fc95de88470b948b980b70a8a108c6c5803b24ca398c9a7809b0d062084964909f2c3a48c46b6526583aa06dc7758fc2a2e745cc211c423012202da819c1b72aed108e6c580b725060acc16182c7268e39b46bb854505ca00ec819949326fe206c0db81bb03aa22dc25d84b90d0616a49f4870d0fba3cb4084966324ca0f7caf58422a68f5b8c6bc80b71b164a0c15996fd26fe40ccaeb5283a50639b46bb8d8b05ca02dc2a2803b268e4d3c04d868310424b2484f92311fe14d1e81981d51fd14a0eb718d79068a5b8c05b8d8b2dfa00ec81995d7269e026c341892b2dfe4a0c2af8ff3268e3f72819c2051dd714342e4865d249224826c5c0b70cde3daa211d3e91dd50b4e07895d4816f02dc6c5842305a540b610b819e934f00ec4d3442385ca5b8c211902b2dae40cc9ae81b7269e1a0c38687d520594d76b6b902d05ca00ec250854f26ba3c9c0dd914d269e026c2d4868312564fa446a96ab0c914d762a782e50c3646d478f846926ba1a0c25d88b911ae532c329938ca6bb474438644238592010417284a126ba108c0db914d269e16a4341870d0876062cb49814088470b2402084a108465c2ca7a914d0b52062c09e969380425992a7ac1d51fc1108e17294f500760b944d3855b059201040dd81d51e5a108c45a88b9213e235ca6582432d2602ca211c109097612e434185a927d21c340d9842302854d76b71803b09424d740db914d013616a449588d520ce5b9eb7394caa6bb5b8c7f296e300764d74aeb809b125623545748feaabaf5b8c0ea8feaa6bb0b24b71803b26ba4d647ee84ff26b54d76b71935d1e6148f627f84dc85a7362c16980b6a45b5b44b7942d385ca0b24169902b0ab63d84020803b01d6060c1be8087061e012c05a882f125622dc04d84b9036e16a491642d385920b9416995d71ecd0b4e172923d29ea0b24172923d2bae156c01d84a1036e269c7b493892e122354a6586310c5212e445a82d310715c2616484a1116e12e4316889505a70b4c05a9693809659924d3d6112bea1a0c32984bb134e532a9c4c82f213e22dc46984b90c62532a91ec2e50592575cb718f6c9b17362c9c48e629b1702dc02082e50592362c72c80eb0306021c91e83829b170b9416495d71cad02de05b96932056026411e80f505ca00ec731855b2e125c349a7809b0d062084412892b0e1a427c40e88d506f22ba43ea8d8aae1b35b495ac55b007608fc95a94d2ae1340acb7197031b1d5a4e04c823d01ea5b8c9c497091fca35cc172803b09425c349a7809b229a4dfc34188250b520acc386881d07064d4421a842f2d255c360db81d51fc25c2e172970aae130b94b8496f92e1a53d69a7868329e95c3617281b703aa35d4b85c7df0a9e2756b1189d4adf30b942ad803b047e508ca7294cb09764ad4341809b2c2224acb7c5709adc635e4b81c55b2dc600ec11f94cb256a026c4959702a56b090c12692b4ae0f091c31c56fb8d06209c495870d10e623543d89606a7135b8c73793892df64d3a9c4c2e5037607547358e4d2c221f7c2a792f10d264e24ae2570189f63a3aa02c7c50ec102de05b94051ec1539645a88bd213e207c1bc5405816e40ac73191731ada156c089803b009a501425d94c3116a22f484f881f244602cca729492a80b156c01d9405036e57ce04d892b2d5d5016172868327d257cc026855b00763f0cb57892b116e026ca2484b91e4e18c4a029264abe71a0ca075173adc63f1a26cd3510ab6532c05981610ca6136205bd70122e639b4af980b727a700ec25d88b911ae3d9ca65865309224c163eb880486f3524c9e99222816f45cc172848f06fe0c3c01d81f7097622f440f88b5213e0de445c88d71ae6156ca6580b70ca64c12af9c03b097622f440f88b5213e0b94b7195f31ace3e7cb82c04d2926156c9e980b4abe700ec25d88bd103e22d484f82e52dc607dc24783791af145ce01d84bb05ca026407a934f03ee123c73697052be63f8c45c88d7116e) (ReplayFast.packedGroup 6 0x525c41285a9103a22e425d86831a7a3ff4b674d3d807602c408b811909b2027441288b909761a0ca4b85a90cba5872404d2d72d8d136626c88090d064d3c71f9307039a19bc72d480990124c1c735480985da576472044d99c7e3b0c1768e628233046408b80b10076027441288b909761a0c6c784d91bb634f42a79283101236a26edc4d91b1e00ec08c809d104a22e425d949701625b8c250834502da3c126c7c119022e02c4b71834509b2363c6ce8ddb2b7a35d26edcd8f1a81367601d809d12562354a658653104a22e425d86832cae525a6c7c03b013a209445c84bb292e12840b6917289b304646ed95bd09b23a5a316d3e9118d136608c94970076027441288b909761a0c2d48f87022d05b63b9809d104a20740b688208233046441681190162045c3168d9d05ca13641bc96130d065ae49e944d9a60e3f8208cc62d0162045c6ce811909b2363a819c04d100e4c2475d4d8f9b1e3e4e1768d6c9ec35b4c0ec8d5a9b1f5b8c1a2804d100e4c240ec8f6089b34c1c26c960b260e5b8c1a2880703b23f0a403c03b0942363a26cc2e5022e13647c981d91ad91366b71803b09420d146c7804d0ab600ec25081b709b21a0c25d94c3116a045484f8807059e488a26cd40f022d046631693070162045c6ce82e50132269c08c80f51aea0b9408c89a7260e5be47b4411985ca269c983848f1b560b9401d84a1009a414c0db84d902313b0e1728ec29d8f07340ec8e589b3b36749838ec705da39fa763c2e51d8e3e4e95a934e9d8f07647314ec386f23b0a6ced3071b3a39ac761d6130d064d3c0e68e569b3b4c1c17283791cd50e5e9ae934e86f3123c2a787df2c2607fc81b86932c4a55e41cb837b07560de2316cddb022e02c404c862d01ea3c147c98ec72066156c76196d71d763672763c55b05ca00ec76394e509764ad634190698faa1c327c9c2e5134e3e4c819cd352dae34fa7c9c2e50ab600eca72938c9d87156c76192b51b39269eb099033134d18b66dc862d1e09367601d95f28c5b18b4763855b05ca00ecb5894cb1f260bb46ce4f938936414a6cec1b71dd218c424d8f928c5b156cb71848f20d234fc31688d51b3a532a316c03b094224ac45b809b097612e431687730b56225433a9686a0d3123c172803b20a606dc26c938ca0a7156c9bf9263056620841bd909f2b353e4e26c84b89ddb153c386962320661932763c2ed1a75376e0588e489b3b194c9824d8b813a209445c96ea9a87209445c96f5097520b6176902a822f02c408b882d0592350c6b0d6f5269d350e6b096e3039a3db2416d221022f5b8c6d880b1105a5bf4b71803b09420d140268d431b165a5c8d694971042209440e88b900ea12ec1e28773022e3c426c5c04d2dc600ec25083451ac24c249838fa50a1a19744908d8f0aaa00ec0db8f932b213586b718f109a87013405896e3068a350c6c593091ac23e7a6c5d1731e0d350e02696e3007612841a28d4326123e7c6c7855b009a00ec2508f93023312e408e811926a23674a5d4d43adc63b1cb818f06905b19bc058882d1a865b8c01d84a1068a0274a4b8821104a207445c84bb0ee6362c6d38f0702db5a5c026816d2925362e11e96e3068a36c46b0c03b013a525c41288b909761dcc40e882109425a5c0269493078a539c08bcff5022d350e41680b12dc6392c6988e9500760274412881d117212ec3418d432b9201dcb5d8e8e9a8756f474c8661292e16a40b092b90de25c02416c0b12dfa5b8c6b08d43105a3c1c9839064905b00ec2ad95f32dc620b42478d8b260e07648174d8b9dda077c7864d439a864c1c6d6482d836e156c01d84a1009a136425c882d0ab600ec78693890c62514c9fb94ca9ac35b8c01d84a1068a362c6b08da71e0e40ac0ec8d8fa69e414c8a64d61adc600ec25083450ab6376c9a7914d01362084412909f103a358482982ed1b1d414e04d8825103a20843b9804d26fe4d440b6c16d022d376eb718ddb1b1e07646a14ddb8ab600ec250804d1bb63e4c41684b89f2722dcb574ddbadc60bb4776416d82da3fd26c5d6e31fca5b8c6c58d78905b047408c9351105a367640d82cf0025362e01d848f03fe4bcc26cc04d116a22f445c909f103e235c26c4d61a8a6350a473c0ef0a1e211632e8590816f158ca6840b1816202dcb7040b1816235da3dac5450ac624da058c0b11cda02dc01d969702c2525c2d486e38a1a53f21d3c03b29260f142af8af12a0a4f2c8538149053a1164b1983a686f30ea41a140b1908a39b405b811301321b8c6b080f51b3a36946ce803b2d2e46b44108825292e22fc40e88b9292612ec3b980b105fa40acb13837911ce362c3da90530abe2bc4a8281490ce64eca6c5d1ad104e21cc41288b9103a208445f909f1fae157c70493cb2e0e362a473cf9d20a2059c4738af086f300ec8d68825117212ec341881d2d76524a058c03b235a209445c84bb0d062074a4982b3104e21cc410909f2d2e0de43868b3f06fa145c2af87b109f60c3c7c9905101620754b834d9d8076027449588d522e635d45748d569ac339b405b8d61292e376c0c385a90076027441088bf20d23674b4f94cca0d3061c27d92b89bb708f4089803b2d2e46b44108825213e207445c949309761a0c6ed8d8b0abe414a6edc2b3047a587c6c5856120d1362e1e2804d244602cc14d8d8a9ac3)) (q (ReplayFast.packedGroup 6 0x354b60855d1d6e355c7b693071ed2139c32f87d50de20b947c2514b80a6139c46a88d311ae22dc45f881d09764d8cae3513da16a38c2898c683216b197c3ea854f2c1e175c385437f8a9e0dfa852c6832c1d3e167768d5b0ca62354a69484b9f0a3f8c06a8d7709d6014c06a884b1b8a378c0b4803500e62074b3690b4909713ac019884b214a4fd4172910505e23b62425c4eb00a6212c1729593220b4b1c7c3484b8a0e00cc42593ef056644147b651098a0e1b12882c6950d9142d628384eb0aba1c5c40c881d117e235cae393f90d3a40cc71986950d8140ce2839032a14b13ac029855d284602749fa884b27de208449582b3117e2354ae3857b0d3a194c28386c524521a542e28f0ca0d303241b680c2a0a7253438a50338b8a197c30385fd02a6065c1d483d325c540be06a8db09ffb463c4024fc7905245f4b2c868319793e4e2a586951f0e16ecabb4f878a96141c8f34f8581aa35bc7e68ecf1ec637ec7c0c4eb27e93d863fd92670d813d1627493f49e87154c9d4414b917e20740a5960c9e0b0424b314ec7ad8a3f8a761c551012a4eec30d81f12705369606a8da49d830f1c15c4eaf8f7218f272dc04325f9376e48d9658900f07a49444257a4d2234a06ad6e51cb6488402d80d50592144c047808b0032095c02d80d5032a0604923852f1bb64e5419580c106fa0e0411a8431083606ca12bc25701aa0b24289808f0dd2376c9ca832b100d095e91080d500b656d4091904b0592376c06a805b2b6a095c0918eaf0a26023c0b09395065603041be8381042a0bf423995d11f9a38947b18ec1104e218412d82530ca619540db87cb1f013b0604e91871a793abe6fd8ea380723b3a48ec91d2cb105e617d81788247396c0914e7f85de257272dc2c92cd5391e28986c69c8b19546f841238246380a71ec2c92789376e02d80d5065e030423183809b3b07047a146778a1e19da6c7c50f28c9095e2888256850b08941424d8b8cce0a3a6b0d109038e077c7574d5b807622dc08a4d43a7b2565c3864d35adaa5142547c1d51f01269e2e488c68b27053c11a41238a26048a1bfc7df29d1048e06a82c902460cac1979395011d048e06a82c9024600ec1be82e506fd048e272812304af164c19580d50ace2a3c164808f0b22454c2f8959e8247035427282c9011e048c195832f2729048e091849104ad248e1788fdc84af035416483808247139406a82c9011e095c0914811a8aa0272403c2c92dd1048e09180d5100e0b2404c96e8900f139440342cf85e20b3a091c4e501aa0b24047812304af257ca05846d06564e52091c0d509ca0b2401d805b04ae153c40390c506fa14bc3ea88c70cbe57442d4864d0d0612f40db88bd1056048a403c2c9151e201a12bc2c909ca0354547825705ca0df4403c32b22a5095e27290b50132488410980d500b60b240458019011e058401d81950302201c86280c106fa0e04297821508c611cc11a95d103661a0c38391930ff6194c40884e71d460284413886104ae3b048a58f9c90233f64404d14b1df9201e19592d089b35b4c7b08d3487bf0bb46ad42e3a9ea396c0e98e7e83431704085813c833b07dc3ef8b64801b06740d0800d0a3e0b8a1d3c3a7038e077c7ab43a79e8a07248174397809a509a1bcc437028104960788124859f0bb47e3419f842e44f40cf428d851a074c0ef8fa4851b3e140ea902e82db150c30d85c9220904960fb848f25d104665b088bb10e620fc2d8884f020218dc10a828d0249045e03084f92b59045625d86830e1902c601d8117022a0b24058854501de14442c695bf214a04641728d8a82330df496b868d210a1b1a058c115016204640b682cf06f20b241cb81cd1ac10e5e9838f6886f33c1475b96d71da90b3e0b68119022a045c16782c900760de41bfcd4301390de61bc882d05ca5844341934f039a3d9a1bcc03b06f21a0c25d934f117206dc46b94cb0ca61f2a1bcc2e520d10b3e08b811901620b3c6ce8f04859f0b3c69e43439d9a074c75b42cf85ca269c7694119822a0b2408b80b1023248841a182cf1d8e3582167ce451c7a391c167865505ca268ca7985572732390a1a1d22105fa0b3c9838e5b039a0e5a169c55728710b3e7228e3d1c8e19540ea94692df64d3a08cc115022e02c4b6f8683023205b471f8ec7269d05b69108114823300ecb6f8683097622f44158e3f1d86027208ac11909b20454167816d260e35d20b6d3072dc600ec1a2804d261205b417288070686076434184bb117a207ca4982b31f860b4c7b4416d8076128404e9497104a05b4a574343809a4c24983811701625b8c1a282e5100e4b5c0e08343206619acaca4343836e151417292c90e1a3da417282d301e2585c24782c322620dfc21f8f2d07be0d0a167c0b11dad045626c96e3007612841a283a7022a0274a4b8825117212ec0b68d76822b0e9c26c8117023202c41728115059e1a0c9a781cd10120de46ab48098cde3d82167d6131f25045617296e3007612841a2804d100e202434184bb116a22f484f881f26a2045440882cf1246488a1d3c4d9023202c46c783a7250639046a243a780760274412881d104222fc84f94972d2e0e9c9418ddb1c831594b634ddbab9e3c026c7c0b1022e04646c78683269e06dc69e865d2be9363eb098d3d85da3b3226cc117023202c401d84d9013a) (q (ReplayFast.packedGroup 6 0x95446c88db03a206e449688630ea61c9c18791dd042a096c239856b09e2567c0ad87e300ce432438b80950b6a377411790791b192e2e2da89c284ab1ce4a8b88d911b6218c496825524ee1d4a4e1c6551c6116d639c84b10c46145465e85c50ca617c435d8bab2a2e2ec44e18b8b11a61da4a4283c70f1616644a5912f0b69145635585e10a2936963c087609b1b019c2b584f121921aac358959f0bc617846c685f1100d14562548549197a171434b85149b1b0ed436487fd07ae1a5c6a5d18f0731201e86692e310060cbc23891dc8a2b47d43b0879f0c8d0b867f1834301aa14546cb80d51a8203546b882e100ce15ac39c85590d9a5b8c8c384e5105224acacf90c9125a235434e86b10afe1d4c3938653061e1f8c8ee815b286514567f187390ab21b341a188070a2a3bc470f9187039a212c414892b207245f449688d50afa15fc27286532d36407c17c917f0dfe1a0c3d88f608a2b035427685151bf9201e4038ef51c4a27560b480670ad61ce42ac86cd230e07344148827125624b443088d50afa15fc272865321921a743a98727061e1f8c8ee821504a611cc401480781aa13b428a8dc5006e13b439c85590afa235445b88d7103a05a403b82b320ae12ea345d1f7076a0cbc06445798d0604148454343822a3daa0bcd65f22fa236449f414b85e2378a08ac3430aba128c06a811513aa033c865804502f23d0c0a590c7100e0b943458d8d0b9a53bc2728d750caa1ce42ae84a325ae15e46a58d4facf2234a345cda32056369cb1d8d4e829727541a1811502961a2c6c6c045019e3d0c817468b8aba03548778045019e05e406a8da50d1636326d2c0cf21964b424eac1150686275476384e51b4a46241708e2f07b21a548174e2f81aa0bc4717882922fa596434183d89d8f275408a8343029603549e182e11d8e0c8c6bc4ec7a8ce38ce46a892b05e238beab28d7493ab045406a8d6f022a27546d28e2f1a6a4b42717c11505c1275608a8343029627544d3d0b5134e33ce34994b093ab40bc06a90ef01aa345cb718d6e928b139cb714581a8765962170c0d51a39052e6d2811582960d0c9e7814b068601140678f4302f2432c08a855d05c213ac7e98fcf0d163efa170c1151f99052e1a1814b06463f8c4a282e109d61574a11803309d616047f5494582960d0c19183431fc6052c170855d09d6251446a916d0946173428383d90d064c8c70286d909d61ce437d8e010c5633ca4a2d3f928ce38ca1ecc0490b9a141c26342e185c2052e1a181151fc60f64275855d1c4a508c0a58fcf040b0bf42a782050fbe27520a5cfe3022a389408a84eb068a052c7df43d987b23892350c1bb1e910f662ae803309d6508c1a28581208e052c2e4862d20490c8e2a592cc85c34f0c1a1414b8db2014c2ae803305da54444148821104a203c45f881d2a0a01cc3508167128a0c8c1ec82e0822b0d0c0a58115019e1a7e0228178822b052c36c803709d20d0c2ae84a31d8e38bc17e81150d3e38c443388b72719045601b82050a9e1f7c08a88b5117220e446b86092bb6534a717c4e901aa38bc7938d350a2a3faa717c6d90aba128c71788b5117220e446b860929a6194c8ce4e2faa1616a4316c65f2635052e36c84e906861574251814b019e432c0228f431d8e18b47178fc28c5b1b64274855d094618b4717d3f911aa234c46b88b7112a22fc40e8e088d170bbc96b462d822618b4836414b829638bc7938d350d160bb47e14f278db2157434f8e309c5f1b642ae84a3205638bc41695111042209445f8839103a22e47048fe08d3f13a493493f8829700dc27483430c46052c701868b10ce0bb4167892b0a9e026c2e4935503763c9a316c2ef0c59052e311803709d2014c1a18113094640ac6ff81d3229a511c9a78821104a1dcc0a5468b806e13a404e892b10cd18b601b84e9094651b4a3386870d0a2354469916d116e59f445f965f2a1658343ca859926e10d0e7b58fe30686033c316868b24524ba406a80cf0d3e035496352e9a5d23b3c9758ed8a5d313ac029855d284e207446b93f91f9e4bac7f55229a452499a968c0d51b5548a67f1862d2452139c2ae8ed527f21b64934c8d511a64b4446b522989ce47947f4468b9fc61a2c27592668d3f431c6cb468b81aa0d0c7f1862d019e49a469b92290e7224fc46a88d3117e571c34f916d0d9a128c76a8ecf218e4c8c172860b0d1549a639c926924cd4b5e39c86550f725a0c2bc5229a45234dc39c86cd0aba24fc46a88d311ae3b54968c8b7103a5a42914c4e70e72157493492291ae949a6029893f27ee509a316cfe30686035431684eb09ce49a2963c2ff1b6118b63169266a4d34e6c6b7526781aa35da316ced71fc6014c1a194271036207445b88d728ce18b4a0c8fee8c5b014c7e881692986542c34185a91fde0bfc31652298caa570a8f3c5a929dd44f62d4850729dd44c646a88d7125622dc40e92632a160474ae44f858a0e1b22345c7392cb21bfc3ca876d0d15212e32a95248de31ec431e434381aa212c1a18ed31ece35cc7a28dfe8687157406a84e70686345c6e28de300a605a4a1394752986207434188d728ce44f4702434381aa1bc427396c1068635e47a28ed8868734d427383431a6e35d40e69131269d0d0e69a803b09ce3d144338ed5125622dc93184bb06861a0cb0946f189ce) (ReplayFast.packedGroup 6 0x48ea343c6870da1219e69a8866abb319a4a4445ff8cba17faaebc7eb0e5d575611280d912bd03ae07595b4ab8b0134ae1c325297956fe84f88bf2de5451e27e9146828b1cd4397830f0d3a0512adec0e92d7956b6955932eaa4315b406680c5287a4b3a98bc499262d1d4e39c8752a903128cb47529fa8f220a449585a922fa2354a4050c38936430a916c4e72459494e92995210a464a7aad5d66727054fbe46a93ef11a52ede10b8bb68ba71a342e9559f808e4982acdc0cf00f14fde2be93f726a1565628386c6ab2313c4b17557d8dce4df2abac5752abf1ec4a92c49b1e71510e2ad873f27c615f2063d44300c60ccc06396c2aa1f275403c54fd89f658baa5ac033296953d634184fb0d8153ce459801524c153a69ed908aa83b155c275941ca9cf42bc8b7918aa9cb44cc19c547f8d9a51faa68c31b25fd52ee3349028a96f13a499454b18aca24da7fcc03b1ff14e4e0249392a95f13dca4454a9aabe20829e0c561278152962808aeca92b0bc4b21547781c654aa076c0ed0a222a9208cc03d023151d617b8fdca55700649555471855e0ed2a36cfaf2949519617b8feaa8b3412ca2ac2f71f614b0e01d92c30979514e2a99434a72714042e6887ca34b4e4c4174d8f81ae363a1f0c61f07c1453e01c91a5229e52a242fc1cd10be461aa1cc7d512f150d60f19348a1bf437c0fc93712b322d92264c683099142a617b83112151506603c80f6a82303641a153f586022d0a9f7c851213e067a9f4c03b0942183c41c88212745433e10090cea70b1b3439d964ca57b259c9db50378caa1cfcaaa88d511e645b49c2479386021f5c81b46ef81d2428a33ac6750dde1e4c96c526d8392498a6eac73d0ab215fa5fcc03301412fce10b93ca97e3027c414882722fa21cc936870097ab07d406f92888dc309149c0440997aa10243708bf107e22fca370c40307ee2fe20a8c14f02a2030a0d2ce171b8e07146ea41558dc21a02096c155034a04b495e53e5ace620ba9e9d0c508da030a9ddc1f526914ea62b59620a747072404d539d89d6155ca11538d81ca518a8d7c5a502ae0442113c1f10c36154433091af01ca19341139600a713197cabe520385d2559243ac85910ea480a811d0232b8d4b360b092cca707019c2b590c8a6e307e40c39338a6c71534868535da99e1cf446a8f9510e242de00290b6a6ab156c91153398b9204fa091c12301614cc627d9640a64b154c06690d0a63707eca8953058c1250d297ec4ed299e500494252f785d24a0a979c8d7103a234c45f96a0a5d316ccb3d52e78a9e1a0c97b52d78bce4a02966c5a9257149fe32985a9032249fa963c1910a264ae293bc0d500f122a602788a8a4d315340f194d4a4c3152c93051aba35645fa930c69525cd48a62a59410a3571f5c181510985661a54884519d91aa234c495909f21cd01f63f887fa80f701f403d802ea31300ec9a7809d036e51c28a5c037229545fe2a586950e1545ce32a803d28ea16c428b9458a29b13b48b950bf8aae51da819c4e700b240ca82bc513169d40ce39f831123d540be383869aa04b1954a874f618946155c94c4f2d89d6509a793d3e5240d3bc617d820c9d8f23cc2ad8655037e183caaa88950dda18e2757c55b042e497484f88d3105e23cc0268655037e183c41995550c72003c37688949c67234ca8b4e2f847206b270fc2ed2505363627680b0975725b447485de93870edc1f7916b1215212e3b889e490471dc43cb88ad1152221444c838907ba044c0cc820a900f0c0452e47db827a0f3c0a1468b8a9e4cc43ed870c8ba71a4c9924515a132596212ac68b1fc609541a18e2901aa367c39c85590a2a201c82c87390ab21b348c485d324c2152427286830afa2354495916d24c61bec0dd87b1296e3caa403c9d520751a2e12a8fe310461a2c27891891386019c2b584f121921a74acf87390ab21b34a8b88d511b245b449687530e4e0c3c3f191dd02b61ac435580490e721b349ce85cd07b2178429385290d061a5c35d86fb2cb21d843d882e50f5e0decb1684692b6e08d40d381428d1713c48c480d50d1638cc425468b8e72156428a80670ad613c486486b12b3e462438b85e30d16201ca8b88d51256498c5c5c1bb1e591a2e2b5959f0bc6173403381090d1606348d18607036e194c5c548239fc6208c06a8d1d04aa3f8c4118d8d1755377e00594849b1b389439c88d9125a019c85f869d0ea60c3c8ee88d5116e044c25084ed006e542c25d86830d0a1a1c6c68ddf045e15ac27d959f0bc65afa6c6c8d3235652125d5d46709da38925c5d4952a2d208e411884b11aa24ac06a92370076365a411c0331046212a4eac4ed2dc5212e2b584fb2b3e178c03390bf0d621c5ca8b88078ca6201a1f0c10907c2598a2dac1d71d5d0b8617c870084b715ac27780672192173402484c70cf212ac04a8109274600ba12ac25506860b847f1825b1c511456ad5942084b71ce406a8efd0ab21c5c425903320b1095612a8fe305c203546a080d51a3a1ce42ac871701aa212c8198daa84ab09547f182e11b9a019c2b584ef2192567c04a803304b6145441195168a2b1954785425b8e721b342a48cbd0b8a145434186532a2e2354495916d24c61bec0e981bb0f623b34ae28ea484ab0b847f189d502d2019c2b587390ab21b3404a84f12b3e432434e8b8b2a2e)))) (q (q (ReplayFast.packedGroup 6 0x1b1aaa1ce01294f0ba47db4f1b95be45ec34d46a18d42388a3d0c4612c9a1e826eec4a9095e1494754869a9b8303ecaa180f2921b24346e08ddd1b9606e46f7407fa94e01fa5dbc1bf176d3aae7558f1b1d793aae0df81d11d5501fe5b483cf00fe5a42b49c0810a560b32b48c4832cfd442e06b92769b8337048858dc29b8307440df8dc0a1d30bac874568f807e0292a32c7872afe27929fbc797078e560a948d2911de607347c5529183aa076c75e515d84fa02041bb915d059a03f42b3852b126d458607e927701f1410e29e8fb68a67115c38e94a280ff2da42488b690a6609f41e78083032e01fc215842d2522410c28680fca08704ac8b080ad0a4a14ac82186c2a523120cadb4b45a526256a299cb69085e10b42fd8b2527ee2cac948842b08320fb498a807f014a14f45a28b4b169214cc3b682d8a7ef4c545b4842f16564a44215842d0bf63edca3293f71f6e5a3c6b5407f879e04d403f8196ad1f020c59255438a8e02b2a32c50d1f694fde2b8806d164a03f407d926922f63ec298ac49316d1282e2ad93f68a7b519470043e19e0a0f8498a453396962cec5a4876513c909c6138853314150aae5b4838f025604d42158419085e08c4adb82ab2d1e14f43d793af2086282c138453d8a7a550ab47c53b0a6a00bab3fd67f0d915a2602d80c8969b0b445de4b37969a2cdc2298b3a969b2cdc5a38b4b16922d34390876529455a1e01f8b42ad070ba48744b2b8cbe2caab3fd0930d812cae5b4842d085e529c3254111a35e04442d085fc8d431a847c54b2596562c925c5cfa3171638c2948cb69085e10ac386515d84fa4572295c52b0a4a0a825b4d291079e2da41d7849d030e553ab3cc9a1130e0d3c4c0516388aa458a881d10312c159de20089e4a3db47b432b49dd93ae277c4f889ed0ed259aa32cd1ed0cb108de4f38237005d276e4ed89dd005d59ce390943ea4e3152c938566d8ed21dbc6105293a2be45d2717c3472c852f661e38bd896d30f3cacb954f03160f3c94882cd1c5e4a4c5b487faa03f40ac6c484eb203d59ae3c3966392ce45d2b2cc6b70d81595e2a9870a9eaf1ba41824f239eae3f140eb81cb1e453d5e7e28fa5037a3d5a5b3c3cf2b2d2cae0db8b6716553ab681581dd03963ab29bbc33926ee0cea928c2ed24a109a613484630469593623082ad2b6d4a46acc92910bf61fec1e78393219a121c3aa93d920f21b0c35787f0a24704c4aa74d9d8a4a14d43244d61830e069689181a51ac2076c6ce41a5a2460692b21c29b222d52562b086cd29294d1e2949346a5234a443c086c9090e41e2b20d0430d8d3aa638896231d5138be23295b68463118415795b6841338bc11841638426058c1044e1385de384a891d641224637040e58dcaa247070c891564183b23582821c2ab2085445631a8633158d410e15882a497e35b346ae4b678c6a18cc5b34b739d821d9488a878696d317ec3644b2785f21ee45f843e78f460f9a592cb2b164e18bc5924b2b96562da43188b72a003410c80487392001410e39f873b208558ee38f967aab0f17cc86485e6854b04d4ac342a1854a0a829d6c79708ae4fcc4b582eb275958ce1ea94eb010255428f3c4e523cd58b60669362a78b06449e24ddbacf2376aad6d2f5060947f604792ab23fa56b2b13c19100c213f4a3e56258a26589211fc033047d589678e95daa83b159c49b53e38a8e24da38cc7192a0923be2ab803709d2014c169941d11aa234c46b88b7117e207425c821f00ea16ac0a483c511de177299bc037266e46b20a2c0590abe05128f8d42103aa47c29efc55b27c6520a763c55b042e20cc059800f105e427c4698ec682a300fc06580a8818b15b402d80c50112022c9e9815127bd0a86150802e8eeb046c3ba56218e42116c3c589670fd1537e2e694dea8f716c4a3d50bb812a15b485d4119838a046228ac515013d587e78e808ca85b14a4a16561d8ed64edcb09d3ad12955016a0293330f9e1a4c38654058e1e1c44349868d28092576428887112b958462879500ac1f3efc1ed8f28852f19f414b475b8eaa1d6c34d549ba9361e2ab05c79b0fc9580638b908492df1c843f28745126a25ba56fc20115bd57d61d783a9059957ce2ad93ef15d10876026855b0afa08748f55485a7965004169522580664894a374eef916e3bba719d4851c654d4e99188d4901717249a942d790160b5c29055df85b647ba48ec91d2a2d47ee029941ca16701cc8fd881a97eb05248594b9b97ea04745cd4bf596f6047c5fa55db811e022c02f9394aafb14a4abe4adf8aa60c0456f549ba93a1d1295dc7970f7a526c1ee4e2185360d1c15c47c1879a565a23fc7c10e921f0a23dc47f073611ea531c3b722d64f1a523c283093928b62b3858894471dac507ce21276d282e5058a2d141e0d2c5114a2d86aa0d1c5314a0b948e282c1a78a2c89c3018427980432576022c2f686bb09c1569e2a680cb29a9566e02184f300c20232a1cc1d5039a3ba298bc66d262d212e2a794388dc30fec42543c187821b82113d38d044d045611e8114919b1724466426384c659da94ac1e925294c8e2519322a1ef158487b526981a2566a751c0df24d11bbe2a386ee96d704245b547938aa61e4a5b2c03b1d450a4e36d829283f307e45b240b9802a02e290ec0d3243951061e395a6a477053ca2046d18abe) (q (ReplayFast.packedGroup 6 0x1fdc5b4848309220a042fb842b08320fb4adb8299025601b413886f7067e14ac1188c53199e0ac6a2083c7224d08c63a287651a0e0ac4a178cfd113608c44b59179195d1d163cb87bd2576258422b894d1a0e5104635452b837e07240e28de51ef62b7c75c433f86aa0d2c6338c6b18a6311c3b28231275a1c7463142719882325c64a8c8b28820f1c3c8876508ae25244a8894b22be21ac47d87e5057e1cec3de412b96d2120cadb842f08561fdc24882a104e20a042fb807f0f020f3c0cb85fb0be204ac6ee9640854309a429982ab0c6a2da424885f700fe1e04215842f079e55e42fd813502561d1416685f10cd214ac9a08ddd1d52130c1508a39067e2aca3a2c07f031655e2158c4570e3a50bc93a93f285572da424185f700fe10bc1558ad115a60ac46349579026a04ac15095b685632da421785f70556106466887f718590aae44e87f716d210ac20c842f0556323466f8ce305621d1462c42b196d210bc20c82ab15322a5c248807f079e55e409a812b05421e82155c89d0fee2da42418281085e0aac68a8769056256da3d0c18b05990ac65b4842f1a2a10ac64e807f079e0a641589579032e31d4036835522310ac65b4842f16162c342158c9d079e04d409587a118c90aae44e853304d21fdc5b4848309220a0403f842b085a0fb422b879b2526252445087e512d6226ca1781bf03920aacadb8b372af20a8c09a812b0e6214ac0568df4855714cc13481c5037e1fdc5b4848309220a041e790932b6e0ac415581971d9217ecb2348a196d210bc390871d11422f6465c82311a1922865b4842f079e228465a8c6f05460b340408b74914308c48498c4c913b14cc13487f70bee2da420c842f114222744a4915f130618d4689917519b5260e681917519992286687863519fd22765b485f7085e1e1c3b487651a0114ce5b483ed085a10bc20c842b0bee1fdc29988a11836307c60e929312922272450cb6907da10bc20c842d085617dc3fb853311422f7c5f08be30eca1e5c22b89831292457c3f291790e3a2f4c1188bda93071e1c5ef48a191422da41f6842f083210b421585f70fee14cc4c18c2118263094b3691b30f36115c8af82d10fca2fbc38e82311831260e3cb86f70f7a59b43b28c1091432da41f6842f083210b421585f70fee14cc4b08963129a24d44508983169a51041688bed04622d125a6cb690bee10b42178c2117b2304a5a2c35528821bdc60b8c230e3a1d0a4c1cbdf28822f82450c95b22be0f3c5b483ed085e1064216842b0bee120c3fb8533130622845f18bbb08ae4fcc849871d17b5260e5e78c252126115c3cd87e50e3a3062450c95b22be2da41f6842f083210b421585f70fee14cc4508bd1169a115c9f982310e3a2f22450c95b22be0f3c5b483ed085e1064216842b0bee120c3fb85332126228460b8c2308ae1c749f948a192c2253444ec7650f0d14ce5eb8bfd1802300c5fd8bff0dee1e44b3682d90f7909a65b4842d083210bc1f68983113a09a42998bfd18022ffc5df86f711425102299c269113a17dc5b4842d085e0fb42998c1b181e30748ae8bca8a6709a444e898316d2124421685330462197c5a68355202514ce134889d0fee17dc5b4842d085e0fb45a28bcd17922f145e88bcf0ed214ca5a2c2690fee17dc5b4842d085e0fb45a2966d182230ac6094b45968a222c4a4894b22be23ec4f28c19184a1c7422b960a968b305c6108533184509a64c18b69092210ac21683ed04d22d1462a876f18ae27944b0895b129a457c63887f7111645d46884c7186aa1bdc63881350cbe405452e954298e301fc1e790f898af2d1462a8269113a260c3fb8b690906124403f841907da0f3c62b95b705620aac87c4c578ede315c6708cdd11161bdc4504c578ede1e44a0a896112c6253449a888b19aa336438e83550dee1d0a62acb4504d2260c3fb8b69083210bc62a8cdb19be338c3a2c355078e2f644a48951122221ac49a8c57194a08c466b829d0e3a1a9c15f874509d617ec6654c5786aa0a6c7604c5593061fdc5b4842f18aa457c8ba8c5718cb0b4465d4c5796d210bc3fb8b0d0856120c248889d04e201fc1e790f9026a04ac3d04c55968a09a403f83cf12922f6487c8b69085e2c1c21587f70906124444e827113060f3c09a812b0f420b4465c4b4584d21fdc5b485f7083210bc5a28cd1185b34246829293129228025a2c2690fee17dc5b4841907da2d146678cd30eca51043c89580968b09a44c187f70bee2da41f68c2b19fe341c37b8b4508fd30ae5b483ed078e1d9488189e484d322743fb85f716d2106421783ed04d2319c6358c6518a631a422b876529461c743908c630462311a44ec98316d2124403f842b085a0f3cabc81350256197c6158081113930ae166852b015a550a134c98316d2106421783ed04d12276b47954284d31fdc62a889d0332066c1348c2b185a1da4a324c5598b2315c62a86f70ede1e1c450d57f08fd227644e8c7318ea1da43cb82d928292276a17879b113a22844a68965282a31c49fbc7690f0d45763b493f693070f3c4c190f900fd260e5b4849100fe1e04215842d079e04d40958983014a02b478d96930cf22cde2fd86c693072da40958135092210ac1e785fb166e45740c582cd130626141504b3796d21fdc24882810856106421783ed031619a407e8b370462) (ReplayFast.packedGroup 6 0x17842d3852f09b92f5e80483111d1525ae1ba8371011d23dea77908b0b521a0c47b863a84571cec17b896b06360004115446d87aa11b23e1c94b11f644bc37988050f861eec1e583ed17ae044c1c84ebb823e272a75cc79128293aae88f8d129d5311841b78e16941f0f245074e1784fa472a448c73b1122597a6e1cebb19c2370c0ee8dee9bcf1e8c3f04cbf87e6101465f43a38eca4c3c3c583a3223933866f3943919c2385a6f3cebb1bcd037606e94109d0345ac23d45ad8ee20e1c2d68e2092770eec08d8771082624ea611c29f2c750dae1b58c229bcb18bc23f4ddf86b211da6eec7072425375e051830688d3069c23484289b9310e43e04bc5884a2f126e3c04123f9370613a91ca9a2b0f441b8849c9a27113423b4d11879610ac24e4d0fa3960fb48874d0d878611f488f95e09a131714325484d87920524ad78843109a43844aa85dd0e961e2a5efc79717bd1d260cd87489a0f4dd406449cb8776568a470c9ad1396274c4f789df0776238408f90ff2b453416090811d1365340e0cd82431e4133fe6e481c119fe37a2680c90d060249a47558ef31f1606e47a44cff8372375a5efc63317bd33f60a3951e941f1dac08d8a0e99c71cbc157873499c307440eb8dc68cef156c9f7857e8bab1b7c39741ed8cee49da0b6c1ed02d917062e085d52415337e2a680cb219d3376942831b0ac24e9266dc47503a655a266cc2f7062242a4369800500020b7c84d894699af1e5cb0e4cd5a1d25a0c702487d808621f2669c0b109ca59a2236c2a308d918b62e4862c8b87170c9384cd189263ce2595c1870b9a2caa408c55b1021333e2e29684997732ec4254ccd8a4614bc9c44ccb82b6179a4bed50312fa520a65dccf3281d2dd62d48b748ccb14bc3324cb9ad0646b265ac56309ee40a2657d0a12171329624987d71e71327634e8c88838307047974c9791aa0b946ad45bfa3ea16fc372943680a31cf40284c9582420e22646c62f0dc1322e0a784712125185e1ea860484cb0ea41d68265034e08d21bcc379027914ee30b853b0a5e174a37dc5370a4a0c0437d871098eb1494296893698e70ef451148bb8f8a1f3c9d746fb8f9a1f749d7451f8a3e1bea41fc0cd2635049e080860f0b622d8445a88bb213a20fc439812698e3154c02281e92aba315407d4c6f8aae13ac9fc4c6b83de0bec8bd4c6985360d3c7604bab853e1c9483a489f82920f2414d889712aa4eda42ec1532b0d1d2622a83dd0442217444f45df8bbe25243c587490e962eac3f245dfa2be43843f2874f0bbd319e226930e98cb15042604c638ab602cca008ae898b322f440f88b5213e5c1262bc2c92a7d0e7e4798895073e18e262ac2ff14b9314e24d88028e8b1b342ad82f1064a256400280010e8a4ef2415c2f7215e246c492909f105642e40009502989b0b949414c4780c213fc0464c418ca62472616c04d0ab600dc2768e80985704240f480451ddd18862d18620984b1e5c8b14c2387a20a8c1664c21ab26378a4bac975290519d63b68674982700ec6094c1fa7a608d260ec037252e524a35ac06b0d6a432260cd4cf2cf6571a585cb0b1141305e07996bc98274ca4a46488d8e7a2232608c0e32d79303ea4486ad27f9300e39d955698031cfc4484bff8a22038c2a390a297fb1504a584be381c22f8a5fdc6d305de471a5f7c04d11a6427cae140c78ada031a5f1d0c71de24a22590c2e9216e4c6258ccb1916520d645904be1823605c488d93b697bf0f243b2958297b70f0c4dfc241270122c6127863311624f1a236c46d2cb9238e1db8777137e1014471881507112f5e3a4874f0b6d2f4613c8bcf8146084a4b8c45d025e562c476897082ef01fc21583b32a9e05dc8e54bcd834e2f2605e8232978b069c3c44af582ba52b2470c147048e4d32214c42927ad22263b783891112205447089650b6e1d3c3df44c98f72597a0bec2c9111d022e2d484c880bf022c02f805d15e9022e044808b058a05f25dfc55b0ab236fa5bac683067d2da627480b0969b13a4a8248d18db215744684b4b8d9a15844684b4985661b225a2c0ef21452d060ff924c9657141c95c40f181e22caa59bc5f510092cae33585010b212c962a295d896170accb644ad181ca431a559c0cf218d2a5e3139480947313d49c148a18066228404e4983a35a4264857496b86361584aac48a1a1aa1f9a44ec4ed2a65224648d88cf124a21fc84f831b21ee42e41af956308a2377c44887992a29226e84f831b21ee42e41af95630f2211444489514911b01642af831b2ab11e86856916f128d1d1684d94bc8b17150c287865d0b1519f60fd92888a67156caac43cf819a0a9694490c703f60c12150c4ed006e01342ad86f50afa47ac505953311a60a6c1e2909f1c4202cc432813788b2051c446413589da282a095c04d298501fe1e78b69085e10b4215807f0f0204ac150827d032e04dc09a8dc1012a120c25e95b700ca0a9433e8f1b01fa4e4c2b3869b05b3151449b413789222da2095cb6909222da4215842d05420f3c98a8197026a029409b8b2b025610642178b252a862d0458d8b4b16762d243b482d92ced14ae0e68514897b12bc29b8268867f00ec8ab84bc855712b425485250c9a1762150c07f079e062c87c42718f5e4eba134c4a90a4a1c4434d4231aafe59da095c2a104d214cc1558635113a))) (q (ReplayFast.packedGroup 6 0x26a40bb9533079a543aa99c28105460d9416681772a3f0a041518365003a1ff4237833923d2144c062543f8a4a00742129439814e0c1a919d193220750e4881417785020d941b58461135214dc292801d004a48cc38587110d7e26940448177131250fc1f6841b2c3a1e5c4c6543f88c200740128089287e0c0a919c3d106d61184012923321423bc424e5233860e48caa8ad46d1c09543e4c789a52cea2622a51c73d294511b6151802508da4ddaa6fc99d0de62682a5ec23302bd528e03c9001200d0ff622b879b02d705ac9db42818a5a14dc1fe8735225a0d944d489ab130e26844cf917912da24544a68973133a1ff43fd89a50eca1e2c9db83c9131225dc3c08281097a09c468843fda94611941fe54a393520ff43fb8025005a007401589871342265c4d294a30eca268429b852d0e2e1ccc35e86bb0f0e26444ce89510aee1bcca59c9350e81528e3b284af09521fc43aa912d133e1c7c3c3894912a2244449a8973133a1a6c35f86e9132252762bb8740a25b12bc255912c87fb26a44c7898713420d4422685370a5a26943b283c307fa1ccc15386bd0d761e2ca4e94a287fb0f0c3b292dd07fa26321c5c3bd071552b61e4878aa91b1dc43b28a7ea87f149400e80a721423702a15c725287d0d061518340a46733544c2447d878611f4456894d0f161d943b38af28df312b42558cca87fb0fd4a15437186e229349198a4886e31be437b86f515e50d96a468345095e12a44d489a1058626943b2878712a2255449a910707fa528ca5686e90dee1a6c4c2878106e20d944c4898f130e0edc2038d12a95b52341a289a9058626943b2878712a224d41fe94a30d76267c4d08537095e1d0c38b91270e3e261c1b2846f0fe21d5413454a3934212bc255899d0d821bcc35b87170e850ff6a4689a9134a1d943c3894b11f6254449a8949122226841a286bf0d7a26744cf86f312e61d0c4c38717224e0d944c283fd25ba2632a40c4af09560e8414d829d2902261c4cf89ab210a1c5c9f9548d935226041a284af095626844d29441129225448af8935291a528c3fe89ab22f2261c1b389850dee1d0c38b9085224d528e4c089a1134a51044aa91071296220c25784ad09561fdc4c783811bbe421c4c686c70d8641042fd85f50f0225dc4c993eb131152364d48981134a1d941a287fb2902445a3adc75b0fe1520625784ab05360a744c39087133d51f625784a90ec61db43b2869b15dd51965608a8714e20fec639545f8e3e2bfa498c933126225348af944114ce45e458451d596022c14502876511161e4422e91d4a8b325548838ddea873101c1fa8a6c93872a544e18a7e9bbf0efc22583f51bbd50c622583f508ed25be22d896e90cf13a4433427188ca09c264ac0372861322e1ea8c8a920b0b9c4824bcd8eee3252130c26117994a6e17e929aa28b0eec8a248e38242238a468c4a311a1142628494dea86f0f24ad753d78ae24f5aa17c03b097550462b196b6984b1004612540f8aca40a243ec0452c711416282887c8d6b15a435a4e098a2e3822368c0330da1208e1fd8822a81b149cb1453fda13a5032343c6cd0d0d4f5e374950ea2e707448b94255847a09529e3c4a32cf94d360d9890c958f2a5452582d114cd286e03c80fa8773286c52c8a3b077229ca2d6d34d158d0ee61dc85ac94c30a6c14e8a60a62b12a425681390c824c529dec02b0a6a06cc5718a7d152627ac56691211409105620a89cf080228ca20ac41507fe275a9d6c29f130d4e969d2827b050625ea9d2c02d003a009401589e304ee265a22fc6230bb109c629b853508be09c29c7cad309662bca56acac515ee12cc56a538194be12cc52c5375940612cc4fe4593884a464a135c47104d6164a49dd3270bd229fc2fb8adb138e092c0a4893aa69b12cc570534195d612cc5665327895212b498ac7830bb14c3e53a8121158d34166828a73023626ea979cacd024229f2905d20b0bb14a5e4fa812113f94a4e1a69642a4eb1e0434d5271940a27145808acd14fa051ca59526ba32642da91ec5370a5a1184b7652338de6290a909c525003a029c1ba80ac8583149400e82c0a4170074015813b0bee050a713d4591bf5384e71382f11c251be657586f916050e7629b8535095a119422f87af21d90b06056827701510aee160839d057539ce8c98a9497af2f5c19283131ce547f63ce93aea38f18bc4f151b3806613ac8d6892b0da13cfe0e48f3ea2df0ba4993516b8abe336273fc82f10a221c473f400d87b600328b1c01d004a48ca0dac5350369457639e8f94a2af427c45f96d0a25b0a9c35b5127933e1c744d551238a2603f288dc7c1079a4f64b2b510394de0fec54250ffa71e2a7a87cd0f907e20fd452650f9946a0ffc55750e9a1aa28d41fb8a6ea1ab0fc41f78a30a1530ffc5178a0d146227cc14d9123149642a44d750cfa16e28c454083ff14d942de85b8a3308222a6285bc3f707f62932854c3c7288233f44aa50a18a4a00740548431014d19de32a8676a13726241f7898ca13300dc61684b90976156c979923e9e371cf4b014ef3826e219415c4ef18322144ca3e4eef955e2a041f78a989d9342848d64127838600f40934ec182920f24896878a9b97018491e41b5805606bc21281b49b87462ca0094ce99c3370c67081d303ae073c6e545a7a8be49aa26ec0150032) (q (ReplayFast.packedGroup 6 0x59cc3f29601130d263e7c187e892ef1e6c22b84af095659cc3f2897714a925ee2018a328267021c09987c7109b1f449d7447b950629f2217caf72c162a42099c42f005a00ac00e8025132e04cc043884d0266263c23d8087003a149405480a7087a26443e9442f92f610ba4bfd275133925ee016802b003a00944cb8133068a021c23d884d93121df4426447b8266263c4d283c3010e4edc4aa91072112242c4bf898d08d225ec127840508f52a0e54184af095659cc3f28a510e2e1c748428a7a93230fbc7e2442f826610bc4c747d3810e26344d0873706a2261a217c0871176021c21787d3087a0c323e9c087095e12b48c788bb0fa61df46f389908fa71f4c11e842f132612b40998087095e463c7e290d51176200c8fe877914462f145218b73089e34325e2c4032a2a29f437a8a7896e728cc23489f2944729fc2018a4a93532a6c1f88a4e933711442258a9a932b292c51d89f3147a0f0c47246458df2180209cc1390c89264e4c28357134126467e2898507e226324bbc7170e3a421455447d38fa604cc043884da3fa200a3e9c42f0fa6021c3be89888fa7021c3e98213134a044c3b1838a885f04cc043801d005610bc147884d0ec61dec3e9877d267633844d689df13da274c08f838a909b04cc217828f010e25ec25784ad231e26a23f4c133131d10be21780870cb312bc256918e885f021c29a802b23a610bc6b0897a885f23d44bd441f803a00ac9044133883e021c016801d004a00ac4c98a23047a10bc099899b225625dc08989a50ff20f244d08997109a26542f589910aee19643c64133805a00ac00e8025010e107c4c981330ef6288c5e2863f132e188c4c4823d23da1fa2217ca23010e107c4c9877b16e6149400e8133014e10bc2198985178a1f7c66a4bc589520074256802b226a1762511c087083e264c3bd813312f6149400e80a7178a10bc4c483ed095212b43ec89a50bb20ef40898a22978b12bc25689a896e7149400e8133014e107c04384af095a126c248899312f61dec4d4c761121b14d401587a30f8e06cc47a4133826624340438b732ad61dec32289a9134a044c4bb8989131a26141e483f7144526a604384352bd904ce043841f02652436043841f135204ce4c98133121926a65e2841f13520d9c4c98977134226944c3956b079258843b589889353021c21a89a911760c325e2c0870fea26aa4d4c087086a14944d4955d16e655ac3fa83e7135626244c696630fd12dce20f89929353107c0438993121b1dec322485d8ef647f23f4d3b71349191625484ad0c8a1762392d30f13c50e961d28e18883f1c9404387f5134226ac4d283c70ed25884b358987131a118420f47258b52021c4c087250fea44b44d09127134a1da43c389491222457c3f4899d0d7e021c01287f9095a14b42fe885d0c0d1fa6896899f010e1fd44d5907507421fa2392c9810b52021c29b84ad0a5a12ac392872f0d7a1fe4a6e47258fea021a2c7c58f28be2c122c7c7210e4a2be21fec2ed1f890826231814f04110c26313889482ef189c41c408782ee12bc25683fd010e0c244c089a91342263c1df87fd134a1e344a88955126a441c6ef898d20824b743c08717287e1d0a1b2c23713dd0c26292853707fa0c242158711083200ac29a842d036642840438365092626a4a1c897b1ef638440dd8f3c86130c241fe83cb02ee0d9425784ab093a0ebc138923d0f024de2184c3fd07960c242c7808706ca149400e80a9135250e4a6389848b1f0ff41e5830906ca0c341fe83cb0a4a43441c843098a6e14949ec870a84f71bcc11b84011521021e0bb898113520ff40bb91c507960d9429b85350a4a007401289a12cf20d5423089851a2210ac9ec870b29be26741848fc50eda2634200879712f64e94ab582631b8209ec4c9897f010e25dc323862f078a36b43dd82b519fa2592184c525003a0f8c18481e3014d117e29b8525095212b4374870b0d26117c23f43fd96e626a4a468177238a14d40158981134226944c4888b06aa252c4c288fb178a31cc08983fd2142124c218841b12f606cc4c6890d0c461b821fec177130226945b989a913122f144d08355130a47141b29377131a1e5cb0e873b0e7e0ff481589ab0fee163a9bbd19313560c143c886e92c392f165b98177130226841aa8985238a59e4230898913520d9429b80250a5a0fb4a8f83fb131a464c5e280c326ee338c19e475b8e8e526c37487170eb52dce0bb8981135226944c493b71292457ca408b72aa7f1dac1c5551f93522624209897a9ddf440c777550f94521bcc512543fa9be26a28e2c98113420d644c7428185021bcc577910f14f12926524841114f90a0653e910f160105de14081770dd226a41b291c5061a50e28e2c28102ee1ba41b28525003a11b618280a885034714140836b06ca118400e8025287e1afc2368088a87f26a4a6f8176a38b547c1d6943f238a110414087fd08de05dc37482a306ca009429683392a1e030aa1fc9a902ee1ba41b2943f287350e44d0551f85020a8c1b2951f059950e637b8984a38b05dca9f91c5086e1ba41b28525003a50e211bc02d003a009401582370de627aa93ac4af095249d2a9fc537095e0dc43c08268a38b0f3414082a306ca0094a9491c5059954ce3f590ec9b4b12bc2568da4aa1f0d94a1f8307088607bc0fd823482ef) (ReplayFast.packedGroup 6 0x51041e382b112a213b449a875a857f24e454a8a27077e377c45688af10d224d493a82bf0dd213b43a349398eca0f0c755878a8fd312bc2558b03160e2a046d287e9155e1fb43f583c311f20fb449c9087225a29a451483511a26447c500493987da2c1c1e18b030a6e149457e92750dd24a6c36391e914d20d4438f8d1312721d0a47cc8f927b20f3436349818f0212f247ccda50fd612bc25586b707564f623f4c78107961fa41f683928fd32c0c01680870a6e149400e852d0fee2b9c2c48577205610b62488493085610b41eec71107b90aae3bf82aa8df72a242598a9086f3277c25989e684cb1de48fe402d805a09944018379005a09944024379805a2a7425784ad23fa463c3be8a7113221fa2016c02d0fea0de221ac0870a4a007421a84330fae124c1eec0ad22c10de60168ac504ca2afc29685250b120de404384af003a12b401283dd130223e445d918f00f23aa437d808d093203ea4c0c4af09561c5c38e9085157923e61e884af095a463c37dc4611582021c754849d137209b41e4878d13f625248af951c87bb00b42968537095e12a439a88bb07ba44b40f386c087bb12a4ad84379805a021c1b7837514ae28dc47e82d1150d00b60438379005a0dbc47c402d87ba0de413284af095a12ac0168a57210e1bec3f590830ec21dfc36046fb86f200b452b84ab095e421c232833b05461b1a016c3dd15860de4560876508ca021c37d8e17137252b44a48899005a1f4c24e402d810e14d4016801d004a00ac136827713f6276c0d78c2521222a1a3e9c4ad09560eb42f346fb95860de45608765157e14b413285250b12119455c853707da124c37d89b9295a1f4c4a58711146e23ec37b8fa90696404432a847e8df70f741bc8ac108ca054c03f8d0f14e10f76561837915822afc29682650a4a16242328087095e12ac1ee8abd210e295c302827d0f7e28641a7829b056201b447c80fd01f6472c37d807891f3295c0438375092228dc16887e9a3262a1a1eec37904ca14b4292858908ca0f743df86048fa70fb4016801d004a00ac688843114e2283c4ed47bf810e0ddc29b8525010209f48e580fb01fa01e4180871087bb1a7436343798ff609963e98ac104ca2b141bc83c307920ef454e89b914e21fe42fb807f15862ad40a9814f156e25c44fd437995822afc5628087005a0074012802b06f22a741bb82830ff20f4456187650f221e2c4a4894b1132457c47d917914ae118424e83ed0f7e1ef437b8a371a22106c2188a8728ca276c22b81c507b90de65608abf158a12bc25684730ffa1e344a489551222457c88383790fd22a1c3d188f9130e29c247cc7e9150e1e8c1f68ac50a6e00b400e80250a5a00ac202840313b628dc32187371bba1cd452b8abb225a2eac55e47e987de0fc45388dc9146d0de6228847706a20d5c52b8a370e6e45d454342658fa62b04016801d004a00ac3f987f715862a743b283c30f1625244a589551132220c88387e911f20de41d683a9079a0f5453889b9080e272c1e0811b13f6276c1328235150e06643cb844b07b923e6043802d003a0094015827904de276c4fd840d137d1fa6043834506e60db451b8a570816344a1bcc7d3010e0de40408ac1157e1fdc54e83c30fe62b0c3b284af095a1e2c4aa91070fd223e434982cd20820a8c5438a5706a250c247cc7d315821fcc56187f7153a1d941e1878b1296220c47c87e892ff452ca2848f9810e49d4b198a710226101c1c447e995821d941e1878b12a224d43f48abe86f32b0455f87d30fee2a741e187f315861d944dc8379156a1e2c4a889350fd22b043f98ac30eca1fdc54e83c30f162554883894b11f6252444c8653095e12b43bf9041150e1e5c1fa89e508960f743de83c111f21ba493a946486f326e454e8ac315822afc2d48a1f12a2252c49a888327d629c41bc87e995761bcc55f84af09561b04843912d14ae1c5c1a8874286f3007401587812af24f641bc84bc8fa72b043648abf14321f4c54e87f90fee2b0c562876528821e444a4894b22be23ec8bc8a570cd21184043836f15861fa43de86e900f21b1c19c86af06791fa65618087050614dc292802d003a009401583ed1c2e291c04683cb01f603f4538807908261c4405189da8fa728641e38abf095e12b41ac87d315861de43f98ac508a21e344aa910708ee22ec3b087c70fd249d453847e987da1de41f78403150e28dc3838de68fa711cc55f87b128821ff44aa91071bbe2a1c3d48da514e2101c888416b959e2b042598aee826726e425989c0810f04cc04384af095a1fcc3f489810d3a26941e1816b0efa26844d5912708a222ec3b0878f0fca25b44a695e112fd05ae09980870fe626ac4d289810d3a1fa409980870fe611444c289930fa61e6c4d08989224e05aa4c2c9a5132e262495e87e908a226941e189810d3a04cc04387f31342449c4c687e5276e56a43a68949080624444c286a30e6e4eb24cbc7e908a226944c4898f87860fbcad44981930226924c3c77d0ec126064d0899f131e265c3f48133010e1fcc4d58989130211449db919912a2100c84d886b130a1cdc6348986932f263c3f48133010e1fcc29b84af095a14b48968735231e265c4c489850806443a4cbc7e9010e1cdc84d8fc4931f04cc04387f30fd21df425784ad0ec21e8c4cd878f0956263c4a4915f1356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b42bb902b07de464c37d43858f3a09ac0cd802d14f212cc42e8a7284d712bc256898684cb066c016885d0fea43fa0cdc265033506e63eb869a8337021c29a84af095212b40cd838503721fdc1ee83ed04d610945808aad160e2b3c1db877f20822a5422084430896028c13c85f70c82271c41185d9078210b47828a071792299a212c26b07ba0fb40cd81b9095212b4639842502262b4c3bf865f0bb110960cd81b90fee0f741f6826b084a0ef425784a9276e31cc4a58955022623ec883845f0dc21a6c216877f15991b869db8955220e252c47d8c730226021c25784a90956117c34d877f14b2421c363836d054621a44dd83c113fa16de05e914288bf12bc25686e90d26117c15f90410f2e2a22212c4af09522abc54f877f276e31cc4a5811311f6117c34d426b87ba0fb40cd81b90fee1ddc13585b7155a2aac9db8c73129616c409088fb13ca11fc4ec8a850dee109451a45b7833606e43fb83dd04d616dcb3a8b008b6f066c0dc87f707ba09ac1f685b7221e0edc3bb83ed0dc2271c3a688ad1156221447d8389179a16c44f689e508fe2a5421283b88e9b021c216847714ce113c91d8a068dc30edc3bb8385010e4fac08f888311123a044e188ab0c6a091421689ed140e098453345b7833606e43fb83dd04d6021c1a2835106b20d5c13f8a67144e0a8c32d89c70b6e43f49f5465b8102554a2dbc5a907da271c1e08a070df2180a13fc77707da021c9db8c731296044c2d8811f024223ec4f2827f10d226bc4d68425136909fe50689cd084a2852135c3ed010e2c0c5838aaf27ee31cc4aa8113023e048488389c913de09fc135834506b258cc514426b877a2abc1f683852b52242c2278a9914121094af4826a885b0d4468943dd833606e43fb83dd155e3f141f7919315310f763fb838524663f121dccb010dee292a158c2eb242106e60cd802d0a4a14b42c4880508ca06e45818ae70aee0ee4583876b276e252c44183bd07da0e24402852d0a4a16248888a290f7e0ac21dcc465205649ac1c28087003a00ac1ba8e17074204ec15586068743021c1ba8e17003a00942db41b9900a119429685250b12066c0168087003a00940dc8ae515c60ef49db894b11060ee41ee83751c2e26f41d0841313c64e9421643a185ca1dc41c28683010e12ac81583891d76139c1d0833f014638521eeca3f08223f121dcd3b71296220c1de8771070a0fb41c483a10862107451f8a8d0dee335a1d0c11305561c920dcc19b0ee2201429685250b120e140dc8b01077a1e344a5888311f60e841f6849109260e2408983b9086227ac15592f28773021c29b8525095e0074388826922c21dfc0568acd083a323454943a183722c040cd83bd0f1a254c8798805070a0e841dc8a491f890ee601684ed08ca021c1ba8e17138a05d4502826d093a1f4c30241b98a5a14942c4819b0d0600b42bb83b9037240ac1fd8e72837315dc40285350a4a00ac255849109260f74218841b0c9a06cc4f6863320a23e747a884e9049a06e46d189c703163c0a1eec0870a6e149400e8711149601e48b086f7168602b410081ef1f3e41947a98e951e0e085c95643b9805a15dc402852d0a4a16240438537003a0e8424884930772106c20e83dc8773066c3b8802d276e252c44183bd0aee0e841f68389022623ec40284650a5a14942c482b10f7e0ee421882ab0cb62a244ef86330dc1196e1de8bcd191a275a1dcc3ed070a14dc25784ab04d21dfc36390870772379464686f714650ac640283ed0a6e12bc32d8431056209a232dc113070a0aac68289df228a26b2155c53505550e8640284650a5a14942c4819b010e0074012902b08260fec93583751c2e0e842db89d6874312bc256904105631dfc303419b805a14dc292852d0fd2066c23287f70b120ac453e948d14ea29fc2bb87871296254c47d89010742196c3888a310dee3f9232dc087003a00941ba8e1713660f2c4e985b784ee10b60518d15011a03f21e5c633049a196a1d0c3a10862106c4e98a6d0c6659da1d0c49309220fb453e80870a6e149400e87111462458437b80ad0f7a10743cb8a6c856314b4292819b0fee16240438537003a10b41e593d88337066c15888f914dd0ac60cd88f914fe066c47c87e903360e84919808705620dcc8c98a6d0f2e3d5c15f43a19462102c7e2419b8fd220140cd8a6f14fa00b453f948d07861e2c4aa9107129623ec8978951126a252448883ed095e12b415886bb14f61d6c3a6879714da41043bf8a730b6e11fc31a89d3084a28c41ab84770e8e0e8427386a48b6f29cc3cb8a6d0e9e021c37b87b3146216dc1b984250226274c682886984fe58ca3adc3ed010e12bc25482bf0dd21bdc51883730d361dfc53994151bae274a158ca7f14fa12bc2558a130d8e0d64843893914a1066e1f6802d0a6e14946d2878f0f521fb43f582b1130210dc93a86e925361b1c8f4819b14aa0afc533419b8eb62ab45558a85155227643b284530f7a4aec4b0819b122a27e487a86f915411d6e15f8b0115f60d4438f8fbc857f1d941e196130f150ac66d287eb095e12ac843912d05622aac5808a65144a0d3449c42b19b4a1fac89684ab095e421c3d482b114aa299c5298a1128b25102158cda50fd644b41588351069e285a158c4ab095e36943f586b7053244b43f687a909520afc5568a170eca) (ReplayFast.packedGroup 6 0x293c2c786f7069640721a0c34122160daa0b5c5250a5a12ac49b816a857b14b429b872f0a4a1c442558b0716122c0457d82090f221c743de816b12c615c4a59420987722c1a090c12104121d943b48ad284cb04cc0ba87fd0922120c3fd8087050604dc29b8535095e12b413284311a22106c3d7876104631d8c3bf82090243007401581430a6a14943278b0713da29fc56781210c6a3b52104c41b086208245398a8114da274c9fb863504610826218801d0056050c29a85250c9e106c0d983ed010e12a463993b7077a25244a58899110623ec1408bcd1a0a34045448ad30412309494b428193ae277c4f785b113c9099609981750ffa1244246848307da04dc01685370a4a12bc00e84ad280a1b1c93a82690ec61dfc132841d015a335451d8a4b1462273c0908c7284cb12b429294050a6e12bc29684ab04ca0ecc35b8735067224dc03c42658ff612ac1da947105322b1c13183c71116254443582bd09da13a43348fd684c728a45158a0d142628940dcc7910dee58720cdc0870cd2286a0bac137095e12a43bc81b882e70c6c01d9334826f14b409b85252bf504de0998173100604dc0cd8133010e14dc296866d0d9205d439a836d03db03ec45d807882e7066c09980870a6e14b4364817506ee1cd445d8264826f04cc0b98803026e066c3bd84af095a1d8425482630f8e17620b9c025033604dc31f84a90ef612b42ec90eb05920b1449381130bee17a425787610f461e3c03681730266021c29b801d0a5a00ac0ba87170e6a1fe494088bb231e07b48b0932f20fe0e4c0f48233067211241408aad154226dc3b38ec085032e8414089c7140e288c64242818ece1c544a4894b22be220c3f2847b13520e220b9c19b026e12a43bd84ad02e617643e391ce84cb01e48a041738266066c04385370a4a0074296802b04ca05cc364817506ee0f4439a923d086a127475482770276372445d80ad283105ce0168113026604dc5778af7154e11441e1878d12a643cc14089c1100617a40ba8ad70e2e05242ef84e902e50a062fb880284cb044c099813704c62bbc55383c300da021c3648803010227042f4878d15ae254c0a490f302e5098e01289270336021c00e802b0d9205d40408377247a566421a813b04ee12720d3c4931f89066e09985370a4a14b40cd83dd0e161b240ba807922821cd20cdc1330ff905ae83584e720c504de0998ad502d600b429b852d268204dc0cd90ff078611440ba87170e6a069c25995e11292252c8af88830fca1e3c3cd826b0df629cc39b907b1475069e22883c315964fdc4a4915f0fca10bc3c7873704d6290c53c8357080656a20cdc13702661fe429685250b12021c29b81750e6a0dbc21a8ea90c0d05d6364912d0d8104de360816b005a4e3c3b2813315aa1e449a087fb0ffa021c36483d106ee44b438b923d148e0fb409b8acb0de61ef44b0895b129a457caf0839b27e504de9c787650f224fdc4a4894b22be23ec9f987bd1d7211741b8837904c64dd2099c175033604dc0b5802d2682099404384af095a009429684ab0d921b04843912d0e2e069c06493750fee1fac87f83c3089e4e041a8847d0ec208f412287630266526c0408571078203ea099c1331375069e37c819b0d821b2409b8c8b0c0505d609b82650a4a14b42c48425100a11943df8606826f066c29b852504ca1c2c01684af095a14b425581a70b122014232840700f210941e887bf0d8259fc843912d0e2e1fac3b087630f060a040e8860500da056c0ba8ae515c629d452d89ff137a1e1c1de894912a204dc49a87410e86139c18a8e8e82eb0f2c5808a7f140e271ca4e83bb02ea211c49943cb8f0e25444a9893521e652744e28a05079205d2140c1a704ca12bc256842503361b0489687eb0ec21d8c40284650a5a14942c487bf005a0dc4216828115d62bbc4e08ae1295a15dc4a989010796279c21883a0850310b40cd826506e2069c25784ad084a1b0489687eb0ec21e0c40284650a5a14942c486f3050229f41f68413074227aa216c19b04ca0dc40d384af095a1094360912d0fd61d843c18763100a119429685250b121efc58389c915020e2c887811b07da0e844f7442583361b22203c265100a066c1eed4d7010d069e0cd84af09560f740d383af0fde59621eec0870cd217dc33683c101aa03848b143c1833614dc29282650e1600b404384ab0d920dcc1b881d183a213a42738da683a336842769054834f066c13285370a4a1c2c0e881a687473c7436441d1875a021c00e80250cd217dc33680792c3e03ea0d3c7f70336099429b85250e16021c257801d095a009425581a70cd2197c2fb85e90cda01e407d806d011a0f7421283c10d820b1484386b70fd61d843c185cf03a22ab449d89ec83a31db43c38955220e07444ec89eb13a627445d08407085907463b68787129623ec44181d114de26dc1de84130ee907462068ba108fe0e8c12581d118e626ca1d1cc67074626c2212cb07155e27bc56e89c90e2a0f0c0a4824b22390f0611b86f316022aac1e089c487bb2bcc5538aef1382279c1e0c3c3081a092c1d141a78bee4c5404382790fee066c13285370a4a1c2c012802b0cd217a403c9161014659fc0af82332bd2069c7e29103216e2a021c2c4a9095a197c90542658fe609940cd802d0a4a12bc256852d0b120e1442e918f2682)) (q (ReplayFast.packedGroup 6 0x17ec0a18525095617bc0cd8a1b068a04143e092751352266c25784ab0d860dec84283332b2e1c5c9ee87e5132a25b41f8894d152a2a2450f89b4834b00b42fd8087003a00ac0d285f502820744321843d17a1074601684ab03361fe401585fb003a17d40a081a50c86021c13c86530286139429b8525095e12b429681d10d7a1afc397870f1206463c1099269046235d47f08fd92296534a118c23111aa15ec6b98ed31cd2493c7b34231916e2d8476b41ed89560ac46d8857b2296417a0e8c4a9095e196413f80870a6e14943878a1b1f8a0dec9868298834b00b42fd87f903da06943d185f513be274c4ec89ad0eee099c8a2888312964edc4f641a583da1e8c16887f90ca6050c01684e5010e14dc292801d0a5a00ac255813b0bea341412587c90f8a1f1c1328231034a02b493482bd0cda03841b48f2303a2041439a8739037a3ad215ecea71f8a072c770424b805a00ac00e813b0bea34140f682d1049609963e487c71d5a3c0a125c02d0056007409d85f51a0a07b43d182d10ff2050c118873f0f921f143e38eb31f8a072c78642319a0a2c1453e8aab0462271456687770496298a0f6c2d10ff2050c01685370a5a07b439a872f11761af42898087004a00ac33685fb0bde286c1eb832d066652f20f6c31705a21fe401680870a4a12bc25684ab03da0ecc1d793af1176463c3bd819b0cda17bc50d8235068a0b0c13282bd020907b633684af09561adc18b87f906d60d040f68299087e3f120f6c08706e607b21b5c4af09561adc0168087010a0d063618779275d0c5e16884af095a463c1f44263805a098c04342d18a6a00ac25784ad231e474a160c51301e9050e3f98142856341947cf8da723ca3c1a0e8c4ab1cba532c46a88b71d7e452c6ab4143828622ec3ce826b005a021c292801d03a2021432c82b1068a0b02158c659003a050c3ce826b005a074404380851176149415882c180f23f14a0c80fb2bea02b40f182c108520a62158c087010a149425583772326041414cd0e9150a25ec53641d18cb20742131c513283107460a1879d04d622ec13184af09561b0c843919305323f143fa837b21d22b1c7dd81d115090a668fe877b0ec6050c25584af11761e7413582630d86421c8c987f5298a0dec14c82b1158e3edc7e285b105de0e2c5184263895e12a40f341439176021c32c814301460c2a0a1c6590fea1fcc45d879d04d600b48fe87630ef61f4400e802b0286021c289826305a2286c067834506e60da467089cd13a2590c4f642d1810e149425580fb068a464c08282bd14de2a141fc89d8857b099c4e983f314d9099e20283ef13ad098e00e802b0286021c29a82630be6099c0d7909105320af453f8adb15ca2ab447189ec857b4fdc4a4895521c2441c15e82d113a629bc4fa83f317b50b4629a802b035e26444fc8aa32242276215ec9f7025e2a2a14cca731512264454f4263895a12ac3008ccb051108c665f8aaa8337144c0164175862e59220b5cb03155e0d645144133895e12b445d918f061504864e789d105a2275a046c9ef139e1bdc4f5408183de201a016c133010e14dc292801d004a0484118802d01021b1c15e87fd0ff61c441418175011a066a09bca4f149a28f44f989711475020614c82cb010e02040168121026e04cc25684ab057a05ac131877f0762122a15ec137095e12a413f4299826e00b40908133010e12bc25495f504c609fe3bc88bb0d35098e3fe87fb07a2291a0e8c1d1221e0fbc4bd41d194fa0d5c518416b810e1ff43fd8271148d00b629282310a6e00b445d8710805b0744099813704fe08c401680870a6e12bc256852d04c628345138a2b144a1e04363876105321ff4514836f0dee1cd4508872102d50a663c78a25068a021c3d18a1505321fe41b78a1d142215dc4b7429988ae28341a284af09560dec50b908507860fc438b958508ed09fe04384af09520ddc0f387fc84c712a45068a27142656c4514841104c5074609081370266021c29b84af095214b425582b30d361b1cad887630efe1ff43fd828306de125c39a86b707660a640e88345010e14d429284ad09564dec2f38603032e01b4070911919c2084c4f641d1895612bc159813709521b1c099852d0a6e021cad887fd06de1cd435b82990d361d8c1a281330ff60acc118802d004a12ac33490eb222e08240e84231826e12bc25482310ef240ba132caad153e2a844fc8c4f11c908c609081370266021c3fe87fb05060dd41188d15073a0c12118c087024204cc3fe87fb06ea06e414181370a6e0074296802b09561b1c0ba91530e6a48f468882310282099413f85370a6a12b41f187af21da0c1213fc0870a6a00ac2db81ae84cb021c1d0866317a108c60438375037214dc29a8525095e12b4296802b0efe1d843d783e3067202f40d78937074106e61d583af148d05d60438537095e14b42558ea923961cd49394121826e04cc01681750ffa1fec13281b90862021c1418491090634441188693070a0482118c431095e12a4118869a83730acc3fe84910ff60fb404385370a4a14b438884bd0ec61e043bf86bb0e5e0af41a081b9159a2c0c5828a7d14ca31cc2c7845b2c6906e61f6827f15fa2bfc53d81b9148909fe29b85250e220fb413f910f150109fe29685370e5e0dac38e816b0dee28ec13f8a3086d714b429b872f14d6) (q (ReplayFast.packedGroup 6 0x47403f80ad010e14d429284af095a00ac25587fb08ca17ac2fc8add13920f240a4878d12a2255408f886b0c9a17242e382772ad641045408a99026628a409b83750862028c24e816322720eac3f586b7241a2bf405e829d14d2114c44b411f815a01fc01685f9139217ac56e811d15ce25444a990f3023e2a04ab5932713de044c1269436823f21ac056802d00fe17ac56e85f9139205241e4811d15ce021c08f89ef04ee04cc09b81b9022654fa09bc0ad1452021c29b85250e222934710810506de29a2099c087015a0474573807f005a17e44e485eb15ba052408f89ef04ee1fec23285370a4a0ddc1e8849d0862082208fc3c9049a2f8208ec07f0bea00b2046c29d0d4501fe04687f7011a02b409b819b023e01fc5698acf13be1d943c3894b11f659dc5448419232501fe046807f015a14d4292864703a2119409981370336047c09c84af095a16cc08e89ef13da27ac9fb894b0f8623ec4f387812082444c1f68280823b04744e389c527ee27244a588fb095e12b43b787c3138259dc3c09041136904e601684e5015a14dc29284ad0a5a12ac77d8ee1126e144c7818d3f229648fca678262823f04dc046846500fe0744056824b07da047c24e83ad095a12ac988411f87da119409985350a4a191c0438537095a14b4015823d04da49c40d790910272047c77089371e061cfc39e82639e1a3c3ca99870a823f34144d6811f13a5092e09b808d08ca01fc0e88133015a14d4292864708e6021c12584931dd234144708724849704dc292807f005a021c00e852d126e144c08280fd100e3f1209bc08d08ca01fc0e88133015a14d42928647005a021c29b827703720822099c087003a00ac099813684131c4408241d1805a021c041807f011a119470b827d0a4a12b42968937020a03f41809404837310c45e74143938a1bcc4e0413995a6277c2008a88820b021c292852d126e04e203fc08d015a021c292852d06ee0dbc1ba814300fe1fdc2488937068a00b429284ab0372144c08241b9a32602b48679275015a07448c9841528fa19140dc41d184962c1a0dcd0cf216e42a45498a8d15122a4454a8a150c5e1f0c5ec407f810e0dd41a2802d011a02b429284ab07a6020c248919318ea0414867807f02f60e420cdc19b15a627bc3188ae6833744548e389de8287021c29b852506ea1c42046c19b010e00b42c382830372023409c4137803a00ac0a0814323c102360e881b90336021c056802d0bf60a0c29a8525068a0ddc1b783750922121c046820926f604da104c37104121ae4125826314ca1bdc517426384ca1bdc5278a3b135e1e44131967284cb2c1456689c515f21e44a15826392ce287a125ca2915a629a452687691c5d04de29b852d0e6a021c0168587015a087409b8b0d16061c845344137815a00b425580870b0e14dc7e2852d0e6a087413180e10bde033c2728653120607b40f48233026e0f8c12583ff1535092e0168537010e161c2968735043a098c1258a250e422842131c513010e161c25580f50686417a125c087005a161c29b852d0e6a08747e284e50ca602b425580e1019e17bc48181ed03d208cc1f1813723aa0ffc3908a52843b021c255906b1f5a418c83894511a6a452c71d80e11b6902364e689eb13e227bc4e8808d12621c843a141d18336021c056802d0bf60a0c29a8525003a00ac0db813d0c9e0744248921319c107460dc819b010e00b42c38283027106e601685130056066c04380ad005a161c2fd801d0a6e1494388837505061c2c34982711a22050429686b90e5e1afc32984ab01fa197c2f780a3060206e419d821d1a0a07447818d3f1df608c68a582d2843b27b44e689ad13e2274c4e889e108b6227a0e8c02b003a05046828ec503ae3f120d2c3ad23f1066e05687fa82870074015919e826709dc09e40ad815a0486286802c815b04cc0a18803015a021c13b802d033622ec0438143005a139409080e10a6e14b4043836f0e6a12ac7f18fef1aee3fc47ed914b28cd048604380ad04ee00b416080d51c063f8c7f793d71aed02b60998143010e14d401580ad10060694909836f06ea12448e988fd0242243442688f4834b02b40168087033722ec09cc513143502b645d802b005a021c09c80df034a17cc00e85eb027a066c07280cd0a4a02b4099814309ca14d47f1821d035e0a24219912b07ce4ef44ee81d10e7e3414788421d8df206960998143034a22ec7f185350336021c09c80df01ca0334292801d015a00ac0d781430a5a12ac01682e509ca1ec429b849f03a208746d88dab1b3e5854697961911e205146d9421d828614b4172802d09ca1ec429b84ab043a41b482c8e970e7e05140bc906e843b00b427284ab0462417c746873f043a3d3a118c133028614b401684e5010e14dc012802b1006452c13e84990912533c91f815f076a338c83941d18a6e14b425590191e76360c80590131cee08740a29670834b4864043419b826636743e384af227104e6099814318a622ec1314133805604cc0d2802d027210e43be85f50bf6007409e8398826704e404380a3026504e60d2802b027200b42fd801d0bea04f43be84af095a352a09cc1a50efa00b42fd814302721fe40cd8ab1153e2ab44db8aab143e25248af8977150a1e8c135419b8c86069421d877d010e09e445d87e10f1e379c3fc8139005a) (ReplayFast.packedGroup 6 0x519a1b5c31b23d50d96b45864c8683139c90a4339825e0c548809074865b23544698871213e568218ec73f05ea1ee447b4317a316500478d42d18a365952160d5f11e350afe00e86df0aa642ec29d92f8857b1ec4b2b42b18db2183c1ed887511a1031e06780c685570da4324942d249252ac8fa429b8bba1edc85842998fd64df2144d023053e13aca988a0b078a3bca140c55709d6128c49f90232ba6512ca9888d511a6235c8c19299117e207448c8599043e325447681490bb909fe45b88492531099e0a6822110b623a42ee40b3806e155c27593b5016620bc13394d284fb155c27595d3289657fc81195310ce61dcc46b829d103a205c1e28c9484f748fc81188d511a645b443888bf05d61b4c8ec90ad2532541c10f87950eda19cc2cd40ada63a02b415982798d3a5652138c8bf103a3822137d02311aa45b443882eb0da64a648ec90ad2a0e183430587b70ce649f2136c033006e37a2135c2b5183109a68ab88b484cf22dc424932284cb213c7904263806e09862ab84eb2bfe54c4ae9944b2046234c46b87730b6219cc45f881d0d12087c64a890f02920f1478f424b8aae13acaff95d32896408c46988d70ee619cc14e88bf103a1a24b3d960d192a241c0a48e1884730074023957d0a9a024c199856d0a7e1534023937d0f4e1cd211bc607036a1812059c04d0ab6234c46b909f103a02d4059949326a20c8418e8147245d08762be820991aa45b45fd4201803a0424024802e83db1cb4aa541d183c229020dcc7d50a9e3bb41729561231214e497341b58efe48120d9c1172a6e4dbc28286bb0bda566a0d7c60f22a1058e10194290c36058a0cdc0cd0cf905ae80280791ced058e08480451dba06bc5b5823927ba053c99d84210275050e366873b19b904e602c855f1066000c9ac413586065012090c3db1e5d047e07c968901f9047608e81bb22c904766e98f20820b13d4a6c40dd855e5942056d5c7289a46b2043c277037102163dc8fc480ff183c946402d840e4e22015c65527bd00963668c010df9007600e84a91fa100760438121003a0214016401d805a02b403f880502421af427285250a6e0094056870b00fe021c00e852d005612ac32985fb0b0e1ff479c811f0cbe04141b9836d06e21ccc48192dd043a07b408e813d1f8a080407a80dd20aa3e6482d8da1284638aa090c025015a01fc25784ab005a20143fe86c30bf6421c0a18aa715e62bbc4e08a2114be11341a6876512720a6c23e911907da10341fa8245024204e454881351405050e25584af015a01fc3fe80250d86421c0a1876d02c6543c3798aab14ca4a4c5804163804a00b405685250a6e1c2c09085131b61057e2ab82d327e2134a090c4ab015a009429285370e16417c056807f100a00b4090865309ca149429b80250e16419c2ab914b0af5050e25584af015a01fc3fe80250d86421c5148b0702d629a43b39642827300940568364826f103445841358f52485a082c66d020904ce01b8134804b009408fc0ad00fe2cdc01640258a4a14b449b80ad00fe12bc256802d0d7e1ae440287fd0bf617bc01287811b4a41043c7811f026604dc5568a271602271c56d8a9515f60efc0a48ddf08960a7486b4137a4ea1ba401686bf00fe04dc50b8a1507ea0afa09bc76524ea1ba43c0802d0bf61ae40438535003a00ac445894b11f61eec3de862307da4f641cc813d014609e438993dd028602f41a28a61222d04ce056807f155e2b4c4e48a29160e2b7457e8a9907861da4a568149053a4f3208fc0ad1302009208ec07f015a43e45428a99081628ca012c0ad005a01fc40287fd0bf61ae435f84af095a0f5c08e90410d26464c23587a9015a00b42f7807f010e14dc29687f10e6600941378261017a08e422383b306d20ce2012c0ad005a17ec03f8087004a00ac0af811f065a111c1f5827903de458208fc1b52b110476056802d00fe13943418087023e0474099902b0882110c0db80a3269e37fa099c11f015a01fc01688050ca61ae42728683010e14dc2968fc50882110c17281b7014609e49a7916106d21ccc702891d1c0d047608f802b015a00b403f88050bf600740a086530ffa139434184ad0956047481590ed0fd6240c2bd88d5116e12ec01e8ecc823f01fc0568eee823b02b429b85250e2200b403f8805010e0c0494d844304f2050a03fc11d00fe02b404385370a4a00b43fd811f04ee55ac09c870b026604dc082413980fe00b4043811f04ee02b409c83750146050e04385250a5a24dc89141398efe12f208fc07f023a00b42fc80ad003a00ac08f877f055604ec20f93d90a6e12bc2158268823f14d408e80ad0a4a193403f802d0bf217ac08f87fb0a6e1c2c09c814309261244082414388ca021c7e2814313c227b44d68765295a254c8798163212210544eb837507f6274c9938d11022608f4a1b41638a6a00ac8c981b282873f140438535095e12b40158413028606cc0d7904104da1e0c53a8633136609347d241439f8a10048488a8d0c6641b209cc07f023a00b42fc85eb015a047c3fd80870a6a00ac0a18237027208f41368493035e42440b186f315b22a4c50281490f2e10043a44163846e2b845758aef152209ec5ef4139810e02b41b88375005a149429b870b020904de1bb836f10da3f148c990ce8267021c1ba843120f9047e0568b07005a)))) (q (q (ReplayFast.packedGroup 6 0x514446b881d11a622fc46a88b7217e19542ab84a30ae2067c1a18ff31d0635ea138c05928ce1ce446991eb213e0a249e5423189ce155c1188655217e514446a88d311ae22dc84f88bf103a09c416ec05918c6429caa0946f299a086c14f8d77006e47eca859365025d09c645b857100f2139c2ab84a31cc234947378e3f00a600dc8fd950b2b8e01d425d81610b5216ac15a868710fa09669f68e4c833f139c2518e711a4a39bc71f8377006e47eca858e4d02c2067a118c2310e2e15c403c84e71aea3edc73590991fd508c62b88079023d000e00182312756380a118c0031fd209647b582dd1ed63fa400182590caa08c468e42599ed609641c092ef04e2365c1c0839e84b33dac977825904e2365c1cfc4eb00a631bc46b881d284e15c47328ecf2be631c4794427189ce42fc4bf85711a4a34dcaf98c711a8d09662a982ff0caa15c41a180cf1e8602ac0188045036e09c46cd82591df109c632a8557094642fca288d4511aa234c46b88b704e20e7a1e4c8d511a622dc45f84bb246a134a1c0c2ff018d067e2d4887c82ab1aa40aa411f9fda3edc18b8e6a8007000c0cf811e84970d3c63c419f9ed6092c0cf8e0105bb19546fd85070a961a549b484c50062345c6e2825982d247ea0cfd2ef208a3ec497786550aae15c46b784eb00a631bc46a88d311ae236c428909f117e207443195c7284e1a747678adf1f7e075c12c821505ba3994638819f1e510b7656f8fbf0dbe15b4399872f23260c3c173962b1e52583c16e43398bee17b4266411f8006047c125d2f51fa1047e00185571ed615c408f80fd04960ce4aaa8c6f1a3e1cf468c4339867213ac68e433991ae207468b8dfb00a6152c9b494271b89092e7118d1b0796141c2758b62823f3dac9778fcf0caa047c6378d7d1baa366a08fd2ef200a3dac6b784eb11ae207446c91911ade3f54029873d284e3b3c56f8f711f7d000e7b5811f0006092c70143018a2624f4b2386c1272a133a125cfe91f7242fc1258ed728a2234c45f84e70aae000426885db11aa22dc47986550a261b7c0c58adf1f8a075c180933f096d0c0634184b50de2595a125d45111aa22dc45290bf0aa6144c36f871709ce12ec25c8683067216a4b2b92c905ca0c0412580c51c7d092e3d8966f057a398c72684752385031601f80cb0189000e08f8f6b0006345c4bf8e0080073dac0018fe9217e25fc69b400389ce3dac2b88adf0496000400180371ada35d46b5865528a2057c46a88db0d3a21444318259042a0e046388d252be6351a1c0cadf1ada15b42ea81a3232658ac6a3424b9ed62b7c36f84e704963f14809865528a2075c46a88f3116e12ec25c86830b52595c3d882bd0c72183c79d42bd90fa2d9c900424b95be154c36f871709ce3fa432a945111aa23cc45b84bb09721a0c19c96570f62092c6b68d2503ae0f0c30486388497139ca2888d5116e12e425d877311ae207446988bf0caa1ba41f3824a823f3dac15e811f007a144c1c08e030a26139c1eb8ecb1db60c5c39e83c91c7d0f5ea2888d3213e59bc1eb8fbd276a39821ebcadf28a2234c84f88d923220f5c18b873d1ee2398a1ebc94f1ce1047e15e811f1ed50ce6a2888d3117e427c273805918c6429ca37833929990f260658b62823f139c2ab84a30a260e0485f865528a2235445b84bb097216a42d785ab07920f5c39e811e87af514446a90bf09ce155c6fb8ecb07ae062caf9887d1e49047e341945111b2464446a90bf0a26155c2518571062e0f5c6e28db70082062c02d96610daa599449393ed05660b146e8810923ee050409e81eb1bf2565c23a94fb06c20b941878531023d0f5e2518ed7031621f4b378e4d0daa4fb21e4c8f31c0e3b6c0c58adf10fa3f2479981d70c1e4fb433a86388703155c7008fed1f6e0f242a983171e3639ac46c815123c646441728301056653ec7e142bd8aae3dac15e8037007a35ac6bd8d371a2e1cf478d8adf11b235b48c88f70857b139c7b5838128a2235445b84bb09721a0c1eb83dd1b0616a4a2888db10c6235447986550aae128c39e8d1f14ee2b7c6c881d708ea09740b0887d1aaa183c9f686390d960af21f3c4e700a647ecae3807502de19cc14e967b0e7a205a1ebc3d71ed50f764bf8f6a87af0e04273945111aa22dc25c85ab0b5e16a425d88db10c6195485f85570946092c6b58d7b1a2e1b549f68d3715be351c6b6887d03ae11d4aa3424b8dd2092ca98438187920e021e5ce0d0e7a38d21e4cfed0e7a3eda1c0d5ff11ae207470083c915be0e021e4d5ff11b246447f68fb71ee23f0a1c0cd751daa05a464a437da8764d0a133c33106fa0e04240830a82b31ce402c85570946519c1bb91eb11aa234c19493c7213e22fc30593cb04ce134200ec01d02b10f1e00e8af480f7007403d43c3803a42ea1e0c01d0ba50efe00e879e877b007429f4129803a04a2017c01d005d0eee78c82e91ed20ee401c8eb707b214243418c4087731b3439f855712fa540c2ba8a9710410ece1098b2887431cfc7ca439d92ba20ba1cdc7df0723155c1c882e5292e268c8c485a90ca642921c8cd5b11aa0b4c3298eec871724ac4388b20871300249f0436b8e7a0daa1c2c54d25422f8a1bdc331090e0e021bcd6551f890dde6a7946684d316c45b0826928950c5e2ad831686eb579ca0687c7227219221b8d3b52802) (q (ReplayFast.packedGroup 6 0x15c40e7807929463d3426f860f26a502ce04c84cb000608f41d28e6f1fd602cc7e943a589d61cf4a6788d3213e462c74482631d310e1608f9072865b194ca04411f8dd2047a130c0450132132c00181f5264a154c62a811f26d235ec6b58d6f062e349208fc0450132132c00181f514ba3154992823d25de047c341832d04c23ec473080b31f6d0cb604c84cb00064c940fa804518aa3ef42758fd5006e12ec6168e70823f011404c84cb000607d452e8c55264a08f41c282611f6202642658003008a07d462a9325023e02cc730426189d60b9439e82611cca0cb4a674261806e098408f43858132132c0018187008a07d462a93252036014c27585571faa00dc1c280751ce20acc4a386c310621a7446195c6870b13ac2ab881b1032207445b88bf11ae542c10f82d30b52221a1c0c4e709d634aa155c4eb21dd09be39f84a30aae09ba140c5132bb509eea219012818b139427384eb1d0a03146ca42398e2e155c25182391b2a400c39f827a84731ba42b880791a5a39d401b873f050108c627384eb1b31073e03c90468117041c04585b4837f139c438916d0e72155c251823125324764002862b2895061671b92f51a39041e3dc851f0701031e2a9854d208d02e63ac85c729b9020e0418e048007000c7014083a6da37ea001c003010606fa054c0e129a9020e7b58107067202e438b855101063b5c1f88d77007e40cc7dc80e12a56518ca6a80a91e5e08e47e24083815e139c2e490cb040650a40b18f2f17e6085c41894851186194ca66864b0fa2176c30082ab010617f205cc38509621ba42b88e6d1dae0fd49348079231a06140638d7728c63f1402580b9042a0b9479681cf1e5e257440d43858dd2432c9348e6c820f3dac1c28107074a0f741e4c7d50cbe0fca1d2cfef074a0f221fcd0b519e6231a1e4cd770a2600fc9d593f50792194c3ea83f3a16a1fec3468cf30fd644e446343c980b2139c76b803d0aae5214169821711aa0f2479788b7058a54a40f8952b0972196c5cd4107870a3fbc10190cb008a1724057857118aa041c07d4385870a3daa0d0c0791d39041e289818b020e068424542ab8aa20aac1f94385a7360e141ee82bf1cc90e161c283a507f2144c0628e6c874b139c38b855700a600dc1d2827d0e863b5c499942702d2229c40d8819298622dc45f950b09a616cc84043f99af20afc69243a589ce155c0298ed7284e05a440d8819103a530c45b88bf11ae542c26984d10b66420460c83a5120d0e169cd85712196080ca1483f907e60f9c289818b0dbe2b7c1c2911b26710fe617f80cf1cdd0fce2b88a1b057e03ea138c31709ce00dc13841bf800606fc19c4239836e0b9411c4339a7363f420dfc1bf09ce0ce41b88ff087e30164273942702d2206c40c94c3116e56fca4f43398dd215c47f883391cd906fe0df8fee87d74e6c7a643dda7363f4a016c551005906fe0df800287573f5497a8d7a837f06fc05780930ae21f5432f856f100a42d43fd84652d320f0219cc34300f106fe0df857106710e16101935a867339bc7f9939b06860bbe03c8fd283d7175c32341bf8ae206fc73683431fe106fe7b5939b0aa2024c2b887d50cbe1fec40289a7216a119434187cb0fe2081c0f88dc10eba069424e8235280a0f042f383ab014615bca4c833b0182012c7e88d77298605a476b415f80a613ac2ab803705a6057c8fd88d511a605a445b88bf2a1612ec268877311bd067e0c5810903d6468a097c0d51c1d000e0018e031ed6067c7f48fef025e06fc1f9850b067200ac32a82ef1f8a31ac7dc42ef8da60bbc1ee43398caa0e149ef8f24837f04bc7f78fe9037e067a0a8c54d01aa569cb1f8150837f15347b586550aae142c8ef83390d0606fc8128e6101c231ac8638fc505ca1b4c1ee41bf8a1653bc2d486551c9a06fc3078975070a3982097cfef1ed63fa40cf83f907f604ba15dc7b90caa555446a88f322da49ba097cfd100b23b1c32a806d09ce42fca28948511aa234c47988bf299a0fac7dc80e105920fc47e285b5025e23ac289886b05762cca1f5cf2507d63a921fdc02b1ed50fc607083f087f315c41facfd124ee39b21f9c6552be6479c5f993a721b90fc617d81ef2d1d0ce628594ef0a9a477c01f80cb00b6478c04486bb06710fae0708c5687d33a8493b904e87cf39bc93b8fd2873b155c39f87a084732fcc10b839c833f3dac7f4819f047235da1eec7b9008e1534a7784c50b521a0c8dd85b487af31ac0f780fb251108e67f7805909d631bc46b881d284e449446a94030aae128c7978ed7042a5ab4a12419f9ed63fa40cf82391aed0f2e2648fc487031ee48db4239870231bc46988bf2b8e1a7402984eb11ae2074a1388d511e619542ab84a30ae20f2c1eb823906860ddc71f8e4d18d64a547e285a90b6908e6637805309d6235c40e94270a9a4da471f82391db50f5e2518e651d9e0d0c0678fd524821b4c29493ed2aba3ca21e5c05309d631bc46b881d284e155c7e880470a9a19542839369098a5434765439fa6d2392a1c0cc6f00a613ac46b881d284e3f4c9e78ed885bb462c18d8f2684630c4c9df419f8aae3dac2738fe90caa514446a88d3116e427c45f82dd1ed63fa40cf823085131b7444a419fa8a2235c40e88d3117e235445b8655068a067c38b8d7709ce014c01b91fb2b8e01d487284ba833f) (ReplayFast.packedGroup 6 0x207c46b94c100ea059415a813d117e571c34e8557043e1ba4251856d078650f42ea860907c61e9c41c86db0d46246447685dd0b2a1d2c08190ed18324b2c16d8b5c827b3f240938f32824344ec41f8d41023f3f140938d5081ff03fc736410b8e7a098a07fcfd101fe3b5c5b08c2d1f7103fe6c180c7929e20bca398d36818b22d45b040b38132132c00180c5018e2f549dd85530166139c82540b38132132c00180c72776154c5ea80c5209602642658003018e4eec2a985290a46037c06280b303ea01142b892771d3a060c99488d305a6194c0a2828f08ca144c02f40c7818a0264265800303ea031c9a280e526c608c404c84cb0006031406380e526c607d49a2904b0132132c00180c5018e02cc9ff85290a46495c0fa80e5268a0d1411e8045021603fc74c8187065a23ba07fc03700a6155c2519329103222d446994c12926542c8eb84bb05a60f143b980ff0ca63fd40099238821702642658003018a031c0fa93451b61031e06380c509ce13ac0d084eb09ce13949a58d96818f031c08f810b027a35dc02280990996000c0fa8a5d05ca02cc36f80c50e2e08f40df95ff05a63ee456f8fc5006e30b4a8584bb0b5218bc31886832b7e595c40c88a3057a524c1ac8121082d04f66ba80450132132c00181f50166047c0638717202600dc02c84cb185a542c25d85a92b7e2064a6091d702c21b5a085c11f018e031404c84cb0006042c6d881f5047a011426581bf05a6194c80c8187185a542c2d486012c9604f20dfc03711aa234c45b909f117e098ca8584bb214e51bc2d78c228217047c0638059018a02cc38b80990996000c0fa80451b5a4054616803712ae542c25d82d30b5256fc32988192982475c0b0810b2625047e7e893d5023d06869e78d98823f4f3c062904a818f031404c84cb000607d42b880c7023e515c0d0411f8132132c00180cd1cd9031e06280990996000c063962d264a412a063d3cf1d0d03160df80990996000c0fa80c501be5a3c9dd80b3008a031c0c184e51b8e4aac09d843908563ce2063c5290a46060c2ab80c7023e4ca446941bf8dd215c404c84cb000603145ea83f4823f15ec329945a818f060c2898dc6818b02cc04c84cb000607d40228571018a03949ff9363014a148c29480c7023e05ae27590f0823f4ffc294852301ca07d42ab932911a615ec329849b1e69031e92b83811cd6349492b8e870aae00dc029823d094623bc329827f10362304a6084d302c21a7414783670e6503169e782ab018e03149e794431b0640142ab803700b202642658003047a044c251914b05a609fc40d882f1182530403a93cb214e51bc1e2829d028e0c8487d40c7a79e031c374857102d5031e9e780c70dd215c46cb80791a5d031e06280b30e2e09ba062c0b3279e031413d84e709d63652062c0c5047102ce04c84cb000615c408f80c701662f549dd80df0aa60fa482784e7015e488480e833d0622415a059c0c7023e02cc1308db4818f047c05980990996000c0fa80c7268a05e69108d78818f047c04c84cb000607d49e781bf2776060c06f968f0aa60b9406384e509ce57dc047900702f23a22063c0990996000c0df93bb0aa607d406f80c7279e047c0e7830906e20cf49da8325105e427c58e932311a618a4169437181be4eec2a98e79067a0c4c82b4309a00e370c74441cf8aa644ec1d241bfa79e047c059857104c236646c28079062e34c2063d3cf023e02cc04c84cb000615c406381bf2776154c80a81cf062e3a620dfc11f016609846d640c7818e4eec6ca411f837e02642658003023e02ccb5941bf823e1ba405980990996000c0fa85570ae24f3c18481bf09ce366c80090091d16037cb478059278a0b941598bd72ab10c26066807921a2366c291921d23720b2c16292ce837f047c73894432035047e05980990996000c0fa80450e724f3c08f80e50d3e029417281bf079645f446c95ff28ce139499e8d96837f047c04c84cb000602cc9e781bf09ca139c99e8d94837f4b441c2411f81664f3c04c84cb000607d42ab85710946047c0df84e509ce0c241b8913b019a57dc6a68d7d0c1e061c48f945d203d0c267d886cd0e72155c251918b105e427c8b688d329060c248ec437189ce39920dfd3cf0e721ba404c84cb000607d402285710946519c1bb88d923220dc40df913b019a01e46a680a51e6e487494782e525a50dc611e8158837f4f3c730946711aa06fc732411f81664f3c04c84cb000607d408f84e509ce365480195f701be5a3c9e28e8505ca05e6159888c823f1ba42b883711cd601e482240b38132132c00181f5008a02cc08f80e5014a0b940bc8ff087e73f14b2a8f3287e3194c91c41798132132c00187392abe05e21c2c3711cd5047e9e780b3023e15c41c283f100f24124137900887e3047c05993cf070a0fc4137901a87e313ac80b8e9b213241221c2c571070a0f7603c8fd0870b13ac04c84cb000607d411e8113070a056425184eb06ee519c46b881d11aa22dc02980451cca475c0848e4c870b13ac2ab946711a622fc10f88d7103a235445b8739070a39d47428037097212ecae495310ee6165c0a482b708450e16275946711a6427c9428271200509be137923e8167047c27580990996000c0fa8045279e0e14059913b019a434405282e5074a1a7c7e2906d1eb60ac60e582b0874b))) (q (ReplayFast.packedGroup 6 0x35ac02c92ef06d636d207fc01301fe0404a29901881ff00f402c80ff02cb0dac83940ff80b202bc00980b328a60dac07f8dae823f4bbc80c403d807a4bbc7f7403d807a040c01e823d0166155c08f90071dca40540a2c1bf16c2042c2be411f807a031e06390128207040c0638fd3015e0682081c1831f9d031e0368102807b004c01e8ea325de36c201ec0c70aa6406400981e3018e149c11185530a52148c059803d007e037c0a287ef2c4900f601e8d98820336040818d84818f02bc0099435016603fc6ba403d818e36b2009cf2f023e04040fc8013007a3dac9c6855103fa03942ab84a31f8a070c1ed8893163e182486d89788203040408fc23d039d04067b5803d0202047c009c0131f71047e9c68fc482033dac08081c307da00f40fe801307b63ee40728b1f0f120f8c3308484820302cc01e80131ed63b8ca0d8f108027132c09e803d2736004c08f810100a61ba41a285711e5201e4726836b2131047e009803d047a188c059810100be059476741018aae004c01e81fd2456154405984a30e7e15f446a88b722da08ec8ec86090f62193c6a085a9293e365a009c03d0026047c25883eb007a07f4080811f802600f491583450ae207146a98f4d00f239540c18f28820345ec92187070cc23422009c03d27360d142b881c505de071408f8101007a48ac7e981a1002634c20e2c03d03fa32ea08fc345016615c408f81c500f23bda0e2c03d023e02cc2ab883f057e3b3c7668edb0582241208fc03d03fa02cc08f8cbb1c95047e01e922b01663b3c0c18d36807b00f47f4408d8dd209fa02fc03500a61b4c2ab84a3247e1cfc11d82eb11aa234c46b90231212184c308916d117e207433991d9043e01cc3b68bf4807b02642658003007a017c023952d04720234798854d0aae128c7e2821d0e720fcc24d829922cd0236910808d15a20b94023952d0aae09ea046c0472a5a3f1456882e505620f6c30783450aae128c08f810123de08c442a881b11822354290857d0db61d0c49989151b62014c01a95c7011a01d201ec0990996000c01e8f4b00be08e401e81c5007e54b42ab84a306f2412a0e2cd6f0946155c1318053051e00d40e281010c1e039415281fb05222c6a152c231103601d4159940685230b548f7885310aa0b5a147c55705ca0bec7e9827b85a23f12131c0b31de908e602f8099099608e49768002847300f47e84221acaa36120b8c6551ed5017e7dc80990996000c01e823900be05c4794854d008e0884726417180be08e404c84cb000600f40b892f52d46393a02fc2390132132c001803d00be09ec131427f81be0a9213dc60f0aae128c11d83cf1cdd098e307855709463f4c11dc73f2b39017e01e805e8463214411842399e5e08ec11c426181be431c33e95ac84774bbca218fee847307e404c84cb000600f411d803f01be08e4ae0894f105e2144b0791ee8477040c11cd4431fa508c60d18fc4844303340cd846c82e34bbc081405fa5de3f4201ec0990996000c7f4805f047a155c251803d006e05c45b085b1116a512c84f88bf0e721cfc11c8f3b029a394c92b8f5c82e300f40598ea50aae00dc029823d0946183c1bb8f6110362304a608075043e571c1e2829d029205c4421891121c21d4201ec23d0aae128c118803d16c216c445a944b213e22fc39c873f04723cec0a68e5301aa495c6aa414da796429ca3794cd08b20a7c0a682211226216a11cc5b10c1e4a8c0e286ed0dd6169a118c0b3046208e49108d328473128c05985571a6e00fcb2a952d1d9908c6059823904623a9211cc6e90ae201e471f42318c1e02cc2ab8059253a3b8a08fc0b31e21042e45a88bf2b8e00dc02988bd103e01d414e94c10aae087c0a48c2d22ae386a02fcfe900be00dc029810b01ca07e45b088bd103e01d4159811f280e0bfc79841f981663b5a085c05f021601b425881031e61042e2ab84a302162d842d88101254622d4965909d2bbd042e0598ed900da12c4081405f80be042c090d2211b55042e02f80e50216047c6a893ab1eb5047e24d81188217017c059810b27563c42085c0b31a81017e02f8d831e76404c06f810b024e3f1498d9018821702cc771405f80be5a8c6d5857100f202cc0904013807a0c5c02c84a3129e20bc41888b70026230ca4f84bb05224ba4a37405f8166017c74b8e491a5e3a74729812701be4c6c7e2405f8166017c75893b91ea9017e18b80b30216037c0c8805f0aa63c448368341109e049c32982151f8a07ec143405f81be00fc9a481fb1f8a0f6c188851316b62d3c233805e821736c46d98dab1a821e4c08f40b38166202c0e78045016646c4a14937103f210e408541cf899604f20d0ce9d030700dc616894f2a1612ec418909f0ee6207446188d304d6524a0b2c03700a6155c39f923f2a62512cae988d311ae0adc3b988bf103a087c8da94c0827b0264001410b919a08ecb4a41038132132c00180b30aae128c07f913b0206365c0858fb10db2533c46a93ed1e51042e7d88053107e44ec0668ecf006a3f547948fbf2c1e15b4a1e952105ce4ff41f1881916be01d41ac849916b1040e04c84cb000620fc89d86e9047a02cc090810302163f140b28eca820702642658003107e44ec05981031f8a04f40b2c1271e7504f60598ee2820700dc029883f227603342a98ed716c216c445a88bd1172) (q (ReplayFast.packedGroup 6 0xd7cab1876d026d01fe283807f1fe60eac9b683230d2a13ac0298fed1db61b3c412881d288a1b2203fc55705ee1cfc02f8d7b1e323fb4adc8f6b1cb601fc73840838026380a01ec0430a1615242b68095098613142e8868f0b7d000e0018fd080630ba4adc4003800600f404193c326da3c6405480311dca36140aa8f811ed500c62838f1926da004c2b8803101fa33541838b3f09d635aa018c5070a9217142618031197a1a3c34b868326da19848fa91bf036e07fc04d946d105245f40bc8273257102a628385490b8a130c0188cbd0d063c649b680130ae202a40aa80fd05d20c1c59f84eb1af1055628385490b8a130c00a8cbd0d1e1a5c9b6866123ea46fc737856d25be0cd419b9417257102a6a81873f105245f48564083807a000c0548083029902a601e80030106141c05484eb00a63fbc34a92290d920b94159931c815302a46bc4121806600e46bc83231a6d020e7dc80830e7e0bdc2ab8121027b3dacadc8fe88243396c73640ff8da605dc87140839aee017e2ab84eb00660232001c13d0996000c07f80132786048404193d11e32017a07fc03d0026389407f81218026383a07fc507002603fc0ac86df1f0e152c34a917f0b9616ec262801b02aa04846de4159802638da090d2e1078503fe26580030e2e004c7008db71cb609bc68b403d81fe00f40908f1902c9048607f803d1e324014090803d01fe004c78c8dfa828b1f6466840ff807a03fc0ac90050ae2004c05780f700b24f0c9b68cbd0a0e1a5c347816b028a3b9427591f526123dac33093d1249a07040ff94ed2a2a0c3420741798b8a152433091f5249a191c0ff87b1061a103c381416b80b235ac8d98ecb09d647d47d7930916823daa0acc12102b205961e48fd282b315242e2936d0a0e130c0188fef00b2155ca54950281ff004c01e84cb000637dc0098dfb0ae2004c05780f721be4db49e880131c6e017e0098d171b8a3744275805e807b3ee401e80ff1fa204840a6d2f51fdd03fe0098e0f0026380401e807f002638940368184815302a46b7403d807a35da054c6df0a961a548bf84c1098a006c0aa87c5031d00f602c855709d602a401e81b724c64dfc4a088211256427c05a834f0da100f6054803309d600f42b88013015e03dc38b855701fe056480a900324520b940a6415989d601640858feb1f9e48a4172931d235a0d3c97f40ff806613ac02c8557273a3dac0ac857b0ca648e449593a3013603fc0ef88191f8a01cc24994f882b313ac2ab88d511a6235c495909f103a1942085c03309d6155ca97893f1f2a234c1a3948e815300f40098dfb0026381436f91ab245100f601e80a91b0600f40548121021502a60db855709d602a4019937f244a0234159869d2b2a401201ec571002602bc07b803d1ade155c275813d28aa00cc0a6d1ad296a262c49583f11ed504f60098dfa807b00f40858d6b0243155c66c411f807234da085c0131a2d00f62ab84cb09d600f411e8003284600cc0468fb6807b00f45958f6a807b13ac2ab803d006a02a40468fb70d9e24ac36840a989d6004ca218df6807b13ac2ab803d00663b2c046c2f7074100f66e280138132132c009803d0132132c0fe80028027000c046803d0aa202a40858571044e05ac009410b807a023426590d30279040e7b88fc4811b00f404c84cb011a48ac001408d811a13ac2738d9709ca2bb401e408d811a004c01e81f10c360264265884b000504068e68834811b132c04c8003007a004c0f8861b0aa2198432687d9060a55148e9407f85d6016436985570e7e4a749ef894f0c4e45c201ec03d09ce01fc822807f0132132c01e800309d602340809221007a0264265800309d601fc046826102034bbc6d6408d8132132c001808d24420402046c4cb0132000c0468101807a01fc2758d7480ff0264265803d0006139c275855700fe042c976817901ca19f406392210946351cb2a8d6c80ff01fc04c84cb007a000c27282ab1de2064402e92b9016744dc940407f807a139404c84cb000601fc06f90c70a9a4d240fd94e880ff00f4272908b0132132c00184eb020201fc059819b019a4f6c86340b38d2a34c203fc0b30aae128c3748121020601fc6938d49033608847e2407fa1161a0c39f811f033601fc691411f8dd20c1408f80cd218d047e691811f1a51040e6908d390336040a090d13b1a49040601e84e5211613ac0808120828b1a546c241218d2a35e208fc60f03ba0c72081cd331a76183c0e5831c820300f4272908b09d635ac02c8683073900f601e80130132132c001913b1cd9031e0f180e5251100f604c84cb0006004c0f1803d268a031c0808feb0026078c0729289268a02cc0bc823d0aae412c01b810304d23c42081c557028a3c52063c0af0202031c1c28fec818f00f408080c7047a0564b5940c78026078c0729289047a0664059810304e2031c76d410382b23f52080c01303c600f407292890166040409080b30026078c01e80e52512040438b823d0332040c06381e301ca4a24085d2211add040e05992211a6d04062ab81011f9e00dc24d866d2a79040611e85571dae00d47e88b61116e0fc447740c796c203fc45a403d9f72510c01e80c7023e4bbc02c816481ff427c45f814c818f03fc05985570202031c8038ee5202a00dc2d88b610216512a080c10301ff00f400980ff1d46) (ReplayFast.packedGroup 6 0x24a2144c0d305110a3e06c93a905fa585a144c4fd24a9061627689a2824f36cc8378f131eba13b409341158c0e061408a428789f6087a134c5e109b506b60d683e3012e0ef208ec0990239006600c826880e7186403942838a9e4caa13fc4ed183909f62ab91c08403025c100427b8e76226a138c2f319b507260e481df039637620e4ce151e820724813426f9f8a0b9c1768e0a84d71e9c3b085a30b3e180a134c5a504c70f1c2f3426184ee0a0c326424d8fba1e1211cce871f1a085c7a5423189fa087e9b093c90769087610f821c83bb1ad40ee4227844e301c5e5834d17d5089e1138351069e2f02113cbbd06b22f9a110c5cf027d00c601892fb0ff9087e10f83f716a9087e5a9840316b105ae033816b270507c65da8b7b181a204c604401f8ef6007a0eed5eb26c2496200dc3c9003505ae2f584e2803707743c9816b00363f6a0d6c7ad07c906a6035814c803706b400d81f103ba024c2a9924b0ad21b7c99086ad03520ab40a641ad83ba024c2a9924b0036019c0d4c5690d5a175427187a70c41006e36f81dd0126154c925861d0c3e006c876870e80370774049821f0036077436f80930aa6492c0f8965703521f3cafc41a98ad21acc34082950299006e0ee80930aa6492c36f81a904421c1c3e785692bf224f4359868123a21ccc014801b035a02f4053422183ba024c36f821f2cad06a605181a912bd07760ee8fe2843f1a4c34687092bf2492a10ecb3916760fbc59e421980ce497a0eec3c903ba35dc0b582191fb23804019821d1cd6087c7db932129e60c3c7e7935509da20bc418909f1256207446991ad29260d54a50421f82d63f646c694f31f9d087610c816b2ade3f6210cce0303a20864a798fd084330864ab784ed260e3ee473682e9229908669c38d8c83f307dc1c641f18ad21b7c8d386ad09f607e2034d3b100d207c20fcc331292207c683c933083bb4e640e8c16b1fb5073e97a8ffe8187307c06141c580c2451a0e1c04102a906fe33f84e2830716c40c19342834300fc040419fac4e017602e8ef083371f7c66741858b3a17620c1d5e50c7905e62a7870b16ea191a0bbd301263105be11281d0818b13a4062416b80063f8a0b2d3a3283e3c820afc55327fd05660fd9344820304044a34155812e042401740c5a65203120a6d4e50e65052604b86910779048e01b8ac90975047e97f9186822b064430240b385d24d72056c1d9133101ce3e3937a80bb0174289819101664b1a02fc6832d49014630682888027183c8a740038026380c00183450aae15c402f84e7128a00ec058811f00a609f40919447297e0144a34811510ce057c45b824d2a1250bc3a194c11266206445388bf211e5412028c05f00060d144a2811f0246511ca5f84e701623dac028807305da02b40db814928923dac4778f2f1dae194c0c39412829332947e140ad815a511a039c00300be25147f7405181b22514039814900a2437c69e4149a1be3b62091c4e70aae208441288bf103a22e4a8287e72b925424a17829d078a19cc3b98816823f000c02f84e7024635da056c1b701b244c40e082d3044a194c9434073836e014c01d84e72262070416982252bfa186c32982870a460584859405f80060d1408f8fd1029a4e747c080ad00be46b4172815527864db476c405f8066014c27585571042209449588bf103a2354a82821f00e646842be814902de0a7415c8e1b10ca017c8708e1c815b05340568fd0829b000c08f8fd1029a04840ac8d771fd2075432a81391e5e059476b83d9033e1a0c5938fc482cb3fa40ea82c900b2155c2518039230e4d5c4148821043245f445f95d11c8e1a0c34e84d70da60bc414988390e021834305829a82b3499c73641559daa3fac34a85c3257d05360a68d76827b48846bb41219e3235da08fcfd100063dac09092211aee13ac2ab8fef023e46b41729104824348846bb80ad85e2014c27580ac823f014c4108825117e2074a8291a10d3a4422085d61b25c902a61648580811b1d64a6e405f8946017a001c0031f710146273839a8007004c701805100060ba46bb94bf12562354412881d104222fc2739497101a1dcc2ab803b011a09ac3f3405185d2000c02880a90aae139c01d808d096215c44d19497297e48b440685a910420f9c34188bf02163dac32a855720de1b7c1808e968217139ca4b855724fe268a054c00309ce02a43ea83908153155c273803b011a12c42b8916f07cd01462ab800309ce00ec028408388e62012001c0031f7101fe1bf8fc480bf20e445f871880631f143fe40039fa2020c001807f00be00c42ab8f1926da04840858d7880631cf42ab80a91ed6047c09e92f500623faa09ec1211aea04de32a81d52bdd047e39e80130aae13ac0198941273a4574b468323208502a60548e5b024235dc2ab810b89d60142054c73d0152042c97a8e6f1fd6462c417892b0d9e2cac76c410b9aea34946bc918b064620bc28e8d368153042c4a08e6f1cd6076c1918e3e80bf0bdc02f80a9023e3dac9e18cbd1e3234dc341852a823f4f0c65e8f1927a234dc34181c10a2902a617b873d0aae04f40548e5b00be0bdc6ba8b2b023e0ee2054c0a900be0bdc39e85571cd63494adc83b9077600e45958e3e81531b3417b873d0aae01648c5831b29ce20bc41a9539233a24ac8b693c72322520c04f965f0f32))))) (q (q (q (ReplayFast.packedGroup 6 0x2443741b5acb637520d3c0012171051630381450c09067e25082ad2509053640284650ff505162ce826280e713c42a48072822320140f6880281f7148c8cd40f798fe0d3464840df8ad653649c185e90bda19e41358236819b0eb40c992d680f7044414b807a807b14a40a640298fda200a00cc029003100b6246848320ed00ae27d802a804b00947dc402b8d5a4cc436082b30d0609fa012cfef1fc600b40158025007a07f4915855107ba037c07b80fb019a0ac4a2140cda45634bc27680cc81f707f4915855101ee13ec330873f0006188c11e87171cda1ab49d8804b2c6e33d467b91eb0cae0c5447f89150d4d03de27d86610e7e3a1c6cb8375028a01343558fc50d8e1b0417a82b30cf6300c299904d01a70c3c8d340cd894248ac39f8d2f1d3e199c01b8559289608ec2d49304805b3fbc015939b01a500ae7f780cd005a00ac0128fe3033e03dc07d906f1d2e411497e8daa81f7000c07d84fb0e7e06d40e8855b009a069c276803702664b34a2541a7834e41320e8ce871d3e19b425084ed006e1564b228cf50c4a512a0dac73f1a5e365c6d9866d0ab60c6c25086cd034e002419e8cb105d64a2c313889082ff13ec0bf85e32501069e366831b217254e441787e322da459c9c281a681f7367c746903b25fa418207bc19f01be4ec400a802109f615a4356949104d21ad433691950d8220148b387790fde1fac15c936081bf000c746903b02ea510a066c02d1fc600ac0128079019a000c81d856b00ce257c9e98229191255bc33686b1206900b601580251fc60f3c016829309e2422c3418d770e7e39b42ad804d0f4100b62a680df04f60a4a015c0251fc600ac001803d20be38dc8368db1006600b4825807909da3a7497e8c2d20e612ec35694f4805b36c471b800320be00b474e804d16560b547889073195e1b3a01ecfe300561cfc0e880d301f603dc27d8b63007a0bba07dc0d303a200ac01280791c4a365c92d882922fa13ec644956f29b21ac482685e328fe465415a40d383a23f8c39f802b004a00b407b803d1b7a347416a804d1c721b3418d814316a254e434e87e32b2a44348b3403d8e7e0b02016c96909e24e0c35894d90bc620ea015cfef1fc60094015802d273213fc7368ff11c0608ac159831b05ee20ac34186c50d3a1d4c494892f125620dc873402da7320a22015cfe3004a1cfc0018e2905ee034c13e8cd91d1900967dc8fef1fc61cfc0e88025036a00f401580fb27360b4a015d39b053a39b4015803f0cbe00b4118889105961ec440283190ff50a769cc8ff08463197c27f8c471c8e1794ad8819503021ac4a6287fb08ca0ed2016c65f005a14bc118402b85ca0bd4b438fc4804b3fbc0128fe3036a0a7401580fb0e7e0b4e27d82b116c500ae7b58fe3004a00aa15fc4ff0d8d00ae7f4802b07e900967f1803d036a0a747f782bf01f6431c172873f09e2422c34182d51cda00947f842bf9ed64e6439f84f121160afc17282f522f63fa47368fc503de19dc79742bf8e7e1a0c15f86551d2e009483742bf8d0624749ef8e9e853b3dac001905920be00ac74641b5807a01e419c80791fc606d482590451f1a1cfc32a800320760a7482695232a2e2364496966719110a76001956f207506d67f1803d0526024c2a6856b09e253bc845806721921aaca6c81b50bda1a5c135c3bf0bd21fec3d2826b07790a4e0018fda807b3ee401e8fee84f7477c270919a807b3f8c39f803d053a0a4c07c82d3057e13ec16b8b6305de0bdc17684ed297e36cc6978829104222448c8892d04f50bb617b8e87209a365c448830124b50afe39f82ed0cbe0c3411882bf19990c06414892d23222084743827b20990b4e14980031d1a09f466c8e28857f1f64218880485271cfc03c8e25000640ecab78292853b00f47f1829d01f2000c16982d7057d0bbe71284ed1a3908c627d8dcb2a6a178435886ab231e2014241848d04610b5e39f84fb16c64e64158d6371fa10a7639f80791f1a389482282f72aca000cadc892b2076548c46a952709ca460201ecfe3053a152401e80f900060b5c78c82b109e201ce65e85c522521a3c34b807309ba1d8216bcf1905aa000c39f8f6b1d1a09f47148d9f05ee496c0198b471042204484f86532742171418693731e9d00f601e8f1901fa000c16b82b085db2d1c17b8e02856341847148d9f05ee3f1c92d403d8e7e25a40018e29007a0bdc07e82b0853b3f8c001829d05a60b5415f42db9c8a38c216ac50711664a943568569002a1784360957d2bae4912169c73f1ed64164714827d2b750a767f1829d000603f416982d505af13c492a42d58e7e23747b590592b7638a2169c0030e7e25a471482c185ee0ac214ecfe300860a749cc82bf8e7e3fc47b58fe91c061564add42bd8bc24e0c355918f2c9e120c2f487fd098e1fb4922429d8e7e3dac00190591c5205c417b81d52aca56e4414892b0a2e14648be88d5290e51e202ac2f70e761b3418d8561105608ac85c90f723164f04ab18729053a546c02a845d25a90ae6a0b87e1257207eca2792b0856b1ec479c40d381a60ac61838b46855b20dc5a542aba58a3e1a006c2ed00190a9601b84ed2ba507ae2a787df05fa4bc4b1181ea85370754a3490bd03050a6627d94d8852b071c93142938006548c826903b01660e2c033856b09ca24a4b1842918716) (ReplayFast.packedGroup 6 0x13bca6c85e1018e3fba009c4ef27061a7403380d92c36502c187828f00261d4c49688d9091e1c5ca8b865325c5004e06c895f042a57547ad8e3700263c42024c5cd01ea13bc02484c729b2178c9c1825b052e03fc8ee82bd046903fe35d832b065e0dbca389367190503d69d4819303f1031e2a581492aed01be311857100de1ce412a84ef270603fc06381ab19c203d4a8b8e451f8a00cc2b940f591aa24ac07a41ab818e13bca6c85e30ae2095439c862304b6083c11a8f21075e11c430794330ca623d44f48e3281ff1a744af91dd061e0dbc3a9892d11b2545c329811081eb498c6f8406f8ad6019c31180c709de4e0ca6c85e300de338407a821504023f1435880ff1c6e498c410909d1e224adc7ad40ff8c46084c04a822f23ee084434b83990cfe0c2c07f81ab035a12fc0174211a0f23e12100c4ef270615ac04a854b0d5647fc155818f077e45fa0a4c54b0d32052207ac21309de53642f1938312be4774197836f06d251c47e296bf0d2e0e6407f9193261a1ff2037c4ef29b2178c31180490b9a131c037825b041e08d41d783a908e250cc34b85f1072604fa037c4ef270601242e684c70d764dac7e2811300ce188c4af91dd06560cbc1b493670cfe080410788f501ea38141678b7900de2eea0f8c65502d2217a0d6c3e50f5606b207fc497081103d60f8855928464fe412b8de0818f188c06c93a92baa031c1089316818f4dacb5340a783be15642b880f501fe029c18283d7018e1ce472e86552aaa235447984ef29de16a486e8e52818f031c32a84ef29de16a42a6959f073e395401a81690559031eacf8e5e814f077c07a80ff018e1ce4053855909de422c3418e570caa555446a88f322da041c7e240c7ab3e39ba053c0470a9a031c56880e525da0b9405381b71cde1ce4726860f09de021447b40ff81ea077c2b880ff04f60c141eb8f6b1d5e3cba13dc4f129de16a407f827b0e7215647b586552aaa23547e288f30b6909ee278908b0d061ce43668ad105ca1bf413f891a81ff567c7f740f58ab20ad407f8e0300660b5c07a873904f604dc72c40f58ae203fc0ef82b51c06188c16b82e324c6209c43980f509de39bc31183231f0e0aec10985a9164615dc18a42d783be380c265801103be0ad407f8e030c4655b4670936b05190aee1918ce1076503fe0ef80ff1c060ad40ef82bb09e20b5c74e42bb8066156436c832507fa256215ac2b503be03fe2658e0300231ce4366855900660bc491b85751052208449587b70f6645f4496880f11aa15fc07f8011094e129416f95dd1196232418f896d122e45d43528726856b3e4c7f741df8ae2077c15a82bb09460d0c1778ab305ca031c283908b0d06376c79742ef83be0bbc70142bb8ae2077c15a873905de15647148ab30a9a0b9417d83011ed605c448e82bb0af10c060ef82ef056a38a439c80c7019e153402380a7036e2acc172850700fa557c47b42b585de0c042b88343056a4bb47f742b58ae20d0c2838717056a38da180c2ef1bfa033c9758fdc85df0c042b8809904aa0bba180c3011ed605c4a10882710e6075413b8f870b520c5631e87b106130aac8bf43018e2e141c13b82b58a961a5426280150215077e0ef83010e72156415a8f6b2aaa23548b688f3000605c42b883091b76022c73e83d71ca244f486e43098e72156415a8f6b17de555215ac0030ab237f456880c7060a0b9415a8f2a860b039433e430183be1ce42ac8033026e077c177cf6b05db00cc13ec2f104f9077e0ef800304ee4bbc6fe427780063f720efc5710132077c11e80f52842208484f800305da0c8c18282771ccd0bb6a108821213e0bba0a4d3330291077e7b5800305da077c9318821213e48c474642ed9656000c17686cf1042427c1808f9305df000c1774305800657147214301ab8a39f2177d5c51d1d0bb677f8f931dcd04b6278938300ce02542a68047019e53bc053867f025a257a16ed26d1e650b4e1698fd085af47fc34a85cb0b7654943e2931e85ab000c7ef42d39fe20b4600195911fb50b060018e8c8573000ca7e8e8c856b0b447e042ada1ba4e449af429d9d22006c747429985320a5e2b580670bc6030a106c2ff0aa63d0c05580450419068e30785590db257144178851112a003c0d14289a9fa40ea13fd09f2b8909f636687392ae909ee39c857284ef19540b491f108e61b3c412881d1042427c01c804d26aa01c418792b284d71eb41de42618e764e1418d892510fe481a11dc73b05b904b6096802e84430bdc19f41a7800640ea04ec2f7034e02720f6c0031bf9071e0018fd8834f20a40f688208323215c8c5417f807e3c74447415d8f625a020abc38f044101f63078f4e80bb01f4b13805d00f904562ad9264811f0c6c2b086d905d20e2c4ac882f034d01f601292f5022a13f40c88025003619b4940817f25721784047807d2db6173c1628f1d232a00a4876931e811f0644336854f0faa3ce43fd814d0fe21e9c78e8261011d04d609a9021038e3d2209ac1df1e7d0456012801b032219b42899281257232942ce85e7019a0ec40ab815d25c6045403e854f026908de860835a822b01048e48277265d01f633681910a264ae408a87550ef6053403e423189da48e2115c65f06e908a62b680670d5a4774271873108e2594a0f6d191125a427c02a41d1806e2272004c7a11236)) (q (ReplayFast.packedGroup 6 0x3b5c17f8169256a04aa024d41b1ed500ae06f800d0022012411e807702c63fbc052807705f60134001855b0056024c0de8ff0814b50a403bc4ed006e3b5c0b4839722b2538c40d8653116e12e42d48dcf1e5d012606f800d00223dac2ad8551006e13b407281fd00ee198402484b90b521924304969d1fdd024e7e081bb1e55012601b855b046100ae39c855909da519c469909f009a074409991eb24ba051c1e28329064e42aa00ed06f003641b2006c00d005615c40018049003a006caa4905e803b0124001800d0056033c00884ed014a030c00e8f6b22e609dc7a180451df9007600e82ff019e257ca05832b00ce15ac9e98093045a0464b02409380ce15ac9e9812712bd007605284ed003a03fc7d4401d819e15ac0338093008a0074084960481870a4c085802a814b000c82c80cf28160cac2b5806727a6257c05280c320da544c0f78127846a0eb414340c3819e502c195856b00ce4f4c4af80a5018608b48fb906d05fe046624b957a8187033c106906c814b000c82c80cf275212541d680672c3641b417f957a8093003401580492a920a4a024c00d0056033c00880491fd2030c17d869f09da04640f780a50156005429190c5061e049c001803709da156439c96b528961a742d88c891da1049e7d591731e25030e008800d005601247f480cf09da049c06182d500ce15acb0281091db621047b741098ad6019c02281e902121f6c0aa867f02d5030e001809302320114830801d80ce15ac4af80c302b606fc00e41278e72519c1048fc4823313b408c812712be085476d884104c9049e0018f6b22e63c0208cc4a106ee3c848b98ea48093003401580cf002213b489d8fe900921a7c24781271eba0464789412789420522024c011001a00ac7f4913b019e012400884ed09423f14093814986ee3cba024c1f51f8a3cbc00184ed09420ddc0e5906109f62c8a015c02b05720122015c0490022000c0158fda825b53f47ec40778ab600dc27688b9116e235cb558230809339b47f4800d0022012403b8fab009a13b48b995f315d23d7446a88d718563c4a03bc01109da01dc7b540ffa2e63c4203bcbef15d1012601b84ed01ca012403b907305fe057c07f407781ca00dc27680771fdd03fe62c8b611e2501260248ff080ef0bfc9a2815902be31640f18fc516c2068c75240498ab600dc27684a10e72519cb22944b054a2354315916d0542597a006c01109da15c4006801b00922754058956f04ed01260068003008f53f4714400d81be011c008814903f2080427685710092003403b8f6b1206508a03bc049001a01dca348faa80ef15ac033803709da209445c84bb0d06322427d86b10d5653642f185e103e10036001906101b25754147895f05ba3d1c10a88291042203c84e8fc5001a3d72024c4ed0ab2508c7b5855909da4c1c00180d9032603fc112804905fa123c0f2828507060a2c0b082b30ca655c403b404981b2012477e40ff800601f410182fd091e08440db812d01fd08462ac84a12615080e001807d0ab212840e4930a840307e483984ed0ab2508c7d480030216417a0fcd06d038e07e42b5806709da322427d86b10d5653642f185e11ed207c486686830d2600c49a792dd039a2e2c54783e11e1507e6001803701b207e482e95d528163d641879251051e40c20fcc1c703274ea42ac80d92c2e0b940c286530325052606f8047002238c471b81491c72000c7148559006e13b4033856b191213ec35886ab29b239142f185e129a6235445b84bb0d0607c636490cd2d7e41a423880308293037c0018e290217019c08540df802213b40588e0280e7275471c4047802227540f68011008e27542768e39094215c412a8e011bc60ddcaea8dd0808f00444ea8bbf1c7200dc27684a10d9a1ce4a338e011b6e574ca2588d5054245b444a862b0dfd004600881492009004602380111b2d004e1fc869301bd00460238013008e00440398daa83bf0be46b641bd8d5a15442b480932196080ca148369234e1cc429c86e70b824d1c3f9942c816b4f9405a41bb837a085c73f93fa82df033ca31856b1d860a64067856b28160cac03393d3275207f424a94171b15011e0b78011008e069c9cd81c6808f05bc0088fd1008e44a47f4416f800605bc14482d102dd063e0dd926282df00440a4818f00063f2c0b7904c83a753642f083c1216905be2b58067208a02540e984fb29b217842f183c10d161b24163816e83a7389482281d3209615c412a8f8c83a7000c0e981ad207d074e00181ad05da36e481e41ad8cce064e24d80672c364b8a0c7c1490022064c8268e65035a1564712818f1ec64114158823f0af6194c0f541ad9cca38947e28f6303a655b20d5cb4900e1064e0088149209a3f3c6dc8e250066064c13e8e88832738940c7c745209505be1b9924682930a4c00880731fd104b696e87d7088903fe3eb90c281eb0c2434a91ff09de1f148a4818e818f11bc018401180223ee2053c01b004901be2b880248093089493d927902dd004e0018d9e802335dc7e882d303be029c0968fd105a6029c0ef806f0092031c2b882550026132c0088df0818f004c31180c704163e4c71b8f9309de53648d7829701ea13bca6c85e10bc64e0c2b58067012a4774197836f06d25afc922867f005e12fc1df84450f5609aa07ac2151f5207c478840c78ad6) (q (ReplayFast.packedGroup 6 0x3ee2052c00d012603540654029810200ac008c0110126020400680d5005202cc8024093805e39b2040c0930e7a029400682930102250c2b8806f275601742ac802f00223a1c74b8e5d094219546ea88d511b2464408186d903420962049c00d052602044a1809300dd02960068293010215c403793ab00ba028a049d3ab005e39da040c00d0a2615642b88093014a0d1439e805d03da0b6c04093830d3a06d2061c00d0a264f4caa640318186477423784610061030e037847108c600c2052c00d025e0202049c00d0a2607b4040806f0ad602540e94081805e36f203bc08f200900be2b8806f003600bc7f840498d921a0c067402f80921cf47dc800d0592025c017800300ee3f6cae896db0d064d0c76b40779fd201dc015809680ef012439e808b047a02bc0378571003601dc8ad90b50102028c1fc856f0b720f02040c0490e7a383c03bc00d00de4eac3ea865f00ee07b400684fd0592391c402814d0d624e544b5401d8ae200740374049809215c4049806e80930124045823d0ab602bc008800d0ae20364040809901f2030c0e28b650149030e04080d90116000c2ad80111f96578c7ec408181b2022c2ad806f001a380c01f80c30636037c03084fd1fd2195433b95551e5e236446d80812322218c7e2847503ae0d849cb825c81bf030c006803f01b2022c001855b00de3f6433b95551e56236404091911ee23f0206cc0d90092023c7dc40d98116030c2ad806f001a380c01f93f51f8a11d47b882e702020e2443c40c39f72012602480970116156c017803b014b04dc7f44049812e0124017407780ee01ba015c06f216a0fe4679802a809301bc2a7800d05925744024865f0e0a0292051c00d00de4eac2a9803f27ea1f5485a83f90cbe16e440287cb029a50140d280a302fd01be0378fee8153085c9ab406f802200342b883f500de156c66c806f0152003400187450185033e789934320dd02a6006829300de025c9cc96e309ca0bc4a5f882922fa3fc4054800c8197004480240c3a9163eca04bc0111fa101be037802f805e380a03dc37b050100be00680e1007e05f41494029834e0046006801127320a4a008c00d1e32000c008802920b1004600692f5000601ec0148571001a00bc06a805d02e23dac80790630e7e004404b8e2c80231cfc17b801080f7000c00692f500f5025e065805b0086142c04494ef0bee2dba03dc4b10052003401780d5012e01ec2ac857100ba3dac067826f2b72030a067c00d005e035403d80cb2b49030e2b8800d00ba3dac7058e15206e38aa03dc003005200bc006807b0962035404b85590ae201740b88f6b0afe235449592032015025e39e8739012e403203dc02f001a010c03d80c301965702061c0291bf901ee014802f001a016c04a80430a1637f40a880cb23c6337c84594ef011217dc0c082c500f500be014802f038d025e006873d039d00be00692f5005e022e7b58571001a01ce910805c805f00bc32a8029000601cc8078e9127be418a039c0030052417c01480730582195439c951711aa45b4479808b0ab24fbc2a68003001a477c341891d05ca45ec79581ef1f8101ce01780290e72156400181ed2b7251d47d9402f805e000c0149060805f00bc39c802904ed00be014802f001a038486382fb0ab21954001857f11aa23cc8b680731d1e022c73e40738ab219542bf88d3213e003407085592a7656d2017c0290ab2000c6fe89232b7100a600692f500de003497a8029018601cc8364029801a4bd401480c300e63db2014c00d25ea003406a80c300e63a7400680610592599400684f300c20b248cb865501aa0364061807301be00a4119820b176e3d6a014c00d09e60184164919701be0afc3588181032a0ed40678097001a010c33f90cd005e00a4087924481bf00342f885f701f6372a061c00d00c215c4075805c80e71ba42b88025018641bc061800d01b201cc71887451d2d030e0618ff081b313cc070908b09c253ba061cf6b00e6045439c955511b224b446a916d11e6195439c800d00c213cc164919701860b940678683020e3f14436830f04f21d4a067c06109e6494a061c00d059213cca1d891c8023559449588d50caa15fc28b8519002101ce374800d0ae203540124011801a010cab281d5253d0026188800921590036039800d00221ba4067407380e60a4a059c291016501ce7f780f500e502ce2ac873d018602ca039cfd1001b01cc00680cf868a01ba006c00d1aed030e27295aa814b1f5485a82830d261a3417291f502f10076374801c801b00342b8809380363fc2006c00d006e13b437484a10ab21cf4a6782a52896235446c892d0ee61b6404985991129024e18986d5112a1cac39487990ce64b62015c5b9005501de2a7804880e700346bb402b8a9e1f54a0290b50cbe0b943828178801b00347dc4013823a511a006c00d0056004c0b78292802700ac006801100e6004c2b8801b1206000c71487d509da06e432994d3192e0612009c54f012a13ec00990b480e7004400180730126417a039c011001a00ac03b8fef2ade15c412a807280ef01dc13b8077012727540f6407780ee3ea410c81ac80ef275427680772baa37c203bc06700ee37c439c80d928160c3c64e96b480ef01dc0d68df480ef0ccc92f822880930fe42dc9404805739b406f800d002200ac17f94290092) (ReplayFast.packedGroup 6 0x2c633496bd01e6062c90d4013804a005c72085650052026400e80af002619a449b96bd0a4e03cca70818b293216f42f3815b2dba412c057823920764f2c417892b0132049c71395650271004e2868099015e004c048c0f32a01004e7208565031619a449b94990dc6149c2de85e702b65b740488e410026208403d8fda802700eca81801281233ea4097906c804b005c72080290132007433780b1012240ec012807b1042384c8d68bf1013d02c600b80290132007408c8025015e02c405c84e91fb502e607d94bf1042367c03dc8bf213e159449b85290cd2157c02c90a7061e1ccc39a869d0d5e1fbc26b93670bb6486a012c01d002e14342b28669092224dc40188050a521fbcad882c326ce1b8c2de801f2d7a0db4a554017804a021c01480af016205d401480af0162139400e82c92cca008c0c5801700821b24723814d0cf21a6c13185cf0c05011e2f380cd2aa100d60f082228053380c01495bd010100a601480a68037006c2868b250035007600e801b006a14340854035803a19a400d401d808e412c0238ef5003a011c05780870cde00d4802816302a100d6023801d010e47cc0738e24803b007403d8099008e021c03680af182e011c7c6801d008e021c720807b006a4a4404d8821213e209440e88bf0a1a1594026816900e20acca7e903b0abe429c18786690b1214a4399869d09ae176cb6492a90bf901ee02380870aca4f8c7124047808e3c4400e804700f600a405c80c50cde02bc069930709d2058c82f40d380f60074023802901720314720866f006e02bc80a816302ee416a062c02900da02bc2868e41018a41b407986cf260e428c2c8882109d214a4329909f28f6145c91180d320bd031605780b109d253f482f40b9808e38da03dc0c7008f011c0408565003a01b4057850d0052373403d8ee305ee305c335816329123bf429484e9182501ee05884e92c5e3bf2023c01d008e020402680af00f602e4b5e806d013203cc98384e902c63f6a05cc6cf104a207498384e526861a0c01b84d51ed605a40d5407b81020074023809900f601b405780b9202645ac82c8163182d02e605780b109d204b2023c08100f600740a4804701721594057850d23e619ac07394890a52058c0628e288173007403d80810172011e0a4866f0a1a1bbc6f88b6d008d05262b293e31c61038615996ca817301b42868159015e305a03dce410101007600e8d768053151ca58401d803a412c0a4801d005201ec81d916b200901ee0438bff1c4900a600e80e1010d00760a48fdb003a00a403d916f1f7101ee05780b101de13945a285290aca01ea014c029003a02e401280af01621394164837d005502e6012801d029202bc05884e50592197c05c85e4803b00745ff8e0281c303bc2b2850f168a14a403dc2c91c7a06540c096472ddd0076012801d01c200fc164807a82934e646cb93991b62057c0b8939902d605e469b81491ad605bc6ba41498d0605220bcc16b09ea58ba0b8d5cf02d505be2d8822082bf05bc0af816a82df4e6468e416ba73200c20b1c66b028d057e27a81598a8e5762075d2db002a140c075856328c232d2045c05d01150556175955a824f049c8014151a2d640ea0a6c759254d052627b86ad0d81051ea5785290aca1ab40d49572807b03cc2b286ad2ae61634035803c82733dcc7c7916b1f1104de07791da8267266480d412f9eb604e482f412b96622cb41ac8b2e824f45ac81c411d8aca13dc607411981de144416482670311015e75e8de90072040a013c73b0d9a0c6c2b0847505ea08ec903956710f221dc10d916d213e233c37f90af2172009c87b868500ae562c8de86a4816b00047bd40058132075435040018ac20c94a4a82f1000a000405a4115a7da20bc9fd410f811e35f2013c6cd2b99006601380188217503c00d41098c46072204ecfa5013a3dda083c8572461032e045809d0195040e7c7809d1ee50406765809d1db103fe6b5809d1af103ee0ef8d7881eb32ac6228359194d03ae281869518c9039628182c901de5bc4ada4003800620b206fc003205503760018fa081b3000c6f640d580061d1a065c0031b4d031e00190668187000c7cf40b380064042052c0031e11028e0018ede812f000c6d4409380063f5a045c0031afd021e0018fcc8103000c7f1406f80063ed2018c0031ae500be0018f668057000c7f0402980063b4a00ec0031bfd00460018fe6801b3a4c001c2930126003428994d90bc2016c001966527061aac03782c5124e15ac018821e8007024c149856b001a016c008857100de006c014808b0a264e0c35894d90bc6030c01580bd0bc21aac04b801d28d224ac46a882710e619540ea80d500063c4c067947b0c6e1a0cb0386091eba1ec438680dd03620e8c04380c680570a4c006851301264e0c35880290116025c00e8003002201bc2b8801b23ba085478980cf035e1a0c7ae86150596574200ec00300220072014c0110ae201bc00d800d01260a4c4a18e388007025c015800d00de000c04a8513052615ac0e940038ae20034014834500ba0044017806f0dd2006c6df800301460a72014c02900560292014c00d00de00442b8801b0052035480d4029802200bc2b8806f003600346df93ab1cf5004604080cb012602cc04080110076032c2ac873d011604dc00180291fb1032e006809301aa)))) (q (q (ReplayFast.packedGroup 6 0x35dc0238099006a067465c40358cba00cc001850d020207fc3ef8665205100ae76580038056000c011803500f900ae04087b50055000e0118003230e208484f9231004600ac04080392b9e41ba01cc023000605a40268039230e209440e80710566020401584f50226188c33480b70a820124826403580460204015856309f224840158003010200d40258fe91fe2015c8c38821213e20a449691911fde01547dc4057810200ac65a8653189a0a6a025c081005606cc7e8403581de00d409b4031984e31741248c5a8007000c0188faa806b045c2f88e3c806300c400180011f5100c60018081005600c427a8563196a3e3493091ff002a5182018c0031f5602040158cb50cba00ac0408cb50ca6000c7b481db0d9e209c4398c4d030500ae011800300563eac015803500063da40838030806b000c0578099006201b401a80f30087020401ec50d108900d601580031eca0004018802b000602bc5b4803526da3db201ac02b00063d8a018c003005600c40118d69006a00046b34035805600c40018d5f010200d40018039022600f46b1865d03d61364021882f12560f7c05040438006008c9da8d68807b000c0118d691fee1b3a01ac003004635a40408099015e3564042918b1aba20bc03d892b0d9e358a018c02b0102000c018936f002600d47cd803d000602049b78013009500d6040803126de00ac00196df008602049b780030072015c0818f73032200d202bc003010a3de2021cf8925ee3dd201ec50f00e500c6018802b0006008c01e804300961a0c011804300ba020402b8003006a02147bb865d00d23fe201ac081000600e408980991f163dcc32e918b05d220bc49580a119fe07641bf803480bb000c9a186cf1f2253447b940578086000c089809900ba015c05a808585d205ca02ec0230006012e7be916f1f21010e011800300723c6434a8043013a3e9a021c6cf1042427c9da81db0046000c4cc8f7c807b020401180e50056000c7c6868300564d0c04088e700063da2018c0031f2e00ae015803d024200c2015c03d008e158401880810a82013401585010cba1714632936d0d2e1a3c49091f52492191c3d8804303e600047ad40438102140463286831fde1b348c388291f8a45f4170403d808e158404280310102073401c803d00ba507c4108825213e20f491385010096001c02680431b3d017601e9058808703bc28280432582022201ec039008e02a47f4403180ba00c4009904c806300f4009808500ba020481f808b0062364a045c0ef2c21021604f808b010a00e40548091202502a67fb941e813f022c04bc08f2015022e011906100460734099408580460174042808b012202040018099015e01ec81d40918636047a045c08b00ba4132045c08100060264057807a810b01740408003013202bc802807b9e32305a02ec07b00ba402c03d805d230e208484f84b1002601fe9da901a80fb36c40008db280f7020403d88e71fb63d146bb407b80f6461c410909f276a3f6a03dc05d0962004c0899061203641bc0678f45260e1a0c6d984e500e70b24364405d86224bdc8c38821213e12c400990a720c100f6192811e80630c942b091a5244500ae0e680390151000e039803d0006037c0158f9300fa031a015c03d0006037c03e807300ba00c4026806f217220bc49586cf0056031a001c05d006200f498181d907da000c5fc407380f601cc01e807f09aa031a03fc05d007a01f404780b280fb000402e407b80ba00c4918803d00e620bc49594c9194a037a039c03d010d017601e807a8057066c015404780463fc201ec0231fe219bc7dc803105d2013476490b8806300c4076804700ba00c4078803d1ad602b46b6403d9ae200c401e80eb008f011c018866f0026043c6cd405d994a00f2018c073006100f602e807d00721c5c01e9221006101f602e807b8046004202ec07b01da017203dc0ed0cde00e407f405d804636ca023c13d00ba011c6c140698382076403f4047a5ee011a02ed221002d011e023805d244203b4045405d808e12c400980af012e334c6c340478962004c1a2804700ba025a023c0ed1b6500f602e80cb012d00d606f8f7f01da3622016c2f32a2100a639d93852c7a3dc2012c47504e200941ad872327d100961ad871b06c5008e0098bfd010100860f794f0803b1a0c11040138026007401280af09ea19aca7b8146803b00940098023005200740578099007900760128013003a15a427a95730d5a4a940348021002a09a4198913323521b94a57811d0be21b043c08140804b004ca7e80a680474e64009401b805a3ff200bc0ed00b9004e00d8012800b026435080051e2d004e00b850d1c821594014801d0026008c0c380ed0cd65224293852925724a042d485bd0bce00d40128e41005200741788047026a027c410807b2075011e7208099297e2084413807b10e6416403e8109010a18ea012c3a72096511c41080b920bd008e01280170a1a00a404c80af012200a404c80171c82004c023820f015e009400e818b0082143433480b10dc644fc0a28019004604ec493932c808f009400b850d005202640578091003a00a400b8025002639042b28099015e062c334893701621b8c29385bd0b9e179c0d2815b021a379c4024013802e1434009801d030e07dc0ab80ed004a4ae494085e50b7a011a05cd4b71b61) (q (ReplayFast.packedGroup 6 0x151403d806101a6035c05c807f06ae015c63d40d781a6160c03d8cad054e16146548545100a200c06b835718f6372464f80db17d210f483f40db880a283c05e8b9481af01cc03f82510162322c5ca40d38b0a01ec1a8807f01622014401879d015e3fea01ac0f501a600d467640d3869e0d4462d40cf97222e3c1ac8b8680db01b40cb40a380da028a03ec06d00f9016e02d8d768197062c6bb40ad8a2235da01fc03f1aed01060208d7680f701ec6bb402585e6009200dc0ad0035017602e821e813319a4401408980e22a92000c0010e65016e02d8088812f018484b40918c0e1b241ea86c10bfa054c849407380de000c0388072800701fc02c806f2ae6000a03fc07f019d0016341800480ff01bc030807101a6035c065807f00de024427480970132036c34182f11615036e8aa8090812f024427480e3012e036c0a5880c81b7024404b80db0566052c45040e381225084412881d0fce0acc27481d5269e036e34196c900dd032e065806e81af01bc030806681a7032403740d180c25af2067d6bd00dd0246048802700dd02be27b80ae819b01c4b5e40cb80260b62064c5430011013600994ba805b11d41748237005900260098936800701340018008818b28e40044017802e0022003c0070011029e02680a68183185400440bf820a002205ec04d0cb502ee683800881734e0c00440b7a9b2002205ad38b001101e6004804d00f102ceab780088163477400440afaa4e0022056d519001102a649e8008814b08bc00440a3809a03f2050c0c10011027e8468008813b0324004409b81760022032c0650011018e03180088133013480a4097809a3dea04ac04d2031024e026901281230134802403d807a04a2037c04d00dd023e026833a811702fc0044085809a0c3203fc04d201501f602682cc80f7035c004405b80b6002203bc04d1f7101ce0268f5e80e3036c004406b845a0022034c0bd0011019e0268e0e80c30344004405d8ad6002202cc0670011009e013800880af013418340559f1e13a47cc405180120a5c082404d80125b14040404b8b8a15249bd4049962a2c4c1ac8b0e808f00246c78d76807b0254004403b85ee260a011c65d0a1a008a01ac34d18bd009e2a0941c804715145168008802f159c068946a8027159c00440018ada159400040118012159c040400f9746339c1238c30801b13a4029812280171d7c3ab400180020032004c0011cd9001e2b3920e800713dc92a4001800e003c00483450002008c001800b002236cc00b80e327ce53c42c594771f56418410385551eba01640dd8fc48017000c040800b1f8a081ca788d7680170204a52800300120d14000800b1b2e005c9f38f8d047640ea005c0810006002c0098c111ac9004e001922b1aed002e00480270001000e004800100263f1417a80470d9a1cec18d9285000620bc41a87e322da4644903835f08e600d40178661001500d600480470002004c7e282f518060acc0a1869d00431434363401380463fc410385510012000439d9285105e02048b694a50cba3f440cf860906c900267dc8007001e00240404007800e3fa2005c15d0ffd0026074803c800302040008e032b7a3fbc9cf80071fd2004c7f88009007a039c7b540098cba002407191da801319746bb8fd11f724a14418850d196a20744618fdb09d23254578839702c2176c2ff8ed6800f020400795bd0102001c3da8fb9008e003c01a8c111aee4a1441888c3103a20bc9cf85611fb6002c7e840079fde011c7dc8007009a1cec2b08081001203840aa4007806a011c7dc800704c202040078fc5007600846bb403b8102003c6088d50806b003c7b5808101ce5af2015c06b0d625042007c0011c05002e45b84a3006e13a40028b4d15e2325402884b90ce6059c9d94007800e002c2b0800f000f183c3668561022a2d2c00388592059003e0078832800b13a425d4003809a0c6ca9c40018002020404580350076001400181770055000e00280030092015476540498096001402480350962004c00187b51e01012e0258005802e0264057800501f207140498005006a45bc0374005802e00d400280570962004c8b7805d1042427c03f405da88e52fc0db8eeb294e07547af40578962004c04b8fde800b01242a2850f0316005c04c80612a6e001408b867f0bc2070c65a86ab124e573c2f480570606083c6a1813e80af015c99987610f9a1c2a02bc38f0499012e01a84b10026000c05292f70145012602582f12032012402ad2f70069012e02492830069012601a84b100263fc201ac003010201249c98ee3009202049b78683272600d4001882b1e224bd4024c077006b008c0088023209a008c00193931e250016b6d86bb2a6d000602380011fde0204002939300063b5a002c0351f723f4404080af19a63dac7e88005010235dc0238003246220bc49594211dae05b47f44005808e001470f8fc4800b00d40028f3b010200146bb8033008e000c7588205024a3d549818164806b023c02340059aee011c0029303052a3f12002cd77008e4c0c04080350cde00140018ec5031e35da002c62d006a35dc01993a30102012400294db024a3e8a002c08100924e4c01a8d77006606643378005013501266bb80332746000c78540359aee00cc9d180351aee529c8d64035806a02bc04c80f300735af404040358102) (ReplayFast.packedGroup 6 0x4c4643404b802a08f421e8ddd041e01ac286967e8093003c23a8d0b196231cc1a48cc51b923262021c00f00863724024804b049e32c41a48c9880972fac1a48bdc8093003c1ab835117a6093c63e4043801e11d40218351009231cc659824f17d90126024800e8087003c0218c73198a093c5fb40438096003a009c019007a01040118013008602ea025cc1b049e342a024cca1049e2f92020c023054601f201ec0510032008c00d807f08e619a400788030f3a007c2378035049e0924128804b008201a4045803d00910106007824f0492012c00c84730256010404d803d807a0aa49b3404b88e62c640348bb906b22eca017c01500a9007e00a800f0032008c00d807f0cd211cc017824f044e007c0258055887a3774b64401f86a6007a020c00f04a2092402040518cd2020a020cb8306b22df2011c07b004500d601a804106b201365b78069186d01066148069166900d600c800f08e60914120803526ce0194154803d178e0d6460a402f805e0d641a88c48805f32c41a68c6c803f0d241ab8c4a803719a400c84730f6a13d406280bf0bc20054401880502221e7405884711ff6077400d96090fc100662398669013220143ce8019015e3fecac780b080330054007805b08e6026433488050a1a009c11e80190016007c2ce8605005e4b8c1d883a900d900be00a86690a1a0064013800b08e60264402801f0b3a1814b5e8013001e08f43f7802f29d6185c05e814f017500be00a80270032002c23980990cd2201400f85a1001e016c01880090a8a1e74286802f00fe149c11e80408033003c02d803108e60264b5e80090cd220142a2879d0a1a00bc03f8527047a1b8c2fe94dd02a600643af94eb00830084843804f00060104213804a801f0204066800e805f00543f090d90119003e0178051001e0132023c0b70bc219a40238ffc809b009c7c6400f8a1a016c0308473009a3eac05796bd00123e5c274800e809b0ba4a5f882922fa0134a3f87b129fd013638b8027009a19a4b5e80990012003cac792e300aa11c4058406180e601bc02dc07b2d79015e00a8805013214343f787eb0fc243643bc809080a300c46f1404f844e10f4001804b809603dc1ac824a8097310c61d83511879011604f830f00060d6a021c3af075201f2011c0ad0045010600a81b72699008e065804100b500560278027014e013c65e86830062009c022804300e6008c00a80c301b200ec06e4015809e17142a4850709860054013865f0c0e32f434b868f0062008ca5c839501be021411591f504e6097c13a804b01424c3410e404f809e01442a1808680a3002404340438192010c022823d0062028a027c023019201e2023c6ab017101160238080807f0ba44504035974a2eb41ac8b888047008c040403181a20202001c003018e0bac037400380620b940308097007e000c175803100c20b9404b803f000601142a380ab004e0b9c7e28fd31db207ec10381ef1f523fac0288b6d1fb900c601882f11fdd00c671b82eb00cd003e2c285830a86149c03d806100e2013c0078073006a01a4018808f00ae035462d8c3106aa323c0698737180a331c0d88d0281ab0d641ab8c3f184e034c39b8bc30362340c628408f98ba0d64673405780e215142c1803100f6003c03980d7009e0184047835900ae323a047c5830a8615140308071004e31840728fa51be603547c740318b06013c03d800f00e600d403485850a86149c030807119ea33b462f8353100a324c61a80d30e6e302c0d88d031991003e02785850b06003c67a8ced049209441278c351752302c03480351956113467c880508d245dc664898f1985003e038806100f6149c2a185830b0a013c00788030b0a00c4238880500f601fc3ce80af0fe100c62c1807b00fe02e405882af08de1cb4047400f806a01a4018800f056e0d641aa8ce71862323c1218c0501a633c440085930e26331c1f684370f2e11546608771070e220440a889912ca563484a819922d23392069c737087a1c4a027c02700e2018403d85450a86160c2c2804f00d2034c15980e700e6036c6f48f8f24b61cec07140db804e01c4030807b0a8a160c159804f0a86161403480d301ce01cc7d4873b01d2036c174933681d31a0c08886c0817b0a8c05e40e7809e161415180690b0602f4007c0e7001e2e041248ba681cf05840078251048a30ca072c07b00e601c401386f30e76036c8d6880d01c720947c8881d015e487c7c440db80f6018403880271bd237d400680af1bd5035e1ab8fa90dee33c2069c30f056633d46768c35089e09240698cfb184209b4039835d10f224ac45b91ad1bd25aa46f740d384da01cc18782b31842324c1ae87371b9221ec6648cc3103a0fbc1db8075115211e2027c5850b06151403d806100e2009c0698cf519da32ac402804f069201cc03f8251017202c45d48c8b1005013e649804f049e4614605404f9926372466183b719561134159826d19f237c48d68825103a01d40278949276d034e2c280d310090356317949681a7160c069802700f615146778ca701ae33ac35d8ce901b6323c1a586f501aa414c49940db81a6160c013806100f615146778ca701ae33ac1538dc9198202141f6843d18e6301408d80bd1745035e34e871f053e02e403f834b191e372466093b7129224444b986a319d219c40f340d38b06))) (q (ReplayFast.packedGroup 5 0x38a40138025002e00342ae8e38804f000c03f8005003e4182001c077000602cc018804d1be23eac00fc01924b620a48c882f70075000e00f80190dd2000a00fc0270062007c0598013003238e40148fc4804f009c009801924b620a48be9191005e0acc00f804100be3f12013c01901661cec7f84013806e00c40168013016600643748031008e496c4149191007600aa009c013004d00d600d86e9007e010c2d4859d0442179c341806302b601041598006802700d400c84e9099601fc018802d05ee203401e88a0801b13a4029802500262d3434e80210d820acc341800c80771cec01d802f007b1a0c15980408033006401e8008808b015c0404007800e0112026c0cd0101003e00792ae809701ec040401581120202005c015001e002a00bc0170101008601080808023004405d4049802a003c9484047802a14f2021c6e301010106b648080807f486c04040098012020201ec545010100de00a8092806b003c00a90448067003c826402f800e0d8a016c0151c0100ae00a8fec804f00547ec40258a1a0202011c00f1c49006e334808080330064011801b000b0204265807f006600fcad982b3104a5b2445c80048047417c04080af003e41cc00a808100563f1400c801b019a0a3406284f500b202547d4906d288e19a4b5e8829104e464443080230dc616a496186830d920acc0168025061e3d6c05880c1014a0f449714023800e00440b08253042a02747548110803f020401584f5008e120c246805c8037003c8254019806238da009c081006e230446288b7103e12ec0708074801f009c0404007810219a400c80230226003c239801b00fe11d4003818d100620143ce801306a200bc00f83cd006a09446598c73194100d65cc8c73172500be00c8023003601fc009835906ae19a42398007100a200c3ce818d001e11d4089803d006a093c124804300822ddc01780ce80830f34639804080872e140348b1680832dfc0348b10806b00f400c818d0752003c23a8113006a2ebc1e68c73173900f61d4800f08ea00640898251048a00d41e6803d00d230e46398c2e807b2dc46398b5680270064003818d001e19a4009803d04a20914026403d801e2eb458a824900d22e0a009c66908e6001c40288030f3a00640c6800f0046006c03f84750226007c02483cd04a22e7c6398bb0800f11cc04c8019007a0104028800f0046006c03f84750cd2001c089879d002611c4021805506ae0d440258cb318fa31cc6e48ca080970064089800f04a2012c6408b8d18e604c463b40558032044c021800f08ea001c0248251009601541a48cb7172e31cc0988ca280ab044c64d8b9118e6) (q (ReplayFast.packedGroup 3 0x1b24354800e8003002429480a9004a005401c80050036000c03f80190dd20004024800b29d601b401083d3100a0114088804e8017009400a8005001214a405480010092000c03f801924b6209c4398829232245f417b801b00261ba403183ad029e054c00880070bfa0acc2d4800b00421b2484386830ff61ec4ae540058036000c03f80190dd20034012802724b620a48c88035000a018c0a78153000e17f415985a9003a1b22002c00d001214a40548019009a000c03f802724b620a48c880350002004c00282f700720094a7586c90d062022000c17b031a4d9c05a86af0001009e0188e02801b000c0128017004e) (ReplayFast.packedGroup 1 0xe40258001000a009400b80228003000c03f8005003e00cc012800300fe006492d88292322006c3748001007e010c2ce85e700c6056c00382b30042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37611 : (runProg 6 (evenMask 217) (s37611,get4 s37611 0) p37611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h47 h52 h82 h85 h108 h111 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6381 u18 18) u47 47) u82 82) u111 111)
  have u89 := (R (R (R (R Z6382 u18 18) u47 47) u82 82) u111 111)
  have u59 := (R (R (R (R Z6383 u18 18) u47 47) u82 82) u111 111)
  have u123 := (R (R (R (R Z6384 u18 18) u47 47) u82 82) u111 111)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R Z3314 u120 120) 128),Z7644,(R u1 Z3 1)⟩,⟨Z714,Z4230,Z714,Z714⟩,⟨Z1510,Z5136,Z1510,Z1510⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R Z6953 u18 18) u82 82),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩⟩,⟨⟨Z184,Z3563,Z184,Z184⟩,⟨Z822,Z4464,Z822,Z822⟩,⟨Z1634,(R Z5428 u124 124),Z1634,Z1634⟩,⟨Z2537,(R (R Z7123 u47 47) u111 111),Z2537,Z2537⟩⟩,⟨⟨(R u1 Z411 1),Z3762,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1141,(R (R Z4712 u120 120) u124 124),Z1141,Z1141⟩,⟨(R u108 Z1855 108),(R Z5812 u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2778 u38 38),Z7263,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u108 Z600 108),(R Z3988 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1252 u120 120),Z4927,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6823,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2981 121),Z7438,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3372,Z7691,(R u65 Z25 65)⟩,⟨(R Z747 u47 47),Z4292,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1531,(R Z5190 u124 124),Z1531,Z1531⟩,⟨(R Z2325 u111 111),Z6993,(R Z2325 u111 111),(R Z2325 u111 111)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3596,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z964 91),Z4524,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5514,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2613,Z7170,Z2613,Z2613⟩⟩,⟨⟨Z478,Z3814,Z478,Z478⟩,⟨(R u21 Z1162 21),(R Z4757 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6731,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2815,(R (R Z7302 u47 47) u111 111),Z2815,Z2815⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4036 u8 8) u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1371 27),(R Z4988 u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2100 121),Z6853,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3137 121),Z7466,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3420,Z7745,(R u65 Z63 65)⟩,⟨Z780,Z4346,Z780,Z780⟩,⟨Z1548,Z5318,Z1548,Z1548⟩,⟨Z2368,Z7042,Z2368,Z2368⟩⟩,⟨⟨Z347,Z3644,Z347,Z347⟩,⟨(R (R Z1015 u18 18) u52 52),(R Z4580 u124 124),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1759,Z5598,Z1759,Z1759⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z7194,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨Z509,Z3839,Z509,Z509⟩,⟨Z1199,(R Z4804 u8 8),Z1199,Z1199⟩,⟨(R u101 Z1932 101),(R (R Z6759 u47 47) u111 111),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7344,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z676,Z4100,Z676,Z676⟩,⟨(R u27 Z1400 27),Z5077,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2150,Z6901,Z2150,Z2150⟩,⟨(R Z3182 u64 64),(R (R Z7513 u18 18) u82 82),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3472,(R (R Z7789 u47 47) u111 111),(R u65 Z118 65)⟩,⟨Z805,Z4404,Z805,Z805⟩,⟨(R u91 Z1584 91),Z5380,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2474 108),(R (R Z7083 u18 18) u82 82),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z391,Z3713,Z391,Z391⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4652,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1815,(R Z5706 u124 124),Z1815,Z1815⟩,⟨(R u101 Z2732 101),Z7232,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨(R Z1226 u8 8),(R Z4861 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z1974 37),Z6785,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7400 u18 18) u82 82),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z698,Z4160,Z698,Z698⟩,⟨Z1483,Z5100,Z1483,Z1483⟩,⟨(R u108 Z2198 108),Z6929,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3209,(R (R Z7540 u18 18) u82 82),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3319,Z7650,(R u1 Z10 1)⟩,⟨Z718,Z4248,Z718,Z718⟩,⟨Z1514,Z5148,Z1514,Z1514⟩,⟨Z2276,Z6971,Z2276,Z2276⟩⟩,⟨⟨Z189,Z3569,Z189,Z189⟩,⟨Z826,Z4480,Z826,Z826⟩,⟨(R u128 Z1642 128),Z5443,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R Z2563 u18 18) u52 52),Z7134,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3776,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1145 u85 85),(R Z4728 u124 124),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1859 108),Z5816,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2798,Z7270,Z2798,Z2798⟩⟩,⟨⟨Z605,(R Z4000 u8 8),Z605,Z605⟩,⟨(R Z1330 u25 25),Z4945,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2058 u120 120),Z6829,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R (R (R Z3075 u44 44) u59 59) u64 64),Z7444,(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R (R Z3075 u44 44) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R (R Z7700 u47 47) u111 111),(R u65 Z31 65)⟩,⟨Z755,Z4308,Z755,Z755⟩,⟨Z1536,Z5201,Z1536,Z1536⟩,⟨Z2333,(R (R Z7004 u47 47) u111 111),Z2333,Z2333⟩⟩,⟨⟨Z296,Z3614,Z296,Z296⟩,⟨(R u91 Z973 91),Z4536,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5544,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2621 116),Z7177,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z486,Z3820,Z486,Z486⟩,⟨Z1168,(R (R Z4764 u8 8) u120 120),Z1168,Z1168⟩,⟨(R u101 Z1892 101),Z6737,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2829,(R (R Z7310 u18 18) u82 82),Z2829,Z2829⟩⟩,⟨⟨Z648,(R Z4044 u8 8),Z648,Z648⟩,⟨(R u91 Z1379 91),(R Z5017 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2117,Z6861,Z2117,Z2117⟩,⟨(R u121 Z3144 121),(R (R Z7480 u47 47) u111 111),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,Z7757,(R u65 Z70 65)⟩,⟨Z787,(R Z4356 u120 120),Z787,Z787⟩,⟨Z1553,Z5333,Z1553,Z1553⟩,⟨Z2377,(R (R Z7048 u47 47) u111 111),Z2377,Z2377⟩⟩,⟨⟨Z352,Z3663,Z352,Z352⟩,⟨(R u116 Z1034 116),Z4598,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1763,(R Z5668 u120 120),Z1763,Z1763⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z7200,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩⟩,⟨⟨(R u27 Z522 27),Z3858,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1203,(R (R Z4810 u8 8) u124 124),Z1203,Z1203⟩,⟨(R u101 Z1936 101),Z6767,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2915 57),Z7356,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z680,Z4116,Z680,Z680⟩,⟨(R u27 Z1404 27),Z5083,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2156 108),Z6907,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u128 Z3188 128),(R (R Z7520 u18 18) u82 82),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,(R (R Z7810 u47 47) u111 111),(R u65 Z129 65)⟩,⟨Z809,Z4416,Z809,Z809⟩,⟨(R u91 Z1591 91),Z5388,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7087 u18 18) u82 82),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨Z395,Z3719,Z395,Z395⟩,⟨(R u21 Z1098 21),(R Z4678 u120 120),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1822,Z5711,Z1822,Z1822⟩,⟨Z2753,Z7242,Z2753,Z2753⟩⟩,⟨⟨Z576,Z3881,Z576,Z576⟩,⟨Z1230,(R Z4874 u8 8),Z1230,Z1230⟩,⟨(R u101 Z1996 101),Z6791,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2949 57),(R (R Z7405 u18 18) u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z702,(R Z4175 u120 120),Z702,Z702⟩,⟨(R (R Z1498 u85 85) u89 89),Z5105,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u108 Z2250 108),Z6936,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R (R Z3236 u47 47) u59 59) u64 64),(R (R (R (R Z7552 u18 18) u47 47) u82 82) u111 111),(R (R (R Z3236 u47 47) u59 59) u64 64),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,Z7664,(R u1 Z17 1)⟩,⟨Z722,Z4260,Z722,Z722⟩,⟨Z1518,(R Z5162 u124 124),Z1518,Z1518⟩,⟨(R u37 Z2294 37),Z6979,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨Z193,Z3575,Z193,Z193⟩,⟨(R u21 (R u1 Z842 1) 21),Z4492,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u128 Z1647 128),(R Z5460 u120 120),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2573,Z7143,Z2573,Z2573⟩⟩,⟨⟨(R Z455 u89 89),Z3784,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u21 Z1151 21),(R Z4738 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u116 Z1863 116),(R (R Z5870 u120 120) u124 124),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2803 u120 120),(R (R Z7284 u47 47) u111 111),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4012 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z4962 u120 120),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R Z2062 u120 120),Z6837,(R Z2062 u120 120),(R Z2062 u120 120)⟩,⟨(R u57 Z3106 57),Z7451,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z7721,Z35⟩,⟨Z771,Z4320,Z771,Z771⟩,⟨Z1540,Z5258,Z1540,Z1540⟩,⟨Z2342,(R (R Z7022 u47 47) u111 111),Z2342,Z2342⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3619,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z982 91),Z4552,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,(R Z5568 u120 120),Z1712,Z1712⟩,⟨(R u116 Z2630 116),(R (R Z7183 u47 47) u111 111),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z497,Z3826,Z497,Z497⟩,⟨Z1183,(R (R Z4780 u8 8) u120 120),Z1183,Z1183⟩,⟨(R u101 Z1896 101),Z6745,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2854 u120 120),(R (R Z7317 u18 18) u82 82),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z668,Z4068,Z668,Z668⟩,⟨(R u91 Z1388 91),(R (R Z5051 u120 120) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2135,(R (R Z6875 u47 47) u111 111),Z2135,Z2135⟩,⟨Z3158,(R (R Z7502 u18 18) u82 82),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3443,Z7770,(R u1 Z91 1)⟩,⟨Z796,Z4372,Z796,Z796⟩,⟨(R u27 Z1560 27),Z5353,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2381,Z7059,Z2381,Z2381⟩⟩,⟨⟨Z383,Z3670,Z383,Z383⟩,⟨(R u21 Z1044 21),Z4614,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨(R u37 Z2708 37),(R (R Z7206 u18 18) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3862,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1210,(R (R Z4822 u8 8) u120 120),Z1210,Z1210⟩,⟨(R u101 Z1940 101),(R (R Z6774 u47 47) u111 111),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2926 57),Z7371,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z684,Z4136,Z684,Z684⟩,⟨(R u91 Z1425 91),Z5087,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2160,(R (R Z6918 u18 18) u82 82),Z2160,Z2160⟩,⟨(R u128 Z3196 128),(R (R (R (R Z7526 u18 18) u47 47) u82 82) u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3519,Z7840,(R Z162 u8 8)⟩,⟨Z813,Z4432,Z813,Z813⟩,⟨(R u91 Z1598 91),(R Z5415 u124 124),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2488,(R (R Z7093 u18 18) u82 82),Z2488,Z2488⟩⟩,⟨⟨Z399,Z3739,Z399,Z399⟩,⟨(R u21 Z1105 21),Z4686,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u116 Z1847 116),Z5715,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2760,Z7248,Z2760,Z2760⟩⟩,⟨⟨(R Z588 u44 44),Z3885,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1238,(R (R Z4886 u8 8) u124 124),Z1238,Z1238⟩,⟨Z2011,(R (R Z6797 u18 18) u82 82),Z2011,Z2011⟩,⟨(R u57 Z2953 57),Z7423,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z706,Z4188,Z706,Z706⟩,⟨Z1502,Z5115,Z1502,Z1502⟩,⟨(R u108 Z2256 108),(R (R Z6941 u47 47) u111 111),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3263 u111 111) u123 123),(R (R (R (R Z7559 u18 18) u47 47) u82 82) u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R (R Z7679 u47 47) u111 111),(R u65 Z21 65)⟩,⟨Z729,Z4276,Z729,Z729⟩,⟨Z1527,Z5185,Z1527,Z1527⟩,⟨(R u101 Z2310 101),(R (R Z6987 u47 47) u111 111),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z247,Z3589,Z247,Z247⟩,⟨Z936,Z4508,Z936,Z936⟩,⟨(R u128 Z1651 128),(R Z5490 u120 120),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2584,Z7160,Z2584,Z2584⟩⟩,⟨⟨Z466,Z3791,Z466,Z466⟩,⟨Z1157,(R Z4752 u8 8),Z1157,Z1157⟩,⟨(R u37 Z1880 37),Z6719,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2807,Z7296,Z2807,Z2807⟩⟩,⟨⟨Z618,(R Z4024 u8 8),Z618,Z618⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z4976 u124 124),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u57 Z2070 57),Z6845,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z3117 57),Z7458,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3401,Z7735,(R u1 Z40 1)⟩,⟨(R Z775 u111 111),Z4334,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1544,(R Z5295 u124 124),Z1544,Z1544⟩,⟨(R Z2353 u38 38),(R (R Z7029 u47 47) u111 111),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z331,Z3635,Z331,Z331⟩,⟨(R (R Z1011 u18 18) u52 52),Z4564,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R Z1734 u38 38),(R Z5584 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2676 116),Z7190,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z504,Z3832,Z504,Z504⟩,⟨(R Z1195 u85 85),(R Z4800 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1901 101),Z6752,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2862,Z7337,Z2862,Z2862⟩⟩,⟨⟨Z672,Z4084,Z672,Z672⟩,⟨(R u27 Z1396 27),(R Z5069 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2144 108),Z6890,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3178,(R (R (R (R Z7507 u18 18) u47 47) u82 82) u111 111),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3449,(R (R Z7782 u47 47) u111 111),(R u1 Z101 1)⟩,⟨(R Z801 u8 8),Z4388,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),Z5361,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7071,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z387,Z3694,Z387,Z387⟩,⟨(R u21 Z1051 21),(R Z4636 u120 120),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1799,(R (R Z5702 u120 120) u124 124),Z1799,Z1799⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7212 u18 18) u82 82),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1219,(R Z4838 u8 8),Z1219,Z1219⟩,⟨(R u37 Z1961 37),Z6781,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2933 121),Z7386,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z688,Z4148,Z688,Z688⟩,⟨(R u21 Z1449 21),Z5091,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2168,Z6923,Z2168,Z2168⟩,⟨(R u128 Z3200 128),(R (R Z7533 u18 18) u82 82),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3546,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z818,Z4448,Z818,Z818⟩,⟨(R Z1629 u64 64),Z5420,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u121 Z2516 121),Z7115,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z403,Z3749,Z403,Z403⟩,⟨Z1115,(R Z4696 u120 120),Z1115,Z1115⟩,⟨Z1851,(R (R Z5783 u120 120) u124 124),Z1851,Z1851⟩,⟨Z2771,Z7255,Z2771,Z2771⟩⟩,⟨⟨Z593,(R Z3978 u8 8),Z593,Z593⟩,⟨Z1248,Z4906,Z1248,Z1248⟩,⟨(R Z2032 u38 38),(R (R Z6803 u18 18) u82 82),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z7429 u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z710,Z4212,Z710,Z710⟩,⟨Z1506,Z5127,Z1506,Z1506⟩,⟨(R u108 Z2264 108),(R (R Z6948 u18 18) u82 82),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u128 Z3306 128),(R (R Z7638 u47 47) u111 111),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7646,(R u1 Z5 1)⟩,⟨Z715,Z4232,Z715,Z715⟩,⟨Z1511,Z5137,Z1511,Z1511⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R (R (R Z6954 u18 18) u47 47) u82 82) u111 111),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩⟩,⟨⟨Z185,Z3564,Z185,Z185⟩,⟨Z823,Z4468,Z823,Z823⟩,⟨(R u128 Z1636 128),Z5431,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2541,Z7125,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z415 1),Z3763,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4716 u120 120),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u116 Z1856 116),(R Z5813 u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2779 u38 38),Z7266,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z602,(R Z3990 u8 8),Z602,Z602⟩,⟨(R Z1253 u120 120),(R Z4933 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2050,(R (R Z6824 u47 47) u111 111),Z2050,Z2050⟩,⟨(R u121 Z2982 121),(R (R Z7439 u47 47) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3373,(R (R Z7692 u47 47) u111 111),(R u65 Z26 65)⟩,⟨Z751,(R Z4298 u120 120),Z751,Z751⟩,⟨Z1533,(R Z5191 u124 124),Z1533,Z1533⟩,⟨Z2329,Z6995,Z2329,Z2329⟩⟩,⟨⟨Z287,Z3598,Z287,Z287⟩,⟨(R u91 Z967 91),Z4528,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5517 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2616 u52 52) u59 59),Z7173,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨Z480,Z3816,Z480,Z480⟩,⟨(R u21 Z1163 21),(R Z4758 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1889 101),Z6732,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2816,Z7304,Z2816,Z2816⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4038 u8 8) u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1372 27),Z5002,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2102 121),Z6857,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3138 121),(R (R Z7474 u47 47) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3432,Z7746,(R u65 Z65 65)⟩,⟨Z781,Z4348,Z781,Z781⟩,⟨Z1549,(R Z5323 u120 120),Z1549,Z1549⟩,⟨Z2371,Z7044,Z2371,Z2371⟩⟩,⟨⟨Z348,Z3645,Z348,Z348⟩,⟨(R u116 Z1022 116),Z4584,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1760,(R Z5613 u120 120),Z1760,Z1760⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7196,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨Z510,Z3840,Z510,Z510⟩,⟨(R Z1200 u85 85),(R Z4806 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1933 101),Z6761,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7347,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z677,(R Z4107 u120 120),Z677,Z677⟩,⟨(R u27 Z1401 27),Z5078,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2152,Z6902,Z2152,Z2152⟩,⟨(R Z3184 u64 64),(R (R Z7516 u18 18) u82 82),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3475,Z7794,(R u65 Z125 65)⟩,⟨Z806,(R Z4406 u120 120),Z806,Z806⟩,⟨(R u91 Z1585 91),Z5385,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u128 Z2475 128),(R (R Z7084 u18 18) u82 82),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z392,Z3715,Z392,Z392⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4660 u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨(R u101 Z2734 101),(R (R Z7233 u47 47) u111 111),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z566,Z3877,Z566,Z566⟩,⟨(R Z1227 u8 8),(R (R Z4864 u8 8) u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1985 101),Z6787,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2946,(R (R Z7401 u18 18) u82 82),Z2946,Z2946⟩⟩,⟨⟨Z699,Z4164,Z699,Z699⟩,⟨(R (R Z1494 u85 85) u89 89),Z5101,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2205 108),(R (R Z6932 u18 18) u82 82),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3211,(R (R (R (R Z7541 u18 18) u47 47) u82 82) u111 111),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R (R Z7655 u47 47) u111 111),(R u1 Z11 1)⟩,⟨Z719,Z4254,Z719,Z719⟩,⟨Z1515,(R Z5153 u120 120),Z1515,Z1515⟩,⟨(R u37 Z2281 37),Z6973,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨Z190,Z3570,Z190,Z190⟩,⟨Z827,Z4484,Z827,Z827⟩,⟨Z1644,Z5445,Z1644,Z1644⟩,⟨(R (R Z2565 u18 18) u52 52),Z7135,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3778,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4730,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u116 Z1860 116),(R (R Z5847 u120 120) u124 124),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2800 u120 120),(R (R Z7278 u47 47) u111 111),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4002 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1331 u18 18) u25 25),(R Z4948 u120 120),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨Z2059,Z6833,Z2059,Z2059⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z7447,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R (R Z7707 u47 47) u111 111),(R u65 Z32 65)⟩,⟨Z758,Z4312,Z758,Z758⟩,⟨Z1537,(R Z5205 u124 124),Z1537,Z1537⟩,⟨Z2335,Z7006,Z2335,Z2335⟩⟩,⟨⟨Z297,Z3615,Z297,Z297⟩,⟨(R u91 Z977 91),(R Z4540 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5547 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2623 116),Z7178,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z488,Z3823,Z488,Z488⟩,⟨Z1180,(R Z4766 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1893 101),Z6738,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2830,(R (R Z7311 u18 18) u82 82),Z2830,Z2830⟩⟩,⟨⟨Z656,(R Z4048 u8 8),Z656,Z656⟩,⟨(R u91 Z1380 91),(R Z5025 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2122,(R (R Z6869 u47 47) u111 111),Z2122,Z2122⟩,⟨(R u121 Z3149 121),(R (R Z7481 u47 47) u111 111),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨Z88,Z3437,(R (R Z7760 u47 47) u111 111),Z88⟩,⟨Z789,(R Z4360 u124 124),Z789,Z789⟩,⟨(R u27 Z1554 27),(R Z5336 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2378,Z7050,Z2378,Z2378⟩⟩,⟨⟨Z380,Z3665,Z380,Z380⟩,⟨(R u116 Z1035 116),Z4600,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨Z2700,(R (R Z7203 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z528 27),Z3859,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1205,(R Z4811 u8 8),Z1205,Z1205⟩,⟨(R u101 Z1937 101),Z6768,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2917 57),(R (R Z7357 u47 47) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z681,Z4124,Z681,Z681⟩,⟨(R u91 Z1421 91),(R Z5084 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2157 108),Z6911,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3192,(R (R Z7522 u18 18) u82 82),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,Z7815,(R u65 Z130 65)⟩,⟨Z810,Z4420,Z810,Z810⟩,⟨(R u91 Z1592 91),Z5389,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2479 108),(R (R Z7089 u18 18) u82 82),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z396,Z3721,Z396,Z396⟩,⟨(R u21 Z1099 21),(R Z4680 u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨Z2754,(R (R Z7243 u47 47) u111 111),Z2754,Z2754⟩⟩,⟨⟨Z577,Z3882,Z577,Z577⟩,⟨Z1232,(R Z4876 u8 8),Z1232,Z1232⟩,⟨(R u101 Z1997 101),(R (R Z6794 u18 18) u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7406 u18 18) u47 47) u82 82) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z703,(R Z4176 u120 120),Z703,Z703⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5111 u120 120),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u108 Z2251 108),Z6937,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u128 Z3239 128),(R (R Z7554 u18 18) u82 82),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R Z7673 u47 47) u111 111),(R (R u1 Z18 1) u5 5)⟩,⟨Z723,Z4264,Z723,Z723⟩,⟨Z1519,Z5163,Z1519,Z1519⟩,⟨(R u37 Z2296 37),Z6982,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3577,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4500 u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u128 Z1648 128),(R Z5469 u120 120),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2578 116),(R (R Z7147 u47 47) u111 111),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,⟨(R u21 Z1152 21),(R Z4740 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5871 u120 120),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2804,(R (R Z7285 u47 47) u111 111),Z2804,Z2804⟩⟩,⟨⟨(R u108 Z610 108),(R Z4016 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4966,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2063 u120 120),Z6839,(R Z2063 u120 120),(R Z2063 u120 120)⟩,⟨(R u57 Z3110 57),Z7453,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,(R (R Z7724 u47 47) u111 111),(R u1 Z36 1)⟩,⟨(R Z772 u111 111),Z4324,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1541,Z5270,Z1541,Z1541⟩,⟨Z2345,Z7024,Z2345,Z2345⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3620,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z989,Z4554,Z989,Z989⟩,⟨Z1726,(R Z5569 u124 124),Z1726,Z1726⟩,⟨Z2632,Z7185,Z2632,Z2632⟩⟩,⟨⟨Z498,Z3828,Z498,Z498⟩,⟨Z1184,(R Z4789 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1897 101),Z6748,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2855 u120 120),(R (R Z7318 u18 18) u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z669,Z4072,Z669,Z669⟩,⟨(R u91 Z1390 91),Z5057,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2137,(R (R Z6876 u47 47) u111 111),Z2137,Z2137⟩,⟨Z3166,(R (R Z7503 u18 18) u82 82),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3445,(R (R Z7771 u47 47) u111 111),(R u1 Z92 1)⟩,⟨(R Z798 u8 8),Z4376,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1564 27),Z5354,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,(R (R Z7063 u47 47) u111 111),Z2435,Z2435⟩⟩,⟨⟨Z384,Z3689,Z384,Z384⟩,⟨(R u21 Z1046 21),Z4616,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1788,Z5679,Z1788,Z1788⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7207 u18 18) u82 82),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3863,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1212,(R Z4826 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1941 101),Z6776,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7374,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z685,Z4140,Z685,Z685⟩,⟨(R u91 Z1426 91),Z5088,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2161,Z6920,Z2161,Z2161⟩,⟨(R u128 Z3197 128),(R (R Z7528 u18 18) u82 82),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3524,(R (R Z7846 u47 47) u111 111),(R Z163 u8 8)⟩,⟨Z814,Z4436,Z814,Z814⟩,⟨Z1606,(R Z5416 u124 124),Z1606,Z1606⟩,⟨(R u57 Z2490 57),Z7108,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z400,Z3743,Z400,Z400⟩,⟨Z1109,Z4688,Z1109,Z1109⟩,⟨Z1848,(R Z5757 u120 120),Z1848,Z1848⟩,⟨Z2764,Z7251,Z2764,Z2764⟩⟩,⟨⟨(R Z589 u44 44),Z3886,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1239,(R Z4887 u8 8),Z1239,Z1239⟩,⟨Z2016,(R (R Z6798 u18 18) u82 82),Z2016,Z2016⟩,⟨(R u57 Z2954 57),Z7424,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z707,Z4196,Z707,Z707⟩,⟨Z1503,Z5116,Z1503,Z1503⟩,⟨(R u108 Z2258 108),Z6943,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u128 Z3293 128),(R (R Z7564 u18 18) u82 82),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R (R Z7680 u47 47) u111 111),(R u65 Z22 65)⟩,⟨Z732,Z4280,Z732,Z732⟩,⟨Z1528,(R (R Z5187 u120 120) u124 124),Z1528,Z1528⟩,⟨(R u101 Z2311 101),Z6989,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3591,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z941 27),Z4512,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1652 128),(R (R Z5503 u120 120) u124 124),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R Z2592 u82 82),Z7161,(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z471,Z3810,Z471,Z471⟩,⟨Z1158,(R Z4753 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1882 37),Z6725,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2810,Z7297,Z2810,Z2810⟩⟩,⟨⟨Z621,(R Z4026 u8 8),Z621,Z621⟩,⟨(R u27 Z1363 27),Z4981,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u57 Z2076 57),Z6846,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z3118 57),Z7459,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,(R (R Z7736 u47 47) u111 111),(R u1 Z42 1)⟩,⟨(R Z776 u111 111),Z4336,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1545,Z5313,Z1545,Z1545⟩,⟨(R Z2354 u38 38),Z7034,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z332,Z3637,Z332,Z332⟩,⟨(R (R Z1012 u18 18) u52 52),Z4568,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R Z1735 u38 38),Z5586,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2677 116),Z7191,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z506,Z3833,Z506,Z506⟩,⟨(R Z1196 u85 85),(R Z4801 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1902 101),Z6753,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2863,(R (R Z7338 u47 47) u111 111),Z2863,Z2863⟩⟩,⟨⟨Z673,Z4088,Z673,Z673⟩,⟨(R u27 Z1397 27),Z5073,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2145 108),Z6892,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z3179 u64 64),(R (R Z7509 u18 18) u82 82),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z7784,(R u65 Z115 65)⟩,⟨(R Z802 u8 8),Z4396,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1571 27),Z5363,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2461 u44 44) u64 64),Z7076,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z388,Z3696,Z388,Z388⟩,⟨(R u21 Z1060 21),(R Z4640 u124 124),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1812,(R Z5703 u120 120),Z1812,Z1812⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7213 u18 18) u82 82),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1222 u8 8),(R Z4839 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1962 37),Z6782,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2939 121),(R (R Z7389 u47 47) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z689,Z4150,Z689,Z689⟩,⟨(R u21 Z1455 21),Z5097,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2170,Z6924,Z2170,Z2170⟩,⟨Z3201,(R (R (R (R Z7534 u18 18) u47 47) u82 82) u111 111),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z175,Z3547,Z175,Z175⟩,⟨Z819,Z4452,Z819,Z819⟩,⟨(R Z1630 u64 64),Z5421,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2519 121),Z7116,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z404,Z3756,Z404,Z404⟩,⟨Z1135,(R Z4700 u124 124),Z1135,Z1135⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5784 u120 120),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2774 u38 38),Z7259,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u108 Z595 108),(R Z3980 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1249 u120 120),Z4911,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6804 u18 18) u82 82),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2978 121),Z7431,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z711,Z4216,Z711,Z711⟩,⟨Z1507,Z5129,Z1507,Z1507⟩,⟨(R u108 Z2267 108),(R (R Z6949 u18 18) u82 82),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7640,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R Z7647 u47 47) u111 111),(R u1 Z6 1)⟩,⟨Z716,(R Z4240 u120 120),Z716,Z716⟩,⟨Z1512,Z5138,Z1512,Z1512⟩,⟨(R (R u108 Z2274 108) u124 124),(R (R Z6956 u18 18) u82 82),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩⟩,⟨⟨Z186,Z3566,Z186,Z186⟩,⟨Z824,Z4472,Z824,Z824⟩,⟨Z1640,Z5432,Z1640,Z1640⟩,⟨Z2547,Z7131,Z2547,Z2547⟩⟩,⟨⟨(R Z429 u25 25),Z3773,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4720 u120 120),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1857,(R Z5814 u124 124),Z1857,Z1857⟩,⟨Z2786,(R (R Z7267 u47 47) u111 111),Z2786,Z2786⟩⟩,⟨⟨Z603,(R Z3992 u8 8),Z603,Z603⟩,⟨Z1307,(R Z4934 u124 124),Z1307,Z1307⟩,⟨Z2052,Z6826,Z2052,Z2052⟩,⟨(R Z2998 u124 124),Z7441,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,Z7694,(R u65 Z27 65)⟩,⟨Z752,(R Z4300 u120 120),Z752,Z752⟩,⟨Z1534,Z5192,Z1534,Z1534⟩,⟨Z2330,(R (R Z6996 u47 47) u111 111),Z2330,Z2330⟩⟩,⟨⟨Z294,Z3599,Z294,Z294⟩,⟨(R u91 Z970 91),Z4530,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5530,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7174 u18 18) u82 82),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z481,Z3817,Z481,Z481⟩,⟨(R u21 Z1164 21),(R Z4759 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1890 101),(R (R Z6734 u18 18) u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2824,(R (R Z7308 u18 18) u82 82),Z2824,Z2824⟩⟩,⟨⟨Z645,(R (R Z4040 u8 8) u124 124),Z645,Z645⟩,⟨(R u27 Z1374 27),Z5005,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u121 Z2106 121),(R (R Z6858 u47 47) u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3142 121),Z7476,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,(R (R Z7754 u47 47) u111 111),(R u65 Z66 65)⟩,⟨Z783,Z4352,Z783,Z783⟩,⟨Z1550,Z5330,Z1550,Z1550⟩,⟨Z2374,Z7045,Z2374,Z2374⟩⟩,⟨⟨Z349,Z3651,Z349,Z349⟩,⟨(R u116 Z1025 116),Z4588,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1761,(R Z5634 u120 120),Z1761,Z1761⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7197 u47 47) u111 111),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z511,Z3841,Z511,Z511⟩,⟨Z1201,(R Z4807 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1934 101),Z6762,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7350,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z678,(R Z4108 u120 120),Z678,Z678⟩,⟨(R u27 Z1402 27),Z5079,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2154 108),(R (R Z6903 u18 18) u82 82),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u128 Z3186 128),(R (R (R (R Z7517 u18 18) u47 47) u82 82) u111 111),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3508,Z7805,(R u65 Z126 65)⟩,⟨Z807,(R Z4408 u120 120),Z807,Z807⟩,⟨(R u91 Z1586 91),(R Z5386 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2476,(R (R Z7085 u18 18) u82 82),Z2476,Z2476⟩⟩,⟨⟨Z393,Z3716,Z393,Z393⟩,⟨Z1095,(R Z4664 u124 124),Z1095,Z1095⟩,⟨Z1818,Z5708,Z1818,Z1818⟩,⟨(R u101 Z2738 101),Z7235,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z567,Z3879,Z567,Z567⟩,⟨Z1228,(R Z4866 u8 8),Z1228,Z1228⟩,⟨(R u101 Z1987 101),(R (R Z6788 u47 47) u111 111),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2947 57),(R (R Z7402 u18 18) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z700,Z4166,Z700,Z700⟩,⟨(R (R Z1495 u85 85) u89 89),Z5102,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2211,Z6934,Z2211,Z2211⟩,⟨(R (R Z3233 u59 59) u64 64),(R (R Z7543 u18 18) u82 82),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3322,Z7657,(R u1 Z15 1)⟩,⟨Z720,Z4256,Z720,Z720⟩,⟨Z1516,(R Z5154 u124 124),Z1516,Z1516⟩,⟨(R u37 Z2284 37),Z6976,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨Z191,Z3572,Z191,Z191⟩,⟨Z828,Z4488,Z828,Z828⟩,⟨(R u128 Z1645 128),Z5452,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2568 116),(R (R Z7140 u47 47) u111 111),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1147 u82 82),Z4732,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5866 u124 124),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R Z2801 u120 120),Z7280,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4004 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1345,Z4952,Z1345,Z1345⟩,⟨(R Z2060 u120 120),(R (R Z6834 u47 47) u111 111),(R Z2060 u120 120),(R Z2060 u120 120)⟩,⟨(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R Z7448 u47 47) u111 111),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R (R Z7718 u47 47) u111 111),(R u65 Z33 65)⟩,⟨Z761,Z4314,Z761,Z761⟩,⟨Z1538,Z5206,Z1538,Z1538⟩,⟨Z2336,Z7007,Z2336,Z2336⟩⟩,⟨⟨Z298,Z3616,Z298,Z298⟩,⟨(R u91 Z979 91),(R Z4544 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5548 u124 124),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2626 116),Z7180,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z492,Z3824,Z492,Z492⟩,⟨Z1181,(R Z4768 u8 8),Z1181,Z1181⟩,⟨(R u101 Z1894 101),Z6742,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2850,(R (R Z7314 u18 18) u82 82),Z2850,Z2850⟩⟩,⟨⟨Z665,Z4052,Z665,Z665⟩,⟨(R u91 Z1381 91),(R Z5038 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2126,Z6871,Z2126,Z2126⟩,⟨(R u121 Z3150 121),Z7486,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R (R Z7761 u47 47) u111 111),(R u1 Z89 1)⟩,⟨Z790,Z4364,Z790,Z790⟩,⟨(R u27 Z1558 27),Z5338,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2379,(R (R Z7054 u18 18) u82 82),Z2379,Z2379⟩⟩,⟨⟨Z381,Z3666,Z381,Z381⟩,⟨(R Z1036 u82 82),(R Z4608 u120 120),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1773,(R Z5676 u120 120),Z1773,Z1773⟩,⟨(R u37 Z2703 37),(R (R Z7204 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3860,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1206,(R Z4812 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1938 101),Z6769,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2923 57),Z7359,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z682,Z4128,Z682,Z682⟩,⟨(R u91 Z1422 91),(R Z5085 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2158 108),(R (R Z6912 u47 47) u111 111),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3193,(R (R Z7523 u18 18) u82 82),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z141,Z3514,(R (R Z7834 u47 47) u111 111),Z141⟩,⟨Z811,Z4424,Z811,Z811⟩,⟨(R u91 Z1596 91),(R Z5399 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R (R (R Z7090 u18 18) u47 47) u82 82) u111 111),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨Z397,Z3722,Z397,Z397⟩,⟨(R u21 Z1103 21),(R Z4682 u124 124),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1831,(R Z5713 u120 120),Z1831,Z1831⟩,⟨Z2755,Z7245,Z2755,Z2755⟩⟩,⟨⟨Z579,Z3883,Z579,Z579⟩,⟨Z1233,(R Z4884 u8 8),Z1233,Z1233⟩,⟨(R u101 Z2000 101),(R (R Z6795 u18 18) u82 82),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2951 57),(R (R Z7408 u18 18) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z704,(R Z4180 u124 124),Z704,Z704⟩,⟨Z1500,(R Z5112 u124 124),Z1500,Z1500⟩,⟨(R u108 Z2253 108),Z6938,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u128 Z3241 128),(R (R Z7555 u18 18) u82 82),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z7675,(R u65 Z19 65)⟩,⟨Z724,Z4268,Z724,Z724⟩,⟨Z1520,(R Z5174 u120 120),Z1520,Z1520⟩,⟨(R Z2299 u47 47),Z6983,(R Z2299 u47 47),(R Z2299 u47 47)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3578,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u65 Z872 65),(R Z4504 u124 124),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1649,(R Z5478 u124 124),Z1649,Z1649⟩,⟨(R u116 Z2579 116),Z7149,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z460,Z3787,Z460,Z460⟩,⟨Z1154,(R (R Z4747 u8 8) u120 120),Z1154,Z1154⟩,⟨(R u37 Z1878 37),(R Z5872 u124 124),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2805 u120 120),Z7290,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4020 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1356 u89 89),Z4969,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2064,Z6842,Z2064,Z2064⟩,⟨(R u57 Z3111 57),Z7455,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R (R Z7725 u47 47) u111 111),(R u1 Z37 1)⟩,⟨(R Z773 u111 111),Z4328,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1542,(R Z5273 u120 120),Z1542,Z1542⟩,⟨Z2348,Z7025,Z2348,Z2348⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3632,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z995,Z4556,Z995,Z995⟩,⟨Z1732,Z5579,Z1732,Z1732⟩,⟨Z2639,Z7186,Z2639,Z2639⟩⟩,⟨⟨Z499,Z3829,Z499,Z499⟩,⟨Z1193,(R Z4792 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1898 101),Z6749,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2856 u120 120),Z7332,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z670,Z4076,Z670,Z670⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5063,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2138 u44 44),Z6881,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3168,(R (R Z7504 u18 18) u82 82),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3446,Z7773,(R u1 Z99 1)⟩,⟨(R Z799 u8 8),Z4380,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5359 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2450,Z7065,Z2450,Z2450⟩⟩,⟨⟨Z385,Z3690,Z385,Z385⟩,⟨(R u21 Z1047 21),Z4620,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1789,(R Z5699 u124 124),Z1789,Z1789⟩,⟨(R u37 Z2712 37),(R (R Z7209 u18 18) u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3864,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1214,(R Z4827 u8 8),Z1214,Z1214⟩,⟨Z1958,Z6777,Z1958,Z1958⟩,⟨(R u121 Z2931 121),(R (R Z7383 u47 47) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z686,Z4142,Z686,Z686⟩,⟨(R u91 Z1428 91),Z5089,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2162,Z6921,Z2162,Z2162⟩,⟨(R u128 Z3198 128),(R (R Z7529 u18 18) u82 82),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3525,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z815,Z4444,Z815,Z815⟩,⟨Z1620,Z5417,Z1620,Z1620⟩,⟨(R u57 Z2493 57),Z7112,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z401,Z3746,Z401,Z401⟩,⟨Z1110,Z4690,Z1110,Z1110⟩,⟨(R u108 Z1849 108),(R Z5770 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2766,(R (R Z7252 u47 47) u111 111),Z2766,Z2766⟩⟩,⟨⟨(R Z590 u44 44),(R Z3974 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1241,(R Z4896 u8 8),Z1241,Z1241⟩,⟨Z2019,(R (R Z6800 u18 18) u82 82),Z2019,Z2019⟩,⟨(R u57 Z2955 57),Z7425,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z708,Z4204,Z708,Z708⟩,⟨Z1504,Z5117,Z1504,Z1504⟩,⟨(R u108 Z2260 108),Z6944,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u128 Z3294 128),Z7634,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,Z7685,(R u65 Z23 65)⟩,⟨Z735,Z4288,Z735,Z735⟩,⟨Z1529,(R Z5188 u120 120),Z1529,Z1529⟩,⟨(R u101 Z2320 101),Z6990,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3593,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z945 27),Z4516,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,Z5508,Z1653,Z1653⟩,⟨Z2594,(R (R Z7164 u47 47) u111 111),Z2594,Z2594⟩⟩,⟨⟨Z472,Z3811,Z472,Z472⟩,⟨(R u21 Z1160 21),(R Z4754 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1883 37),(R (R Z6726 u47 47) u111 111),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2811,Z7299,Z2811,Z2811⟩⟩,⟨⟨(R Z639 u5 5),(R Z4028 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1364 27),Z4984,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2093 121),Z6848,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3132 121),Z7462,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,Z7738,(R u1 Z44 1)⟩,⟨Z777,Z4340,Z777,Z777⟩,⟨Z1546,Z5316,Z1546,Z1546⟩,⟨(R Z2355 u38 38),Z7038,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z334,Z3641,Z334,Z334⟩,⟨(R (R Z1013 u18 18) u52 52),Z4572,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R Z1737 u38 38),Z5587,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2683 116),Z7192,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z507,Z3835,Z507,Z507⟩,⟨(R Z1197 u85 85),(R Z4802 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1903 101),Z6756,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2869,Z7340,Z2869,Z2869⟩⟩,⟨⟨Z674,Z4096,Z674,Z674⟩,⟨(R u27 Z1398 27),Z5074,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2147 108),(R (R Z6896 u47 47) u111 111),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3180 u64 64),(R (R Z7510 u18 18) u82 82),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z7785,(R u65 Z116 65)⟩,⟨(R Z803 u8 8),Z4398,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1572 27),Z5375,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2472 108),(R (R Z7077 u47 47) u111 111),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z389,Z3708,Z389,Z389⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4644,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1813,(R Z5704 u120 120),Z1813,Z1813⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7227,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3874,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1224 u8 8),(R Z4843 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1970 37),Z6783,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),(R (R Z7390 u47 47) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z690,Z4152,Z690,Z690⟩,⟨(R Z1470 u25 25),(R Z5098 u120 120),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R (R (R Z2193 u44 44) u47 47) u59 59),Z6926,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R Z2193 u44 44) u47 47) u59 59)⟩,⟨Z3202,(R (R Z7536 u18 18) u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z181,Z3550,Z181,Z181⟩,⟨Z820,(R Z4456 u120 120),Z820,Z820⟩,⟨(R Z1631 u64 64),Z5424,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u121 Z2523 121),Z7119,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z405,Z3758,Z405,Z405⟩,⟨Z1136,Z4704,Z1136,Z1136⟩,⟨(R u108 Z1853 108),(R Z5808 u124 124),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2776 u38 38),(R (R Z7260 u47 47) u111 111),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z596,(R Z3982 u8 8),Z596,Z596⟩,⟨(R Z1250 u120 120),Z4921,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6819,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2979 121),Z7432,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z712,Z4220,Z712,Z712⟩,⟨Z1508,(R Z5134 u120 120),Z1508,Z1508⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z6950 u18 18) u82 82),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7641,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z7649,(R u1 Z9 1)⟩,⟨Z717,(R Z4244 u124 124),Z717,Z717⟩,⟨Z1513,(R Z5144 u120 120),Z1513,Z1513⟩,⟨(R (R u108 Z2275 108) u124 124),(R (R Z6957 u18 18) u82 82),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩⟩,⟨⟨Z188,Z3568,Z188,Z188⟩,⟨Z825,Z4476,Z825,Z825⟩,⟨(R u128 Z1641 128),(R Z5439 u120 120),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2558,(R (R Z7132 u47 47) u111 111),Z2558,Z2558⟩⟩,⟨⟨(R u65 Z434 65),Z3775,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z4724 u124 124),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5815 u124 124),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2797,Z7269,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z604 108),(R Z3996 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1329 u18 18) u25 25),Z4937,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2055,Z6827,Z2055,Z2055⟩,⟨(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z7442,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z7699,(R u65 Z28 65)⟩,⟨Z753,(R Z4304 u124 124),Z753,Z753⟩,⟨Z1535,Z5198,Z1535,Z1535⟩,⟨Z2332,Z6998,Z2332,Z2332⟩⟩,⟨⟨Z295,Z3613,Z295,Z295⟩,⟨(R u91 Z971 91),Z4532,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5532,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2619 u52 52) u59 59),Z7176,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨Z484,Z3818,Z484,Z484⟩,⟨Z1167,(R Z4761 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1891 101),Z6736,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2827,(R (R Z7309 u18 18) u82 82),Z2827,Z2827⟩⟩,⟨⟨Z647,(R Z4042 u8 8),Z647,Z647⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5014,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2112,Z6860,Z2112,Z2112⟩,⟨(R u121 Z3143 121),Z7477,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,Z7756,(R u65 Z68 65)⟩,⟨Z784,(R Z4354 u120 120),Z784,Z784⟩,⟨Z1552,Z5331,Z1552,Z1552⟩,⟨Z2376,Z7047,Z2376,Z2376⟩⟩,⟨⟨Z350,Z3661,Z350,Z350⟩,⟨(R u116 Z1033 116),Z4596,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1762,Z5653,Z1762,Z1762⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z7199,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨(R u27 Z518 27),Z3854,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1202,(R (R Z4809 u8 8) u120 120),Z1202,Z1202⟩,⟨(R u101 Z1935 101),(R (R Z6765 u18 18) u82 82),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7351,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z679,(R Z4112 u124 124),Z679,Z679⟩,⟨(R u27 Z1403 27),Z5081,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2155 108),Z6906,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u128 Z3187 128),(R (R Z7519 u18 18) u82 82),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3509,(R (R Z7809 u47 47) u111 111),(R u65 Z127 65)⟩,⟨Z808,(R Z4412 u124 124),Z808,Z808⟩,⟨(R u91 Z1590 91),(R Z5387 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 Z2477 128),(R (R Z7086 u18 18) u82 82),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z394,Z3718,Z394,Z394⟩,⟨(R u21 Z1097 21),Z4668,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1819,Z5710,Z1819,Z1819⟩,⟨(R u101 Z2740 101),Z7239,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z570,Z3880,Z570,Z570⟩,⟨Z1229,(R Z4869 u8 8),Z1229,Z1229⟩,⟨(R u101 Z1988 101),Z6790,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2948 57),(R (R Z7403 u18 18) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z701,Z4168,Z701,Z701⟩,⟨(R Z1496 u89 89),Z5104,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R (R Z2222 u111 111) u123 123),Z6935,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩,⟨(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R Z7544 u18 18) u82 82),(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,Z7658,(R u1 Z16 1)⟩,⟨Z721,Z4258,Z721,Z721⟩,⟨Z1517,(R Z5161 u120 120),Z1517,Z1517⟩,⟨(R u37 Z2285 37),(R (R Z6977 u47 47) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z192,Z3574,Z192,Z192⟩,⟨Z829,Z4490,Z829,Z829⟩,⟨Z1646,Z5454,Z1646,Z1646⟩,⟨(R u116 Z2570 116),Z7142,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3783,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,(R Z4735 u8 8),Z1148,Z1148⟩,⟨(R u108 Z1862 108),(R (R Z5869 u120 120) u124 124),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2802 u120 120),Z7281,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z608,(R Z4008 u8 8),Z608,Z608⟩,⟨Z1352,Z4955,Z1352,Z1352⟩,⟨(R Z2061 u120 120),Z6836,(R Z2061 u120 120),(R Z2061 u120 120)⟩,⟨Z3105,Z7450,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,Z7720,(R u65 Z34 65)⟩,⟨Z764,Z4316,Z764,Z764⟩,⟨Z1539,Z5240,Z1539,Z1539⟩,⟨Z2341,(R (R Z7011 u47 47) u111 111),Z2341,Z2341⟩⟩,⟨⟨Z300,Z3617,Z300,Z300⟩,⟨(R u91 Z980 91),Z4548,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5556 u124 124),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2627 116),Z7182,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z496,Z3825,Z496,Z496⟩,⟨Z1182,(R Z4773 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1895 101),(R (R Z6743 u47 47) u111 111),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2853 u120 120),(R (R (R (R Z7315 u18 18) u47 47) u82 82) u111 111),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z666,Z4064,Z666,Z666⟩,⟨(R u91 Z1387 91),(R Z5039 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2134,Z6872,Z2134,Z2134⟩,⟨Z3155,(R (R Z7501 u18 18) u82 82),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3441,Z7766,(R u1 Z90 1)⟩,⟨Z793,Z4368,Z793,Z793⟩,⟨(R u27 Z1559 27),Z5341,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2380,Z7058,Z2380,Z2380⟩⟩,⟨⟨Z382,Z3668,Z382,Z382⟩,⟨(R u21 Z1043 21),(R Z4612 u124 124),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1786,(R Z5677 u124 124),Z1786,Z1786⟩,⟨(R u37 Z2706 37),(R (R Z7205 u18 18) u82 82),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1208,(R Z4816 u8 8),Z1208,Z1208⟩,⟨(R u101 Z1939 101),Z6771,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2924 57),(R (R Z7365 u47 47) u111 111),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z683,Z4132,Z683,Z683⟩,⟨(R u91 Z1423 91),Z5086,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2159 108),Z6917,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u128 Z3195 128),(R (R Z7525 u18 18) u82 82),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z161,Z3517,(R (R Z7835 u47 47) u111 111),Z161⟩,⟨Z812,Z4428,Z812,Z812⟩,⟨(R u91 Z1597 91),Z5410,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2481 128),(R (R Z7092 u18 18) u82 82),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z398,Z3724,Z398,Z398⟩,⟨(R u21 Z1104 21),(R Z4684 u124 124),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z1846 108),(R Z5714 u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2758,Z7246,Z2758,Z2758⟩⟩,⟨⟨Z582,Z3884,Z582,Z582⟩,⟨Z1235,(R (R Z4885 u8 8) u120 120),Z1235,Z1235⟩,⟨(R Z2009 u111 111),(R (R Z6796 u18 18) u82 82),(R Z2009 u111 111),(R Z2009 u111 111)⟩,⟨(R u57 Z2952 57),(R (R Z7409 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z705,Z4184,Z705,Z705⟩,⟨Z1501,Z5113,Z1501,Z1501⟩,⟨(R u108 Z2254 108),Z6940,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u128 Z3246 128),(R (R (R (R Z7558 u18 18) u47 47) u82 82) u111 111),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,Z7676,(R u65 Z20 65)⟩,⟨Z726,Z4272,Z726,Z726⟩,⟨Z1524,(R Z5184 u124 124),Z1524,Z1524⟩,⟨(R u101 Z2307 101),Z6986,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3579,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z4506,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R u128 Z1650 128),Z5480,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2581 116),(R (R Z7158 u47 47) u111 111),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z463,Z3789,Z463,Z463⟩,⟨Z1155,(R (R Z4748 u8 8) u124 124),Z1155,Z1155⟩,⟨(R u37 Z1879 37),(R (R Z6717 u18 18) u82 82),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,(R (R Z7293 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨Z612,(R Z4022 u8 8),Z612,Z612⟩,⟨(R (R Z1357 u82 82) u89 89),(R Z4975 u120 120),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u57 Z2067 57),(R (R Z6843 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3112 57),(R (R Z7456 u47 47) u111 111),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,Z7730,(R u1 Z39 1)⟩,⟨(R Z774 u111 111),Z4332,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1543,(R Z5294 u120 120),Z1543,Z1543⟩,⟨(R Z2351 u38 38),(R (R Z7028 u47 47) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3633,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1006,Z4560,Z1006,Z1006⟩,⟨(R Z1733 u38 38),(R (R Z5581 u120 120) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2646 u123 123),(R (R Z7188 u18 18) u82 82),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z501,Z3830,Z501,Z501⟩,⟨Z1194,(R Z4799 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1899 101),(R (R Z6750 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2857 u120 120),Z7333,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,⟨(R u27 Z1395 27),Z5066,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2140 u44 44),(R (R Z6887 u18 18) u82 82),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3175,(R (R Z7506 u18 18) u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3447,Z7774,(R u1 Z100 1)⟩,⟨Z800,Z4384,Z800,Z800⟩,⟨(R u27 Z1566 27),(R Z5360 u124 124),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R Z7068 u18 18) u82 82),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z386,Z3691,Z386,Z386⟩,⟨(R u21 Z1049 21),Z4628,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1791,Z5700,Z1791,Z1791⟩,⟨(R u37 Z2714 37),(R (R (R (R Z7210 u18 18) u47 47) u82 82) u111 111),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1216,(R Z4831 u8 8),Z1216,Z1216⟩,⟨(R u37 Z1959 37),(R (R Z6779 u18 18) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2932 121),Z7385,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z687,Z4144,Z687,Z687⟩,⟨(R Z1446 u124 124),Z5090,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2163,Z6922,Z2163,Z2163⟩,⟨(R u128 Z3199 128),(R (R Z7531 u18 18) u82 82),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3545,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z817,Z4446,Z817,Z817⟩,⟨(R Z1628 u64 64),Z5418,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2511,(R (R Z7113 u47 47) u111 111),Z2511,Z2511⟩⟩,⟨⟨Z402,Z3747,Z402,Z402⟩,⟨Z1111,Z4692,Z1111,Z1111⟩,⟨(R u116 Z1850 116),(R Z5779 u120 120),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2768,Z7254,Z2768,Z2768⟩⟩,⟨⟨Z592,(R Z3976 u8 8),Z592,Z592⟩,⟨Z1244,Z4905,Z1244,Z1244⟩,⟨Z2028,(R (R (R (R Z6801 u18 18) u47 47) u82 82) u111 111),Z2028,Z2028⟩,⟨(R u57 Z2956 57),Z7428,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z709,Z4208,Z709,Z709⟩,⟨Z1505,(R Z5123 u120 120),Z1505,Z1505⟩,⟨(R u108 Z2262 108),(R (R Z6947 u18 18) u82 82),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u128 Z3300 128),Z7637,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z7688,(R u65 Z24 65)⟩,⟨Z738,Z4290,Z738,Z738⟩,⟨Z1530,(R Z5189 u120 120),Z1530,Z1530⟩,⟨(R u101 Z2322 101),Z6992,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3595,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z954 27),Z4520,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1659,Z5511,Z1659,Z1659⟩,⟨Z2606,(R (R Z7165 u47 47) u111 111),Z2606,Z2606⟩⟩,⟨⟨Z475,Z3813,Z475,Z475⟩,⟨(R u21 Z1161 21),(R Z4756 u8 8),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1885 37),Z6729,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2813,Z7301,Z2813,Z2813⟩⟩,⟨⟨(R Z640 u5 5),(R Z4032 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1365 27),(R Z4987 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2096 121),(R (R Z6851 u47 47) u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3136 121),Z7465,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,Z7739,(R u65 Z62 65)⟩,⟨Z778,Z4344,Z778,Z778⟩,⟨Z1547,Z5317,Z1547,Z1547⟩,⟨Z2367,(R (R Z7039 u18 18) u82 82),Z2367,Z2367⟩⟩,⟨⟨Z343,Z3642,Z343,Z343⟩,⟨(R Z1014 u52 52),(R Z4576 u120 120),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1757,(R Z5594 u120 120),Z1757,Z1757⟩,⟨(R u116 Z2689 116),Z7193,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z508,Z3837,Z508,Z508⟩,⟨(R Z1198 u85 85),(R Z4803 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1904 101),Z6758,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2875,Z7343,Z2875,Z2875⟩⟩,⟨⟨Z675,Z4098,Z675,Z675⟩,⟨(R u27 Z1399 27),Z5076,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2148,Z6899,Z2148,Z2148⟩,⟨(R Z3181 u64 64),(R (R Z7512 u18 18) u82 82),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3470,(R (R Z7788 u47 47) u111 111),(R u65 Z117 65)⟩,⟨Z804,Z4400,Z804,Z804⟩,⟨(R u91 Z1580 91),(R Z5378 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7079,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨Z390,Z3712,Z390,Z390⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4650,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1814,(R Z5705 u124 124),Z1814,Z1814⟩,⟨(R u101 Z2729 101),Z7230,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨(R Z1225 u8 8),(R (R Z4845 u8 8) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1971 37),Z6784,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2942 121),(R (R Z7399 u18 18) u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z691,Z4156,Z691,Z691⟩,⟨Z1476,(R Z5099 u124 124),Z1476,Z1476⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6927 u47 47) u111 111),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z3204,(R (R Z7537 u18 18) u82 82),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z182,Z3551,Z182,Z182⟩,⟨Z821,(R Z4460 u124 124),Z821,Z821⟩,⟨(R Z1632 u64 64),(R Z5427 u120 120),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u121 Z2529 121),Z7122,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z406,Z3760,Z406,Z406⟩,⟨Z1137,Z4708,Z1137,Z1137⟩,⟨(R u116 Z1854 116),(R (R Z5811 u120 120) u124 124),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2777 u38 38),Z7262,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u108 Z598 108),(R Z3984 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1251 u120 120),Z4924,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6821,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2980 121),Z7434,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z713,Z4228,Z713,Z713⟩,⟨Z1509,(R Z5135 u124 124),Z1509,Z1509⟩,⟨(R u108 Z2271 108),(R (R Z6951 u18 18) u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7643,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37611 ok37611)
