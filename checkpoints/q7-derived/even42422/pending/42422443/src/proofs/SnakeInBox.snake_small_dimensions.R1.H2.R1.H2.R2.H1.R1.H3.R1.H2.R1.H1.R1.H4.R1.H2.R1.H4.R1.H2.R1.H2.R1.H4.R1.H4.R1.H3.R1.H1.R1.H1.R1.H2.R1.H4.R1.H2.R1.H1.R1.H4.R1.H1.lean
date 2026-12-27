import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s33324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 57349) (lf 57349)) (node (lf 101716705222793) (lf 1008911878976176192) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 8264979101420431556638) (lf 127008023060679) (lf 127008023060679)) (node (lf 827465) (lf 103365904662576) (lf 827465) (lf 827465))) (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751783081) (lf 1135033563021803622) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071978770998018190) (lf 9150485875051465343020) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 663601) (lf 8707745998485074772004) (lf 663601) (lf 663601))) (node (node (lf 32437673631771) (lf 900827138058944536) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 1116988374764159022) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 882803942382665736) (lf 1794139) (lf 1794139)) (lf 17114816699)) (node (node (lf 1297089471254331416) (lf 900827139132686376) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362592315) (lf 6862963500321660567580) (lf 4362592315) (lf 4362592315)) (node (lf 6510338129) (lf 96766150443016) (lf 6510338129) (lf 6510338129)) (lf 8658067521))) (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 4094042157) (lf 1026930675532202056) (lf 4094042157) (lf 4094042157)) (node (lf 44535120437257) (lf 7379481348182792060968) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846266603) (lf 140750105870396) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938927759) (lf 3408255) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466531) (lf 837755302262030364) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 7379535397975390371892) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 8707854091473201627184) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 756690508633669660) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 1144019868133081152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675162) (lf 16577511494) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180253)) (node (node (lf 88255274414891845003001860) (lf 1026915282369413164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 7379508363183486566428) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 8781442887394336833544) (lf 15504007331) (lf 15504007331)) (lf 1157564759124410592))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1035944475614822484) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 9298059825442386935848) (lf 1925325) (lf 1925325)) (node (lf 1135037413930598572) (lf 15838576720) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10403111059) (lf 107214061830190) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 1008893187614048286) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 8412724209487914467392) (lf 14967038103) (lf 14967038103)) (node (lf 16712114405) (lf 1062957271447371844) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 1008913529384468508) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 1117015862554853472) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 17181892736) (lf 139103322218653) (lf 139103322218653)) (lf 9335178535360133824700)) (node (node (lf 125906229436549) (lf 900818890849321012) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 8412616103305648078876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008066820260036) (lf 90169483231246) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3195229) (lf 13356032135) (lf 13356032135)) (node (lf 1071953480082833550) (lf 1035951072684589152) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465223) (lf 9372080988917983051816) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 8191147080333092323342) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10268893331) (lf 126456924602470) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 1116985076229275688) (lf 1515577) (lf 1515577)) (node (lf 15101239497) (lf 9371954905720602493000) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 8781713137456840015942) (lf 2039929) (lf 2039929))) (node (node (lf 999886538786652302) (lf 954849991749959710) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557138605) (lf 7895918118056491204636) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025195735) (lf 1071964470836232243) (lf 123710025195735) (lf 123710025195735)) (lf 9408965512754617893054)) (node (node (lf 15503515783) (lf 878307492936286266) (lf 15503515783) (lf 15503515783)) (node (lf 11953940559313576148996) (lf 9298194926834138529820) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846534) (lf 10335420442) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277083)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 828755251310133384) (lf 1035935129564659776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7896134315035445444742) (lf 9298185920734395400222) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778593321) (lf 120958090969136) (lf 6778593321) (lf 6778593321))) (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390276241) (lf 1144050654123114616) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150867) (lf 8265105209906579554348) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 8117450194722365145136) (lf 1007699) (lf 1007699))) (node (node (lf 10404369013426366930962) (lf 1008889888743620632) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9150449853405299277976) (lf 900818891184865332) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087635) (lf 9530433550) (lf 6376087635) (lf 6376087635)) (lf 70926889492573)) (node (node (lf 303139) (lf 1026927928699289640) (lf 303139) (lf 303139)) (node (lf 4228341807) (lf 8264916049926136627228) (lf 4228341807) (lf 4228341807)) (node (lf 8657838173) (lf 9127460872) (lf 8657838173) (lf 8657838173)) (lf 70926620958785))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 7315365933) (lf 1117002668079775816) (lf 7315365933) (lf 7315365933)) (node (lf 110514274869385) (lf 9297942731852075089960) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 122058944790596) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 107212585435160) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864357) (lf 963856091828633628) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 8265042163909842763828) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 7305793462074738245692) (lf 2007157) (lf 2007157))) (node (node (lf 4093878299) (lf 783712106397941788) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026781) (lf 1117002668415320136) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 2023504) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719069)) (node (node (lf 99517145063587) (lf 1116999921515298860) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362575921) (lf 7084387479601361141788) (lf 4362575921) (lf 4362575921)) (node (lf 7852630117) (lf 8707745983091911983112) (lf 7852630117) (lf 7852630117)) (lf 1157564758855778496))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 7449600047) (lf 1135023667417153620) (lf 7449600047) (lf 7449600047)) (node (lf 1925327) (lf 9150539916047970631720) (lf 1925327) (lf 1925327)) (node (lf 1135037413527748780) (lf 129757136912476) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3556974611) (lf 107214867136570) (lf 3556974611) (lf 3556974611)) (node (lf 1515671) (lf 1144001176435408926) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 9298276011418640646208) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549845) (lf 8707854102468317904964) (lf 16980549845) (lf 16980549845))) (node (node (lf 4228112399) (lf 1116999920441557020) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810909) (lf 1135032460087623780) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 882803944261713956) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457138711704186634616894)) (node (node (lf 8412526037914533249156) (lf 1008905281906409524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620096901296) (lf 8412670146501176623132) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003074083391570215076) (lf 108861181181966) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162383))) (node (node (node (lf 9740205152082650513412) (lf 3342685) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450033) (lf 1144037459983581280) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 7379508371979579588652) (lf 6375989319) (lf 6375989319)) (node (lf 7449976913) (lf 8781532962685419290638) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671546515) (lf 138551552508028) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 810742500590780460) (lf 8120639541) (lf 8120639541)) (node (lf 14295834777) (lf 9298276015816687157320) (lf 14295834777) (lf 14295834777)) (node (lf 17249018041) (lf 1071977664975962192) (lf 17249018041) (lf 17249018041))) (node (node (lf 8191210140077751713934) (lf 1116999920575774750) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472877) (lf 6420223628153316507676) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 108863664291910) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841377)) (node (node (lf 26940786647049) (lf 1026922978950807610) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 6346436652957855711262) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 130852219371546) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211553)))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 7181033517) (lf 1135014321366990912) (lf 7181033517) (lf 7181033517)) (node (lf 1646665) (lf 6862963506918730334248) (lf 1646665) (lf 1646665)) (node (lf 8120770601) (lf 140749300564016) (lf 8120770601) (lf 8120770601))) (node (node (lf 1171595) (lf 3219847) (lf 1171595) (lf 1171595)) (node (lf 797232803100295312) (lf 783709907710230552) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 9150620983040286703660) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 8191246178216592326704) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776339) (lf 1035935126880305176) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 954865385248292922) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 12013830180) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658419772)) (node (node (lf 1017911383462019235) (lf 1134999474403246120) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341855) (lf 9371720694350722990108) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 130851011411976) (lf 17248821471) (lf 17248821471)) (lf 141304359002305))) (node (node (node (lf 73733) (lf 3260741) (lf 73733) (lf 73733)) (node (lf 103915728511141) (lf 1144024265844047944) (lf 103915728511141) (lf 103915728511141)) (node (lf 647235) (lf 9150422822457658785832) (lf 647235) (lf 647235)) (node (lf 13429788191944845590572) (lf 13288210502) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96766755192968) (lf 86871082819614) (lf 96766755192968) (lf 96766755192968)) (node (lf 103916265447589) (lf 1134992877669023772) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 8486403096093294919738) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 891820483728162884) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241624093) (lf 878304192388087836) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860085) (lf 1117009265485086804) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861148) (lf 16577708126) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224522429)) (node (node (lf 99517413531813) (lf 1026927929101942830) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421873) (lf 9150422815860589019164) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162274341) (lf 8117459179931387346952) (lf 59930162274341) (lf 59930162274341)) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3342673) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221927) (lf 1008923977362178134) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 9298167911833444024360) (lf 1925339) (lf 1925339)) (node (lf 8523735087) (lf 130856782774366) (lf 8523735087) (lf 8523735087))) (node (node (lf 5704687645) (lf 109964250185800) (lf 5704687645) (lf 5704687645)) (node (lf 1466519) (lf 837761899331797032) (lf 1466519) (lf 1466519)) (node (lf 16711868629) (lf 8486457146985404858440) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 8781713136357328388164) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421577519247) (lf 1144021518205829148) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187757) (lf 1135043455203901560) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 891820483057057843) (lf 1826911) (lf 1826911)) (lf 141304358887647)) (node (node (lf 3154452519) (lf 1035926879670681652) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 9371909845535072895004) (lf 1614019) (lf 1614019)) (node (lf 6913024071) (lf 129751902421006) (lf 6913024071) (lf 6913024071)) (lf 3293455))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416622121) (lf 1117018061242564708) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 7379535393577343860780) (lf 6375989263) (lf 6375989263)) (node (lf 909361) (lf 8781541969884674048014) (lf 909361) (lf 909361))) (node (node (lf 14429642887) (lf 711652313336627224) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 954857688666898476) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 9372081013107238862932) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 9445732885811436437596) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362330137) (lf 878296496611885096) (lf 4362330137) (lf 4362330137)) (node (lf 139100905971869) (lf 7895963154052764991516) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 120958292295760) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023808577)) (node (node (lf 3288670217) (lf 1135014320964337722) (lf 3288670217) (lf 3288670217)) (node (lf 8412634141899923931268) (lf 7895981169550786134046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040425) (lf 107763145932836) (lf 6913040425) (lf 6913040425)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 1342130966965370924) (lf 954873085252239432) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436416071) (lf 8264916056523206393896) (lf 5436416071) (lf 5436416071)) (node (lf 8255299691) (lf 120958896275516) (lf 8255299691) (lf 8255299691))) (node (node (lf 1216014782356905990) (lf 3441021) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 434227) (lf 756690508969213980) (lf 434227) (lf 434227)) (node (lf 6241820741) (lf 9150539919346505515054) (lf 6241820741) (lf 6241820741)) (node (lf 2023603) (lf 999895880608383024) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 1135014318682636312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 900825488254632000) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846151899) (lf 12617932860) (lf 16846151899) (lf 16846151899)) (lf 114852675792886373586534460)) (node (node (lf 55528894308389) (lf 878304193461829676) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 9297942725255005323292) (lf 17114341567) (lf 17114341567)) (node (lf 106993846205060452603936802) (lf 738665111048454152) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304224751841))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 103365905588388) (lf 1008922874092453972) (lf 103365905588388) (lf 103365905588388)) (node (lf 1486246157188972610) (lf 8265042157312772997160) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127590573) (lf 130855172161606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96766755192968) (lf 107213659177000) (lf 96766755192968) (lf 96766755192968)) (node (lf 1098981675520925874) (lf 783713206245113886) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967038163) (lf 9298113878533520130106) (lf 14967038163) (lf 14967038163)) (node (lf 7852564565) (lf 8781541999571487998020) (lf 7852564565) (lf 7852564565))) (node (node (lf 14765236378) (lf 900827138327379996) (lf 14765236378) (lf 14765236378)) (node (lf 35738221977645) (lf 1026938372449140822) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766869) (lf 15973376110) (lf 139103053766869) (lf 139103053766869)) (lf 139104127525053)) (node (node (lf 125906229469349) (lf 1144021519413788718) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728441) (lf 9150449837458353291292) (lf 141300197728441) (lf 141300197728441)) (node (lf 134706081079493) (lf 1062924286098538504) (lf 134706081079493) (lf 134706081079493)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 1135024763170685014) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738501) (lf 9150620980841263448104) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712696983758) (lf 140753461313646) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981059645553180676) (lf 123158389719136) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1368215) (lf 963862688898400296) (lf 1368215) (lf 1368215)) (node (lf 15101255833) (lf 8412724213885960978504) (lf 15101255833) (lf 15101255833)) (node (lf 2040055) (lf 1071965570347958342) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592731) (lf 837756396606275614) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021045) (lf 8265042148516679974936) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 135802840023108) (lf 69825364418591) (lf 69825364418591)) (lf 140203773386943)) (node (node (lf 11745419427) (lf 1135006071473012788) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 9371954881531346681884) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 96767358402586) (lf 131407143526599) (lf 131407143526599)) (lf 3326229))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288703017) (lf 1144039659006836836) (lf 3288703017) (lf 3288703017)) (node (lf 13893165199) (lf 7379562415175108132908) (lf 13893165199) (lf 13893165199)) (node (lf 892977) (lf 999883785980477466) (lf 892977) (lf 892977))) (node (node (lf 10268893321) (lf 878300893584719896) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 1116987275252531244) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227672) (lf 9298276032309361573990) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980599003)) (node (node (lf 6509797401) (lf 878304193193394216) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808194401697948) (lf 9150341751067296202780) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690051153) (lf 1153057309192093790) (lf 53332690051153) (lf 53332690051153)) (lf 8658067577)) (node (node (lf 97318121824393) (lf 954868683447631936) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821735768226848834) (lf 9371720695450234617886) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016393) (lf 122056797306916) (lf 8121016393) (lf 8121016393)) (lf 3326245))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 155655) (lf 155655)) (node (lf 6789194545579406164104) (lf 1008913531800387648) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127007083520135) (lf 7379562407478526738462) (lf 127007083520135) (lf 127007083520135)) (node (lf 827433) (lf 107763951239216) (lf 827433) (lf 827433))) (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524493969) (lf 1144040762276560998) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510223433) (lf 9298059827641410191404) (lf 6510223433) (lf 6510223433)) (node (lf 8657707057) (lf 999889283538616356) (lf 8657707057) (lf 8657707057))) (node (node (lf 10404224882845128286226) (lf 954846693215076376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 1144009972528431150) (lf 12416524441) (lf 12416524441)) (node (lf 6376104027) (lf 891811141637423112) (lf 6376104027) (lf 6376104027)) (lf 16846119099)) (node (node (lf 1297089473536049180) (lf 954870334661230632) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362592303) (lf 7084324429206577840156) (lf 4362592303) (lf 4362592303)) (node (lf 8657838175) (lf 103363220307976) (lf 8657838175) (lf 8657838175)) (lf 70926889394241))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 7315267629) (lf 1026930679290298440) (lf 7315267629) (lf 7315267629)) (node (lf 4899512329) (lf 7822203205952626606120) (lf 4899512329) (lf 4899512329)) (node (lf 16040943843) (lf 108864805060676) (lf 16040943843) (lf 16040943843))) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466515) (lf 864776900026302492) (lf 1466515) (lf 1466515)) (node (lf 14832804037) (lf 9297996781644673400884) (lf 14832804037) (lf 14832804037)) (node (lf 1859763) (lf 8781641067768174051376) (lf 1859763) (lf 1859763))) (node (node (lf 237595) (lf 878294296783290396) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 1008916277358231624) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 655411) (lf 1810525) (lf 1810525)) (lf 139105067180221)) (node (node (lf 88255274414894044026257412) (lf 1026927928967725100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 8264952078723155656732) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 7231970428395444469768) (lf 15772442787) (lf 15772442787)) (lf 1157564759124410560))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 3288719375) (lf 1117009265149542484) (lf 3288719375) (lf 3288719375)) (node (lf 1679499) (lf 9371846801737359360040) (lf 1679499) (lf 1679499)) (node (lf 1067481769849749676) (lf 15972810832) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 98965711314996) (lf 14161207443) (lf 14161207443)) (node (lf 1515699) (lf 1026907586123563038) (lf 1515699) (lf 1515699)) (node (lf 14430036119) (lf 9150593972437638709312) (lf 14430036119) (lf 14430036119)) (node (lf 16712114389) (lf 1071964470836330564) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080595983) (lf 1026906486276390940) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311901) (lf 1135030261064368224) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 1071955127135223822) (lf 139103053717661) (lf 139103053717661)) (lf 2089087)) (node (node (lf 6641602578041397330052) (lf 900827139937992756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 8486403079600620503068) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820260004) (lf 96766553096206) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3244381) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410574) (lf 1117015862219309152) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376005711) (lf 9150368781461153497132) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 8707655914397899292686) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 136349106659448) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 1134999474738790440) (lf 4362543157) (lf 4362543157)) (node (lf 16711950549) (lf 8486529204579442917448) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515448) (lf 9445795924111591833670) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 999903581552459926) (lf 1008893187278503966) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557138589) (lf 8264852999531353325596) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025097375) (lf 1071964475467087940) (lf 123710025097375) (lf 123710025097375)) (lf 2105473)) (node (node (lf 8486285992611741450374) (lf 900827140340645946) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 9298275991627431346204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846502) (lf 120956614574106) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293467)))) (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 828759099802173576) (lf 1116998270033264704) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486430125394151096454) (lf 9298194927933650157598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 991305) (lf 122057602613296) (lf 991305) (lf 991305))) (node (node (lf 7379454317793297612932) (lf 3473785) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751766673) (lf 1144050657881211000) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 9371909854331165917228) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 8707746005082144538672) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426501148690) (lf 1008913529116033048) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1531963) (lf 1135006071808557108) (lf 1531963) (lf 1531963)) (node (lf 8255168603) (lf 16577052686) (lf 8255168603) (lf 8255168603)) (lf 70926889492541)) (node (node (lf 811043) (lf 1035935127954047016) (lf 811043) (lf 811043)) (node (lf 4228341791) (lf 8486276978811053899804) (lf 4228341791) (lf 4228341791)) (node (lf 8657838161) (lf 120955406614536) (lf 8657838161) (lf 8657838161)) (lf 8657838145))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 33538393350181) (lf 1117002671837872200) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512009) (lf 7379508369780556333096) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 129755526299716) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581174410) (lf 85771571781660) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4094074917) (lf 1008892088102420508) (lf 4094074917) (lf 4094074917)) (node (lf 1098999269653364932) (lf 8486403092794760036404) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389599349) (lf 8117450201319434911804) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241361947) (lf 878297595318222876) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311931) (lf 1135017066924834888) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 14765416540) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719037)) (node (node (lf 125905424130211) (lf 1135014320024813612) (lf 125905424130211) (lf 125905424130211)) (node (lf 8657575997) (lf 7379535384781250838556) (lf 8657575997) (lf 8657575997)) (node (lf 7315693637) (lf 8781532959386884407304) (lf 7315693637) (lf 7315693637)) (lf 1157563659344150720))) (node (node (node (lf 4764803079) (lf 3211601) (lf 4764803079) (lf 4764803079)) (node (lf 7449468943) (lf 1144030862913814612) (lf 7449468943) (lf 7449468943)) (node (lf 1695883) (lf 9298113868637915480104) (lf 1695883) (lf 1695883)) (node (lf 1957999) (lf 130856648556636) (lf 1957999) (lf 1957999))) (node (node (lf 3557007385) (lf 105562781081664) (lf 3557007385) (lf 3557007385)) (node (lf 2023609) (lf 774711504548495400) (lf 2023609) (lf 2023609)) (node (lf 9076798001593970114710) (lf 9372062987713613070400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 8781641078763290329156) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375596047) (lf 1134992877333479452) (lf 6375596047) (lf 6375596047)) (node (lf 68723570745373) (lf 1144039659342381156) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 1112497971423395888) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358985967)) (node (node (lf 8412526040113556504708) (lf 1008913530995081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 9150539909450900865052) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 9530114062) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211535))) (node (node (node (lf 9740205152083657170950) (lf 3162463) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26941189365801) (lf 1144037463741677664) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 8412526040109193527340) (lf 7449731143) (lf 7449731143)) (node (lf 7449976881) (lf 891790796914212878) (lf 7449976881) (lf 7449976881))) (node (node (lf 14429642899) (lf 139647641542782) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 837764098355052588) (lf 4362543145) (lf 4362543145)) (node (lf 16711852185) (lf 9150621005030519259220) (lf 16711852185) (lf 16711852185)) (node (lf 1153058410315284664) (lf 1153042459476590672) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2080612377) (lf 1134993976845107230) (lf 2080612377) (lf 2080612377)) (node (lf 139101174472861) (lf 6862945485923151052828) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 135802974240838) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841345)) (node (node (lf 3288670245) (lf 1035935129162006586) (lf 3288670245) (lf 3288670245)) (node (lf 125908377247941) (lf 7379454321087469649950) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 140747824168986) (lf 843877) (lf 843877)) (lf 3277089)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 7181131821) (lf 1144019867797536832) (lf 7181131821) (lf 7181131821)) (node (lf 44535120453701) (lf 7084324435803647606824) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 107764756545596) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 3375485) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 900803498022076440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 9298276000423524368428) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 8707755012281399296048) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820755) (lf 1116976279800709144) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559963) (lf 1008908580776837178) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846135515) (lf 16577232932) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658288700)) (node (node (lf 1351717) (lf 1135014319756378152) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 7379481341585722294300) (lf 12953575611) (lf 12953575611)) (node (lf 17248821469) (lf 140746616209416) (lf 17248821469) (lf 17248821469)) (lf 141304358969569))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 1144024269602144328) (lf 130304007577765) (lf 130304007577765)) (node (lf 745551) (lf 9297996775047603634216) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 120959567364166) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9731948680) (lf 107212988088350) (lf 9731948680) (lf 9731948680)) (node (lf 134702859460773) (lf 1144000076923781148) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672278) (lf 9150485882748046737466) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 8117459212916736180292) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241624093) (lf 864776899690758172) (lf 6241624093) (lf 6241624093)) (node (lf 33539064438813) (lf 1135023663994601556) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492372788973043740) (lf 15839158380) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527069)) (node (node (lf 95119098552453) (lf 1035935128356700206) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744829) (lf 9297996768450533867548) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497681093) (lf 9445624753240890982408) (lf 130307497681093) (lf 130307497681093)) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3375445) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155279) (lf 1026938372113596502) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 9371954888128416448552) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 140752387571806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182836931263069306884) (lf 116561319952468) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564839) (lf 864783497096069160) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 9150539933640156676168) (lf 14430150809) (lf 14430150809)) (node (lf 991351) (lf 990900775847329862) (lf 991351) (lf 991351))) (node (node (lf 122606218076311) (lf 774706006654812190) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187741) (lf 1144050654458658936) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701911) (lf 891820490371940420) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887615)) (node (node (lf 6912548903) (lf 1035935128759353396) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 8486511165991677591580) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 130851414065166) (lf 7449927751) (lf 7449927751)) (lf 3326223))) (node (node (node (lf 92919001325703) (lf 3342687) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288719401) (lf 1117018065000661092) (lf 3288719401) (lf 3288719401)) (node (lf 7449731087) (lf 9150422824656682041388) (lf 7449731087) (lf 7449731087)) (node (lf 8657952849) (lf 990869989521752078) (lf 8657952849) (lf 8657952849))) (node (node (lf 7895918115861830975622) (lf 756688309610414104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 963864887921655852) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 9298276029010826690656) (lf 16711753881) (lf 16711753881)) (node (lf 8523833403) (lf 8781713149551467921500) (lf 8523833403) (lf 8523833403))) (node (node (lf 6509813785) (lf 878297596123529256) (lf 6509813785) (lf 6509813785)) (node (lf 139100905906333) (lf 8264898035527627112476) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918370892693662) (lf 135805658841168) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8658083937)) (node (node (lf 89462576903014139050622984) (lf 1144021520219095098) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8412670170696942895236) (lf 8264916051025648255006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 991335) (lf 108862657576996) (lf 991335) (lf 991335)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 1342130966965354530) (lf 963880284506996808) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 44535120453641) (lf 9150359772062875484200) (lf 44535120453641) (lf 44535120453641)) (node (lf 909419) (lf 122058407919676) (lf 909419) (lf 909419))) (node (node (lf 1216014783430647814) (lf 3539325) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 483379) (lf 774704907478728732) (lf 483379) (lf 483379)) (node (lf 12544308438262509879364) (lf 9298194936729743179822) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056419) (lf 1062946276331094064) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539944263818) (lf 1143997877564981272) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 1008911879311720512) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070875) (lf 16577429564) (lf 14967070875) (lf 14967070875)) (lf 141304224768237)) (node (node (lf 55528894341157) (lf 878307491996762156) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 9371729701549977747484) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 7305703361494888349704) (lf 15504023779) (lf 15504023779)) (lf 141304224751809))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 129754184655012) (lf 1008922877850550356) (lf 129754184655012) (lf 129754184655012)) (node (lf 1695949) (lf 8412616109902717845544) (lf 1695949) (lf 1695949)) (node (lf 130307497500845) (lf 140750776959046) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11812348040) (lf 94567664803884) (lf 11812348040) (lf 11812348040)) (node (lf 1098979476296319140) (lf 837756401773658142) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430134471) (lf 9298276008120105762874) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 9445624786226239815748) (lf 7852564533) (lf 7852564533))) (node (node (lf 120958896808090) (lf 954870333855924252) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738221977629) (lf 1117010364996714582) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 15972884590) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345131228)) (node (node (lf 125905424130181) (lf 878304193998700596) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197728433) (lf 9298023790048298139676) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079461) (lf 1152996279988125704) (lf 134706081079461) (lf 134706081079461)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 1135024766928781398) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480325) (lf 9298194933431208296488) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712696983726) (lf 6493947546356924235790) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 125353990381668) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 1008898685172187176) (lf 2023591) (lf 2023591)) (node (lf 16711868617) (lf 8486511190180933402696) (lf 16711868617) (lf 16711868617)) (node (lf 2089207) (lf 1153030364848586822) (lf 2089207) (lf 2089207))) (node (node (lf 122606218043535) (lf 864777999202385950) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399599773) (lf 9150620972045170425880) (lf 103916399599773) (lf 103916399599773)) (node (lf 105784551419033653416149022) (lf 990899676335603763) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099734106334)) (node (node (lf 15503515811) (lf 1135014320561684532) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 9150611967044938924060) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 103364428267546) (lf 131407143526567) (lf 131407143526567)) (lf 3162395))) (node (node (node (lf 110512261111941) (lf 3482023) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477613) (lf 1144039662764933220) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 9298023798844391161900) (lf 16040845519) (lf 16040845519)) (node (lf 8657936465) (lf 792723699739787300) (lf 8657936465) (lf 8657936465))) (node (node (lf 12416393353) (lf 864774700667502616) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 1135001673762045996) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 9372081032898448162936) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980598971)) (node (node (lf 6510092317) (lf 864783496760524840) (lf 6510092317) (lf 6510092317)) (node (lf 9298023808194401632412) (lf 9297915703657241051164) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329693) (lf 78074452492296) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590881)) (node (node (lf 101716705222821) (lf 954870336271843392) (lf 101716705222821) (lf 101716705222821)) (node (lf 98530627489893313900199942) (lf 8264925058224903012382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016361) (lf 129753378816036) (lf 8121016361) (lf 8121016361)) (lf 3457321))))) (node (node (node (node (node (lf 286727) (lf 3440943) (lf 286727) (lf 286727)) (node (lf 828759099802173604) (lf 1026926277485690944) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127008023109831) (lf 9150449838557864919070) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121000009) (lf 108863462883376) (lf 8121000009) (lf 8121000009))) (node (node (lf 6198790635083801870468) (lf 3408249) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751783057) (lf 1135043454868357240) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513262256791076936) (lf 7896161321232462676012) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007733) (lf 7305793455477668479024) (lf 1007733) (lf 1007733))) (node (node (lf 10404368998033204142098) (lf 954870333587488792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 837768496401563700) (lf 16711622825) (lf 16711622825)) (node (lf 6241869907) (lf 9529876494) (lf 6241869907) (lf 6241869907)) (lf 9372081034554964132026)) (node (node (lf 1297089473536049176) (lf 1008898684836642856) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592287) (lf 7822194192156302082076) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 107761266884616) (lf 70925010313297) (lf 70925010313297)) (lf 8658034785))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 4094009381) (lf 1035937874786959432) (lf 4094009381) (lf 4094009381)) (node (lf 5436416009) (lf 8264925063722461151272) (lf 5436416009) (lf 5436416009)) (node (lf 16846282987) (lf 13153992772) (lf 16846282987) (lf 16846282987))) (node (node (lf 6420178585566483398790) (lf 3539327) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 900805697045331996) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 9298023803242437673012) (lf 16443482325) (lf 16443482325)) (node (lf 1728691) (lf 8781650074967428808752) (lf 1728691) (lf 1728691))) (node (node (lf 4093878299) (lf 774704907143184412) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026805) (lf 1026930675867746376) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 1466448) (lf 68725987057749) (lf 68725987057749)) (lf 139105067049149)) (node (node (lf 88255274414894044227608580) (lf 1035935128222482476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 8486313007608072929308) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 7305793433487435923464) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482770506747171569856))) (node (node (node (lf 1006706695) (lf 3260747) (lf 1006706695) (lf 1006706695)) (node (lf 7449485359) (lf 1117009268907638868) (lf 7449485359) (lf 7449485359)) (node (lf 1695939) (lf 8265096200508301541416) (lf 1695939) (lf 1695939)) (node (lf 1135037413930401964) (lf 17180917840) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161240211) (lf 107214464483380) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 1116979578671136798) (lf 1564857) (lf 1564857)) (node (lf 122609976631495) (lf 9298167925027583557696) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 1153029265336959044) (lf 16712114357) (lf 16712114357))) (node (node (lf 6375596059) (lf 1026927927893983260) (lf 6375596059) (lf 6375596059)) (node (lf 33538661785629) (lf 1144037460319125600) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344076) (lf 1153019920428040206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023726687)) (node (node (lf 8412526040113757855906) (lf 954870335466537012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151792) (lf 9150485866255372320796) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1062975421309026468) (lf 103363622961166) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260681))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781505959783715618958) (lf 1117015865977405536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 6862999537914772619308) (lf 7449747535) (lf 7449747535)) (node (lf 909421) (lf 8781442890692871716878) (lf 909421) (lf 909421))) (node (node (lf 10268893319) (lf 136352529252472) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 1144006673993547816) (lf 3825639465) (lf 3825639465)) (node (lf 15101239449) (lf 9150611991234194735176) (lf 15101239449) (lf 15101239449)) (node (lf 17249018101) (lf 9445804931310846591046) (lf 17249018101) (lf 17249018101))) (node (node (lf 999903581552459918) (lf 1026907585788018718) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472885) (lf 9371657643955939688476) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 1112519962998456388) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841401)) (node (node (lf 1384489) (lf 954870335869190202) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 9372062967922403770396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108012517094375590) (lf 122056126218266) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326235)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802157192) (lf 1116999922857476160) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8486466154191170060422) (lf 9372080983420424912926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 991273) (lf 129754184122416) (lf 991273) (lf 991273))) (node (node (lf 7379454317793767399558) (lf 3539321) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751733905) (lf 1144052856904466556) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916691) (lf 9298167914032467279916) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 8781532981377116962864) (lf 2023669) (lf 2023669))) (node (node (lf 87421711769747) (lf 1026904287253135384) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124059) (lf 864793392700719162) (lf 4094124059) (lf 4094124059)) (node (lf 6376087579) (lf 12013748250) (lf 6376087579) (lf 6376087579)) (lf 70926889361469)) (node (node (lf 11208532131) (lf 1116985075893731368) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 9150359765465805717532) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 122054918258696) (lf 15101321437) (lf 15101321437)) (lf 141304359002361))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 1135017066589290568) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 7379535391378320605224) (lf 13490495625) (lf 13490495625)) (node (lf 8389500973) (lf 130855037943876) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574514024582) (lf 107212853870620) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7852171301) (lf 1026906486611935260) (lf 7852171301) (lf 7852171301)) (node (lf 1761367) (lf 9298059832039456702516) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 8781532987974186729532) (lf 8121131109) (lf 8121131109))) (node (node (lf 499741) (lf 878300893853155356) (lf 499741) (lf 499741)) (node (lf 33539064504365) (lf 1144024266179592264) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861204) (lf 16577691740) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224653533)) (node (node (lf 125905692565667) (lf 900827139535339566) (lf 125905692565667) (lf 125905692565667)) (node (lf 8657575985) (lf 8264979100320919928860) (lf 8657575985) (lf 8657575985)) (node (lf 7315693605) (lf 9445615746041636225032) (lf 7315693605) (lf 7315693605)) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3244369) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 1144030866671910996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794243) (lf 9371900844932887904296) (lf 1794243) (lf 1794243)) (node (lf 8523735143) (lf 140752253354076) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704491033) (lf 107215269789760) (lf 5704491033) (lf 5704491033)) (node (lf 1564851) (lf 783718703803252776) (lf 1564851) (lf 1564851)) (node (lf 15101255893) (lf 9372081002112122585152) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 8707863109667572662340) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 1135014318951071772) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 1117019161089736806) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298154428528259072156) (lf 882808893070671932) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358985951)) (node (node (lf 8412526040113757855876) (lf 1026919680415924276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 9298113862040845713436) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 120955809267726) (lf 1892455) (lf 1892455)) (lf 3244303))) (node (node (node (lf 9740205152083657170948) (lf 3211615) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416622125) (lf 1035953267949748324) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302181903) (lf 9297969755648862617644) (lf 5302181903) (lf 5302181903)) (node (lf 1056879) (lf 8117459183229922230286) (lf 1056879) (lf 1056879))) (node (node (lf 10671546503) (lf 139651064135806) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 864785696119324716) (lf 4362543129) (lf 4362543129)) (node (lf 16711950537) (lf 9298276022413756923988) (lf 16711950537) (lf 16711950537)) (node (lf 2056315) (lf 1071978764487606352) (lf 2056315) (lf 2056315))) (node (node (lf 4362330141) (lf 1135014319085289502) (lf 4362330141) (lf 4362330141)) (node (lf 103915996946589) (lf 7379454319987958022172) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265145767599913156766) (lf 1112518863621029958) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8658083961)) (node (node (lf 3825541157) (lf 1116994971498381370) (lf 3825541157) (lf 3825541157)) (node (lf 8412670172896167502018) (lf 9150341752166807830558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121016421) (lf 96768029491236) (lf 8121016421) (lf 8121016421)) (lf 3326241)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 1342104577880981538) (lf 1144021520621748288) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 4899528773) (lf 7379472340983537303592) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 108864268189756) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 864788446912512144) (lf 1116976280136253464) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8043744303020015894674) (lf 9372062976718496792620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 8781541988576371720240) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 1116999920173121560) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528627387) (lf 1116994971833925690) (lf 138001528627387) (lf 138001528627387)) (node (lf 14832853147) (lf 12013928496) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672121417788)) (node (node (lf 29140078370853) (lf 1144006673658003496) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 8486285986010308657180) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 8117206978352254140424) (lf 140752589668572) (lf 140752589668572)) (lf 141304358969537))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 130304812916909) (lf 963886877818667092) (lf 130304812916909) (lf 130304812916909)) (node (lf 876623) (lf 7379562412976084877352) (lf 876623) (lf 876623)) (node (lf 130307900350637) (lf 122059079008326) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 96766755192968) (lf 92368641548328) (lf 96766755192968) (lf 96766755192968)) (node (lf 846777897163571364) (lf 756691608480841758) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12618104419007622332438) (lf 9298059835337991585850) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 8191246189211708604484) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730843) (lf 878307490923020316) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 1144030863249358932) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441811996) (lf 16577822828) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104664527037)) (node (node (lf 125905692598437) (lf 1116999921649516590) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 7379562406379015110684) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681061) (lf 990866690986868744) (lf 130307497681061) (lf 130307497681061)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 3490133) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 1035945575126450262) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925259) (lf 8486529186987256873000) (lf 1925259) (lf 1925259)) (node (lf 140203773452495) (lf 130857722298476) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981046451145162756) (lf 117660831580246) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564823) (lf 900812294115098664) (lf 1564823) (lf 1564823)) (node (lf 15101255881) (lf 9298113886230101524552) (lf 15101255881) (lf 15101255881)) (node (lf 1040503) (lf 999907975236288582) (lf 1040503) (lf 1040503))) (node (node (lf 105014032031887) (lf 783713205909569566) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472891) (lf 1144052853481914492) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 1112497972765573188) (lf 53332690001951) (lf 53332690001951)) (lf 140204578824415)) (node (node (lf 11745435815) (lf 1116991672963498036) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 140747018862606) (lf 7449927719) (lf 7449927719)) (lf 3195157))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477615) (lf 1135032459752079460) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 9297996777246626889772) (lf 14966972615) (lf 14966972615)) (node (lf 1056877) (lf 8191147086930162090010) (lf 1056877) (lf 1056877))) (node (node (lf 1253401) (lf 878294296514854936) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1008900884195442732) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 9372063005305799114848) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114833147) (lf 9445804943405474496604) (lf 17114833147) (lf 17114833147))) (node (node (lf 6510092319) (lf 810740301231980584) (lf 6510092319) (lf 6510092319)) (node (lf 7084401006900703232156) (lf 8412471988117571960860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371950412022486253726) (lf 140754065293392) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8658083905)) (node (node (lf 97318121824421) (lf 900825487919087680) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 8412490003615593103390) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843849) (lf 11006509092) (lf 843849) (lf 843849)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3178813) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1008916277022687304) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 9297933724652820332584) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 129754989428796) (lf 16040960235) (lf 16040960235))) (node (node (lf 1216014783430770703) (lf 3359103) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482931) (lf 783712106733486108) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 9298276001523035996206) (lf 14832804051) (lf 14832804051)) (node (lf 2056403) (lf 1071953475720052784) (lf 2056403) (lf 2056403))) (node (node (lf 8043618171440365453450) (lf 1144021517937393688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1116998270368809024) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 13154803780) (lf 14698569883) (lf 14698569883)) (lf 141304224768221)) (node (node (lf 88253503491431971867082756) (lf 900827139401121836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 6862999529118679597084) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 792708306576998408) (lf 15772459235) (lf 15772459235)) (lf 141304224555201))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 129754989985965) (lf 1026937272601968724) (lf 129754989985965) (lf 129754989985965)) (node (lf 1679555) (lf 8486403086197690269736) (lf 1679555) (lf 1679555)) (node (lf 139104127393965) (lf 14764703824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 107213927612460) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 900806796556959774) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430134423) (lf 7822320312737077985344) (lf 14430134423) (lf 14430134423)) (node (lf 7852433461) (lf 990899676335702084) (lf 7852433461) (lf 7852433461))) (node (node (lf 120958896808090) (lf 963877533110681628) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723839311925) (lf 1144031962760986710) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 16577839214) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513900345131196)) (node (node (lf 125906229502117) (lf 864790093830291508) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 7822320292945868685340) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497435301) (lf 8191345235418162102280) (lf 130307497435301) (lf 130307497435301)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3539287) (lf 13355835527) (lf 13355835527)) (node (lf 855780697969049742) (lf 1026943869671735392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906611405) (lf 9298275998224501112872) (lf 15906611405) (lf 15906611405)) (node (lf 1076488969238724782) (lf 6936669404126758780942) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5838675991) (lf 125357412974692) (lf 5838675991) (lf 5838675991)) (node (lf 2023575) (lf 1026913083681701928) (lf 2023575) (lf 2023575)) (node (lf 14430052505) (lf 9150593976835685220424) (lf 14430052505) (lf 14430052505)) (node (lf 2023655) (lf 8781641079862801956934) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592719) (lf 900806796221415454) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021037) (lf 6346391615862070296604) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664121374) (lf 990899682174271556) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881521099734106302)) (node (node (lf 11745419399) (lf 1144013270727770164) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910847266882) (lf 9298185919634883772444) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 127008828350631) (lf 107762474844186) (lf 127008828350631) (lf 127008828350631)) (lf 3195163))) (node (node (node (lf 92919001391241) (lf 3359091) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362477609) (lf 1117019160754192486) (lf 4362477609) (lf 4362477609)) (node (lf 14966972559) (lf 7822320301741961707564) (lf 14966972559) (lf 14966972559)) (node (lf 1056849) (lf 8707655926492527198244) (lf 1056849) (lf 1056849))) (node (node (lf 101165338640520) (lf 878307490654584856) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526441) (lf 1144008873016803372) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 12013600776) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17114816747)) (node (node (lf 6510092313) (lf 878307491728326696) (lf 6510092313) (lf 6510092313)) (node (lf 9298010295745849426076) (lf 9371702679952213475356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510338141) (lf 84671522357256) (lf 6510338141) (lf 6510338141)) (lf 70926889590849)) (node (node (lf 97318121808009) (lf 963875882702389312) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 9297942726354516951070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912811049) (lf 130852890460196) (lf 6912811049) (lf 6912811049)) (lf 3162411))))) (node (node (node (node (node (lf 548871) (lf 3375413) (lf 548871) (lf 548871)) (node (lf 792726454291169416) (lf 1026927930309902400) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486466157489772093634) (lf 9298113863140357341214) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8120999977) (lf 11811815472) (lf 8120999977) (lf 8120999977))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766697) (lf 1135043458626453624) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 9150539918246993887276) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 882802289357127728) (lf 958547) (lf 958547))) (node (node (lf 10404369013426501156891) (lf 963853892469833752) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 864790094165835828) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 12013649934) (lf 6241869851) (lf 6241869851)) (lf 2072701)) (node (node (lf 1297089473536032792) (lf 1026913083346157608) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8523358271) (lf 7895981168451274506268) (lf 8523358271) (lf 8523358271)) (node (lf 6510321745) (lf 108860778528776) (lf 6510321745) (lf 6510321745)) (lf 8658034753))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 1035937878545055816) (lf 7315234853) (lf 7315234853)) (node (lf 13490512069) (lf 9150368779262130241576) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 120959433146436) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 83572548526104) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538930286629) (lf 954848892573876252) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443416773) (lf 7822320306140008218676) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056518695862450) (lf 8781713125362212110384) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241361947) (lf 878296495806578716) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026797) (lf 1035937875122503752) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 974928) (lf 53332555767837) (lf 53332555767837)) (lf 141304224719085)) (node (node (lf 95119098552483) (lf 1116987274916986924) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 9297969746852769595420) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 882780299124572168) (lf 1876069) (lf 1876069)) (lf 1157564759124213952))) (node (node (node (lf 1543577607) (lf 3342667) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 1135023663659057236) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794255) (lf 8486457129393218813992) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 122060555403356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 945853788618670227) (lf 102264246198330) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515687) (lf 1134993977180651550) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 9371954901322555981888) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 8191345268403510935620) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080563215) (lf 1116978478823964700) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810925) (lf 1117018061578109028) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265136760400524181660) (lf 1112511164086730778) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 115457138711704186634747966)) (node (node (lf 8412490009117514285188) (lf 963869285632622644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231119024) (lf 9298059818845317169180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099004218327990436) (lf 107761669537806) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3326217))) (node (node (node (lf 9740205143286557491204) (lf 3293533) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664227982) (lf 1135030264486920288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465167) (lf 7084360466799689891884) (lf 5436465167) (lf 5436465167)) (node (lf 8657952877) (lf 8191201123528620867598) (lf 8657952877) (lf 8657952877))) (node (node (lf 14429659287) (lf 138548129915004) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 783720902826508332) (lf 3825639449) (lf 3825639449)) (node (lf 16711852233) (lf 9150620998433449492552) (lf 16711852233) (lf 16711852233)) (node (lf 16712114361) (lf 999920069864292432) (lf 16712114361) (lf 16712114361))) (node (node (lf 999903581552427150) (lf 1116979578335592478) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557073053) (lf 6346436651858344083484) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612319) (lf 1153029268759904324) (lf 140202699612319) (lf 140202699612319)) (lf 8658083965)) (node (node (lf 2751782949) (lf 1008913531397734458) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 9372080982320913285148) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720617126) (lf 129752707727386) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178785)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 3959808045) (lf 1135012668542779456) (lf 3959808045) (lf 3959808045)) (node (lf 8486466157489704943750) (lf 6641602578033813061672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 598057) (lf 130853695766576) (lf 598057) (lf 598057))) (node (node (lf 7379454317793767399556) (lf 3187075) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 864788446912544936) (lf 702645114417414168) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698602707) (lf 9371954890327439704108) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 891809488611885104) (lf 2056437) (lf 2056437))) (node (node (lf 102815008792731) (lf 1026927927625547800) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 900822189719748666) (lf 8254873627) (lf 8254873627)) (node (lf 14967087323) (lf 16577151002) (lf 14967087323) (lf 14967087323)) (lf 114852675792889672658419804)) (node (node (lf 15235063971) (lf 1116999921246863400) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 9297933718055750565916) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490653) (lf 129751499767816) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002337))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 1135017070347386952) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514207752328) (lf 7822257249148155150376) (lf 110514207752328) (lf 110514207752328)) (node (lf 68726792429613) (lf 140750642741316) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316511015049) (lf 86871083409438) (lf 97316511015049) (lf 97316511015049)) (node (lf 93091568025198314593337380) (lf 1116978479159509020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641470535) (lf 9298023806540972556346) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131093) (lf 8117459208518689669180) (lf 8121131093) (lf 8121131093))) (node (node (lf 761885) (lf 837755301926486044) (lf 761885) (lf 761885)) (node (lf 33539064504349) (lf 1008922874427998292) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366271999406669852) (lf 14899634270) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224653501)) (node (node (lf 125906229436579) (lf 1026916381881040942) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241712) (lf 8486340029205837201436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778560549) (lf 891787498379329544) (lf 6778560549) (lf 6778560549)) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3260753) (lf 4764917767) (lf 4764917767)) (node (lf 97318524477583) (lf 1008923973604081750) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925315) (lf 9150593959243499175976) (lf 1925315) (lf 1925315)) (node (lf 7449927727) (lf 129757271130206) (lf 7449927727) (lf 7449927727))) (node (node (lf 5704687641) (lf 109960827592776) (lf 5704687641) (lf 5704687641)) (node (lf 1466535) (lf 810740301567524904) (lf 1466535) (lf 1466535)) (node (lf 14430150857) (lf 8265096218100487585864) (lf 14430150857) (lf 14430150857)) (node (lf 16443547829) (lf 8781650085962545086532) (lf 16443547829) (lf 16443547829))) (node (node (lf 52231030431771) (lf 1144000076588236828) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115557187765) (lf 1135033559599251558) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976408625308) (lf 1112496872717058108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358985919)) (node (node (lf 1368103) (lf 1026927929504596020) (lf 1368103) (lf 1368103)) (node (lf 811075) (lf 8265105201110486532124) (lf 811075) (lf 811075)) (node (lf 7449927779) (lf 122055320911886) (lf 7449927779) (lf 7449927779)) (lf 3260687))) (node (node (node (lf 84122371432583) (lf 3277151) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288719405) (lf 1035953271707844708) (lf 3288719405) (lf 3288719405)) (node (lf 7449862223) (lf 7084387488397454164012) (lf 7449862223) (lf 7449862223)) (node (lf 909393) (lf 8191246159524894654478) (lf 909393) (lf 909393))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 900814493138354220) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 9372062998708729348180) (lf 15101141145) (lf 15101141145)) (node (lf 8523849851) (lf 1153043558988234832) (lf 8523849851) (lf 8523849851))) (node (node (lf 6509813789) (lf 1144001176099864606) (lf 6509813789) (lf 6509813789)) (node (lf 139100905971885) (lf 7822176177757792567324) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194654) (lf 1112519963132674118) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023808609)) (node (node (lf 2751766537) (lf 1116999922454822970) (lf 2751766537) (lf 2751766537)) (node (lf 7822338331541218279556) (lf 6862963501421172195358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040457) (lf 103365099356196) (lf 6913040457) (lf 6913040457)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 1342130966160048162) (lf 954873081494143048) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 40136939708425) (lf 7822194198753371848744) (lf 40136939708425) (lf 40136939708425)) (node (lf 893035) (lf 12617121852) (lf 893035) (lf 893035))) (node (node (lf 1215997190170861574) (lf 3416479) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 864788446778294416) (lf 711654512695427100) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1744981) (lf 9150485876150976970798) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 990888681219424304) (lf 2023651) (lf 2023651))) (node (node (lf 6862900449933387776138) (lf 1134990678310223896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 1135009370343440442) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070931) (lf 16577331248) (lf 14967070931) (lf 14967070931)) (lf 114852565098911132447113276)) (node (node (lf 55528357437477) (lf 878300894926897196) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 9150368772665060474908) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 693629114774667272) (lf 1859683) (lf 1859683)) (lf 141304358772929))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 130304812884133) (lf 963886881576763476) (lf 130304812884133) (lf 130304812884133)) (node (lf 876635) (lf 7822320299542938452008) (lf 876635) (lf 876635)) (node (lf 139104127590605) (lf 129755660517446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11812348046) (lf 92368640958504) (lf 11812348046) (lf 11812348046)) (node (lf 9002857885867424759972) (lf 774706006990356510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 9150539925943575281722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566517) (lf 8707755023276515573828) (lf 8389566517) (lf 8389566517))) (node (node (lf 12617752730) (lf 900805696709787676) (lf 12617752730) (lf 12617752730)) (node (lf 68723570860061) (lf 1008923973939626070) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 15972810803) (lf 139103322218715) (lf 139103322218715)) (lf 139104664395965)) (node (node (lf 99517145063557) (lf 1135014320159031342) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115557171377) (lf 8265006121918684200988) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909316706469) (lf 999873890375827464) (lf 125909316706469) (lf 125909316706469)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221903) (lf 1117010364661170262) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634058124478226382986) (lf 9150611973642008690728) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203773452463) (lf 140753327095916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981059645284696068) (lf 123154967126112) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 2023615) (lf 954855489643642920) (lf 2023615) (lf 2023615)) (node (lf 16711950551) (lf 9371900862525073948744) (lf 16711950551) (lf 16711950551)) (node (lf 974935) (lf 1062958370958999622) (lf 974935) (lf 974935))) (node (node (lf 122606218076303) (lf 837756401438113822) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399665325) (lf 9150395792063801491480) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701855) (lf 107764152664132) (lf 69825498701855) (lf 69825498701855)) (lf 140204578824383)) (node (node (lf 15503532199) (lf 1116999922052169780) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 9298167905236374257692) (lf 1859779) (lf 1859779)) (node (lf 6912794663) (lf 90170288537626) (lf 6912794663) (lf 6912794663)) (lf 3277077))) (node (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416605737) (lf 1135032463510175844) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714439) (lf 9371783753541599313964) (lf 16040714439) (lf 16040714439)) (node (lf 893009) (lf 990876586591518746) (lf 893009) (lf 893009))) (node (node (lf 204809) (lf 810731505138958360) (lf 204809) (lf 204809)) (node (lf 12416622761) (lf 1026915282704957484) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 9150621013826612281444) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599019) (lf 9445804952201567518828) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362313753) (lf 878300894658461736) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808194401697964) (lf 8486258964412544385052) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 1112519964743286878) (lf 1843297) (lf 1843297)) (lf 70927023611969)) (node (node (lf 92919941079177) (lf 900827140743299136) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 9150359766565317345310) (lf 1630279) (lf 1630279)) (node (lf 843817) (lf 120957285662756) (lf 843817) (lf 843817)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 3288703013) (lf 1008916280780783688) (lf 3288703013) (lf 3288703013)) (node (lf 5436416069) (lf 9371720700947792756776) (lf 5436416069) (lf 5436416069)) (node (lf 15906726115) (lf 130854501072956) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598982) (lf 3383707) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1532083) (lf 810733704497758236) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 7084387492795500675124) (lf 14295916741) (lf 14295916741)) (node (lf 2056371) (lf 8191345257408394657840) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 711654512359882780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 1135012668878323776) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846119067) (lf 13289021510) (lf 16846119067) (lf 16846119067)) (lf 141304224768189)) (node (node (lf 88255274378863047984037892) (lf 954870334929666092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 7084360458003596869660) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 8707655911099364409352) (lf 15772475619) (lf 15772475619)) (lf 141303956119745))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 129754989961380) (lf 1026937276360065108) (lf 129754989961380) (lf 129754989961380)) (node (lf 1794253) (lf 9150485872852442087464) (lf 1794253) (lf 1794253)) (node (lf 1135037413930598604) (lf 14898937936) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 221203) (lf 95667176431662) (lf 221203) (lf 221203)) (node (lf 466967) (lf 963857191340261406) (lf 466967) (lf 466967)) (node (lf 14967038151) (lf 8265042170506912530496) (lf 14967038151) (lf 14967038151)) (node (lf 16980582645) (lf 999906875724660804) (lf 16980582645) (lf 16980582645))) (node (node (lf 14765490333) (lf 1008892087766876188) (lf 14765490333) (lf 14765490333)) (node (lf 35738221912093) (lf 1026943870007279712) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218701) (lf 17181335680) (lf 139103322218701) (lf 139103322218701)) (lf 9445872513900345000124)) (node (node (lf 125905692565637) (lf 878307492533633076) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 8265042150715703230492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134705543946405) (lf 84671925010446) (lf 134705543946405) (lf 134705543946405)) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410598) (lf 1026943873429831776) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695823) (lf 9372062974519473537064) (lf 1695823) (lf 1695823)) (node (lf 1144045712696787118) (lf 7231916388498450808846) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5838725143) (lf 126453502009446) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 1035920282936459304) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868569) (lf 9298167929425630068808) (lf 16711868569) (lf 16711868569)) (node (lf 2023639) (lf 8781650087062056714310) (lf 2023639) (lf 2023639))) (node (node (lf 855771350710796430) (lf 900827138461597726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021021) (lf 6862900449926877265948) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658223678075989245982) (lf 1062957276212330564) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 9445881521099733975230)) (node (node (lf 15503581351) (lf 1144021519816441908) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 9150620974244193681436) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143297191) (lf 108861986488346) (lf 131407143297191) (lf 131407143297191)) (lf 3244315))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524526737) (lf 1117019164512288870) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714383) (lf 8265042159511796252716) (lf 16040714383) (lf 16040714383)) (node (lf 1056817) (lf 8117450188125295378468) (lf 1056817) (lf 1056817))) (node (node (lf 1269787) (lf 900803497686532120) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 1008901983707070510) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 16577003528) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17114816731)) (node (node (lf 1297071879068287000) (lf 900812293779554344) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9298023808193998979228) (lf 6641602571436743295004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329681) (lf 90169080578056) (lf 70925010329681) (lf 70925010329681)) (lf 8658067553)) (node (node (lf 101716168319113) (lf 963877535526600768) (lf 101716168319113) (lf 101716168319113)) (node (lf 127007486189767) (lf 7379535385880762466334) (lf 127007486189767) (lf 127007486189767)) (node (lf 991333) (lf 140748495257636) (lf 991333) (lf 991333)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p33324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6417289c90a4605940bc87b914c61ef42a184a3026e2a1419186b70f06282c1b38353134e070c4f681950de20abc40587b711321c5c313862f079229c23deca631226114c22180930a8a04dc1b58a388f73244c4ea853d019e290a0bcc165012604dc4e489d911ee246c4ea8a850d6e2634172829908a6110c1918a4f134e06541578807101a1ef43dc885710aa295c0bc854494af148c04980910b1a139427784d902c2290c5148a5712ce1b5c24380df096a105424d4a4f82ca0d9c47b89d9150a1e0450549d991ee27240b280930122150453189d906d6282c7a7817512ce291e07183a502bd27660b289bd812604da0bcc4e91379059647b89471392246c4ea898d012602440b289d914c605e40b7817b1226259c50580e313fb0e5c0af49d989ca032c4894165928e114c22180930122151c2c6816112ce05ac48984ef137905860b082d502c9272647b891b13aa024c4e48139128e032c48984e514c6024c2c489fc93a31b6c7c249c991ee246c4ea8a43012604e40688946923723dc04989d9128e04e447b89d9128e2724514891b012604dc4e8837106c613bc2c68a851416244c3b58a89145a024c04883a502c928e60be8a0a94631b2c39f4a2d82e2259a4fcc7bb104d276609088f7139228a448d8a4308a6110c4fc89d90a8d27e647b89c91452246c521809313f227f60918de293f3149c53189d989de033448949d188a6110c0498139026e0dc42a249c98c1e26324e3c59b0b8127061c983189237246c4c688f709c226f63078a28923723dc53186d1053a1dfc7b68a8505ea0d9415c491785ea1b4447fc29d057123de47f88f7131a245c48189c90db2246c37583010f1626f248dc6bf0efe276248bc903095a112c012801909da10244e085fd13a2241c30489cc920f1b643608a59058e1baa481c6d90d8a0bec37548ff8db2263448186eb0d821b0c48384f109da23fa483c6d912061bac36086c30d7e263448d89070efe291a483c98d11ee1b6448186eb0d821afc3618023054a00440e4891b120e1a3c48b877f14e9245e25686d90c12245c2798a2d0ed228c41cc8f82922f033c3bf8916923728e452e8609143a13cc4e34907923628e452e8609120e287248dc91b0f0629d40be8f6709e61824516491b8886114c2a2802500220fd44fc8a01140a283c0cc85251cfe0f6c4fa890789e6033c7b3487d8f7a21f4345490391ee12b422989fd09ce13b4183830105920b1436c844b0126024448389031ece24243bb891b0dea3dc43af4903819e240a51ac17d14b927f61838301131a27f42718a350c1e293a52cc59b0bc9293e4fa817d143928d67be88fa93fb0064008830701160c044fe8a349013225c4044a3581223dda50bc2c9058a024c048815e93fb033c48189f892c31c043af490385920b14049809102e2057c4b048f78db2240c47b86ea938f033c484490793f2033c47d4903931a1b043628903138e273426d86091381240e36086c3131a240c26d84df11ff23fc51e8609142d23fe067890d0c1223fa481c6bf14b2240c3bf8a4e92071b0c51a84f1019e241a47bc301060e23dc26884e313fa241c0be8a4e91ef23dc18383011f12240c51a89f909ae05f451c48f785f60c1c18088f7137a271c26b817d13913e260678307060223ec48384d71efb1e2c484498d931a00640088f89130a13c427688b501163df27c4c6d90f161dfc4bd899106023e1e35f86ea9f0b0e6437a8f839ef61d7a7c0c36b02753dfe37a86a69efb02440594f7b88a6112c0498091004a008c00c80110ada3d340af4f798d9e0aea7bbc0b3114d3dd604981389ee7104c6814f7182be15b27b7c6f50e7608d439f4f6d94161e2c5314f6b81e60b7a7b4c29f0db61c0435342b7853a0ada15dc29d05753d9e48489170f0623ea7b2c2271c193d8e04880b69ec3227c42b42638dea1d72130c26105a6098a7afc18d03c53d7641887d790f21f5a15ac29d05693d6e14f86fb063d3d6614f83188b971b243a045c58dba076c2d085e28793171434885ca878b0f2416283c49eaf1b342e04f558f2e0e643af4f538606082a7a8c3bd076a0b7a43bc4bf081120be43b8813910220ba402c2d3078112de36b84b6849b093416088051112204a205c3d308153d3e5448a630eee282a106c1d70bcd081e10382c704193d3607180e10ada114c0164f4b812202a27a4c1df0b36178a7a3c091014e02a4044808701de0e841818f089e5710747954f45911e1ff27a1c3cb0b5600d41f04f4185ea0f0a79fc87910c93cf61e585b107c13cee1e585b100760f82401c03303de01a23dac7b510053ce630e84569e6f00ec1e583e103463cd641987f790e21fda799c5170d4d1ffe44887fe9e63091c04d4f2f81363c4e78987fe9e5b146c22b4f2b809601a2794c61b048a085a793c03b03d616bc0cf4f2585fe0f1a791c89710fd20de44788369e431fc444887c09e3f07f40444f1d81ee060278dc04d01353c361d286f51e1910d604d8435042d3c6644787c89e2f223c3ed4f158fba3c4e44887ca8fe722043f94f118a4a1ad43894f0f890e12ca786c6db0aca1e3c3af4f0b88f61982784c6dd03ae0b7a783c39f0e020c72782c47f01593c0e0d581bb00593c0636d865703be17a277fc5eb0c06316277ec1d70bc53bee26580e709fd3be61718325075d2d5e17182ed16ad) (ReplayFast.packedGroup 6 0x231c05b88e70f1e203470848c7812202dc46348fb86d2283a478c09301220e5c077815e8ff71fec500894f12111fee3fd88f111f51fee0be87fa918f2724465489f88a6024c22580910ae215ac26089fc87230e440498091016e235c44f89751512229c0b989f5142e0e5c1df815f06ce0d4c16c88bb118e097410788be9513298c4ba889f07221c1c229844301262a24269854502712a26229844b1ef60e642b54a63812602440b08a8892eb024405b83910e0e114c22188ab1253152c44e489f8722024405b88d70e0e114c049844b11961e0c4e4897502fa38443d28161114e137c2b54391812224a4730889f14fa0e44531858d012202dc7ba88aa94c702440b580b7114d0e4673a8453113e29f4225839114c60f1c1cc84d90ae9298e1c88e1105fa059244fce7513e90e4649480910722398244ec0931cb637621c8c79f0f2e1d8c73a8093012202dc4fa88eb11c6298c53e86d507221bbc355858f0e922274450889f112e224c40c8f6702761ef445588c7066e0c4614d810106213d9e19187130e2218b445d836706a222ac4638f4d824e39fe14d83109ceb024c04881610b22024449489a71cc302dc46549ed85920b140af49a7812602444f6492981223984708876b1252269c05b88ea925324a44fa4e619252024c04889f50b22058272dc1271c11296644f889c925329641d380930122050405b892894b3163452c8a8994fa27d604889f494fb024c0488a631cea050c7304a63812602440a2814b1cb529660498091134e05842c780b71c221dac4754a438a1a05340824a2d85aa0f1a509c0bf0209282e3e5882d912220b24eec093012227724fac0b7115d27b61cb83c70592057a4eec3a104ba0b640af49d5907622043e649d190d6223c4244827904e20a444d49c98126009401180110032112c048897502c215a41d2815f1e9a235c0be88a692eb22bc0ba88d692cf22bc0b888a6902f227c40b48f182ea23c24a7c17102fa258a494c139124b22ac4ba88ae922724a4497820f124923ce13688be9017075c2f243699016059422a844b088602440128019101a23cc27186c90a761384266840906d2244a39dc3951ecd0da636d86f507321cfc39d8f6704c60da4321865d03ae2962479c165101a0bf4405897b11e61b6c37a83991eaa16341e3828d1237293c45548f382ca20344058a1d147225ec479891b0eda277248dca4301a22752489c97b149e23ce4a3876d129d2036406880b02ca2874505876d142623cc36385ff140923ce786895b0dea1b6c47982c506061d7c48988fa91e7287450588f30c1627d2479c4ef11f623cc489c58d13d923ce27080250042114c26a849509de1bd436d845508861d7c4e482cd05a61a9c2cd8a630a8223ca406c80b02ca1e1c40686db0dea27444b384ef1226246c3af83a51459246e049858d1235298e37a873f14fa1cea4b3c6db13a2298c0eb896694fb190c11b8f6f0409259e5318a290db6112c0128019134e259c53e840909b205c44894a7d94b218045384a63945217d453e491b949e246a4e4c6f50db6115422589c8923704e44a3480d8eea1e1c0b28a1d1511202e0b2880b143a0b92405c16505fa202c363885712360dac73f8f6d101a298a7b6c6c708aa112c048802500321b6c37a83990ebe098c7b3865d03ae166c52c8877084e170439c8a4e9ecf0754140825c9cff24fc3c289469017246c0b2836900220d9401181cb05fa39fc102828d10163d3e36c8f869017202c4714e7f88aa112c16982db03aa075c32e8263101a3e1c531ca890ee6298a542c4bf0ad929a624e86a69497075412e491b82ca246c50ec6d913a30c147c349c98ebe1d6c4c2c3a30cb90b961728f6c923705944c28a630ee6246c544498582ca20343c3878514020bf41cc83c292bb0b4c162820a901b1e14406491b9eda0bf41cc83c1051a238a375c6d9060a1baa42bc6d90dd5202e3c288d682f3272442b416582ca1e1448d895d101605944c28179101a274426e8611143905e60b2895d02f127764ee80d11495264601180110f6e0aec1b081c6931b110c012801109a613741f7495d82ca024c4ae81390a822642407c39f13191eee3dd880e8eb71b6c37a875a92eb05b4465495d901625d44ae892094af15345274975901613bc0b2895d12e924ce3c3893292bb048c0498091149e16340b084e50022110c01284ef07de13642258019081237946df8ddf1bc237740a5841312b9293e0498995824604bc6f1480b82ca202c3b6860d132925ee2a0897a94730a741b282f50d960ae24bdc0931f0125d6308893691ef1b7452c48f3812602440b0893311f605ac4ad480b9016059436d891b0dea23cc2c68541134e3d5451c8787126605ac47d48f382ca246c049878711ee23cc4bd8399149e0f0c09d82f512e9293e479836b06ca25d24f6c093027227b251cc78712b527b60b5893293b302cc09c88aa9393227c44149c191ce1df446549918ef218344c849a7812602442b28160931b024c14f8701064125d64ba80cb1241246e0b288f70ef2264247bc60d02c9222e41288879112221a405c1650f0a202a43dc65704cd2156363873e901b1db4534480b8c1a26123fdc17312b50af614e82bc8f7b024c14f89c08f731fec43d888a8f6f0a7417a82b885cb1e140bcc7871401059604980230022263447b891b13aa)) (q (ReplayFast.packedGroup 6 0x3f2e2838f7c9f93174c1574fc7807a07f40424fc5808a02627cfc47708113d1e022824b01353c3e022809a9df711e402e80ac9df31c041cf831a9dbf091c78d4ed9829a290c730c003013129f60fc820105bd264623c805d014d25ee1218f1a912f090c04d489580a23d1a448c6df1df5223e17a8990910311fc7cf487f88f6398243bc21f1ec91d2623a887687bf0f2c1ef43e387960f8a1f2c3cb07c90f761e583dc87c30f2c1f044b38dae12ca3a3c6d71e1d1b8e36986e2896b1b5c25a46d58daa1d221fec6d50e8d0fe61e683f8855f0f341fe429985320aba1fdc3cd07f521d61c08ef890e30a7c53e48299db2118476f481f88f625ea40dc82910351fe640f87f88fcb207c3f247d9903e1f623e9c81f0fa520fe448883e801b224400647f191221fc2435c89710fd211644b88949033225c40c459990e216623d8c8810f6120ee440883a8f5f223c3d747ad911e1eb2421c88f10d5166643a85988873211421c4841908610e241fc84108711ebe41f8438801b1ebc00647b38f6600323d8c7b100191eb63d6800c9f7f024c04881609e3711b478d4f55807e0fc21f9c3d107e523ae1c788ea90171b7440542638db6098a7a4c6db1ea93d0e36e8f48841b1b74106411b8126046a08bc093022d0476049811c823f024c08f4f0588463d0a207c3d3081d101e1e98406814b02440524efd81223c12056c09101592d5e1778b5686430a7c190431f853e0c7a3b0c6db0ec11d7636d875c8233024c08c449587aa12521f7c3d107dd031e15180c68bcb1b742f245e98dba17a22f0c6dd0bc1259e36e8efc8bc71b742f145e78dba179a206c3d3081910261e984088b4b0f5c2d243ed87a20fb21fac3d107e90fc61e883f083230a840c840ab812202aa053c091014d132e36f84ca90f30f447df40a988fe02a234cc69912cd05963b1816490df21e44374fc38856021a7e0c82d0f813efe0208459095216fc1fa4fbd88ee115a7d6c5131f59277622c89dc950b11d45424fbb8876111c2a34fb9849e3d7a7dbc24f05bd3ed622c83d109460fd27d9c47f1f63095c32e4f23807e11641e884a3085a0fba408c05300aa0b7a3e3c067011f207c3e3408d811a003c047468b87a21164251804107dd0b062c887a8839b0b043458f23102107160e68015038902a6048805b04b202a27d7c15105bd3eb628886a69f5700a40628f6e9db33b64234846b1dd93ea609d8a9a95132be43068aca902b0b0441488148fd71e9c54487a88fbb22443ee47c58f8a1faa7d3cddb024e38627d2c1b5040d3e8e1ea84569f430f4402083f09e0f0a7c7834431807210cc21884990a660f7c432c86510f220c2444c6ff0ebd1ff644487fc9f3f1d4c12d865e863b0a7c1ce831c9f3b04940988de29f372c8458d876f16393e662c485309f2f0a7c18e4f958eaa15aa7c9c4890d4d3e460f88f2a90ff21fc3454f8f81c60e840af4f8d861a365a7c5c01d038d3e0e0928de0869b04941a647c590f21f123eac4591f0501b644887d480d701b4000806a9f130b541df4f8387a23e0c2a24f87895212847b64f85874a1d7a7c1c4a909423dba7c0c7a70f420c041df4f7d817e04223edc7db1113223c415485b9112216a7bdc1d504bd0c6e14f831a82ff05fc7bbc7db111e1f9a7bac30705bd269e3a889a69ee321443f6c81f0fd93dbe22b8f6d8c4a188c3534f6787a200fc21683f09db33b7c76c846f1da93b7e23284631dbd3bc60ab81369ceb00a422b4e618eb215c272dc7510cbd2a2635f874094fb1bec18d4a6388ae283e1eb86a694030bfc1df49fd8866284a4fac1f11b0d0d36186834c93bb128c2a349c990f21faa430c89110c1269e2c88570931b014405d497b8a1e1d442c7857092eb1b7c36d857492df10fc21d896b8dbe1b6c2b54967859e1a8c2f149638b163bc23f0c8790fc1258625f856a92b700fc04549558e3e1cac353495384ba198a4a7c43d0886252e15182a1005924a637487aa8ae721444348485086614ba2b7c573088e15ba492c44908a215b2484c6db073e25823afc6db0ebd0fce01f842d07e523ee182820a91d71bbc36a87670ca21d1a15cc29d05f20ae246fc09306330a7c18c48c78b5e3cda3e4c7c9111e1efa423c847087122fe416884a86330e7418c48a787320f0244ec8a712a91f0e44087c28ca709740ef865887230e447b188e7113a194c1b588c70789227644e8f630ca6237c45f88c7918e194c3c8889f14c5237e463839108a6110c494894a918f3d8c1c888e7113a3d8c329879d117f269c45748a792a6083c4ab489d9ec629f4453880d02de22742c688d6914f29f47b186530722229c44f88e706d61e441e248a79ec6194c1c8897b11cd20367b188aa8ca7231c406844b13ba115432f88a701260244463816108a6203422588fb0ad612fc077815f05a61b7c2f38652914f3d8c46546539ec6024c04888c702c2114c406844b11f615ac25f89dd121223ac45f88df114e194c26e898d1d2a233c20a8e8c921305f446b43698ec60da247dc091016e024c04888c702c20e44473859106d23842463c80d0722231c708890911f638441c884530896249453e8575012202dc26c8966924b0da44b54909918e38444068453089615c453e896312b61ddc4b748c7901a114c22588c70ae2298a463c093012202dc53189250b1e04e2406c3910122) (ReplayFast.packedGroup 6 0x14ba8a3c413220d451630b821aa287012c1fd5141810e02240718a7ca27f11fc7a546498856022c26f84088c8319042208648a27b077c2f1513b8a36046a0ecc02d1296076416f46f78dee1be422b51398142059a89bc00f003a072a89ac413090944ce1e8845908ad44c63798e7ea25f1ad42958712a25b0d8c1e1512b80ba11e47a551298dde0ff2893c3710571222e357877111161b8a892c6cb057117c62f88c3f187a17b461d45f18be2181c2fd8ce28be3339c2f88ce4a247187432251218dea1d7a88fc50f223b11ec22b511b9f5a1c842a24f0b8ea23c2a88cc3a50ec144062c99100a22f184c3838644a22b1124492856b074a1d72889c4510c85444602c8f509117222c1d7510f8b1e3fda831c03120c5443624e84a520b13ffe882848486170c2c28a811c9fef11ec7ff44a99fee1efa250c6210c3e12a425086a6a2171f4c428510982860262883c587090944160478850a207143c2b550f58ea215ba7b7cf6f055d41a687a842f08220f4470b8e011c2a360c70e83cd08c2012c018906321761efc70f8f19106e187483482af1bde17340c487ad017e376c7968e1b20ea3ecc6e251018e5a151287fc5bd04660fd48098642a1fb1f043df87f1106e067c2f582aea1f720ec42650f988fa15b287bc507107d43d633b8e169edf17c47954f3d87a63dba79ac03b0ffa3cf2793c189007616bc7938f3507c143ce28d8166a1e3187432f50d78d9e435a877c189033d43a60f790e8a1db0f8441988350fee023c0cf800500d143ae825855a9f2f1bec7cb50e9806616b48338f21033d411e79a819e88d711ac82350e7811e01a2872cfb721c7056c05350e18b361a9a86fc5190a2e42f286ec04d08da026286dc82d1e0943662618408a1af06f415b50d58ab612b42044f6f88ee3dba123c247013941ae08e906b0231225623c80570816225420450d380ae0f4c2158748a1a3126481390cf90ca4042866c24b1e35432e16c825ea19312fc2f1840ea18f02fc006c1890019431641888350fae023c06ac0d50006019a849c0bf2125409e01c9026a187211438847c58f8a060283fc14b0afa41fa860c51f0a3a42f285fc623094d42f62d985b90d4d42ee0258031083a418c85cc7bf106e3f2285bd01120ea1f4c43449fd8062011483187c10f7e1f7478c89fca16b128c21383eea16716342a250b18a0214ba84ec03f07a2116c7aa83ef0b66404c84e84a6a15f03ec07c82de94c7143c22e858d0a8e152c252849d0e4241645314fdf8a0e424c2be8f171fbd42b636385c2a15711bc3d750a984a602927dbc0a71f6e3d2a853c4950d4d429612c825b05bd428e02880af1f8d42860ad815d05bd3ede1d08fb6a13f00f402880af1e3d40462be9010a13b147c22b509b8a02115a84cc1af0059425e0f7806aa12b0b140b15093828a143408250918b261512847c4c305bd085e30d8216a11b11fc053508b80b2016c16f508988b641a2843c041087e147c28e8fd307e93ebe0aa8faea10b3ddc0c04ff58a0e050c7fa8104a10700740e450819e26027282fc3d320bd41fe83a818113921f3a83ecf1920e941ee01e8087011607f405b507980c20b7a83ac47120e927f60a189fd013141de05f80d4a0eb052c04c5073873a0c6a838c4b9092941be125809ca0db1874796c0931e5941ae1ce8870a0d316f481b506783de3caa832c04500cd418e07b8066a0c3411c3e544358486062421a40c98312087c0ce80c90f61417e30e8fbca0bb11c40a6809ca0b706a401643f988d6174c1fc50598c42187c35350578da20ada82ac64508ae1c1c2808532a0a7070c0e385bb11fd035e01380bd03860a9406b5051855e09042e6865c9fb3186c0c48fd8a09f3eb4353862108ad41363028b78a09720fc436504987a2116c22b50478c3620fa822c8f70cb9410e25d84949f43116c7d0503588e240d2820c027038d3e862de8fa0a07f0abc4ea8f1aa07311742dd85b5207140f628e86a6a077117431f8fa38e661c847d68fa30d4d40e67d6854b0a8e1c8453447c78f8e20f281bc61d0466190a81ac14d01313ed602085bd1f6940ce1f883ef08ae16cc2dc848b0a321a9a818c4152051400601f9000a05f1174816c72d0c7d40ae22d84290b7a3d52814c5af07c1409e24c83dea04b1d2c2535023808216f41fa50218f561ea437a8760873f0e7c3808760a03f166c2f1501d8f1a1cfa7a3c4731e8d3f262358fc8a03710ec2248642a0331c1c29950178c3a190a798c4731e6140563f084389f8307c421180691f820f7a809c6210c3e129e24f84a70d4d4046281852ea01316bc20a9008a01f20dc415500d898603ca805c5af08460f82804c3e10ba620ac41b82aea00f10ac044500588b616e432386c907e9400e364873e9fe33fc47fe4feb80723faa800c42900ae021a7ffc7510ad53ff605f8ffb8256041218ec70306393fe616f80ed81d203b40164ff79e3202627fac7e10f9e02627f9c6cd09553fc63ed8fd09fdf062410b4fed9056141c3d74feb8b563f42796c47b1e593fa6120809a9fcf015c0164fe5897e101a7f1c617107d3f867e083e09fbf217c2974fdd90220212798c0451e613f6e300860300d13f6612582169faf140c4234fd5831a00b2452c81b11493f4e2db85bf0d4d3f4624c83e49f9f1b042cd85c29f9b1d443d3400b9e2e141c082800b0f5d))) (q (q (ReplayFast.packedGroup 6 0xeec3de89e9041e0d5a187c30f06d229d450b8a790eca1da45388a5d120613c427189cd121a033c51e4a17861e059450b82fd07320f1c1878165142e0a3446d4a17861e0da453a87811409201e90989e882db05b44b2430f861e1eee048836d816e236a187c80713420c3c11988db051248e4917430f900e2684187836d140a1eec4e68323100e268490c923886db201c1abc35713410c3e40389a1061e28141abc28b11b50c3e1878381070e48f2187c8071342491c4e6830f12860db4710430fa492491c4e688071342490c41188451c420dbc1ab8a7513d20c3c0808965225e28f450b9180a487490c46d5249812637aa923c0931bd609a417183af104621144128887100e26840498e211bfe491c4a1835b06e627a453a830f0d6e1c4c2918138a48f0ab48e980d1019629c451e84eb121948e64c3860d120629c2403c21d08aa110c32188071bfe48e472b5245841e27a291cc023002208740e58093045238846f5862d14ea0dc40918942900f089c72b47bb864a48e21aec80f14f20d7453a86ef047a08ec191835106ae064c50289cd070e0e4417186b70532201c3dd8a59113644a43358710a4470a2c911524384d20a241d782eb130d49061b98541247f024c09d894306523e9a91ec9e9101e29e291dc6b1053148e619e89e906ba29d252bc4530886024c09b88ff12861b2c3688a569f1f024c0488f8ea46f1ac48e9523583fa071a909c093242548ce3b586ef0da948c61cd865ea45f008c008922f0462072a917c0230022072c8e181c886bb024c1ae8f5a843329641fe41098432085421b8009021148b64228884a10311cc8408fd891e3024c048816108a6112c478879d0f2215aa915c7310a9548a616c8266a44f1bcc36a522585ee1b3c0dc82baa4470d8411e52218de6155c36a521f872e0f0a3fdcfbf0ff5487617d88fea4370bec36282b6a0a311b482849339266251a90cc45508860bdc0d8823f056e1b3c365863ea42f22d430688e2a42b1cbc3224f219e420192909c39b1eb1484639c8644a41f236446b802c914f0c043ca88a6a41b1b0437551eda3da156a905c3670789482601e82b103fe070a794c1891e51480639492008e6f1cdc35352078986177c16f519d88e24672902c6a71eda0f5c88f4f1d825e3c72901c3030405480638e86a6a3ff02ec89551fd85f20ad27f2c4751fc9472625f91c8a3f71534270854aa3f3113c01651f784ae44aa254c6c50571019e2548066a27f095c89f51f5808a418a7c5c00f1f1547ce00e85c50815419e0199066a3e3015c20551ef8b3617828f6c8730fa6026285cc5070286041a795c04b083a42e479547e38fc604163da821a812f050c0c187e90fce1f7478c809d012e10cc0018104a3d707dc0c681c2a3d316ec2da86a6a22710fc88951e78296464a8f2c47f00ba17642054f6f806a212c424884d105a20dc3e18f6f07c139d6049851f062e39d21fdc46d07f5478e30e845d223e222422b5051809a3c6441b9051013545660e381c5031e0acc3534ffb8a0e3fea86ac50310863c642be90750296010c86a43fb906e3c6402683fb013212b48ac51e180960aba296c3df10ca14b28efc51b098a477606284948e930f4c2138748a3b701748ecc3d30e91475e3978640a3ab0edc0fd8296a203143c3a3c45d2201037e06f8746a3a70ba4371507980be41e28e8c07d239f0c0c8e591cd85b2082a8e5c07d060603f28e4c50f08ea15aa8e3c04508ce3ffe7ff80669123224427a51c58096105c03351c3851208f2660c5ff198147064278484a37f0e5c0b182c907853ef61e98fbca37b017423c8408a3770bfc1e14e759cea04728dcc42707d946de2108484a107003c84151b58c0601aa8d9cf45042946c622c83f4a35f01fc61d5073823a41cc08c51ad8286040a805c03b201546ae01381c8a3531ca43998e56a34f0c9c58351a5807e0fd28d1c46d07f546865478a9f019e2a9a8cfc467090946760a68fc4a33717b4593519996462cbc1ed8b3ea32f1abc371516b9fa6319602083f497070cfc1a28333193d2dfe6328c3f16fe0c945c14c3f98ca0ca41978c66987b45ac61f85f3187946561199122a3270114254806897ff05341868bfe98cb2e04632833b18dd31d68c98c7b18da0c9463a5193a32631bc1988c66a3270cac19e8c64a31b00d47f0918ca3230394070802ca31f22fc242518d884200d4033518b88ce026a8c4c60d15b945ce8af91731b4d3b6678b8f1908e23b628c3c7e1109d06960f582ab03494616022804d1b0d460e075802ca3031b4415d517f81d200b28bec6ef22521c4c8bdc845114145e62a98746a2ef119c04e5175809a11b404f517388461074758515f883e10642128da499b333643018c38996b0d241978cb49877457c61d517188a210fc31f516f8f76226a8b6c817112545ae30685f719cd45a62fa860b0c1e31628b3c451088e459636e86db0cb1458e02280689f8300d47e04d498b5616b46a45161a0ba290e78a8a42a2bf182c307860118ad4576408808a987730ec301860d19c930ee61f85ff1875456e265840109fd45660a0856ca2af451c2099155909620b4813515389863c228a8c4d10811153e02682ae8a93152421f854ea29f0e8412f49fd824627f28a6cf3f0a690fee02683faa29700fc21488949ffb141c7fe453390ca14ca8a4c3df10ca) (ReplayFast.packedGroup 6 0x1b1c2e350d187c222fe45f8942a19302bc7a5471f80761c7a0d2c0370349402601d90089feb049c7fa4ff180723fc221ac21f086942061259080987f11c48f34b83970630fa85cc461228d42d6210918c8c93015c3244fdf824e3f7a859c4752191424e09390b8987b45a461e507d85ea44b2818c3a12271166601d9030879f0f3c2cc4fd180723f42174c2e9247541de01e91ea8a9f11b42a75071871a489a823c38d2261408e28b90709f9704ac7e54fd585f246027e4c6cb224d3f0e22486449f4f1ce422e82350c892d5678a810a8efb2d4c590877d16a93e7622e92108f5b1eb43df80689f1f23fc0e24f4d917e0f8278fc2f5078d399e39c8a1694f3140c2ad49d193a2157253ac6cf0b8126164c2865894e300f491a4a6d90560f824b3c59b12cd29762c3852e94af10a47aa4a538a2642f2523d155220d28f6230841b23c128d622e8739142e058c510c50f2165285e28a81350a99283e09790d0940b00f478f49e9a15e022a4e6c0571f8526f633091870fb126be23a84569343104c79d4987888e029a4b2c53708ad250e2318579090919862318660922f011483a490d8a0614c2389c87d11261c4a478c3d5141d237e4e48f1c91b7011421190628fb3048c84940d58b0e108401a849901ee04bc2b9808f0fb2035244fc12320ed223e02e874891170f3428184690f5d21ee2b2875e904b41f4424480f8a5e118c79f91c0900f11c486a47fb88b6408a3ddc03f08520fba18ec4592169045608a831c8e3f411c1f046b183d2087c0228033086a01a2330c5810909196e0a584710afa140c8f6465388ce441a21ac7bf1e321f043ff84348b87439c41a43eb883a3f221c7c051015e44fa1b7c47508f617821b6c6610892196a1aec3d300c23f521abc5c708b6170a194c4c10ad90c3e1f585c108ba12aa170c6f10e2509c635986f10c521c42136cf9d1f4d098636882b882db1b44447416983360a62058c093061e1d8c0588a7502d20c8c7ad89e902da2684193832d140a27343cd8261122e449453888a3147a243444382f3232d05b60b48323016229d4187876302da28143cd8a7104c2228c443860d130e486491b89cc84c3024c0588a7502d20c8c7ad82e113d105b60588a7502d20c8c0498f5b13d20c944e69125121a28d404980b114ea05a41918f5b13d20ca4920894282d302c453a830f0ec602441388a0504c205a453c880f0f1a27a4538826d05de209444386e30d6218342f989cd130e29b41b781d71342083c4d783a310f505a618780b114ea098438f8271140a024c0b489e906be0c844a1839d02d905a61388a05070e0c3c13087630126024413686f31042205c52c9131244e0ff42a8864b06ae26bc0a28965074248a40b443578de60c3c3b18271140a0e1c130826d1042296432883fc84c31eec1388a0504d209844108a59104a221c04980b114ea3d6c4f48381061e1d8c91f87290b2629741ab8a790f1a29c417786e30d6218344e6898705ee23fa1abc30f0ec6489c2a885571f7e2592138c0b114ea0c3c048879d0f22297453c827113d20e341ab82e111e2227c45089651032155c89881431ccd0d5e187809107760db2138c09306aa3d6a136c38104e229741ab80b114ea05ec1ae8943135e0dcc13689a086af02c453a830f0ec60e0443a8271139a29741b8817b1285098604980b114ea3d6c4f4830f0ec60e041d7827105de0bb4538826112190b860588a75061e1d8c3ce879111e2297453c8965071a4882058c30f0ec602c41ab8a050f2a29c43558653071e226444386e323a60b8417982f10be6182c4e6890d130e29b451081d701063d4c1dd8a568ca702c440789e906460cdc4de8942871f02c41878357140a1e5453886ab0f2e297440789e90de21d8c04987130e22148c294862d128626841b3813a86af0d5c52e838f02fa24321c7c35714ba02c4049809102ea291c4b2435d82fa05d44868f8f12c90d5e058880f13d20e04195830f0ec61e4c1c7827114e2209435582bf910e1b8a130ca5d09e628842418e1681630d5c50280b1135e0984191832b100d09861ab8707061e1e9c05889af14f20d5c50283870dde0c3c3b180910b220e3c7df896504e2208452c83fd2466192c2ac826114a609a426684d7147a222c5384271861e0e3c3b180910ca502c653c8357140a0e1c1878763012209c415f80b1071e0d74329c3af04d20db21c7c2ef05da29c4278890c857f0d0432989a081630c3c1ab87070f4a29745028a790dde1d8c05882bf05da243427584df147a294c78891791ec2224a058ca5d04e20d5c502838f04d2236c048817d016201f4486465386460cf490c89cc871f0c3c1ab87070f4a297453c8a05070e1d8c1c78a3d0ff60ebc0ba86528ff729e41ab8a05070e1bbc18787631042208c52c884524663c442ab865386460cac4b288df13d10e3e229844b09a213ac2b587fa84e3261c329894306ae281413882eb14f20e1c1878763137a0c8c1c7465386ae281413882eb14f20e1c187876306860e3e1d7835d90422964475435786ba0d5c4d7435d872a0d7414288da86bb115422580910ca609821abca790dde1c1c187876308aa110c1c7863f11d6228440c884506ae285c1c8826f11b626841ae9223047a0d9c4f489cd0646250c35b8f4d0e25285e1878287077626843de924486af0c3c4c382730722)) (q (ReplayFast.packedGroup 6 0x94c7f78dd71bfa37d46898d1108ca186c85790151bf2438c5318a7d011a261c09b4fefa192014405780a7028209041c78fef243d4c96057842b00f54c7e23284631ca13fbe93e883310561ed478b8fef086e284a95ec67d1cb1487e98f93268ffb0f2c1c7845f08fa1ff46eb8dfd1bf247ee30d90148ffb1ff401d927d0b5e20cc3fb92bd1fb51ff61c7844923f609047d385af0ff947ee23e844900a202bc05281630592038c7d3813723f6079487351fb811a47ec396921f05291ff601d83e10ffa4c927edc051015e094c7ed80a4a64f085c6f453258312085c79b82ab1c3d4c8e36f84f8946b1ce422e8a1709c24c624c3c051015e11f405390e325ee0e3c048845d0a1e261c2c68a35010a133c00b856b08ae18843ae53218f4e13b43d149878e72117402880f909d24a0451a8986a63f1ff493e52f7846a4bda98ec5930e5a1e9a98dc39701c6058a39bc6dd0e6d4b7e96f927ca6331ce41e753178c062b527edc39705291cde34c90ae8e4b1c9439b49638b0e258a10dcbc30be62f12083c7cb0f9a20b43e18fdb07c1040e0818107001210dc10d53158bd6153a8dac0f723694c4e879811ca623127424a4359838a41041ac530f8a1e2a127fdc1fb03ea0b7a730c1431cc23fea986c353023d4c2e1558ba0a26b118489a41d983b2077416f530985b6099a983c15305bd4c1611a91d6a6074bbc32e470d88a2153229ac70d0a69019e2388066a603171c80b52ff8e72117432350a9a15e3ebc85452fda5e20a4414b83951ea246ea97dc3990cbd4be61278253215d4bbe12892eea5ef0eec14b52f5a2624bce1908376a5e30a7415081c2a5df095416f52ab853a4aaa976d0a11f7301740fa85df1f714bae2c88ff6a5d30c348a2800902054b9e1dd828ea5cb13047fb52e381c603f23bbc7431f361dc43bb8b40a4d3107c9344db3884610546d952e18a42115a96fc7fd042d4b763838376a44308c491052db88e21eba96cc4231b754b5e118828e81b320c43eb80d8a5ab1b3c15c52d380ae10327f6cfed204d4b4683c84c9081d019e0228066a59f1b6c1b652cd80ae02121acc35902394b2e890865ea5931b6436d87a8a58f11dc3d587a70dd21d4c903d0790812481c20552c5a0f24762961c33d15d14b0681e811ea57f147c35352bd83ca43ba95dc2550ea60db27c2c3d31f7a197c88f85131f0929a62528a689f331c247cc43cf8a2a04d42a5418b83160f3a06bc01301ad24362be890ca573075447d52458a36491295bc38103990d561c9835510e14ad67d78efaa5673c5c50950f587ae063c01646198b2243d2285c6190a161eba958c515023d4abe36385c8a55b0ac418452ab85ea0b7a38fc5af0e3d3fc62838ff0a29f017423c840b2256077c8a752a9a04e219493352a7895a050453c52678a0e126493348399fc620e2952c79104c54a8e39887aaa5430e541e0529f83de43ba94ec03501ee0aac096929d1e6d20be04790628c630f844178630a1b7436c3e0529d8012034a0bfc14502fe1f62862c03501ee409c24c812f21894a6e2569142a533140c7f152058e3a1ca4902514da04e1264097914d10614a5e2a2929589a21e82949c5df081d47b6092830d23d94a463e0882d20154a3e25c8ff6a51b1d54382528b804e072a944c48703994a1e2c987aaa4a349ec9285271a15e021292ac2d905a6063492a4f359e6a49c2825c50d20964972793c21f1e4d432e16a90caa50b03040165283853a0a840e4528189de13a42a2527f8b0e3a7a160c751058149f601d90289d4f19bc753527b8cee49e63408e0ca4ef07fc0fb82dea4eb1984705527381c60b7a938c617044e3fba2b4c5690f4949be01381c2a4db096c77d523d88f248f2935c41f082a35aa509c123142549a620a8d68a4cf049c297526584b6057477e5263875a160c0c152618562070a92fc0c1023d49760a2850d0ab5405628690150fb1496e09784992021496628a811aa1d7140c2be90eaa29f26448a7912aa4af04d42a4525582c604340165253883e494a6d7c415084636ba929c4151c61494672086791c0d493e3ec8de0a49b0eac0c1524b8122014401e894aa3f7111c21d91faa493094c0558397052542660e09098a083004c8205247853a0a840e550c980a24322871c05921c549160ab8efd0036047a921c3d3085e2342920c43f08a2191291fc253015548f636e86df00ba103a03dc07b011948ee81387db1ff948e611a87390c8148d62b2856909f1439e2d781890e3d225636e840e80f702bc8958253132211e41c780510402225403d840b08121a640778f08912b0804057912b04a6093c4c8847907a60e3c02880911296225489c840f0dba171487342178312085a827c45d209d48ce22e863f08a215127e1c43b1f853dbe0258f6ea45f11f412b861d1cb548a67a68660a44f108c6db50ab8a06186c855522381ee418c00180d2a44307ec8bf5219a14603ec87252118402439623e8051015e43928f6c50d028a041a8f5c2a3053e04724b1c58112c5054605381511f6d479e2bf8484a3a72a7c90d8aaea38307fc042503d8a3e40f28c6c6cb11fd460623e80aca2ff0ac40e251798d9e0ada8b4c68f0d36171a8aacbb10c1a2daa8a3c49d0a9944e636f80ef05bd44c61bb810f06fd44b63979120a24f3d441475125a3760a5a873c051012229f403d917ea1ab) (q (ReplayFast.packedGroup 6 0x228c42d84b484ff013c67e858104fe1fa478e81451a1909fe16782cd05860b443ee87d9042d061e2c08d1521aa34ac881894310962134428886100da1f0c3f69141025e00c407b90631e3a488c48681870096050419e87071a3e09fc68c5141809e33f2892cd1f1a663cd451e8d390b9a43fe12b847f0c3a1972681c04f0832340a13fc29f053a264477d827f050a0dda86ac04f053e0a8c28a90d5023e04840a090ff2207013c2128cfca1ff160467e80f70302272442786609fcf0a8415183d31fcd43e6230841b0096441c42687c320c5439607b8425238d2eee5dd83311751438e35b82e09feb02fc7fa50d58a2a47aa3e2c7c500d5432602e8479247a07d40fd90a10fc542a613f8efaa147010418e509f8b3e178a807c6cf0d4d3f7e0978e269f7712ec795420d841a47bc2e281c69f6f111c2a64f3b877a1eaa79bd00f07d5036606c83de9e6b013c33790bb1b113cae06293109daf116c87f4d278a36055c87c4d23818a408a5e9c5930e5a1174919910d0c7d294e1dd92a2946b117498c49878946164c396874724661444529494b89461d1a463c72d0c810fae02583ea8fc702b414180a68e6f05143ec850d118d18c61558ba28b6328848118724871f431471e41f98a0e049c7cc41e7806607bc79540879e7620c43eb85b1045e4a72027c04f010e0e3c69e40878cde34a4027c04f00a20e3c04881e7010e18546b140af8cee3b82043c63103ce021c01f8051015e0e3c2168e5124220222043c631007e079c02880af071e07e42168f231bd202240438e4b017e080407c8fdf1f6e125c21d83ee849f093c3ec41f98c6200fc02880af085a0224043820103f242a2318c38f009e38b40f3c04f00a202440f38d1d0c2b0f4401f894a84a719bc760424fa4ba1f9443941e78cde02bc30a914b007e1994028838f1c8238c422d85d303ce3d2c052847d1c7e10b479183f12282021c1f78e3d23de0554272812f0afa04e45e941e7815e01441278253007e10b40f346158cde013c71242ad8c0606720f3d0af010d068e1138df08333265c0cc89a281a700dc09682ab01a5062e2868129061a062430d82250fc63df203dc2ab0345013e0c5807b009e0e3c721818b00f6013c1c782ac80f7104484f8d111a2602bc0f3912b25f201ea232c22925d1013e332804f031639046fd8d331a6a428c97c803d2146427c232804f1a6a34cc1e58051015e02447a580a5088a11f47278a0f09de13a407d861b1c923eec80a92551f5e379a285c41f082a3b5a284c47d21c5062e1c7818b1c860e3c0c582ad809e092633b8e548317013c0c586651c81062e20f804f031611f486482410cde3cd4720418b809e19bc6918d271c7e39045078f3b10661ed441586150b6211bc01d83cb03123cd4113850b0f5e45143278f370cce18c4284833103160ab438942179a1e343416f415187ae10f4227864521aa190a027c2492192094c12780af042e013c208909f03ce344c68890af00f5013e10b8151009e07f41008d131a224392027c051015e0924053815102ae085c0a0804f0dbe1b6c6898d0f213e428c91d84ef220634b2027c0af049243241278253042e013c10e921f00a2029c0a881570282024490c90af1bae023491d8df7130e28d20a8c217049243241298051015e029c39b81fd0402344c688815122491cde10b804f043a487c940821704924324129824f071e37f469e8736a50309248648253042e013c10e921f049e19bc6fa8d290e6d487e68891fb807a4bc2892c3cb071e058c07190a31bfa37d46fc8dd7263e47ea804c66f22493fbe869925294c7089470a4a35826e298a10bc217071e28d48928e42946b402410b824921920a04100819304a6013c10e83d900a202bc6948d251fde28d2804c217071e390c8048217224b19b47225009842e02bc02792f7146b089470b4217832609248648253009e08741ec8051015e0e3c10b820105023f6c3378d3d1a7228d47f7c151260a1cbc912916925e53f6e33792bc946b089470f48c78fba21b42ae47fd844a3462124c47924a611f4027821d071e092472188c70cda3f0c3968e44849311e4929847d009e08741c78fc30cde092439692bc8e6f42bc8514217809e02bc1c7866f044a387c97b92bc809f013c2088051071e085c864824f04a6494c99287370815085e027847924a5079e6fa84131be5013e1c7804f03ce00f40fe823325e21ff410b92188ffb092433788c683cf013c02880af0ffa37d46fb81e70b0e11f495480a702ae375a3fec04f00a202bc1c787fd2192029c1208141146a055c96f8e4b204e48ec41987b5264d28d696f82488ffb013c23e87fd118f38fc5078e3c8ffb0e3c027847d0cde09267258a0f1ca1079e6fb8a0f1bf1013e02880af071e013c851803d03fa08cc97880f901f6079c7db82179a5219bc69e41e7a13e428c274823303fa1174057844725021d1c39c8fdb2249013e1c7804f1bfa19bc6fa41cd8cde37f2027c7fd015e0e3c02790c90482093c12981891fde4b7c69e8d39215e023451a88c6809f0e3c22f847908fa013c1c7921e809f06241e58d231c86349c7188e3f0c36402493e85af21ce174c0f3804f106620ac79b81ed03161ed428587af055a085c28482490399487e0c484491f4e19bc463ce1f0556231a7f7c1e50e3d1ff61e580af071e02443fe90c9049e) (ReplayFast.packedGroup 6 0x42ba12dc25b1df90d0e9489162867f0cfc1a1834b068a32921a1c33f18f60d24633433f867e0d0c19d8c6c84e31e0419583af104e09c238cc6f10e2245b473f47158e2a1a1438c4ca38cae3d0a64fc29d05ee0b7a647c39702cd322e3c6875a86670ccc1968347068a2eca199c333173a0d2c6514333866a0ccc5d34c89868e0cd464f4bf9888e11243824bf39eca37b25f8cbf119122fcc2ac8c8e97e3322c5f8855317f1322e2aa8557191548ce19383410672328a915c057085200fc800808909a6259c9694825904a1982911c3d10b66413a832c0f720c91eb61e6804b08361eb290fc03f0852015c0455085828a4212150c0410541438e19890e282a30f440a84daf883e36ba8eac23123a911ae1e6846a9e53087c79451418b6a4502795c5111e553eee28e8fbaa063038c8185159a506456290cc6fd08ad484609b8546a40b03dc7e25161848645828fdc74b0cb147ae2128942a38f146c0ab89a6a36f0114125918aa07f01343a8847b0cbe196412085cd207d42163ec8581024603dc842519f8a9e17ac1f05181883e385a72dc84b1cb621228a8c14316c5452e1f088650a6145262fb8a3ca283063c68cc5d91a31444689f80a922213ffe230841b1ffd44964c2825ca22f19644c28888875b0eb471051038bee153a123c473048d3dbe20b8f6e93ab27548d150f38026006c04450d5803a0054044509d8f0e4272664c76d0eea1d9c66450b38742099284ec78119f5424e14082fd254141fe711804d1b8d40ce2d585af1bf53f16097907e9e2b05347fe8f1521b93e1e1e8800f003240ca7b9d0d301653dc628d89a69cc304fc89d49af8a36024c1e989ae9cb71f7478c8e609acf024c84e4d458b1e143c7fb87510972481494b4d438e92003c18e4d3982ae15c2699c5170a32114423d87512246190c32c872721c134be7c38d0c9a3b1cbc8914cf580a246022d0c1db0b4217925d4c14321b92e0e7e1865e96ff2dfc5c18ba9173a0c9c5cf4ba986720cb45d44ba39a3a2e8a663ccc71a5e330c3ba8cf49a5f1dcc3c58cca998f1e1c3c2876d198d039607180e5014d34ae3b28b1e9a3f1ddc5a24d1d865a0d145d64d198c3e169268ac4e722a134361e88459223d341e7a583a1014d33f601e81c705ee49dc4089284980311743969122934f11ec4d34bef892203ac0634b5f8b2648aa569cad304ea2b32583c00b1aad2aee1cc83930e092ae602e847908152ade7a691b6952320dc2a74a4788f6396a4c6c61d08ba447a4acc04f24a10a8616782c318020a84119820a916317cc3068ade85430a8414e85bd0391099e16782c30542099a451c7cd0f8622762128802908f1d843d047fd88fe1ff477e48399ee2060a3fec98d015510ce2c38039148e126421991488d4711848ab44398752266a133c29d0416070a108d1170a61061e20d9062813b2c1c5868331163d002e340800b21a9025e0c4807b806e01ea005c1871a2a0b34168829f053a20e407f815f1a0e119c0a182670016117404e82350e720df41bb8121074e0eec69f858b012e060c12087e7113a3c64351409d81fe0a7c68c830d024a04dc5af400b9a0634440a1846701fe0a7c6958587024e002c04e830d1a3208d409c8b5c813b2fbc5af82350275002e2838143053e1ff4005909312b21f843e7843904220272005c21d0a0e049c0a1829f053a084c107800b012e217c1d392dd0a61099e683814308ce0b3416882cf01fe057c14f80b319fa22c455d8fc5061a1f4c68c8235156e084c1078ab904ce18747ce8d2b0a0e211a41ccd15030e228c41c8141053e0a8c6838d0d0296047c28d8d2e9073341c6868d2b08ce2a44097813f046a20e468e8fc521ba440c68f4d1d8b0e1f3c78c89c910923c7432991030832347a41cc0931a0e119c16682d1053e0a8c0b38d2f023e10fc35187cb10c2243438392408d471a8c34a809d1f8a02641258cfd008634e441c861526012a4616682d1053e0a8c08b90f323d5252e07e84f89147061c16682d1053e0a8c6998515023e05040b38d67114634745488d430ce6252c6a24a91859a0b3c13382c305a234e41258f23016603f467e80f71521228e7b98d1f2166119c69c824b013a228c881d0d319f93dce7b990b38cde350a7b9c413007243743e58f19105a3dca6b3c515012618745fd847b226634746b38d1f1a0e00e430e905110563dce42483df233e125c2c587471a7d359e9348d1c9a670b3c16682c305a2085a681c23310713006150829d0b7a072a451c03508420114083483983fa47ea0c3cd15030e20e4451805d0e9234ba451c8a3084a340c451cd1f22823cd40258d2f1a72418c12b87bf106e449451e867b0b9a3c2c69f4839830e345402788391146347c67e804b20c61efc41b86772249228e4518d010836354a451c4211ee520e6451804f1a5e20e469580d519f920e641c86771abd228e69788a321a92fee22e905e9147143c048805d0d460b3c22e905f216520e602e86a3059e42cc917867d1acd09fe3a885910f4d061e68a818704fe0b34168855102c6013c6868cfd0a1a05142c084630aa21a7c1668d2b1146347c79a8d3904ae11fc5fd875f079a197c1b6861d0b9a34cc41c8a3c97f70a7c2c98c0117f60c341078d1917e608d486ac6771a65228e2a8869f059a264477d8257050a1d8469c86651a6619cc98e8d3e90b7))))) (q (q (q (ReplayFast.packedGroup 6 0x114c2a651899f5a462297ed2ab0dba17c297bc2f901fa00541b183650a923f541b0803d25ee4be60fb9334a5ef00541b183650a923f5401e836109a6127427584e925f2111c229844d0a2a031c82d92f6a5f300541b183650a9213a4275849d09a63f5403c8361069e152c97c811d004e29c492852f9888610ec01e801506c2031c8bd92f79f1643d42048fb6a2f710f4221905b807a01cc82d46d5a2f61b526a3c0b700de02b2599cab305752cbe5f780c7091a13d2559c03d1f1602224a3c6d90dbe2afc6a38d791566251a589ce3d16231a047044ae59b0207bc6f64ac7965e4be2560c12b1c992ace5598ac102022aac3bd8ab095832c5c3bd8b1295672b043bd8ac6928f2abc58a8101158919ae44c8893110e205c335904716a62b9498c8b348cd72c54568931916210e2e5588aa115660e3438c431188b60fd203cc01506ca0d84320401585f2005403c82d3077d0afe1c5831084c30afc44c40b1866e0b8203cc2f925ee19ac5998c59026e005413082f9040a3d4c03c8073010606e40d4908d016218144a48947005902c64a280b10059423649b893900590986599813718b219ac99d82d7211a098417c93450d9e4bf48bc5345987628e43dc801509de1e841e252fd8f720a740dc931111ee166c97e5343954e1abc55740a580a202929a0c26b15314cfe5d88be3066a2e3299ec6af0d6a2f8a99bca5920e12dd65ba85ff16f12f6e3018bdaa6330bc48cb53018bca4bf697e85e2a09b2abc2ff8aac97af1dec3b48be4975b2eb499b8bd6978341345e045fb8bf64c62826d3010c124132980cbdb0c222dd2599d33b072e0054980826116661104228811b1f920f14848813ea65f2bbc57c860515ed2d265a48b510c0a2caa989c80b19c52cce3dc801516663f2415c83c50d8a1e8400a8b33078a164c09f4fb78bca17c2673c5150a8931565558a970aae2aca5e0cc5517812cce846930126760e5c08d8447022e006c17c88ff0d9e1b143488a390f72005432f83c50f4213bc26c8ce68cd74cec1cb908d0f72005498082f902422ccc1e2879f0cd6045c08d88ff09b2006c22384510d221b3c277865f19cf10242f48ce399ce338a335cb33002a0f143ce908d0f72098417c812104da1c34622865f0cd640bc86b845d0c89311621d8fb68cd7311498981251bd219ac6ec53139c0219ac70f4c45a6263872599c015078a1ee451c82f911fe1b143d04b2f82422cbc5994b3d988a14ac6284ac9887610fc2b84abfa65e2cf45648553157d2cf62aa855716794cee17c8015077d423600a82f9072a0efa12fc25d211a097a99cc39702c507761ca81dd2555316617c8c58a66f0cd45c4529380c211dc94953298ef24ca299ac18d038d4cce71e8e4d0cf63922386c4410e194cc67c18e1681bf156406f532f968a2cdc2ac8ac0a65b1b64995c6db0f412f66994877f0ece2f62994cbe30f0a2f5a992cbbd178e14945df401585f2005497bc6c511fd46be1e885c0802b0be497b801511fe03f436791aea63b0d742f14921928e18344905311a62218342f98b76a6232de42fb8bdea3fb0e5c98e45fb8bf617e43088b768bf72db42fd8bc2975f2eac2fc8baea313125438286a68f731b6c1cc92aa802b4c948fe92f7052200540de9189262107ce17881f30f721b8a993c3d30bc94c9698892f711624c7e1ca86dd03be4aaa5a6c5f716994c76950815ea6332f145bc85fd17bd4c4600a82b90d9e2d1a00ac01525ef4bdc8fe52fd88ee197c22890431ed9339e2f586010bfe339a97bc1fd19cb0be407e40158b4e098417c8ce524ba005494ec3f301f9497617c907f80fe03f267bc5a70bfe4a7200ac2f911fe1a442d380151dfe339407e842b0bca0b4c02791bb0bc213bc51c87a10ea247f41198411262233dc2d58e251b8e41fc4124cf79c82374492e8e36802b47f467b801525ed33de8fe85a7038e063467b91bb05ae4bf2958c13f256204da989c1251bcd4c4671485ab1c9d33de14e8f510d1a0ae2672c5a7187531565b68607178917c662a85f098b323fc34980c698af16ac7134c5598aa17bc304860518b1315662a85f90bfa315a62acc550c2233da671cce30bea182c67b4ce399ca17cc67152a1a626045a94ec98f0c0629ca77fd29d1dfe4a8467b4d1b8a5614a451d4b2f8a5614a45974bd18c8a17025e7cd350cca34f25b2cd2d0262346a5b0cb6116ca2f3c2ac8bd896cb155c2aa8bd096c32d8c5b0855316c94c0617c839311fe1a3c18d52f996662aac2928aa696672ac4599852716854bde17c88ff01fa1b3c53850b383aa028485952f387f61efa1abc35707dd4ba63128456a5c3000441252df825e42da96ec4cd0f414aa64a1884b10c204bc80850e783de108c87340678296019a123c14b048d427e233882b10263c6441b884d21ba468c2aa84849fcb183454c4f8788ea1d242138f8700c2427c7f2529f879642aa79cc09108fe3ce2861d0c311093036019806497fb00cc94f45a397fa1944606419180560644350869b0b464b82951c56502c54a862fb8c56a53b18342f985ff18a94a6e0a69192a52f119c72d8652a52320dc94d5283a1ba442c89a52818c3a11ec824526988b61eea92ec04d1049495628d8a849fff012c7ff523b9eda34327b2c45120a139fe24b889e98f7108c5074c6d88464312633c4a51441209e046808900aa) (ReplayFast.packedGroup 6 0x2e6a57ec20f16d109860808af30f2e1d8c2728079002a0d8c1b2832304c22de45bb8b6f16fa2dec3578afc84c304043cb876309ca01e400a836306ca0c8c59a933d179609845e64b358c1a2f7c5f18afd17c9040608086ad002a0eec2c982791c11168e00a836506460e3437982bf208e41c41fe80ff0aa24ce42d1931f0c9a302a559c6f3102e296415f904720e22acc6034af78c1a32da130c0150ec60c8c17886ab04c20b82080caf30f2e1d8c2728079002a0d3c1b28323020231246268c2f18960e34355917d0c9a1944623931f18452bce91280728203005403c834f06ca0c8c0804af1a08e41c4559c0ff0aa24ce2080c7970ec613bc2c88ab3105203fc080933917da182c5f54ab3985a182c61848299052317c3058c429053411c379881b113644bc62e860b18811ab63cb80150ec6139403c807306c20d8c1a783650646489427785930d1a265407f86ad182e30746088829183d1ab6356891b8c1a321a414c6d522da411a356c99501fe20a436a86ad0c1a31ca414cc930c22320a36ac6b518ed1ab644988170c1a411c64a468d971a0e2e3068b6686af0d5c2e3416d87321d7a03cc2f9002a01cc7bc922509e613ac27884df01fa01e403793370d263d8c1b183650a920d841a783230716240c3b1816d0daa1ab4346860f16791b565c28b89171e2e1c5c08b910dde3c442a9934c8d5b1ab45b98b7d16d62dec5b8838d0de218b438a85530da91ab613c8e891f42183c750862d178d05b64ca816d1fbd1a4e1cc8795078d18be0978e088717005403982f91ef2489427984eb09e2137c07e807900de4cdc1b183650a921b641b0834f053a02dc9a491bd0b6a3f0c920890307661e54955856b07160284852811b105226545b08e351c8e455c71f438b9ebe1784116c61d170505b60e086d9053a0f441f790872132240c22080c50f2a1c147e940798382489436c829d2626209a03bc6ff1e6501ce11684eb045a3f5400a836105f201cc1d880fd0e1207f427492fc80e70be407e816d002a0d8c1b0822d1faa01dc368869300f20d3c1b2832305f20a7438487b909a613942748ab3123601cc24680c7095603fc7aa843b087e15ac08d839702ce3ebc1e3876315e22ab454d8ab1155e1ab4317838a95e334d45a4932f0c5e14a459f407380e606a401e905b241e22b429488e88e1300f497c416d802a0d8403b869300f20d947248e0902da2bec3148af682db1a4c03c82231c9101de1168fd50d2601e400a836105f2472c26980fd09ca01dc99a816d0f7238247248d2d04464aac1cb856f17e2391a0b6c01506c208b48e58fd505f203f403b93351f1605b482090f500fe1394269807906c60d3c38491fd237a3eda384c7b906c62bc43dc856f06c20d8c1b2812f16c2393c698822325561c241d98e5295e315bc0978b611c152b0e09391508e131c242c48c8c8d1b2f2499245599b5e45ca116c69305f22ef494e8af11c4e16ac1168c57002a0d8c9a282f90d262bc494e8e2715e62ef41a783650d1a466426c8ac30ab218b45ee45598d1a46640918b391bc6046c89d851f1e92391c2ac8b34958718b4604468d958605bc556422d98ae00541b0934505f203f43498af11a5a2bcc03c829d072e1a3470491f90459315e349801506c24d1417c8af1253a2ef462b8af695e34d1400a836306c20d9492e8af08d1b00541b1834f05f21a34027801323f949769a2801506c62ef41b2862d025e2ac266fc3b11c212fce1118bf297932f24295852719bd2f2666a8529199d2ef69a28af30d2601e400a836305f203f494e925d1c9238ac24c812f17924d2c5de534585f203f403b91cb15e600541b0935107664d4c36c86c5268a4aaa9a9d1cb15e630ea9a8c90318754d3e91682e0a69b0e3436a4c77816244bc3778c76a69302ec4ac80b695e32bec54d852b15e102961cb839501491a361b0829d07624d2415d868d14fa209a9a5c60517954d260fe8ab2a68f1bc415f916d01614cde1dd8902a6270ecc481525d85f21b1415d86d9002a0d8414e8ab312060ecc93b51f9a4ee2aca57ec38d0c9a45f2579c01506c60d94277925d158e1a4c03c8e490cee38f23b4caf315f62bac57a876923f22bf44498553266d324623a842e98c7318c98f8c909b3f19dc7504c518cee367a59ecc51167a14a42928b6e98a3312c628852716f51da63bd8769192908b6724822d1bed2cf659e8b72a3f32bec5758af90d560b8222ac45523f12d2e229844d00592cd65a58b3507b62cb297bc05101592cce5d88697841e2e5a349c01506c2339497b84e506ca0d8c622834f05f21a5c009801b004e13c426c84ef0b2616342048b3322f6046c06386930d420aec98981c6a2f70e5c647804f078d2cce28a8511018d1a5e97b84d9002a33941b2836325ee139499d8b3322f610f434b517b802a0d9497b84e506c63394599933b0a9a113434bc6d90d2e1a3416d86dd05f213bc15d92d320b63eda599c01525ee45ec1cc8ce505f21e5c1e39347053a29f43dc8361166601dc9a2d33505752cce17c84ef166545ee00a8ce525ee0be48bd86c505664d129a3c01505660be497b8ce50d8a4d162778593053a4d141d88a7d18754d161e382d3040a30ea8bdc01506ca0d8c97b84e519ca1c341b0834f05f20a748c4917b05754cee221933aa2f71a6c1eb86a1007a45648bd905b2677)) (q (ReplayFast.packedGroup 6 0x7040d78af3016201e4367836306ca01bc1068b4b04c242641b1892084c30f541e8843d0a9612aa10dc941127e4262106c34f06c205fc0e081af0d9e0d8c1b2829d091a031c0e883c7009e086c08d816721a60984101859b0d4e09ac3aa820c871b0e349948bd4871b1e143bf8be284d72fe42b542618dba17ea10dc48d0a2a146c28f8113095622247e98b6117b235e20e8c2d7072e496408d84ab0a3e3f4a0e7c2f9002a0afc0c98af3016201e4039836106c60d3c130817f00fe13d436f81cf072e0ec448981d083a707040d786cf053a074a0f9c0b100f201fc27a80731ec607420e9d09908aa2d2c08041d180de02dc6a38efb19ea111426584912131073e0bf806306c60f1c9558269039e07445ea8b730c222efa0e8c36106c60d3c116836306ca0d841a7821b03a61e140f981d116cd098600a8af300f20d8c1308015057e064c5798063016201e41b0836306ca09aa052c04f014a0f1a0e9c36306ca2e645b481d3071907461078bb303a22daa135ca9d15322ac49a18aaf15562a6c13581d183a20e363bd81f2857f01cc17c8f78845b2ccc5c64203853a4aac40881e282031c1447840b180e6489415f860d09ca00541b0836306ca02c434682f900e602c400a836106ca49042778363020203f41018079069e265408d8c3d071a45ec98f90d3045a47ba058c2f9002a0d8c080807301fa080c356899501fe13bc15f80b109ca01e4367834f06ca0c8c14e86f3071a45ec28d811d018a1a5c36e859b0d4e1c147b686670b4630bc2958c328b47168c6258c610eda20a22d1c6ab0a5618b43bc85a28ccf392c72686671c911bce27780730d9e00541b1834f053a046c28e851f0d2e1b7487046ad85f201cc07e86cf1e46170403984ef00f2166c61e42f18dba30f210bc123042d0afe03986ad0b360bc4101810109ca1b3c00a836106c60d3c1b282f9053a0afc1e380fd009e1bcc4ca859525420314869851b22761a9c1c687051eda47ba379c70d1e463e744e346d5a676293a15fc0730d5a166c17882bf040600541cb839907621b5426c84e500e61b3c00a8363069e0d9417c829d1ef203f40d781c100de1bcc38b89950236031495f4717988a351a379c11708aa46244ca46d587320b4c27780730d5a166c17882bf09ca1b3c17c829d01fa43cc98046ad89de1a5e03c8c3c8d1b1c347ce42f180f21b742778c3c857f040403c801506ca0be40bf8b5102020bc46a082be85e30be4080817f00f21d9c15f86db16a50afe17c8101072a0f1c0bf807303ba0be47bc80fd09de2812101c079002a0d8c130801506c6080c5b482bf09de2e4a15fc01506c601e43088b9683a70d941b18b99039e074c3dc8b9517361b743b28cdf2555080e0588079002a0d8c1a7820284374cf43558bcc8407080c1078bb0840718341078b6a816301e400a836106c602c4346417f872a0a141e340b189ca01e400a836105e20be400a8323069e0d8403c84e50202080c0bf86b504360e3405887790c1a30449a38be881631ad403c801506c20d3c1918c730de22fdc15f881b113602c433a8716871b15948bd80fc84371ad403c801506c20d3c191821b18e632543b3838d22fa19443268c6284371de436a8893102e29643068c1f18221bbc57882bf17d1080e03c801506c20d9460e860d192505fe29582f082032bcc080817f040614ac3cb80150ec6139403c8361069e0c8c178862d024e086c57b8c2e8437168c3558cef0436411c6758819263e22844758c988b471c641c68cef0c1a3132178c91b182d086e1c6864d208e22948944203802a139403983650406086c9128c4a84370054191836509ca1d8c0bf8203069e32e43cb8cf11566220c03c821b19d9080e00a8079069e0d941018cbb15e6183461942038f2e080c03c801506ca33ec03992250c1a3182101c17f02021e5c00a83b307761d8c191838d0de60bc4441820307fa228440c8127208d080e03c801506ca194432682032632327498f8cf8840701cc00a836505f2168c64d8c5b03720754101807d169d168e14e931f1e1230a2178c81714b2168a10dc2f109de1b8c35786ab0c2233520bfc29d05f200541b1836100f20ecc0bf8b8d0c1a086c5b3417f8d2e0a7417c801506460d941a7836300f213943b183b30f2e05fc3568be317ce2cd44418afd16f6086e78484ef04352cd6379838d14b2083c1fe8b990c9a4c7c5f046ad8de218b4388933d0d562f2a34bc29d05f200541a7836306c201e41d9817f0d2e0794356860d041e09845cb4afd802a1d8c272807906c60d945f1931917991ab63068b8c8d2f224c52c829d05f200541b2834f06c60d8403c876307661e5c0bf86ad0d2e2e445b3838d22523c243268b8a8d5b2dec5f38f09071a1bcc1fe864d17c11a5e4498a59053a0be400a834f06c601e43b183b30f2e05fc34b8b7d15fa0e34894931f0c9a2dda34bc89314b20a7417c8015069e0d8c03c876307661e5c0bf8f0909de086c5ef8be5071a1934894421b8c16086a0bfcbb10c1a2dac78484ef175d040603c801506c60d3c579810122aa040457986ad0f2e005403c836306ca05fc40c88a1166a4c7c34b8b7d16f623ac5b446978c1a1a5a59ac10115e601e400a83632621098698f931082ff040457986ad0f2e00541dd836306460e9c07a8261263e164c2c88afd04f23a7c107817f208e) (ReplayFast.packedGroup 6 0x438a178c10f073a0bc2143c2fd050e0f02563c2fd050e0efa55fc383075d2ace17a8361077d2a7683c840e94f31b0c2b748f9a11602b2066c0d1019a23e252cc1231bb92266347856e910f22644439236949f0bd41b083c083bf19640ef865e940b116c2de8642938f30e42fb8cda92cb10b46e349618ea23fdc26d87a8928f116c1f749218b4217941eb802c8a6b162429a491b8e5a11741198bd30c8a49042dd9059093a1d1a43bcbf310ee37ea389c5790a06118c12b847f0e2615740a080ad00860abc87d89428e2721bc38949138c3a117423f916511e23eb479c48eb885617648f844078dbe1b7420348b185920b140b348a586060c1427e48a18c6618dc22b489b858a0b2408781629127437c940485b8a3a47a240dc81b0c8920fe278808a90531c6c39388f090371c8c39a88f09033108440bc03521d9203e21290968837118420d9106901b191432187070b4e452a3edcb5d06322e02344c5af21dd1a1e119828e8d0b31fc6548339197d0ff634488830dc61a14343885b07f91a2652c8f6107fa1a2425a477b88ce0264885865284232184108883e8edf140c96d47698a3604623b2cff71c4101a601a804b229201a239ec41910491c5e2bc8503101d1c4e42789428e1b11fc7b68fb08de711ec4158f650d5d0a567fd82948dab157412087430cbd1b4e0a6919d0a1a2d52357c4131056204c1fd884d0aee44d2356cfcb0fb63f4234bc48f23d11a3613d8aa28cd7341c0b14667806a3f848b1406180c2177c20545fb8c3a3e9a2fcc59f0bc9168e39186a68b373d2c02c829124923fea2cbca9904fa2a8a29fc53f12c905e61d186f52242098c39f898d0e79037e35780df02f21b8a2b7c30110ad15261cc88888a570e847fc44dd874249ca22ac6b7067a0a621f2c37114610e26362921c81e303c48c1435fa3220052178c35f1f2d0afe20b91e0853717fc594426b8ea2088e2c88960843717cc512421789ce13843d5420d8e8a1cda101c11f027107ce664909d1999074677880ac839f15f453c411795fe2c043b78b028163002c6b440a39e26462a03cc00b1a4901d62fc8a7280e709048c5406f96160c9458b401599ca02c403c8073002a0d8c1a78365014a0eec15f806f014601d4221845316be293c40640a383721d8c3678323005210f42268b5f04c204744ca821b127625244a6893112464cf498c8525269d01d600a80a5016201e41b2932b05f200541918365069e0d8c0398079016202941d982bf00de06bc0e0802d03721d8c367829d014613a403f84dd022e2b1c0e7820d01fe0744369860d15c62b5c56c8ad10d56121c14d86f105c201d438941d181fe1d8c0e78ac716a22c545988b3b05361bc435a86d7090e1c4c89780758b2e01d433541cf958e073a08bc01506c60d9405882bf00e606bc0e0806f005a028c215807f014a0ecc955836100f20eec0dc80a923de13a42a4807f158e045c70441cf954e2a645589343155e2a84170922d2631045e08b88b115c1045e306827915f1028e00a80a507660be41b2834f06c60d84039807901620eec15f806f038206bc0dc86cf053a022459780c501461a6c0e880b70142429489d884681472cbc0628089077602dc353851f0236028405180ff06461e8437e8e75061e1d8c08b860d0c1630dc60a8c41184230b435781f2822f073c3078c1b18ba30c46248117184d07ce1c4862d0e31073e6698c81192e33a465981178c5a1ad41c4871881af035c5bc860f1789035e306860b16d901d606286a70a3e1d340b3811a80df0be400a82bf00e607040dc80a5076602c403c8363069e0d9414e801b00ea01bc028881125421b7410685fa814b029408b804f002a0ec41a782bf05f205fc03f81cf00e607040d78af3016201e4367836306ca0a7406b84970a9213d44ca82170dbe4a8406281f304060744089859b0e0a110482c83ef0b81035e11180a5022e013c00a83b100fe0be40bf81cf057e2bcc058807900e6169c1b08363069e0d9407a829d024604bc1358f2301ae40e451a8d0e81af38ac6f3803907ca4a847ae80d684d706bc367829d132a085c6968e492542031492081d120b21c12111c0a5022e013c00a83b1069e0d8415f82f902fe073c03981af15e602c436785a706c60d9407a82231a52080c091812f0b36378471e92a1018a0f3c1878548844719ec091812f1bd639349508549094638bc01c80d71eba0f9210bc1af0db6080c4ca92a1018a07cc0e881670eaa434c8f741f3818a046c28f82f103a31b3c14e90e10405045e052806f05f205fc0e78015057e02c403986cf06c60d3c1b2829d078e0b5c1cb8399022e07cc24681d1018d045e0e081af022e074c5a589950886152a052c1cf002a0afc57980b100f201cc1b08363069e0d94191829d014a0b5c1cb83990762085c00d8117132a152481c84d3132a148c2b78abf0ed2393c1118e0a842f070414e808909d2152436a899503a6031408d851f23d22b1c99940a585f2029400a8363057e073c03981c115e602c41a78365041a4a8487984e90a922b1c726867d1c7908364ca854909d2022402a8216839f0be400a82bf00e6070457980b106c20d8c1a78365053a073c26984e9041a029404490f323fa015408b87b90ade2d8413583b1128e209a135c3c7072a382c54e93411535083617c8015057e073c27484d300e6))) (q (q (ReplayFast.packedGroup 6 0x427c6de44f580d23c3c736411781ce01dc01e802f0b7a18cc2d3811709ea1a1432c836d08be11dc23f82410ab239cc75e8db507c2282c787468589ea045c073803d005e16f42d385cd0dba35c475e8db50862108c1f08ee7105620dc29b8ed308d2478229bc0110c6618dc5978fbd0df247a227ac11701ce00f400b802f0022003c2de86330c6e169c27a91d91d7a36d47748ee70796108c1f0846f1056204c78c8f470c3639cc4208479213513d62d38ebd1b6a3ba4769855907d5103623d865887d73cdc1f0411781ce00f40dd80170022003c2de86330c6e1b1c08b84ab0916122422b840d09ea38941f5853388f638fa1f5c5a71fa220ac41b8533237a11f46db8eed07d63b52299c53323b238fa299d1ef0a6d13d620686330c6e1b1c2de811700ee07040dd802f0c72169c28184970e0e13d42bd8e450e5e385c0998e250a663f4227acc39195233843068cdd09d62b5c5ac8cbf0d0a032c3ba8e17101a1cbc762440d8c6e1b1c2de80e7022e12ac352869d091201dc01e81bb001e16d431c840d08621564597913d09ea15f4307860b1832313c6298c2515ae194413785e71d3913d69138ebe881b10342ac411780ee070401e81bb0c72296424c8ae700f230dc6678cd7022e17dc3b98cd1162e241c397879b09ea385a58bc6d9138e47a438d8e4495cf108c6c44a598b7a38924e3c00f002612ec24a8447081113d663e8ca7067232f2218c6dd002e00442da86330c6e0dbc22b86f7080b145c8f442138a3247a208bcc370c1a334a073c637022e10c40dd8213187a1b74390803d002e00442da86330d8e01e47d6845714d213fc27a80e7080a179416380fc929747a429dca692045084e2188213022e1c84396803d037616d42de86d91e9e0b0c163830723d229a427b84bb0bca14ea3b0ce8d048639a229dc5590a6f02cc59385f715a910c6390872d002614dc29d84310db23d3c26b82c30eb712548f444318376045c2a082130e7200f400985bd01ae02cc218933114b2107c32acad50c1a2ca2218c5410a6e1ce48354213822e005c00886330c6e084c22b853f00f214e42da86c70d2e3eb41fcc6d909e9084e08b8721037616d423f847923de01e41098a6904cb1b6461e421388fe11e48f785bd022e00f42ac847d088e1c8439681bb002630f436c8f4f23d20b1c24a84d7138e084c722866f1cb1084e109867d1c7d084e336857f1c85045e01e80170022004c2da85bd0c6618dc36380790862045c34184570a7e084a08bc03d0166045a109c6971f5a14e416e82cb1295045e31b86330b7a004401e8213088e1a642da8117002601e420887210e5a00bc13291e914d2125425684bb07f2364471c8dd3234620f4047906487f30fe43368e3a87f30fe441e808f0cda364c8328dd484cb0b5c98442138d8e18dc31985bd0022005c01e8079001e16d422b86971f5a225421741178e72084c31c81bb0522380439681c10026111c08b854120d60f147ad8b7e822f18dc31985bd002200f4223869904261cb431c81bb052238440098079086201dc6e18e0f0496045a109c0130c6e18cc2de8011002e00f403c84310e5a1ce403b81bb04d2084c28a84570d0602d4132906b0a820f1466386548d0711e421742658d0618dc31985bd002200f410985150d3209a4009807908621044390872d0e7201dc01785b504ca0b6c16391e914d20f04795902309aa331c6c98e531baa07c461f46838b7a00f410980790e420b5c8f48fbb085d19563b08d92842709a4009807908621cb439c8f5b042510c639085b50d8e1b6427391e91f5a09ce26d849484270f141094263959609cc57342138e7218e401e81c10e5a01dc0dd82131c421a0c70b421396fe15041108cc71b26084c0f88c0f064a304a109cc1104fa31ba03bc0790caa104437a86db038200f40dd8017005e00442da85bd0c6618dc31c86c70b4e47a403b82630d32111c28086970a3a122c10988890a923eb448483a30e7e0dd409081bb0c720a3c20884310eb51d860f88ad28eb716f4717867f1c0510c600b802f002218cc31b86390b4e10c41f088311e7e1ab624c90548863393433f8e0884271c1c397872d0f2204f47838b7f1c36384c13683cb1c32376c218880d0d5a3fb47f884990426155464246999f7a10ba131c6f50db6004c131875b22321d841cf872f0e5a4b042f1813d04da4c4203bc6db00ee324422b465580f218dc34c86f50db606ec2da86330d8e19548f446998dea16d431986370d8e1a643ac875100f22c5a34cc6330c6e06ec2da86c70d3230f4131c78d1e9e0b1413146998db6005c008869906de01dc22b46558dea1954645875b0ec2178c61e4655802e00445978b330e5e1cb43c68c3d0caa115c28e813d04da035a599c6f5162e0b4c16285e51e9e30f2598c2d30bca2612597c011001e11dc204848f20bd2c5e890801700221b6c3ae807722391a5e36f86f90d2d1a1e449845b07e1179e96b86870e81167e2f285e70b3e1d6423d865e938f336447b89c6962b171c11985c08bc70b4c3a985e29607015c0f085e49603095452348878efe221a57fc395050a280257ec6c10b812be60ff803d011a435417c81c295ef04bc70c4af38126014c9424af18a3611f469c44dd85fe0e5426e82df01ce15d256cc3630f6d2b5e3cd856e85331c548b78298910f149438a439d910e) (ReplayFast.packedGroup 6 0x1de4533485b8efe1e14543482f943e1dfc5174697887228443bc8a0c88731e1c3c08a8687d71e1c53243cf87a238bc1e78d93006a1a5c72b8d411a7e0f4c6d98439105e113c21e83d5088a190c32281510b4e47a437a840d07d6396234bc3d11c5e16ac1e88e2f08720f3c6c98417006a0f8441a808f08720f3c6c9804b07a238bc20b906288730f4c71d43cf87a638ec1e78e210d2e013c708822108711a5e7228dd507a238bc20983cf10b6384434b882f089e10f4015803907c2169c5388dff1342190c72b43cf87a238bc1e786a31c990f3e72283d11c5e104c6a0800b105e113c21e83d707aa1c9449c87cb109644d42bb83cf1f3a37ac4ac8ba91ba924e61e88e2f00723504005843d07ae00a43ee882d07be125c2d88a171ca61f646f544399c2220bc71083c5087120be57b882f1c9a0f4c71d86a38d463912417c3d31c76350469f8af7105e10f41eb8029127204d46f580391c8a104c58a8d930096418c84280f70f82394c0368e7f0b612c5658a8dd51c8a013c4a94b1587a638ec57b8e45082620bc01c8d411a7e10f41eb8029009a1a5c41283df1ca6125c2d84939905e0f5c1ea8d411a7e1c94226843d0a9615341e98e3b15ee2c546f584e11c8a104c0918938962b20bc1eb83d51a8234fc392844d087a1534227844516292c5e40588e0942f10f41eb83d50e4a285a44fd267113e05cc7fe4b159cea29a257bc3d11c5d29661eb83d115ee262c301860d14de296453f4af787ae0f442f985f70bd6263c52c898895cf17cc2fb898e956f18344c54a598d822c52516c5eb1411282e0eb85e8905f0f4c4178e3a907b107c75d482f9c8a20bc42d8e1107a238bc6ea883d0cee395a41ec4130d2e3504005821d089e0f5c0128445046637fc01d83e10b4e40ec72690b9109621243ff90511fb23962417ce45089e0f4422283d31c5e38ec209899b009e3cd46c98e5900963ec42e68a3d105e20f24cdce4512a71a04708485b9c4209a41d483c5016e2332420ceeb141e3bba40dc9bf06622782406c9890c1a29ca3adc75b13360cb44df475b864e0c944cb46af8c1a2392356c6dd05ae0b6c36d89528d3f41444244699889e10f411a881a8d2f0f4c71d844d088a427c3578e528d070f441e98559248518ce23e80910a324ba21a1c1ef08460d0a2f3ca7d224d158e1648a2c825737840958e3c8ac32eec192833d176514c622c84a3237114b6049851517f5103e409884d22690ffe073907286df015c151c42b20f508463ab90f081cf0a8c06291e880ef0b1c47f907680d301dc108871b0e5e01a4073803d037616d4363836f09da1e7422f813f017602cc2b0931086df01dc034803d002e00442de86330c6e0dbc22b8683016501de31c85bd01ce01a4208807904221c6c39780770376004c38383ff052e103c2bb845f027e165c701914d1c11103e3d4836f2592139c26d875a87ff084439780e7027e16d403480110c66005c31b82110f3a0dbc22b85bd007a1a641ff879b01ce1cbc0dd8013262241ac13643ff87fe17821b7c5a70c7218cc2de80e700d2104403c82110e361cbc0e0803d002e00bc008800f002618dc22385010d2e10bc1b7840f0dba47a42968531027a3d6c2b183e1105620c478b8f3f0d5a378c7be830d1c31158e7128e291c4e384c2bc8ba3171115862f38257227914de7f28aae842316f41088e2f0b7a19f4712452d8df2216a108c36f00d21044073802f0e0e084433e8e3f1c7a140c2bd84990a5910c623191e68423394c72282111c990dbe2de803d00d201e4217800f08ea12fc218840e822f19f4708406981ce06ec00b8011001e16d43198637022e01a429b856305860b3c7a78c3d06de23dc22b85610811158e2b187230376045c0348265002647a42188c3d09c6408a2b1c1bb01ce045c034853704ca00f400b8011002616d42de86370d8e1cfc34f86f70df610c423a856325821564136813d178617dc5b645378e5e1e6406b4531824209b428e906a81af04fc06b845f825a2bda034c45f00d200f42de8d890846389222fc069022e15dc073802f0b7a1c1c7128e3d1c7e1264281852c881b077c47b865880d3103408b8577007a00bc2de870700d236346c285030932107c2964069881a045c2bb80e70b7a1c1c21280691c52140c4a1884b10c23f7c2984069884a103401785a707c2204c426866f23d601a4728440d822e15dc073803d005e16f42d38e471c4e362c231841f156d084624c85030af214b208bc117007a16f4005880d0a6e457c206845f005e169c1088d8507c2204c42689431b19084608b800b101a14dc206845f038200bc2de86370c7210940348e291c46140c2bc846312860f347ff8ca91096032c10842658dba099229bc0110c6618dc7de91670a6d01a6212800b005e169c1f0882b106a204c41b808f109a250c034840d1a6214dc71a4069884a01a2206c0770c6610c4206480d822e117c017800f0b7a169c40684250cde38b41f0882b106a204c41b808f109a250c72891d900d238e2406c117007a1a963378d9088bf045c073845f0d0b19bc72544f58cde3b7222fc1170016039c03b803d005e16d42de86330b4e117c2e686dd086214dc8af85e503be11fc71383e1105620dc3428a3d1c65117e32c836d08be11ec23b847f0482457c71383e1105620d478c8837011e13d4342cd951b62)) (q (ReplayFast.packedGroup 6 0x23f647e89bf019e27ea55bcef910372dc440d427187ae0f4c13889ab11ca17cc58b48c18db21b6c3d1427184e2075446e88c10bd62382505cab711d317ac2f98a7291830f5c9934271888a113c138865f070623842f588dd1356193e2f988e484e323a40bf82710f2a2394327844f07ae11141e9839e8c9f2e8c1c1c3d707a6282a138c8e902fe2e1c227802b002e007c2228029119a230413a8b9b04e2066c3c9865d11c2483c3278e9d0b023a92138c8c104ea0e0c22783d7088a0f4c4728271073f202c32e427185de0e7c464827111ba259c5d1c5f311c12e6e03c817f0db60f5c1ea87510e9a1a9c2c888cd04ea05fc5c3844d087a00ac00b801f00521eac907819b0d8623842a288d30c9e14947514b99859247325cbc3d507a603bc2654b9587ae0f4435486ab0d66170453942f385e61b8a5c8ceb908323b0a5c7c07516be289c3028a7e96cf00ac00b801f00522334907817d11512a3643b88bc8ad30acc1ea83d301de132c2c8856885670acc0bf8a10887305fc21c8a8c9357113c21e83d707a229ec36081b517a118ae3158b67135518ae316862b14ed1d76347875c970f1a0c1e983d7170e202c47081fd0be617ac4728a7b11b92e1e5bc88e516771a0c00b801f16752de630688b896772cec0444a838c9e2a0a4d9c64d13652dc619e832b13752d6619589ea967b0e0419583ae96733be43d1497d92ee0cf44be4ad78bee29ba53dc3d707a22cf234cc60d0d31216e3068948907f114488a42d185a2216a150c2a1107d04061cc8100942b15dc50a4a79806a471252fc235242929361a08c8893bf1dd484e48eb88ee23aa349c3010d2503860708c58939f163498749cb850642ca150cd03054126de35f8ad680c311dc03049a187324a920bfc70702fd25c614e8cfc820f1094083491d88ee3e123f9d2c9258d03263f980c891a311b481f48998a22451a43dc43f1a65036601c80d890b70b24968483f80823b5a417c42d1acd10ce0978432861f1b3418741a5845606923b3c17f056628443b3828511d11d9e1e7817f14ce216c227844507a619744838a770336180c4c9419b87ae0f4c405417f879e05fc0cd8938866b04744ca419b879e1de45c383cf087205fc0cd8399066a0f1c16382fd0d330f5c1e98ae70bca29fa19ac17f11ca0f3c0bf8767136e10e40cd8b87089e10f414589cf0c8a18b419a869916b11d9e0bf8b870ece0a14472476782fe2e1c1e7843903360e641e383d307ae3c0453f82fd15cd1a661cc870106420d4c30443359df2387419a89ee83371de4545417f8ece138c5c383010db210e458a817f13420f0c166839911e21b042768a7a82ff1d9c276817e832b06544c48977033625c20bfc76709c62e1c21c817f16e629344ef84f1019e24720bfcb870ece0c0434986d9162a01e434c88d1107e138c0bf8b85105d05fe5c383010ece007c222817f016602b444c887a907f005c00f883e91a3138c58a920d051a20be46e88d107b6234a3b3cb8714f20f3c4e5882f170e0c0421c87670d261b641cc83c300f21a64226843d0a8a297c5bc823116721b0422683d707aa00a47b48ad9023a26545b84a5f962a0f3c3bf8a5f1475272e27984e7079e2e3c481877f13952e3e1e7877f1476033c4854b8785660f3c5c3877f14052e1e5c382b3171e26fc15984e313f613c406788fc971f240c5c34b7d87a20f545be47678efe29aa21cc3cf08721d9a5c1c2f507260d3c1e14101889e113416b839302011d9e3b68767150d10e63a183cf08722e0c2718b8f16e62e444ed8b9389e2033c48c4b73853a2dca5c8c767079d2e3e3b38a4897071d9c3b98a6696e71b64227844d0d8a23c4382834f071110e61598b83079d0ace21c8b7307a60acc9068907132617dc54042b396e629dc58a82b314ce13b451783db09c62922159cb73056628bc279817d12310ace53b8b1508220f6c52486c30dd60aca53dca3314f60f6c5264b8d87a20f4c2ac487b874a21ea52fc3db14bd24160bb8914819b03344e280cb12092e0e3b38a10942b2e0c3b98a1497172e0c5014b898d7e2cd659a85ec8c131134014811d0c1204625c3c697079d29d61eb83d114e92e161eb83d115f92e0e3c5877514d52ce601580171672072a5c0c78b07d510e621c83ce8b931b3c2e44b7d8d8612aa5bcc3d707a21b042e44b7787ae46ba5b9c781079d2dc63bf894096df0d947a041a3834638aa5b6c44f088a2da61ca92fa96cf18a44d149cf8ef226a2406c39504b918262b289088567264c517860914ed066667b880c832f0f5c1e8802b002e0f242e082b3038506560cc8195032e273a5b0cef913dd1d86227843d07ae0f44322863f046e2cf2122c7610496091472f4805858e2012308c6090c2229ca5afc3d707a629bc4058988956f29fc2ff8a6e8bdf2adc53f45ed8db61bd4478445585c6115203ac5ed00ea288a2f6c5ef0bd92d764e78a3f019e243a5acc20f13dd2d562928940969f0f441e98081085d2d2e1e883d31aaa174c6b24b4987a20f4c74685d31d092cfe1e883d31d52174c7564b3d8d82171a59dc4f3010917b62f68a2a967348340e149b7936a1de44db4b3585861a5442b4b3394562cbe3068980962b0f3c33e8af787a2389255dd1651ac917f654085fd1325285e8578fc68b1316242c58ebc9343113c226830115760f0a49cc85b14ca) (q (ReplayFast.packedGroup 6 0x152e3cb817f095105ae3cb817f01be0e64145920b1e4a158c4a68609123205ac951896c8a53032c25480cb0a52182c5324529873e032c24185430a52385c1988b608a53120c49c83cf0f56113421e8029077617b41b383510a9604744a48529024639da2f6c0df089e10f432293488677113419d45438c16032a1cfc0cb073e182c4eb439f87ae0f44367839f037a171a254c60b150d0e7e367844f087a0f5c1e88bd086771b3413042fb83c642ba138c6c70bd905ee4af8b971435032e06589f704e2287c06f844f088a05ec17d827d04ea26044d6819b0cb2272c0ba895e85f709c450f80cb13ee1e2c1e7817b0f4e1ea435f8a33070e4b241eb83d500f220a44aa86a70dda1bec4f18219138605f4254890082f7032c1388a1f13ee1e2c1e7844f087a0f5c1ea817b145e1eac17d833b0c4e18fc4d586c113023da417589e306562cf44118845110e1c5450c852316f90cee0658271143e27dc3c583cf02f61eac1eb83d115fa288c19d860313010cee0cd85eb144d0bee0bd80cb04e2287c4fb878b079e1eac21e844f04d209f44c089ab0c7e49420bdc079019627dc1388a1f0f160f3c3c6817b0bd9032e1388a1f01960cec1cf83990f220bec16183c687b70f6c4c0439f819628cc1388a1f0ee60f3c3cd8b330ee60f3c3cd85428677032c06f8285051626b44ce8355041e278a17dc7910bda0f3c35f87851455032e06f8a2f02fe0bec3ca8a2b01960a3459740cb945e05fc17d80cb135a1e5451583d307ae3c042f98a2681970e7c517817f05f61e541cc80cb077e0b1c17e869907ae0f541e982c9058e132c3a885e8819728bc0bf82fb0f2a28ac3558271087a0e643b18a1f089e0c8c19d890105e6032c4428645133a2114316826f1d36161c38a433b945e05fc17d879506750e7e517817f05f61e54138839f06770cec599439f945e05fc3ca84fc819700ac00b801f00522acc1b389c30196423219dc0df051a474217dc33b05f6260219dca2f02fe09c43d0819b13560cec513427184e20e7c2a1ca2b07b70f5c1e985f31016289a1cfc271060a0e7c51787991e9d0e7e138819b144e1c1c4d5833b8bd6288a138c981165e28ac1388a2f02fe1e4c17dc3830bee289a138cb2f14561e641e78b8914661dd44db89f682ef00ac00b801f005213944808177134242320f2ca4514560f6c539417b87ae0f4c34a86c716e21aba06fc17b079e037c0f28271119a0bec3c38f0d11ca22cc278817111510bee0bd83cf03ca23343ba88ec82f70bec2f9817a85f7037c138879911c90bc614e86cb0d4d05ee06f82710f1e0e0c47040df83ca23340158017003e00a49078bbd02f609c419d854311a60f5c1ea83cf0e521c7417d88c505c60e7c19288c9053e0bc47b486a7116623b436f86d911aa037c472439f84e205ec38e87290e620e7a19dc17b04e2113421e88ad0a8e1b2439583cf0e621c7417d88c506760e7e03c839e8cd30ce44cc42fb84e205ec38e87290e620f5c1ea829d0d4e0b2c8c642b78db24c8a11ec6f50d7e40720bdc1e504e20f5c1ea823d04d223340bd86d90d7e1cac1e7878d11da01e41c386a71052255437686fb1192086446282fb056e1a0c14b86690b922372341c1fd0d0519a630188b882f700ac0148017003e483c0f288cd04d209c44728789079e05ec462829d0d9617b43d4417b83ca2334472878904e248dc44689f902ea21d445988c905e205ec4564219864a21d470b8e1d104219a410c48d9870e0e044f948bd9702280c3c28a0c847b08f4395cbbd11b11b8650a8b8a847b079413883d707aa0f3c11e92c907d701e44aa423d87d61cac13883d707aa08f414f86fb17461a9a11ec079047a2f0c370827b11791b8670088bd064e232211ec1e5079e4b24138882904790fae1f58a8d079d0fae370878507d52a361388bbf03ca2d9c5b68fc911b223343b1827105de05d446988c5232e22cc44282f11012232419282e9032604fc1b9872f15191cae13886bf0e56239446c83cf03ca1e24466472b977e09c4395813e978b0f5c1ea895517361a9a5e1c1e511990fae0f283eb14052efe0f2802b002e007c01488cd115a05ec9074bbd83ca1e2c466439f805600a400b801f241e09c422683d707aa11142f686a711da25ac1cf8e1a977709b449d4bb385960b5c1df4b9b889a00a437d871d17352ec63b9876d14c92e8e36c88e4973704741364b6d8d922682535c6c90bd926861e883d50a8612aa357c3d707aa17bc0cc86dd07061b1c7bf464f8eda1e14535438387ae0f4c5c385e083cb09c432786f50db60e0c0f283d707aa01e435386c70d7e0662327c64f079e09c4476876d136e2392327c38304e21e6c357439f97462e6a1c1c27111720e7c4d0838311da23845b6879b0c9d2db613883cf0eda2874472439f91722e1c5b6839f05fa09c43c883c6873f113c1eb844507a60a041cf4a838ca22a0a5d7c2251bf90b6e16d82cf10512e8e2a88553172e23525bcc629149117260de85c89677113c21e863f21ae19120cbc367032d09c61388b3b11c909c61388b7890b7216c4914197889e10f4322819692fb25f44c945ef95ce17ba34cc69915ce262a5cdc55711652e1e2278017004a007c222802907a6077c4908658967709c459d4b719016282a58bc5f3135117261eb83d10b9126fe1eb83d5053a403a38cc3810e31) (ReplayFast.packedGroup 6 0x424422783d707aa1e9c3b086451ed2435c152c13f0052113408e8363177505fe0f1816b0566085c294416b8a520f3c152816b0a4e14a406f856903c60d440bf83cf0f420e641e9857105160d9c56383bf058e23dc34c4571889e10f41eb83d10c8a3d5a2b4c16b0a4e078c19d8529054a0f3e273816a86a305ac0f18351150e139c294435183c60d440f1819b079d149e0b584e309c2079227dc93b06c7033447780cf1259065e1b3813e832b18a4487416b832a065c1f5816b01be0d8c146828b070a0a921f5c39906021e541e14363832e06541cc8017004a007c01483d3114e0efc16382fd0bd9065e0ca839903c6113421e8029032e1e5c0bf8a4906c6276c5c1907d023a15344ca894c86c71e5c0bf81e31726078c06f81e5150e2d3c1a8c60d1325065e191816b032a078c06f844f089a10f4222854506a21d8c3ca83bb0772079427d836706a60d8c2938197150e0fac30689930336083c174c1d50cb9065e1b1835306ce0eec3ca87630646037c5ca856905d2275c15280cf032e245404091ce85d31d8c226843d0a8a0c8c17489970c5a3922174c3d1246e2214404884505d21c540c983c90c5515a652289c513ca4d3c91b45278a4e2e5424c8a45133e27144f2862d246e1bc4861452783c6126452444fb83c613ec21cc439149225342938a6689f706540b583510776078c226843d0a8a392433c8e088873346c5aa893a87d70fac75086711de50fae33c86651d450f3e2f98a8086a30e640f183cf12721a4c2b787670eb905ae0f1816b066b037c227843d051619120b5c1950d26079434a81950d260e640f1844f089a10f431f864502d6151422683d700520f4c2f785e5058e0efc0cb8351066a216a0cac1e301be10e40ca879f03ca2d3c1d7c3830bdd065629481e3032a1e8421c439f85923e221aac5712196132a0cac1e308721b940f1866901be02045b9819506020e7c1df8761269106560f180df089e10f40158017051619145c281cb0c5606546fd42f195ae2622152c3d707a6282c405819884e305f4488420f81020a3410541e384e218140f1820f0dc20f3a107c1e30c0a4b24357860504e2078c15285290cd21afc1078b770706037c04080170056071c06f8a592691083e302827103c60a9410c852901be19a4040820f0ad2486c11f81951bde08fc3044219853e1bec327420f83c6181496483d707aa0faa0f1c1e3041e0dac06f828d05fa49441e283af077d078e107836b01be01e40f183c5176620a49a441e38c0a09c40f183cf136e0bc20f1c079077a0ed4222827101be0a14302844d0056007c10c85710ad644e41c181e284330f4c29483d10c221e6c22780df050a0d5422282710cbe083c294844d07ae00a41e980b30432047c64782d90bd108663cd836b02761c74394869711e1083e302827101be113c22684450052194427d8219054a01e42e4828505160eec32f906b06aa083c5cd826d0e522f3c478420f924e24ac10789308bd317a42f745c98ca2494210cc0790d7a193c37d86ed07aa1b6427d83d712aa1e6c35f87630ca209c406f9349178a09a41448951126a24c449188d9043224b42e4860312891af632786fb07aa1b6427d83d712aa1e6c35f86510c0a14a406f843d07a64d245e282691282249c49a8931064e41a40be807f11dd13ee30282710a52113421e83cf05e21b6435f807911e2139c2a384fb12a21dcc4a046518c0a09c432886bd079e26dc37046bd8db21abe03c88288ca3181413880df089e113422282a505e20f3c396872f00f220a436f896b22ca2ecc1428b65125625444a0893d0ca2154c6bb469781be020436e85ee8d2b2d3c06f46058a520f441e9842f0a52037c04084ed0c0a1aba334c3d107a610ba327c6d90d7e23c2308c04f085d18263ad89e10cd226ea2b4c3d707a24aba138c52901be2d3c2b4860504e20662302c017004a007c01483d3059e17b649086988ad31afc3c68b348a971134222874d0ad5150e508827d1325115635b845522de1c4229ec601136114a6065850b87a6494a27dc44f087a11144ca8e7508bd03464eb8a4501a22522254c9771306034449143af85ae0b34414439f859a04021c2ca7507a200ac00b85ec83cb079406583830c1617d453f42f19762193c54542a5917a1ea41e7407587ae0f4c3088075171e2d7c4058605131d09d639d865e83cb032c13a82a50c160792152c38504ea113c21e82a50c7e49441528939079e1eac21e8275089e18fc06580df07a60a2c1784385870a09d4227843d054a18fc06580df002e007c1e984e5073e022c14482f0873f2e34065438581be09d4152844f087a18fc9a442f18c56142a152c54305490b861eb83d505e10a9613a81e500f229aa13ac27500f209c213ac0cb07ae0f441ea839f054a14a42a5869504ea150c52286cd1ed20de429e84aa84eb032c294854b04ea182c5064275873e032c294854b0d2a12a434b82750c160b8c35e8323019e24541c28823108a034424c894905c21c544f7835b0c110e1606f8707075e26d41c289690aca40c213ac0cb0a52152c06f826904ea09f413d860b135226d44c781d5036a13ec03e920289f7125c48a817112d215a427d470784ea2afa34ac0cb073e14a42a58695142246041928ef913e11a562a582a5156e4602341c4991fa204bc86746098c5a26a22f6c1c30791)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9140cd88f70331091606f8245051a17ba122c0d1162a0404130872f17661aba080c26100ea037c227843d066a191431f8101056617ba080c101087a113c13080d1162a0bec32287970db601d406f83d7002e009400f802907a61784490874b05b20b3c16388f1053e091483f80cc85f70bd4227843d0c8a0d8459d4101820201d406f8081075d05de22784450cb203441e881e502ed0bc63a9865e84c3098433b80d107a238aa130c0d115ed04061e883d3085e01d2065c10107a2032c13088e8820323a403a80df02022b9c14482b381023e9214fc44f087a1b24366863e819b033427d426195ce0f240da8b16848b113421e8545032d083e068844f07a2111455d41a381a20f446ac40cb819623a20bdc0d107a2068a0bbc2291d5905460688b150e5e0f446a68d4f1051032e10e80cb0203034458a844f087a0f5c1e883d5088a2b9c32281510d8e1cbc0dc810122ca2e1c41487911ed218246a6410181a22c5439782db00ea037c5a58b3f10520a7c161820f0c11032e10e807501be2d3c1c240ad8dca23c203ac0cb015a0acc03a80cb01a22c5406f844f089a0f4400b801f00520f4c36c86e50dd213c426b87930f3223c42ac8383170e1c14045826103ca07544e5839b1ed502b61eb83d30c1617d43078a7f1016263a03ac17701a22c5415782b300ea0bc437288f1015a1d3c08087a6815b0f5c1e98177055e1114159807501a22c5417886e511e20a942f080cb04c20f442ac8017003e05ec0f2874d05f613dc0458b9713560cec0568355048a14f21aac0d101be0f44144862b04a50bee06f802b003e01f417d417b87ae0f4c0bb82af056601d40688b1505e21b9447882a50bc20f44065855901be0d543d3835b02f62bfa1adc0df050a005c00f8f7b01150d560bb82af0566034458a82f10dca23c415283d307a2032c2ac80df002e007c1aa90af01160a0c7bd4355887a0acc0bb82af01a22c5417886e511e21d341eb83d51ed21e541e98075054a17841e880cb0ab2113484880df002e007c01481d5011617f4818811f06aa0e240bdc7610b8205ea1aac0d107a2206c09c837908723aaa178c43d0196034458a8177089a0abc15980752122182c06883d105e229941b18ebc8567032c06883d107a6354c20c8d56855f1b7c1fc407581960abc478864f0d8e01d2157c3d501a22c541eb8829088a032c0bb80df089a0f4400b801f07a61a3c37a85590b822e1c1c1817b09ee022c13081e513960a0c1aa426181a20f441e98b9083cb2a0c4d989b882f70f4c1e8855901be01f407f417781a22c5415781770dca1b3451585ff144505de157817709c60d6a0bbc1e5055e078c47880d107a2287c1308a6b146605dc1598ebf0aa6155c0bd42b381a20d9c58a4177855e07940f188f104c2034458a8829143e05dc2bc82b306cf152c268835b945618341ed42b381a20f4433b8ecc84c30abc50f81e503c623c40bb80d107a20a9413082b30af219bc76742b383ca0abc0f188f104c20f440bb8a1f01a215f475f426181a22c542a5874d252905de15780d1162a1d8c1e886ed04c2138c2c984e514563af44808177145e1aac1798885108a19dc387417781a22c543ce817713ed098606883d104c23af406883d1054a19bc7654261855e287c0688b1507ae0f4c38e82a504c213ac26885e11202286c2a58a27056628cc3ca817d13ed0ace06883d10aa619347674261855e28bc226826101a22c543b183d707aa28ac3d587a115b23da44e1839d13c50abe15983d301a20f44157860b1aa6079400b801f1d62156417886c309d623c4045833b0cee3ada178c48314c90abe06f83d707a20f4c17884eb0ab201f415782a50bc230f2157c1e501a20f441788b0709d60abc47842f187a20f4c2ac841905e10cee0688b15089e10f41eb83d10e36191431f81b50b8d0a9606882a516290bc61598017003e022c0f283d101a2355c1ad8b1501be113c1eb83d505e226ac366833b0f5612ac08082fd051a0efc1b38f9d1ead0bc61e880d11aae0d6c227843d0c7e0bc4760435b81a22c541e883d50d9212ac38e88f085e303441e880df0c560a2433c8e868567034458a83d107aa138c2c984ab055f1b3403a42a58e962e1a0f2c0d107a20f4c6aa81e5083235620cac19512310796068844f07a2111436e86db22ca289c519864d1ac9078e06883d1160d034606f80d103c6020429441e38cd214a20bfc283257105ae230913521f60aba068c0d10a16032c0b584ed033105ae0f1816b0566230406883d707a61eac3d386e501fe17942f082cf0e9623c207fc2f10bd6180c4c540d183c605ac15980df089e113421e83d707a205fc53d85c70792079435486cd0d9e05445a79091054a034452f80fe81a304fc06842a583c605ac15987a31df207940f1816b05661eac27780df11fa2d3c1ad84a90c1a241442d40ff82d6078c15981e50f5613bc06f88fd089a10f48488b4f02a21044313823906460de409c80ff16260a941a8c4331c0d0a960f1816b05661d8c2a1827d0e3225e20bfc3510a52078c0b582b302fe113421e909101be0f5c1e883d50f561e8c2778b4f079e06f429385c11ed208dc1524527837a037c2dd80d1027e08c49a440d18952183406843cf889e10f4322838486c729142928a8686a314a427684f303c605ac15986e90dca2ddc0bf844d087a) (ReplayFast.packedGroup 6 0x117c985444f88f61a7a00bc01715e5113600b8632888b005c450443d802e14fa076c01701d910e600b852a83b3005c0ec435f802e0d7a078c01701e105e600b817887f7005c8c843f9802e3ce21edc01720d90f5e00b897087ab005c4c643d3802e42621e8c01724950f3e00b904e875f005c8f1439d802e1bda1c2c017223d0e0e00b8f2c8703005c7814367802e115a016c01700590d8e2168fa08333005c32386f703310d861558ba486b70b6400a907686ab146c98687688693030c8f4411f81ce047a1a2d11320d50cee18687da866b08947ec432f882649f438f882b0bee2a4217dc26d1f510ab6156809685ef290c81a42db861a14340a6905d0f961f743ff82db02150bb624c852e85d73b6442442e18c3a234216dc00904290b3e381831e85771ffc79442b3892647a2152c6dd259d0a7e2c683fa8147089405142718aaa450a130c225012d094e2e687430e2509162f58a3c84331d44206420fa14223e20f2c451134d078e287910e83c308746008e1083b7005c22d90172246024412b847f21fe3ce444986f711ee42f416c82c705a6147401541a3a20a250a051c24b01463f620cdc0b3153506660e381c5031e1b4435341978da20bdc15d419583ae23da0bfc50d029a157c43688730fba1f4c0858003206905ee247849120be4c720bbc6cd1f2505463378ea482031dac3b88b5081ff0d241a28afa81bf0cc41978ab081a30bdc0dc9178819f02dc97b80ba819b005c0ed81e10059032e00b888924321d7a056cc3b11ee30f203ac411237900ae0b188f8805310648814025885246f200fc33d08a9005e00b86a90196034458a80df003e189c5bb8029004a1e6c0678383170e00ac53780ff0cf20a245a4402b803e16a400b4025802e1aa403a80cb003e189c5bb84e7004900a600b86a900ea032c00f862716ee034458a87950f1a085c012c017004a29dc35c8a48804b005c35a86b3147d007e06580d1162a007c012878d170d009600f80170d52032c36c80d1089e10f41e880250c7e357c15288f0804b032c0688b15089e11141e9840d0f26009200fc0cb0db201d40688b15089e10f41e8801f1da2358c414863f09da00960658025002e1aa403a8b770ec204040688b1509ce1ba459d8028804b032c0688b150f3602b200fc07501be032c334807f089e10f400f80250ec2191431f8a7b037a139c2768028804b03441e88252803f0f440688b0701961b6458a882904a5005e06580d1162a007c00b878d0f3602b450383831459005e065807501a22c54227844d087a0f44015801707a604040a8879f0f2a2e1c273854516e603340cb8645170a009431581cb1d6e3b440f38e8082a3007c50880cb0db201d40688b15089a10f41eb83d107aa0f4c27384ed0dca136c2a289fb14061e9c4ff84870a4a3da436b849b1d6635746ad89e110a623c4378887d054a17442f08a088203032c2798074803f01d400f82eb05da1a54065807509e623d200fc3a7019601d40688b1501be0f4400f878d015a0e0c5c3810102a2358a080c01f074e033c0688b1501961b6406f83d707aa20a44aa91c30196034458a878d07060e9c05680fe819f02b406580d1162a1b64227843d07ae0f5432180cf12aa034458a80cb089e02b421e86430f1a01d406f83d107062e1c0808ed102a303fc0f2808102fd040606580d1162a1e341c180ad00ea037c01580170202071c040817f02ee26942f589a28203032c0688b150f1a2e1c10c83d1243618243328eac819f03441e880171abe491c6a4817b134502b606586bf04321b640688b1516ee1c6c0a8863905c2182200fc01f053a032c36c86c511e21bb41d3807501a22c541eb83d509da136c3d3854b054a3da403a80cb09ce13b426d80ad0dae0f5c1e985e1089a10f42a280d107a2033c7658eb91ac23b3c25784b10afa29844f385d70ba24ada067c0750196139c27684db015a1b5c1eb83d30bc2113421e854509e603441e880cf0ba6173c2ea8d511d6a3acc2be89e7121628ec1c080dd2511033e226843d0a8a032c06883d11502298452089eb0cca14941958ec90ec23aaa056c3d707a61784226843d0a8a03441e88a5b146e294452a85251d66174c765401f819601d400f86c116ee1d8427384ed09e600a200fc07501be2d3c00f80fe80530334226843d0a8a04fa012c01f004a00a403a80cb0d1e2ddc06880df07a20f4c27384f316ba03fc0408da91b5636940ca8b790ba6033c4e9402981a22c54227844523f5009606586d900ea034458a80df07a21b945bb88f11a02020407f401f81961b640688b1507ae005c012801f00520f4c1c189210bc20b3c3a580ac819701d40688b15089e10f41e982610202066406586dd034613bc31f87a323de1d2c4df84e1033624544eb80cf1489066e06586dd087a113c13081990c7e034458a81010f460f4c03a91ef0e9626fc0d184ef0ec613840f188f10d5223f45ab8ca303361b8c44689f90c1a25cc4be87068347066408080d10f562c52065c101019601d406f83d107a628240d18a61085e01fc13841a3819629fc0808a0905de066454086ab04c2189c0688b150ec6113c21e863f11821e8c3718885108a068c4df86ed0e022d6438841a3819601d4277891113a6033c2708a40833309840688b1507a22c1c414820f0cde068a080c26101a22c541e9810105b6)) (q (ReplayFast.packedGroup 6 0x39547278e490ca2094a0a4c0d903a2052401490670f7e3c640a38f1b04821f042308419106e47842e687f1006607bc138861d0cba11ec7238fa70837386c1ecc1890c110aa6155819c84e300a40f392bd0052419c3e0882d2016079c716845b03a2394406c8e4b0f7e3c640a390dd028210642308837228612b42c7872d124a191431f85a7005208742e441d18052419c3df814708c210643e1884d04e212120a3c1470052419c3e0882d20161f0c42686770016052415483d91a6a37447158e4f04ae074420d8e4887b30aa40a481470052419c23084190f7e20dc8f085cd0c3a43fc6e7847b0cb21d44170c67d1ba90aa60a481470052419c3e0882d2016106423087bf106e450c25691e10b9a1f0c4268677001600cc0f7894308620aa469a8dd11c56392472b809108fe095c251859306da19743a584510c4606243ea87ad235202f485342a9a1fe37346858dc7130e37520a4c677029249e2129c67d1cad052606c802900c6081c0a381ef017619f445a81490b021a0470483d51c1507b672983d51c9905263408adb1c12164c70841478052079c83387c1105a402c7168d3d0cee395400580d90cfa392c4c38e5881b300a483387c3109a106a014c64d083203640148d7b0cde36440a38d8d05c205ca0a3c0d90052142c6bd402981b219340148d8d02923cd46c8922f02e500a606c80290c9a10640a481470343187423f825721fe094c32f41478832250c4258503028d052606c816e828f11ac6c840d9805219341ec80d9028e17bc30e803f001610642168697128e16cc33e865310923c6441b90511e36153c23d82410b9a34c4729902506d9051e06c803f0c9a00a41ec804d0cde002c20c8d371a7a34ec2168697128e169c2d98497006e129c376844f0ca61dec0a3812f109621240a488610fe220dc52e91a30a9e14142e885d70966216442e886b102a062415481ed0341113e69e809500160fdc2a88f15090220bc6f440d987b200a4326841908c2115c30e85ef0c0a0364242844f1c5118162c380288bdf0f64285c04d0e79115e337850b1c590f6601485230c9a002c20c846108ae17bc1ec845b007e1814318804f1a1625946e7868707b6265409c89368c6300fc22d800b085a251c24b8587090a212c430863107f204bc85846319a16373c34380b7119d181601f842d128e125c95445ef805217bc0278dc70a1716bc28545ef8052161c06c85998d02380a22bc69f0cde19e2207c66f1c590cbe115819c84c342f41f640d9881e1662014c0290c9a002c67f8d8b0cde364406c816f031218747d38d83044a0cbc6c2898702e719f46c940d98c9a00a46c5845d19fe189c00584191af6024406c861d08fe0fe42aa85130a2236340b982570cbe098425190bd130e46c41d7800f0c9d09866c2803b0bdd05ce014816f8d02360206cc6a500530984026864d083219bc340867d005238247258e4d075a1874713845b085a1a5c52f85b908ae3862014c67d0cde0984026864d08321184318803b0b32181441288331056204c3fb8f19106e213486e8029090a05cc0b7857701b2104c600821d0d11036672c8e511bd2440451a849701b2387a318c64d04c219f433786311e46013420c8e2f05c2209471442618c9a19a40278dcd0d2a19bc2cc85af1ba620cc30e87f71f4e09846e246698c9a002c20c869f0d0219f47048d171b863844334845d0122351401d85af0d5348a4705469f8cde1a663408e0e8d2f116c7b346959b9a1a3e7918dc68c9b193433b8d8f24f2013c6e8804d0cde395420c84610cfa395c329877b1cb620940a08de71ee2393a33ccd91009e374a328c81f03c6050425689d521b9193692886771b1e392402786511ba219bc2cc864d1ca918c672586311c5919a67048f231c0519466c78f231c55193e1d2825a84e33c6441b827121b9104e209909f0de6394a326c413213e1bcc72746338e8643c2318cf231b2118b6393863e8c571874523411b9df2046a314c66f1d4518463378ef28c130aac112819c8c0b2ea43e587cd105a20ec8cf45fd8cde3a322fac66f1cc917be2d792288bc319bc6d044379eda0d9a082c04d0bc21ecc21b81048bdb00dc2f045e98cee3a2a122c6771d4d003601b800c830f012c0c380f70f7e42d441b82448bc304a405f8189061a1ec43ef8f7c8bab10bc56a42f7809a0bda081c143061a049408145cf9056409a2e4c04b113a1f043f88bfc8b8f050c0f791928ad311ec2b445c18a320d9a2d4c3a521e1077600e805303ba070a2b8c51b25d515a628c862506cd157e01a922885af0b7416b815f12e9074623f809109461164287858d144234344ee8623215a46c4009800f0b6207422abc441148d15566c78d7b01220f522a9c61d2059152e096926281b30aac06c45438e5a4cb45e943a9875238441d58e008a7f143c23e83668a7b44342a2452f8c3e29a2295c73318cd14a609f86308a4f0f3494c452584ba0db203dc00900f50a9612b82a480cf03dc033450b882642e401d8f4c875b18740b58dcd075a20944248e47226a0b842c58e4c82d743fc2e6816b0b161604726922f1c8d13ee23d839d09ed0eb6026882520a211ec72343a987520eb227bc47b22ca3ccc1b344d1892e42da258cdc1009a2094828847b1bf112be20f902889530c5c5fc41e583ca291a24dc2350e46448a22bc2bd027e) (ReplayFast.packedGroup 6 0x66622d847f012216f430e8647073a1fec24f8041094e16940cc464d8832400c3fd46319a3a414a304c36902ca3e94891460591ee17ba13ec8b504fa232a2e7d0510b9d07ae0f5804d08da225c3e587cd0fe220ec8778601262917be892865c8b9316dc4444133826617222edc09321820d9a099c133005239022ebc60d1699153e05081d10cb914d69298f268a172acc1df830103b707242d08efe8267142c09985d707ee013c0148d89006237d483381ef03121f043f88689033a389415581db046a385a10ccadd0bfe2b820f8c1f11b3a07ac6cc418f86622b42099c50b0052381c10c845b026637d40c78d8920ce1f0420e804b006e07ac01483cd0312003405f8de107b638fc23490fc831f00a47038df503d6062434b80370122187423f90491a4a34a42d38893033e38fc3f78f172182493a099c0910c3a11fc10c90490a02116c0148e3d1a4a381c69485bd0ff6125c0c782371c2e04cc1b18d8900623e443e088612032187431f418f8122187423f90490ff6122c02085bd08b6153c3238199073a2e644ae818f094d08660148e0707ee389492982191e4e37d210cc0291c4a00e41fb92531c7a409c4188f3f0fae20ac78b8499025e283c44f8e3f1bc2086411b8534843300a471e8e25093200e41fb9253204e20ac78b88311e7e1f5c703889f1bc2283c71f812f043214d670b8535238e1a8a10cc029043107c60f881ef1cf5170e0f88ae4880b0fe422684048a17087401483f70a16170c2e481db80f2390487f86dd03b5170e2e1850a8baf00a42e190891c81170e2e185c98052372a2e1c04f00520fdc2ac8e25071e3622285c50b0052381c10f8df48aab00d42e183e08a1700a428585551b96018c014821d08fe02440208e071a52390469285bd0ff6116c30e900520920884323848b1c2e0e748ac86a70b4b2e644ae818f831e16942ed8c9f039515562aa850a8b6f0b4c47b89848aab012c0148e071c4a38f424c8fc08a1700a42858d890a9f0d8c720450b805238f40148dcb00520874703854f0a1608661fb8e411c4a19fc50784cf0d46086468e454f9c0e088470b450b882a3892267ce4123ae391210cc47f0882391410c8e3e88c319f477b44198c3a08dc50244138c4229a2170c6771b510b5e3378daa84931a047004187862a1c1208bc681022d05ae29d86a6805319bc0c3824905ae05ac0c38d3d001600a448d92bc85af061c34c41e388ba399a0c3c187009a106416b81e30cee09c64128e4e83c7061c20c82d702d619441384187830e0b5c28541878052104c20c82d702d6013c0c381e30cee116443c847f0122002c69a8e4f1b1e128c63285b71f5a44cc7b6804b08c242148318de70f7e4a4479541e3809e0b5c33b841908c238ac7278d8f1ede19820c3c02905ae05ac00582e1030e133c36f8d3503c619ec6a044cf88b221e428780911a5e48ec2c684b91e564842170c2d7001605ac048818705c209c20c3c413009e19dc16b816b1c56061c2aa441385ae49ea170c47b0a1e078c2c787310dbe1f5216bc2e1009a05ac22e8523001600a420c867d05ae42241199037232a30042d387211a8238bc8f48413104a0f740f68e53092e008481142d78cfa1a04170816b00520b5c7088e0b08d616040a585bd2506380a16bc2e1012a02dc20c816b08ba002c014850f0ca211ec1ea83db119e0b5c1d683a9078a232a1d6c3d5004211ec287861d08ba14142da85b10b1a133c7ca8a6885c305ac22e800b00520eb41199037232a30042dd85b50e42244c17043ad82d610641d6845d0d02370c70583f9137a14546ec4505846e4bfa1d6c3d50d020e420b5c3ad02d619bc12443ad82d61a14337816b083200a487c84331b220d8c716416b875a174420c816b009a0eb441285050cee393a282c41902d611848838849106e153c2e68f191e3609041d68f0b04e10eb62828b110a0a05ac0268419005242241d68e268a0b05ac20c804d104a4a5c28286810b91141620c8461220e21240b5804d104a1874014908920a211ec28245c9872237642198e031c16146c94041a18c3a19620b5c1a102d643e46e6416b8342172434285d10096106401486811c1205ac8448e268ba319dc72445c9a1f20682138c67704a506860d082711af61a942a985c18cee363a2a9c6810cfa36049178d9288af19bc6e9427184e2115c285c6771ba1115e014841904e237341b184331b8d09c613886810832013c01484331c0619dc22b41a1834236346e7804f0d02382a282c4331c51068633b81a11b163734138c04f162106860d08dd11b1e013c93c41a1805209c420c8505211206845078dc68a0b00a420c816f06c61a045078e02896708dc8eb42718832118413891070d0909c642483cd0d3e19e479a827089633e8427087fa88d711742a944579c1a0d8c6c0444f8d02370a138d0ab1b99073600991aa81b318842e040298052036433b8dfa81b300a46898d11083207346fb80d9089e37f430e82711bf219f46ff902f0b4e157c4c38df0889f42ec06cc029039a37dc6bf80d904e237e42c086811bda013c6e0814b25063c8c6f84271805207346fb841907aa02446e0865103cd073687c80d90052187420c8461039a441a0f3c67d1bfd07460668920839b21246bf84b10052052602781478d0237b206cc1cd00531064014867703ce051c0e880d90292))) (q (q (ReplayFast.packedGroup 6 0x41408490d30a510006082868f0001041608490d3020904962c987f2820b0424000852d020a058420f81250bf602dc0c88df9029610ac55e4191883e00ec2d786810d51049620f81911bf2375c6f78661024a0baa0c8c41f007616bc93e9229106620ac6f28e1b0cfa1ed478b8e530207300410e8102820b0424869810900ae04142088f9f095a000479184670a5a37747148581049d041608480010a5a05840828001001617ec18c8598820b14b40828f231bba049470941058a5a3c8c6ee8e291c26050c76c87e7020a38bc2359169063e10ac5ff40018212434c00081910a5337042948dce85e300ec2f641918212434c0008dc700160c640c840018212434c00082f10bcf37dc7238529807616bc20f922885e3000408484770856107c329884b109220b4403927d1bf10006005810900020c648698e2700ae10ac7cf84c300ae3e7c2568477080e0184233800b0c3a38a40a581cf10e619f43e986811c5e45dc7018241046a0bc42f340018212434c0004483848243c2000c10900ae000421585291f3d0646084842b08ee101c030800b08b620bc22f848300460642294ce271bee3864723845b0f761604266845f034a14a2000c00b021211dc02b8587000210ac7cf86511be100062c3800b021211dc02b842b1f3e12b43288e131c5204c40a588070cb61f9c3f7884910be001400081830cc224341a0833d0c1e0672328c42b080e116c3dd882f099a117c09f816115862d8c0a58de48633042423b842b080e015c7cf845b0f760c6426980b7200117b620f88bf095d120e02b842b1f3e12ec2618477080e002c22d803f0f7620bc26680c7005a10a400584770c3a45942a5813b126e120c49f454b88b6176c52b4535a5c248a2299c3a91545042608484d1805638c2084c10900560eb2084c02b1c6200ac6e4802b021237cc23385fb00f200ac6908e330b0e0c6471192530076463c257431988b61a5c15e849b217904260158df309a200ac70a8ddf0212050c092830d026e247c18c892e89a3024c084c02b1c2a00ac20a84d11c66161c08444d180563c8c1ea846b1c4638d42d39253007648a2084c02b1a42119c03c813109a210449298e23007e1a1c4a38e35092e0884084901089a3121442587f10441105633e8e3a87ef298c6f942ed9fa2219417643e3a5260b7a1d7c4311bfd0eb63408e04870b23dc1b64311827a09b4455430b88c6119c73742f783fa00f40ee8a16857b00fc216849f128d0ab630e865d21e216843a980ed1e11080607682de81a3080406890570621090e40880c3005908860c48225055600dc15641a588b60af436885b9234904ce11b917e825318f41ce8a308237117428a83f882131fe4434402b821200a41fb861d005608cc08d8dcb0122095c23f90f10266117460083af0b6e40da08dc029021200ac8448e251a5208cc03c83f70c3a04cc929845d1f4e300481b91951c2e39142da85bb0e420da47d683851c7e0eac299814b0b061f9c0c1812107fe4cc2015c1090c3a00ac7d38132805700ac099409788f6146c08d90f0805700ac04980291c2e187422e8515070a0fe46fa8e3f1b96013411290750f961f343f887c320ce36247918e250b5e025a082c583249900ae0148de10266187422e802b070a02440148e17079a37d46e58037017e0c340c48225020900ae0148e171f06042403c83f7026e04a412b847f009e43c478381a504ae11fc878845d07f2024430e802b08d618fc0658539074a0c440078efc834b385c2178559061a2eaa094c0291b9600a470b83cd009a37d471f850d0bd9042617b810901260f5409941098052378417b80291a4a381c69481a507ee1874099845d070a02446e5897b04861f2c3ee87ff0212385c28285bd016e0eb47129253119d0426094830d0442042217bc0291c7e381c0d283f70266117417b8de10a2a0fe46e5804d20ea052c3e587cf105a272420a85a70b7a389401c925307c6125c0f187470615105630e846b0a0a0c2e722854b1c2d0bde01481331c7e349470381a5028a02fc3ec812305ee3c5c6e587e70baa18ca0d2c1a5026507ae3c28bb8834b00a422e81a503d614541fc8dca83d700a470381eb00520f346fa8d891bc2012c0198f91218e1f020f5c02907ee37d429a8f231c4906960148e0708ba07ac1ed81a5005207c46fa8e3f1b1200cc20e8c3e834b3c8c02680291bea38fc7128415007616bc83a87cb0fe220b40d283e31c2e125c0f140bd817a0c2a0f5c09508ba00a430e81eb040e07c42688385016a22d2268c02903d607c4103809502c202e455a814b09a107ae0148f231bea389410f803b03d518ce9318e448bab11741fc851308d616d42dd89128b9f117430e8739046e191227bc5590ba910d6421855c80cb07a444b843500ca1f32064c56909ed019606480648b8f15ec722455d88fe050405086330ab904ce01481331c79134623680291b6e39e47418033083a171a08dc13f023504ce2e7813309a2013423680290ca23fd46f0465188b6013401483db1b12481471f44d1805200fc22d804d08da04bc7fa8de107b638fc21684d1128d14ce02680291e32414483a85328b9f04cc30e80291c4a105481385cf106211ec79f925b1c7d00ae23f82570c3a459422d90ff0122224c2ed85b711ee0b64163802a8c9f08f477f41338c4e04ca2d2c2370789) (ReplayFast.packedGroup 6 0x26c012800b000204242e1900b1026213421885af0d02078440c409b884a081401280010136081c05a85c3116a0f5470586b11b9d026e019800b0bf607bc0bb8467008a00cc8b187c10f7e1fc478c809b0482079c20d41778a5a373c6e28dbf0322079c0c48225061a169c1208177033d087601985fb03de402c2d788330cce1fdc6e282250d110816012845d0016024491e83f902120f5428985111c1608140f68e28840b109479341eda17a14c20f3c3d5004211dc30e916508ba43c432e87550bb214ac0b5419187aa008c01084770c3a459422e863f0e661c8468c816a8293011404c8141139d042623b861d22ca1174048805d21fe095c1fc913f0bb23bec28883cf1f4640ec48e86c10c8a0a2c9434025800200946bf80251bee00940848dc10322052206ac42501a906460228425104905260158df31bf23704689800b02920b6c6f84149808a00d4083918b048218ac0f34109804a00ac6f98425021215e4281814701a311dc12b8efb21e205043a180d0821300940a38df9245e079a039c47700e5034623189d1090901ce12b83f91df6159c87840438ef22d02012c109000200946c580431b9a01cc723804508ce00cc69684770016187421281ef113a464c3e087bf0f8605344168f19109a378c805809b0862024c71382411c9a412422d85db22e2147c28e824e80e70114696800b113a1f04416900b05b6389a021c0730b0200040128d8b03de01cc01981091622118c2a8809108ee187412b8efb21e20e942f38e2708b64124065850114be010c70c886d0fe20f62039c0251622391c048922f0cfa07b2021c05d04ae44fc2ae8efa804b010c0128109000210940f78073040e052402180d1006617b4084802500e616620bfc0bb0b2a2b6a068c025021200040218073040e03420a4c0bb01ab109c56a40d180e619f42c381ef0d02382c70880bb0b222b6a039c1ef084a024423b861d04ae064477d865f00e6035471487510cfa38ba039c3a50282116c82485671112161c52f8e1b026203dc3e24043804a000402185531b19010e0848025000205bc281857908c648f402e84770016187412b90ff227e3bec32f85d90aba21bc42789430cfa104420f8d93237a36143a584bb08b6129c1304025808601cc22781ef084a00cc233804522c6009434081170f7e03447054073800205bc021c109040a0884039817f084200cc23b861d22ca002c0f783430b5e373c40b8555043a010c33e8dd510f608946e283bb0b2225848ec40739b8e05247148045084a200c33e87bf1c5e3c64039862a8443081408484770c3a4594005817f084a088416d8dce844307bc01984770c3a45940058467008a458c33e87c10f7e1fc478c809b0482088416d8e528443116c30e862b14be088470d417f840a1094102894302fe2132102c109000235ec1028d8d05da361401d841f0ca6212c41684ae85db11dc30e916500160b6e3a48427001e00643434205800208141788d84840b140c2bc80011af6042423b800b0c3a02cc0a582db10921984208860b040a04fc0978d830556474a16dc4671e32210c36a9176849f1c9c35385d90cb9081622d84770c3a459411a849b202e42f42d985b9093e271c1ab41978c9e0682084c02b021200046c383ad005638cc0c88e35245e10520c8c5030af2118c12b8025084a010c4a1913f1dfa10d44244109800200ac084417f8f8603dc4074149808a0092084cdc91c66361c0228467113a00943df84151c6a034678c8fe90c55009644e84250345000601281490002034408d8de101220f5471f814517f6013c7038d250a22140491e805108fe048c5098f170fce10ac4758f9f00c20f3c26181090c650096012814901a237d471e85af025e3f4424c88311e7e40448698e3e804b00040a4923d01a20144027847f012218746928e3d1c4a116c3dd8a570852152c824802502fe134c68a849f099a42f4030895b1bc238fc1ce87030dfe08140cb82fd024e15f409c83790f4a0ea45db414989a2034600080d102910426252861d1102164c0b18051009e1ff412d90a5215e1b9c27f41058cd6029a068c10921a6041408490d300020344084819105b63c8c714858108c63774028842b049e3e7a16dce471c4e378c2318581004a093e256824e83231a042918051009e11fc048861d1c06116c3dd9049004a122c290839d0dfe045c68a92dc82ff00fc0c84109800200ac02783ac81a3000401580d10212434c027841f1e4e3812084c0d1020b000401d84af10262134340841f009e49d2068c001009e11fc30e80d1020a1662068c02b0d02002c027847f1d0a352c417400182120344000817f0a5a048c6f0417f8212434c0008df50002372c08480d10a5a00040bf85fb1bc238fc70380bf22c105fe084800101a2385c296847700ae10ac7cf84ad1bc238fc238830d044a05fc16d8743090505de8d987ee81a3000471e810921a600046fa812f01a216bc0008e3f0a0615f417640d1800214a471280d100f20c62068c10908b61eec02b84291f3e04ec26980011c2e042423b8429080e015c7cf845b14ae16cc3dd803f2002487c05b80d105120a3403c912316fe1bec0bb45298c3a042423b810500023892082c09300ae116c30a810520910c7e2158f9e85d7119c0a585810ab5064623b8429080e1a1a082ca570852101c86040018002)) (q (ReplayFast.packedGroup 6 0x2cc8c68a970306386c0a581451cb904467c581c514721b2c15c8297054602ca06ec0010466051c0b781fd0165025e06e851b07b611dc30e916500f2000409f81310c6e0ffc3aa8705012e044425f8574812f000423b8079027e04c404980d1012e06441e980570165025e00080dd012e11dc30e9165027e146c03c813107fe1d540ef811902a60b7c04981e10cbe0f6c31b845f01a208cc7b982971ea20c0426e819d007a4b320cec18315622abc3bc8e20826308cc098819d018105de0bb8c75149a32941968cae82b313848ec409784aa056404b41f38cfa07b20f8c425083e36b20f6ce531c5e39346c9803521a1079e66481f313be1de466541e183f641e41c040c18c3a45941198013004e030406281c3039647a40fd8ffb25de084206ec0d1000204fc06e819d25aa06441b780b2833b08cc3208131231a07ec8204191846616ec0dc87b7052d04c61a2864081bb04fc22f80dd01a211dc30e916500f200041199141030600f40fe81308307000411980b30336051c54f8347065a2ac44388aa082df09540b7417382e6118c41c848482e705cc0c14177874e48cc63a41738fd21fb4416857307ba3b1a0a7caef16120d1c1968b2b10e22c3a06ec09301a2000411980dd1b06015c0fe813f02e60dbc96a82f92082053a0b9c001007a07f423b861d22ca01e41199141026341dc0e281c30b76009c81e8119116210ac098416fa1e20e6414740dd9c361604068802b00c61094059845f027e2a94555859509aa138427684ef0ec62aa45538aaf26862a3c24382f301ba220c7b084b4828f09548788399052504c623b861d22ca04c412a85a8826344e483c8f9e81a304c4136813b01a20456000847704ae43c477c8efb074a3ee4119807921921d54917815b0aca0a3c8dd83eb0f7248d48018115028e3882068c131000208cc09d826d08ee095c8788ef91df60e948fb805d0122058c16480e901a2053c5bf814d237d053e1e9918d0c8105365bf828d0f220fac0a3c33307164cfa068c2571df611dc87883a502c603bc8de84111c3638642bc850301a104c6000847704ae43c477c8efb074a3ee4119861d22ca01e40ab8faf03f60a3c1de83eb0b2a4484098845f027e258c5d6413184ae3bec23b90f1074a055c8908e21022b117c09f838c8217305461a833918550426330918723d9041e39a8646820703dc0228fc48197011441240659df248c418d40498c3a22047c04003884e46f2000c0031bea000c01580011c61011e81e905e804b2ba4575832515d900060018001004a032c6c48e25006607bc02485fb040e381c0238dcb016a011445a88b707aa38fc2388064808f000c02340498006040c06580251c4a000c6e58e171a52000469280491c0e261c33f8e44809314b46f08d291b1234940248e3f061a02fc36941038006032c0128e25008f34a4692845d008d032e01280030002032c0f882071a4a362471e8d291c4a040c6e580b5020e378408482db1c7d041e30e8477116a412422d8d291a4a041a081c0010196081c00181f1004a389408180bb1c0e087c4c881410216378422d8e3d1b12187433f8e450e5e18fc2d38bfd0fde3c5c7fe410b9a4a042a081c0031c0e385c1158103000202ea083c5db15ba187410c863f0bd61afc0838ade820708e456540cb804a000c71284770c3a459403c82db004a000c71280011b1207bc71e8e3f0196372c0f781031bc204268ce814d0f961f747fe4103806601e40848411187d032e22d80031c7a11dc30e916500f20004048805d21fe095c1fc8efd0bbe176487883a50196297c70b81150262040c6f0816302760c34164820916d5040e22d81028217109c084c45b08ee18748b280930bb6412431f83f107da003c364840b020f176481e41038bb618b481e4025800600040128d890206381c10f90e71b11040e2fd8e17044a439a012c00300023624211838e800700ac0018df3000600940a3404787f2144c28881ec804b00040018d7f084a344c012800b0212370402280471e32212404f8df1009237e44c383ae813f00d408340478002000c6bf800b004a04246e080450a5a375c81a918b1bf209040f340038002011c0158d870002011c0b780470002002c01281091af6119c2fd8d830a5a35f467f81031b0a0624112830d009236340a6850d029e090410a88010f6a1f843e8810b0006027a0a7c52d1afa17ec6c1800b08ee0c3467f861d0cba43c42ec8f07029e3efc4ab414f88ee117430e905f207616e47d640498bf618741ea850f0322079c01085b90b66484c0244103808e00040058025021235ec296803b095e20cc41587b51e2e05cc00085fb1b06040c6be409b81760412024c16b0e424a32023c04700560eb4023802b084a01246e481ef0066458c3e087f1004a17ec1fb8e1503120aa2024c04700560094048811b07aa377c8428e34808f109404d8463004a14b4019800102ee07840238207016a170c56a84270409011e0f081770136009423b861d22ca17ec13484630a5a00cc005864b03de08144c3821d0862212c42687dd0fe21ffc3e19163113a34246828dc51b7e0014001804700921434186810b029e08940ce8215054e093210ecdd5253637aa102cdc7253637720f0c025247a002c22e83f90a2614440f6802502ee002c084859882ef00cc0128177043a1a041a18dc282ef) (q (ReplayFast.packedGroup 6 0x7ec06e81e11ff641e406080c301d204e48f487e306fa0dfc3808274823301e4000807d046e19042dd84770c3a459422d816f02323fcc34e8489252604541db83bb0ade0c942ca816d0822197c142833305660ce63c2877316a50cce5a0860d15b50466000807d046e004c23b816f00f219042dd85a70c3a459422d91410666104408a83b7077615bc2ca8339066e04644ca838d03d90ce623b916500f20ce4949927309f10ce623b916501de1004981433782720d4c960433380c211dc000807d046e05bc03c861d22ca0c941db8114864b41e486c82de84df09e41378acc82ff02ec5a0860d02fd010e0218b42822b4b5c08a829685f731e4634832518e10ace4b180c790823b1203ec4770002031c01e807d0566015c4e684df05d310ac20442b380fa031c22f813f08562abc3058aa4812f11dc02b8269007a3f9c01682b320bd01f623b80c700ae09a4000807d012e187405b809107a20bcc174806105cf42bc17342e98856031a173c47700ae09a401e808b1f3e06ac078927684bf00f41df8a012381092623b805704d2024c7f38046843b483447140c7827e031a0f6c1ed1c8907c672281f103d9081677c809c8337085c3f940ff919609ec45d40c788ee18748b2800100fa16ec04b9141018e0b9c03c821d040a1edc18d8b69002603fc31b8069136e111427d819b008e0e740e1835d0f221e748f4801d0cbe122c247825f263613e207fc001018e01f42dd82050f6e187423b809700f20c6c173824905d203fc585834b15d10ba654f8a9b068e2ac2124ce0108be0922009c01324dd092654d82791531081604b82e7000201e406384770c3a459403e85bb2282081447f82c5049218dc023887105f5092604b82e7018e08e422f8248840b025c173821d000201e406384770c3a459403e85bb228208141748637088a011c16742e985d2380422f8332840b025c063820486671a3454d42fb84da0bec11c8aa1064e2a8a18dc95d05fa060a174c33f06362a8c19c8a9e840b2dfc11c40df89c23e7a063c4770c3a4594000807d0b7616f404b9141036a06b40de81bf0c7618e403c804705da0b9c136821d20be0ba4063835d005a01742f78a9f1542100c06f82051549031e249839f018d011e0498046845708ac3c3877516a50c6e57692c315f50c4647d929309b60182124caa315620d0454d418f959e063c571421d81260c42041c3c508be04fc299407d843a092403e831b0106117c09f8aa50c022ab218dc21d00ae000401e807d200d0ba62cb82a71c01092603e800105d20872012c24900490a6e14d8b24843b01f404b84770c3a117c09f8079155a08744ae8183060a17fc55742e9807a273210ac0010c821874313845f027e2ab403c82150ec6064c0d881b312ba2b1c10f821111f62ce203ec2e905ce015c03f8f9f09be01f409f845f17810c663d387ab0ea63dd2186c01325150ba6174809705ce02dc02b80811f3e11dc8f8800103fe18741e882f322a508161028e1685f32fbc01642a9855232d4650833719590ba600082e7007a015c17442f388ee082493642ed9df248c47ac42e98856022a173c09701750b461688cf30f0e3312168c7810efe1de466142b983e24b6476242a9978e2eac1988ba0854f15845ce8ba706562e7a080c77d020234ac58e42a38a324a32149cab117ae2aaa12dc15504b509a636f8894849f11dc91e86ac849b165405d817f163609dc57a424984920cb48d34249960a0ce458642398492385a115cb1d0eda2c82110c0b512ba086210fc2c7031a060c0e44219843218343018b46813b077c12e865e80df0274037832b067a2c1210ecaad042b180c54c41839732060c1054211953e2a845588aa30ac21bc422a4209874a0e8432f419189c210220c1cf0905d1025e09f809682d338941ee8e3d219e38fa08ece3d0b8e38fa04bc0dd023a025a06ec47704aa03742d48efa823b117c000811d00ae013c0b48001023a07f40a6c38901a104760008233029a19042dd81b903221edc08e414da31a28e40fd8131852e0476147811584ae02ca04bc45f012e385c23b861d22ca01e40008233026216ec08a8077215e047208cd03d02310476000804f06dd045622f80971c2e01e4000823308ee060c8fb8257022a3bec8788ef916fe04740a683c2823b0b241de81631112030408e413180f2000411984770c8204c40e28f5b03fa2dfc0c1828d23ed0816212841f1b45067683c841100c2423c7cf419b8c6e01a442a839d01c7008c0e140d196ea18345ed40978336434c0cd800101c616ec04b813b04da034403c914108ee187405981910622060c0648d83087e18dc2128aa5097e081455584ed0b220672102c5770b161d920cdc00101c616ec04b847701a2037430e91650466044403c8077215e0dba0b4d2d5054504460b0813b04da00040598191152e060c70d814b1b89038e23b80d101ba025c09d826d0c3a459403c80010466444c08880e302d207f40fd8ffb0166132416885750cae1d441e1829282d3000481b84430466444c320861d1f16071451c86cb05720a3c14b80b320f6051c3a88178828f11dc32c84010ae9038e2a880010466190423b80dd005627b40af918d01b6132407181c503fa02cc0cd818315522a3c5568a9f096e0b9c35d8859101205a2088c0010466190409d826d08ee058408881fd03f6) (ReplayFast.packedGroup 6 0x564277929305be03043aa856523d2030c80640c1876e11dc30e916525260b7c31b843f028e197c0748153050212548f48313054501ce23b8079000208dc08a812b03720dfc0608138808f01f400d81070c3a01e40009141008e0f6c81b919500e616ec0648369021e2762083c3bb0e5e3f32023c00100fa006c03c80dd087e11dc30e9165046e4504023864124421cd43918f4f0d4e1314949856d05be42840a980b3132a04e48264047800201f400d807901ba110c23b861d22ca08dc8a085bb008e0edc06f8107023a1d5435380e7098a078454e8657052104768b281df260e2b22083c001003611dc30e916500fa011c1db80df23ee03742dd856f087e110c03c899502722abc542860d02be03a40f08a9881bf01e414280b325da3bea023c00100f2037421f844308ee18748b28237022a04ac0dd81ab1ff603a4078856c8037000403e8237003634742ca8046818f11dc03084070649011e02380c7000201f411b801b1a3a11dc30e807901be191c391836502da08740e240df800201f40238079018e08dc00d8d1d228211dc30e85bb0ade037c391806906ca05b48b28b690636070c32c86a7013a008c0bd83f909163c9427c40df800201f4023801b020e031c11b8d1d08ee037c02e85630135037e000807d046e006c68e80c70b7615bc0238107016a058408e80df20be15240ce899503d9087617e80ea83db0a4c62a89631ddd06764ca8aaa823b011c00d81070271037e05a88d7023a22aa023c0c7000201f411b801b1a3a450423b861d2112126c81b919507620edc03c916502da169c2dd836b136e06742ca80470cbe0a144ca81ed155e1e1455540c7800201f411b801b1a3a165406340db82ca270410e40c78036000403e82370c3a190c06d800100fa08dc00d8d1d020e037c2de82b9022e031a083c00100fa08dc8a0861d0126417c127851d0a3e01e481e91e9020d037e000807d046e006c30e80df0c8507c605a8f9b0eee347c3c48b5281bf036c000807d046e006c68e84770c3a07c4391806904ce459430491e920be124c88b80df00ba0bcc1e9832102720dd206fc001046e187406f8f4f058a080e896809c81bf02d411591210cae257408c80df066507c600d800100fa08dc89141eb96562c8c3c18b1881b7000403e8237003634742ca8001003640dc2d3807d046e347484481f101b6000403c84770c3a459400d903700fa126c8f482e520be124c095419183d60642095c4770c3a459403c8001046e03740f0811481b7000400d903700fa08dc68e920d0229006e000807d046e11dc30e801b0e4618dc39780db06ca05b40e281df0cbe0bf4140820a81b7000403e823700361cd431b872f0256187406d912105e6037411041f3816a08620f5c78b03d506465ea8787176d05a63c38cc081b711dc30e801b22ca01f431b87230e6a10fc00082372282077c06d80790d4e05a425d817f1732257464f913708121384186849482ff10fc8208f8b02e7064424a416981b6000403e823700361cd431b872f0256116c05d822b1c220ae41598b1b04f62bd2095c9030dd6071206dc61d003611dc32f81df22ca01f439786370e461cd422d843f00024504015864b2442095412b80791e9e41e40ce82df0d4e036c26380c30812125427080b304560acc58d8b41168a2cdc177838707f90476095810f0b0a15fc723410f958237aa075c95d1732082c78481d50cc5037e08e857b0b0a3a6200dc43f0886000403e8237228211dc30e91650c8216ec06f829d056206bc0e0801b069e2da41af9079005a043c0758169078d047e1378262823b3a7c2bf8e9681d711dc8b283bb0ade16540b6869d061e13e4075915b2605043e30e916503be1c141a482de8037000403e82370c82037c0e081af03720ac414e85a708ee18748b2845b087e110c087801b02d22424481837b027204740ce82090eae047a08ec59503e607b408e82d082d31d2c3a991e920f200b4061849107c50466569827904c5006e14e847722ca077c32f843902321e9c3d184ed09ae0c94204839b0036080c1bd41198b2a240c6638e111c8a258c126410f800201f411b864101be06e408a40df800201f411b86410b4e11dc30e916508b6110c08c807901be0c6c4ae818306fe0ddc16383050606043c380889b017604e44c880e70bde0e04201816902e32af458c8171152505a605d860b152a2c740b88ac4821f1e8c13a40df8002046403c807d046e19042d384770c3a459422d843f002602ec06f83a716d2043c349817f07721d2c83c819d23d20ce425d9293153a125416f8657092e13a48068141067a05a40b98a8904de160493f433d81762a24137862e867311dc903417f8d2616540bf819b92c60472087c61d08ee037c5b481190176000403e8237002601e432085bb22ca116c21f81df021e0ee416f819b0f3e0c9426184e1092a47a4382831706270d4c4ca8536833701e41dc82df20f202ec11b80130c821e8468a8325098613cc24a91e90e0a0c5c1a989952341043e05d85950ade0ce415c82b30665037e08c80bb000201f411b801300f2190423b861d22ca10fc1bf837702720c4c0878317132247a404e8909067a41e40cd84bb01be12520cdc19b20850cf64948793061212ec272849486730ce4021427583ce07c208cc00100fa08dc32084770c3a459422180790232))))) (q (q (q (ReplayFast.packedGroup 6 0x16d42d085e503860b6400a84cb1fe613e206dc2d11c750066481856f00320ddc70a4043800242240088559085e08cc320919508ba010c87f8595033606544838c390c1a3372021c559085e02cc021407d829e3852021c59503362c8a00dc0f109950066481856f02ed004603c80190086004402b801b08ee000430e807d0baa30045b48237016e097a03ec001021e006a00cc0430036006403e809101b61cb408040db8036004406d80dd8856049206dc07d08a6024400c8043003602dc071407d8c3a000423b91410036004422e805704d23e8c7de85130a2247a430e811f0035006600085cf0035004603c807d003600441ea80dd08ee006413480210002450430e80db020e1ef4151816b0b7611ac1e2410788ba1874083850481b711dc00d801107aa006413480210002450439980da81bb11dc00d801107aa0064134802108ba00048a09037232a01e42dd80db8e4205aa008c01b0002187403e801101ba0b0c16680db077d0376000801b00fa004422e914108ee187408e85d508d645945b4831b017203742dd8fad077e2fec1809216823b000400d807d0022043e30e83c501b708dc7ce401188ba11dc30e82330bf640dc8b28b69180216ec1e181fb002101f603c8043003614b4000914108ee187403e85d508d6300439688c1017216ec11b81b5037a0bb47d6806f023a2fea03ec04300361174000914108ee187406d807d021e3e8c0488100821f006c06d80430c3a043c08fc45d0c7d038e0718bfa821f000403e845d228216ec7d68bfb07f2040605b80e38752232a06dc0430036148c00091410c3a189c19182370a0a1ce42dd80bb01c63eb406d8bfa81c71b6436d810112a635d206dc193021e239c46580db0372230c35b82e30531010e00d845d000211dc30e903722ca010a008d14105860bd47d68bfb0022038a08ec27d1c0101f623b861d22c9010e00085bb08ba450423b861d232a01e43908fa31f5a47a453480212085006e23b807d0086006c02b82e9000208dc01e8477248e450425d811e812f2c6c3c38b408087006c86980010036010c03e82371a3a11dc30e8097023a07f40ff8b69078d047630e8477012e2da4000807d046e006c01e92f101d311dc02b8269085601844f44097800201f411b80431a3a165400d8057007a04740fe81b9035603a40958097012200847df80b7241e22bc0ba88ca82571c8c18a837681d3000403c81f703fe11dc074411d800201f40219141003616ec01e8249000208dc01e92f108ee015c134842b00c23e7c044808b09762fbc85791e902de1c8c3ab83151ec6074c1bb40e980ae09a4215832481bb08dc30e82030c89011e0ab83548087000400d807d008600f402b894f0c6e10fc23b82690c3a10ac03083251f3e12ec8f48757030d010e00d8001058a0b1c01e8057129e110c23b826908560b9a00dc00100fa08dc30e80dd0c86000403e804700f208dc06e80430036450423b80e9023a047e30e91650c821cd42d1411d846e11dc2629293041605fa074c0dd000201f411b82b1226e011c16381331ea60b2c03c80430036450423b86410e6a1c8c35384c5081213848ef8995027202ec8d040dd808e006c000807d01ba01e4083807d0036011c06e800100f203a405a82371a3a16ec8a0861d023a215c07f410f9176232c45a80db04ee384207fc0c901fe043c465411d81d208dc68e861d05960b1c16282b101be3ef400880231176232c12e81c311e623ec087ce110f0e238a06ec043008e006c23b861d087e043c5b480dd078e1e5c11140dd8c3a11dc000807d008e01e418d8b690086006c11b82b10602004c05d80dd06aa15940ab809c821f11dc0008637087e16ec00d810f097e09ac000807d008e01e423b861d0036047c94980bb041608dc42b80731c22047408c411f84121d642ba411da52611dc8b282df153a142432b809c821f11dc00d810f0ea210fc111410f808e01f431b8001046e0ac41bf837708ee18748b280790086006c08791e9062e04e2087c0bb0272477c271899b00e701cc3c0878716a101ce58e8779163d010e000807d046e18740218643000201f40218047003601e403981078b7608dc8a084770c3a0c6c32280c906ca01a407140738036010c000807d046e3474023807900e503a691e840480e700048a084770c3a459420280b500e5037e28b821280e716ec30e80c90c1203fc7084043808e006c03e8001087e010c259807301860f1c1cb887e81870bf409940c182720dea039c00100fa011c0218237017612cc060862700e6045c26740c192060c440e2407380e61e2c3c28b1c80e705a45a04043800201f40238079003625bc22d843f046e11dc30e85bb0c6e03045b4831b01864a4c7fb856f017601cc20880dd1a4e097408f8e11008616241a88e0881bb265409c8536818712fc00d40c18c6e000403e8079003625bc21f8443046e11dc30e84bf252615b42b582090eaa4bd415881af03820802039d1d9258a2294007801d24c1011e00d807d0002450423b861d00f245940238073093640dc8f485bb098a145c0648021003205ca039c001003601e402384770c3a459403e8237228210fc039864124421cd439186a7098a4a4c06e907905be0564061849480e7110c000801b00f2011c23b861d22ca01f42dd863701ba01cc1dd83b70ade41e406f92c5097e) (ReplayFast.packedGroup 6 0x6e00085bb0b6a005423d8011005618748b2840d0eaa47a400f80010022036c015801b120604c405a8013204638ec27181ea803f08cc31d8117016a09f4064401b8002004406d802b00860a3c12880ac802b0044000861d003608cc11b80cd007a007c31f843b002a2da4563850a80ab420c0e681c903a206342f74015802a187400f863f08764594066801b00020154440806f011a49dc04080a6811b005400f806f042e0004066846b00360154028803d046e08cc04680cf827e117c068408d8c3a18fc21d9165088645c426d86e509da01243a5805307120732037c001019a005400f846b0036015430e8881046608dc31f82390876459401e806f034e06c493b8017027e117c7ac82a680df015400f8c3b0002006c11b8389019a0144000803d002a187400f863f08764594235801b1102004411982370472110c0e681c903a206340d08115027e3be41544055803600041198237002a187400f863f047210ec066805500de1d4c990406f802a187400f863f0036033421d8001046608dc11c8055016e459401e820500de06c407c821880ab000411980b70c3a01543a987a70f46197c278839b011a06c40374055800208cc05b861d22ca00f411b820500de06c44134053a1ea429a00fc001019a00f400d8015002218742da85bb035a18ec00f808900aa024423f80510baa0fe4016916500a61032044c2d307320e541c24055800216f400d8233046e03340de81b50472007c00a85b5011202dc0678bb3007a097c07c8055160609741b68ef90bae063a067c08d16562c24500833107262c3a044c001007a00440158411021e02dc044882716060e641ca836c803f006c31d8001035a16ec2da80cd007a0054008861d1182007c048847f00a217541fc840d005a014e37f903d0926148200fc01b000208cc11b8239037a00540c9862700a602dc0378ef90f4e1e8c276801e80a70054460801b000206d4066803d0466104405b8089011a209c02a805306321d4c27887a2819b000400d82370466005430e80cd1f4a25740d8863f08760c6c0c18239060a1e8c77c80bb00dd0336000801b046e08cc00a861d019a18fc235843b01760852066c0cf0002004406d801b04660054015861d0b6a16f42dd81bf0c7610bc072809108fe17541fc9165081a1bfc81e852109261e5461e80cd0159039621780b515aa27d470240cf8002004406d801b04661874067863f08b610bc05d80e481db02d4072d3171649033e00a88c10002004406d801b046e08cc3b181930c4e16d42de85bb037a18ec06785d507f240f416780bb027609b410840cf885e02d411c801f1df201ba00dc0150022000430e8c010c82448c7e18443020245942db874b23d2039407681630036033c3ca83bf058e0582067c01b000200543209123088618747e19165002216dc080874b23d203b40b185bb248230040678217025601dc0b0c8f702b104ae0b1838909b6004c24a4027a0ee04aa00dc001002a190489184430c3a3f0c8b280110b6e04043a591e901da058c01e80e502c21e543cb83b9102205a404280b701e6009c00d848d09f103ce8b285b702c600f4408808507a6074483b865d05be028425e80f282d30d6c8574163807a07fc0d5824324ed058600080150c3a3f0c8b286410022448c080874b23d216dc9208c01019e085c07d84d509b61eaa07dc49501ce030207cc4f30dd23f72067c00101da00f407280150c3a3f0c8b286410022448c080874b23d216dc9208161016e014404580f90f56139426c80fb019d03e605b800123d20c1c27584df019f125407c80e7214a058c0674161807a022457c881081db004407280150c8218740008a05085e036c89181011f8603b43ca831b02bf02ec32a40ed8c3a00045028011085e036c07286410b4e00ac05d8b1915de09ec7478e851d22157c6cd40e58002005430e8fc322ca190400885b701ca00f40fe80ed02be0ef4071865d0b42414a0afc001002200543209123020203b477c80e503fa3004015828f0cae38540bb838902b3117c09f931081db000400a861d1f86459407281fd007a1904008912302021d2c8f485b70886490460083bb25ce094406080e701da07f49738251077642bc956881125de0f4c25e913101e503b607684e704e5045620880eda15e1ba48ae40c186420302072c001002a18747e191650c82004489181010e9616dc2219241140a300406d842f01ca3be407681310f2a0ef4088825721fe23e447b82d902c604fc1ff4111885e02cc32a40ed802200040dd81ab1ff60654076925f21fe0442072c61d1f86459489184430c82000400883bb022a06ec0d58ffb032a03b41fd90ff016605c2053c051014e341c048803d05920b7407280ed034e3f720a7c61d0c7e079c21d8659013a077c2f282c50d22215a00ac015028f004401580190cfe045a052c03d05b20b1c0fb9077014a3f72095c8f70c3a10ec2f74125901a0db208fc40d06da11fc12e4117822e3a3a08ed1811d51006e248801a821f49ac6aa4107907a3b6a080c61d0876103200fcb2b16122cb458c86ef0ed6007a06dc4111f421562021c0b516562ca43bc801992a63b6a00ac011000200ac30e9089046646547e1864108ba45942dd85b7081a1d7c484869d008600f40fe85950336006406d80e3002a1972071c0010466094414282f6802b)) (q (ReplayFast.packedGroup 6 0x7431b804300e201240234073816e08ac71d40718e721654037c19b003202dc04b4049a24201dc47b8524808f004401580b1002a18dc0218013008e25740ca912114960db2023c0010b7a004421780db005602c400a86370086004c30e801d01721952021c61d08fe0fe42e4840c803b3d3c48382c7058a448408f4013805600440588015000218e430e8043009e07f4147829704aa094489088f7081a111c225801d082201c403f804910e2004c02387211a4247a403784d50a823cac98893311c6a38540848dde80df16d453491e9207213e425e849102ce4ac2023c595008d004e03486390b7602c436c890300261c8409f805396fe3852024c02b002202c400a86390002010c0fe8297051e0954128861d22421034223801d00e2112c03485bb0bf61c8c2ca8d210026011e6638e3a8027240c27384db0026014a00ec63903fa013c03480b104ca42bc83d801d0386240c05640438056004405880150002036c2de842f008628740ca90ff0166009a021c011005602c400a86390261009e59485f3164d005e17d810b0bee32c41968caa802b0044000861d002a11ec00b80270ea22da420684b300de02742c88048804f000430e8043004e465403980168087000401391950086005c00a804700a2101493282cb078d011e0008027002e005423d8011232a18743228237100a1812013c043002e0054000802700de011c045c05124ca020e1e280c3078d011e0008011002a11ec00b8043007a110c013806f0c3a2da43208a4f046e0a1c02a402788ba110c0008043007a005c00a847b002218742da85bb020218ec36d87590eaa47a40b180831e3e009c009805103a20f141e3865d008e0bfc190808506fa028419b40838002110c00a801102021d6436d80430eaa47a40b180170b7615bc31d85b508ba00f423d802b0c3a038c32e85a1160607440e180e717062b644ca8e3b045a1de43068b7a80df08cc32040438002005c00a861d00de465402180730122000430e85b50b760322021c00100de465400b861d008601ce2d286468087000400880db002e00ac2de85bb085e15bc021406f802e005423d8011000201cc037801108b610bc0008017002a11ec30e8b6901061904119823707820c0461d40838c3a11ec5b491650022116c217800101b616ec206856f0eaa47a425c815f08f6095c87f88f705b20b1c07e88f90aca13f2037c0110002005c00a847b00de01ce30e831b04660a040fa90450c8101be008845b085e000406d8017002a11ec015861d16d201bc3208233046e0274453804280df004422d800101b6005c2dd856f0221005e00a827f002d006e3ac90af102241ea00bc0010c3a01bc00d803d002a11ec008802b22ca18fc320845b08ba08dc039805124ca020c0d381b124ee142400b813f08be020417682a7023a0232041c02b00220054000861d00de18fc22e8641046601cc00d8019046e10fc22180830116079c77c8eff0cae33d49228565027609b41c6408b80a200f423d890309b613b427981cd0ada153c0424083802a014493280010c8208dc30e863f088611ec8b2803d011642bc0c681df04b207240168ef9248a0382039c00100de1904119861d0c7e110c00a847b22ca006c008802b01061d640538019018207dc04085ef0bca01cc34886ea818300ac00880010c3a01bc31f86410466006400a847b0036110c01e805512060392053c03d014e07fc0d3927710220fec83d40a7807a029a041c0010c8208cc008802b029e0062037c01b002a0044000808300de014493280910b7616d401e847b0c3a459420680c90eaa18ec8f4816301a20304054927081830244028926508f618748b2840d0eaa47a40b184b90b6a16ec064863b01be0f5403f80c107a6123491a80fb19ea195c0ac40c18122004c18480f280df006c00a847b0022000430e9165081a16dc3aa91e9019a005400085b50b760044015861d018208cc31d806f01910306000801508f618748b28011081a1d548f48083003600ac06880c10032039605b80728183448c22e844308f618748b2840d0eaa47a425c80df0b6e00f414782970cae01fc0ac80c101f64ab407384e103b2054c2b640d19206139c009902281070054041801b00a2499404883d5000216ec2da803d08f6004430e9165081a032406f87550c7647a40b1808b215e0b1c0c69053005a12e424680fa8107000400d801508f6004430e9165081a16dc3aa91e9010603360da81630886448a041c01508f6004430e85b722ca000400d803d0106029e05b88268107000400a847b0c3a4594008840d0b6e006c01e8233232a0a3c22e82510cae42bc83d915d003a48240ac8389038501be0b280188037005400880010c3a006c04883d500de10bc22d90890b7a191c11b80bb0105023609e8e1504da2eac5e3832b176901be000808d0022036c0158641046601ba046c0010b7616d400a801b0122004406d802b0c3a032431d801f00df006405d8b190f022caa00fc01121fe0654098401b802a0044000861d003610bc22d90890ff616f47da84b107b6191c2748237016a04f41368a8f155605f4551401b8036000400880db002a11ec015861d003e190411981b303622574021821f11f5007e00a847b0c3a006c000801101b600ac90681950cba010c14180731c75006e00080110036036c320823301d9) (q (ReplayFast.packedGroup 6 0x2da40414043863630ea011c6370085007623f80910c3a08cc12b8b6922ca2dbc2cd865f051a448401381c48033004c0158011016200540008019003a014401e806f008e01bc23d803d0c3a2da40248a4f00aa008c0e4406f88f6187431c8089081a009c3aa802310aa48241e340518056004400e801908f602c400a8013136e000430e80db085e02d459488cf004e2c94303831b15a9009e30e85b50b7618dc064401d803211ec009802b002202c400a80010c3a08cc5b49165003a00f40fe80e316de19742d081c2803b006401580110162005400989b70002036c217801d18760a3414d401d8c3a16d42dd8637019228a430685f312fe065451240198056004405880150002004c00c801d007a0094013804783ee0bf4023823721260a1c1cc809706d9011e30e807720360d945b483c0804f0094000802b002202c400a80130032007401e89b7009208dc4028eff03b6179434d8a30804b00ac0008011016200540098019003a0224690802505fa011c39183c0804b00ac00880b1002a004c04491210032348431c8001003a00f40b480b7014a021447b81dd06d900764db80b101b610bc05a8b29003a2c9430384f705fa2e644ae8f09233500762178027032a195200cc01300560044058801500021874119801903fa007480d81c516d22dba00ec00103fa00f41198013005600440588015011244845b781c30b420db469080e28033000411980130056004405880150c3a10bc00c901b00de2da414092ca8033004c01580110162005404491210032006e0ca828106d90066008802b01620054009800101b626dc0884013803a00ac00880b1002a0004009845b0032024422683d50c99006600980011f6a0004009801d08f600ac00880b1002a422430e864d0d361bd4598809c80270074009802b002202c400a8001003611741ea903706d2006200dc01d002600ac00880b1002a0004012803d00360244046807f03ee07fc0289265011a024401e847b0c3a459493b90a1041e14240408ce30b42202c32b80f10d221a6c2ba873f046e444a03fc47b1dfe076c2d081c7046e04a200dc02500fe007423d802b002202c400a80010c3a026c0fb801b046e17bc04bc80b0d221a6c39f401b8002009404d81f70056004405880150026007423d807f012e18748b2803d0c8601dc22181a90036020400c822b0eb21d541eb83e5132a413200dc01300360004008807f005602c400a801d08f6025c05b829a80370004012809b03ee07fc015801101620054009801d08f601fc04b861d22ca104408380b7003608aa04dc0010056004405880150026007423d807f004a00f4024801902ca015611b861d0252015204bc61d1e9e28741628133047a0272012c07f002600ac00880b1002a00042178025000200ac00880b1002a004c00e808d01b602ec14d408d92063d3c50e86bf0266071439f863d0899009621780db016a009450e829a80ff004c0088001046601fc0fe8a71038a16844818efe80ff007423d861d22ca0004119802b002202c403f825721fe04c40eb859f03f6083a03fc0110002004c119842f0056036c03780b1002a2874038c0b3053501be9a881c4803b00040378fb5000201bc7d087fb2112116c01580110162005400e8a1d00fe08dc80186f50df20fe40388019010208aa03fc00100de422400e801300560044058801500fe0d8c23f8001211200ac00880b1002a18744ae819922420b2c075407f8d2e01c650e895d1c0a12c489081f10d023b6a037c013000201bc22e9037028d01be2ca806f003a00ac00880b1002a01c400c8a1d011a331a037c01d00560044058801500e2165450e806e80ef406c30e81cb0b4217ba038c011003a00040fe842f002600ac0588015143a338c40586a10d2212ac2ca8890803b0074009802b002202c400a80010c3a01c4048847f00ee01fc00c808d03be19642f286910d361cfc21e8cc6811b44841d283a30ff901fe11b85050e46444c0e280190b2a0f941ac8995032101de23f80910c3a00040158011016200544818f4f0d7e07140e6908305920b14099863d22420e7432c873f03a2046c01e809a80e300040098071003a00ac00880b1002a009405b8219007a240c7a79083060e0212038c01d002600ac00880b1002a000422d87fb00e201ce048847f07f20e7429c864c80e31fec7d084e70d2e07ca024c03d0c3a406c32190411f16110c38481d10bdd009606d842f01d90076009802b002202c400a80010c3a08cc81b828f203641047c5844304aa448432c8131007a0742009c02b002202c400a80010c3a16d42de85bb0c6e004c23d80c90122007450e81950cba07542f781fd01b610bc10d8a28803b187401580110162005431b80010b6a16ec00980c90046024403486390386240c00e80b701fd0076000802b002202c400a80690c72187431b85b50b76004c06480230386240c23d840d0eaa45948f4802107b6007429d873e803b17ec1b88995126638ea009c02b002202c400a8637000218e40098043003a28740dc8049016e01cc484802504710126008801d005602c400a8a1d0c6e010c0098070808f1874890804708961032023c16323d10076008802b0162005431b80430026000430e801d008e16dc22580710c7216ec05b807302f204647024047805600440588015000216ec31c80130c3a) (ReplayFast.packedGroup 6 0x109473e820710ee08ec0f784271829008e03b80a5001e030c01191fe814b01dc0078029016a010406a831d014903563139250816b003c05a8029001e3814572820701a902967da8e9280ef003c03b80a50002367a052c077001e18a204dc2252101003e007809b001e02f403c800f00ee362c33b8cff1b1e261c7ed406f844e01ba017c8b10569003e007800100ee0274000802f012e037422c825700023bec0a08d43063a109c29884a30082479485686771c9e02946fd8581084a03dc28a81ef0a9a04843e2402f800200bc06ec677014d02be78b8f4508c900be04b80011a860c7401786771ba2393c2128066812f00042e840438b26010a02ac45d08f2024428780d906ce187c2c684bf14d2440441f400f801e103a012c58d2391003e03b8079001e015404b8029015e19bc01289870cfa3b92057c0290cde02ba066c6731c75025e01484f480ab003c048807700f211e491e86850cee015418e84270a62128c011804115723f3c77d901f058e4b8c27f859301bd015618e84270a62128c4e385b92445008e2138054801f01dc0078097019a00a401140cd8cee00a40228e391c6e3ed48db88a31be5028e3378e38804719bc738400f80ee01e433b802301ba116405184a3063a109c298868b001e033406fc66f08c1033639885932122033452940a39f4e48e422485b901460c7421389c7080e416206ec61101b619bc33e8ef481b7109c22d930514be0eec39785b30c42230425390bd138e251a011c02309460c742138531138e036c3378e5481b7036c2c98fda8147028c25040239c92109c7d0802281b716cc2dc84a308b60abc88d90bc819b3f3c223840a81470fa420340239c32373472580231bed01de0518077019a000462840cd80ee1784051c0a300ee0334068c001005219dc74940cd814601dc061c0290cde3a52051c0770146030c065c0010bd1030e05180770bf9028e03b80a3018603260009250818702ec213914e8183116c310901304c1028e03b80c30002028c06040c380ee17d403b8245008a01e42128825002a0542060c6771cc502f600085c080ef01dc33785c10002364205cca5f260a16e482c40b1880e028203bc66f00ed02966f390851c9d028622d85b90141005622d84270029028682c85da80ef02840528077016219dc05c888f1ca102e62138e551f4203dc6fe84250346203a058c08b00ef02840528677000202b4058825700ed02c64478e4e80ef10942c384630cc22124421842700ed02b600080a7805238da00ac475080e0052052c6770146374c0008dd0814700c42c390e4814319bc0508e2c8137026c16b40a18002027633b8e2a813700041704097805238ca046c40923e60be200fc451003e3db2045c0291c7102267bb8f1c8107012c04187c1010b1074831408388d2149a040c4ad00ff015c18f407d8196370a03dc41d228501de8de92a71df501ce4b383f280e325543f9406f8ffe062400680bd228901a6215873101ba01961dc83b3018d01562988f431571014e03d80d280a31d042e585bf07e9012622d8a57245649a2023c2bd217a1a5a021c45d0e7208d47d392410a7900ae8548990804f19f433680011c85009691e8d6e80470114051402185e2392a00fc591251d007691e92b4803710842af40198b26150a00bc45d0a55005616d8f8680270f2c7f6401186163b542388e6a800300ac0088001075a38c2000c001046600ac00880b1002a004c393872f002e1e441de8019203643c41408f8e8033004c00b802b002202c400a8791136e000411990890e5e01a400d80231a42004c0158011016200543c8801b0c6e000403483bd076a08cc071836d0b4218c200bc001046600ac00880b1002a004c38d872f0e5a187400b90372036110c032916500322204027825721fe04c40eb81fb11f20ab47d7801e8033004c30e80010466005c80d916522264224015801101620054397801d0c561d4458086590b4229c406d842f00320a0c7fd829b0f324b9200ec013000208cc00b901b0056004405880150e5e1cb400e81fd14e216840cb401d802600041198017203600ac00880b1002a1cbc84480db085e006400e8070803f06dc09e8052803b1874015801101620054009872f00021c6c03282330e5a1e643c690f105062bbc5878b1916460c9c70d8e170af23aba00cc1c5071230ea00bc0010466005c027801e802f0004015801101620054034823300261c6c397872d0c3a00640fe828f04aa094443888f71a4238548f4801702b21e34273840d088e112c095401791ee02b41c48115002d0066000802b002202c400a82332112004c39780db085e00640dc8195257602cc03e4019800208cc09840138056004405880150002006422d87fb00e6000400c8fb5005600440008019002602c400a90890c9a106434d86f5100a179409240198056004405880150026000400c8739004200741e2402180560044058801500321ce422e80130002009401383d5004211ec01580110162005439080010c3a16d48b2894a804b00ac00880b1002a006439c845d002600040128027a06e0f12011c42f015a0b1c0c690528033004c01580110162005400080190122007401180270116000401580110162005400c80910046009c009801d08fe26dc30e842f0085008e000802b002202c400a801300320074011847f0c3a)))) (q (q (ReplayFast.packedGroup 6 0x1bc05d406980d215c201fc42d007e024c1c183ef0ad242fa037c00100cf19d406540538026019c02980b10022004c6a180c3017a025c20e89fc80cf004c02980b10022146c23d80130b1a350c0618077012d014e79180b08023014c0088057814e040c05840118022030c03f84ad00a6000405380cb0162196c00380568023030c04b83cd0022029c02980b10a06000404080ca80a7004c7918053084e1a2c02480c3014e07bc07b8045122e1f2460640538026000425184591e46025c8c280c3014e032c01880f7079a245c03387cb082201b43f8868b07da01242d3806f00a60342032c06500e101a62608068802302542368010814b20b4051cf05019502661e58fd681033f8c0a584710f9621b486e81cf0102025a009c001002501de20e92f323e9004e01480cb0026108c86d91f480d31d4423d865f03be4bbc7a886e90581004e0098028805f02fc09191ac802701a401780cb012e02c401c846d0c2e01dc05392530b560f84009882b017a20dc33a91a3017612b42b84077812e222c4159253204d01a6065802f00d101be05387dd0fb202f409a806e80d300e404b804d08da185c1e592530b560f844158f190f5e140404c814b014e11ec14f403780c2164c7a892010fe500be01b80c300520f2406583cb005e01fc25690d3014e015e23880b10c2e052c875402fa1a6029c2d590d3012a0124113814b00ae034411f82ab17ea00bc635405780f201a401ec675017500de9288037007a02d4051861700ae029425f85ab0cea01dc30c857102823fc404e405787961dbc4158fea807b434c0658029014e16ac3414037816200dc86980c2806f030c03c8477012a00f402b81fd019600a400780a701d20f2c215864911d601fc30b814b08e241ec8f884bb09b2405426980bd01f6110407f80d105a60b54007807916d2082401b80f1075602ea07fc72524ad03ee28a80931e7a339c3638c3a81f3062411390e881e7024c28a836681e3300c3058c0481c702f430b80e281db16b4075c22717f9039e09380bc81cb20043f091ec81c743dc3e5910880e34b24038405180820142070c51d23b9037e23e820e8173116c05c4053845e014a06ec2bb0f95036e1258f2f066900160028f8c81ab001499840d1800a385a066c0051c85032e0028e40818700146c440bd800a378205dc0051c8902de0028d72816b00146dc40b1800a38f2053c0051c7d02960028db6814700146d3409f800a3ba204ec0051b2d025e0028e3081170014769407d800a35aa03bc0051b7501260028df4805300147124021800a381a007c0051a51002e6e580058d02003c002804f0cde01240008e0e800b19bc00280490002374a002c6810cde002c0248001000a003c7078e2d0466107c04590d30856394429a84330b4e392c46380490466003c0fe800114e207142e289030be1002e024866f000200147168dfd0052394401080490cde00040028029004e39647288e2d1a7a002c5e985a700ed00a600780490cde000401440638ffe0cd202ac45d00a9012634080490cee3832024c00f12b219dc6e8800f00c607f402489590cee029c02b842b21a6107c83d8e4f01ea16040a586611092214478c87ed22ee06040c28241025a0e9c96b8e1c80ef107c29a40638cee003c4ac8dd10092107c33b800f0092029c8698e4f206614d2024c005013900de7a885e30f5100a6869808a800b00a406480048053003c03c804f000a000401f80290cee392469a8dd108ce00dc23b90d300fe393c25684c30a060bac0a588730cb61f4c00391770cfa43ac1208e570c26197c3a98a7d01d100de002800101b900a6791800e800b003c791866f000a022a011c047105e1c8c25440058016003c01f80290046003c0248005016d00a692880058d0a003c21486770cde395422d8f550b4e40ac6fe9269092e018c33c80291ca2002c097803725be404438b80051fb6183c43380db0fee387c5d7819e8053434c00740258ea2291c1b6845108023fda011c427237a12ec22d805d08f2024403b83f0801f1a04007401b8ea20092007c00f017a1a94007c01b24a2006c04b800f0842008c03e8e0a8047006c0148e050122006c0008097004601e491e847900ba02ec68380a50e5a164c0518d15093a129404f40a38b261cb4895805d08f211740008ce7014502960008e110ce6383a051d0cb0209027e1e7869b108d025e000801b1c1e008c287845d003601e404f847507220d9c06c861f012e143c2c7910112d629a204fc0291c09025e3398e1080ab1cb446385930c8a490499685450b3a104a00dc0970046003c03c809f00aa028c00d80290002033471c401b805238d4690801b0b4e2f4a051c0011fb6015491e800117a6169c00d866f1ca1015602a80290002028a02ac001247a015204fc00f013e19dc2108e4f00361984052884c813f025c048802300f200a404f86771ada19bc33e8ee11dc602b612b85571a8902963e191b4813f19dc011866f1caa00943a88252812f025c33b809e812f025c0078421008a19dc13880010cde209472840978cee025c04fcdd10002115a04bc6770046003c014866f012e0114233809f0291025e0568e38811b07d499a4023801e108421980970cde003c21084331c95003e0078d81001e008c0658023001e17f203bc0b10119008e00780770046034485180010cee) (ReplayFast.packedGroup 6 0x1e4027800b00ee00540148035253e29b2015c001019a186c00c80b1014e11bc00480bd001e062c8f680490fca0a8404c80288033029c00380bb001202f40078001019a01e4021891b01a2062c0244007801202f400c800500fa1d8c000803f08f2033479a84bf009a02c422e850f0b1a001a00fc04d0161006600080cd003e029a004c009017601bc00c401d80ce02ea00cc009008e02ea009c00508fe1d2c312865e801301f400280090026164c28a8079009e002c00c8729003a00a42518073008a03dc23f91c7006244cc0538f6d1f763cac04b84ad0096107423487c700f50076002801300321ca438e800900f2002c0078045238e029c051882b106e007404b8fbb0d4e3db42ec8fb2803b001403c800b08d201ec15f84ad0b9a3cac3864019800a004c28a802b0052164c0048079009e002c02f801900ba0114051825704b603dc41a84231df60074063808f25c6177c94984db00fe01aa00cc0130a2a00ac00c80288057128c22c90908033002c04b80f70012002c53c8017814a1f02004c0050026164c28a8079001628d422e80550e8e00640688233094618d401480f3009211e40044013800a004c027800b0052005c0ab8591238e49542ac90c500d9005e0058013005202c463d80a6802700b4009802b000a004c0168017238e095c0058efb028202c4011804901da237c3fa4013800a004c00b825700b201e401c805d0006018412d84c3003a3d447fd86e925ae035a01cc005002e00b48e3800b0162025c04180a6805b005c00080ca8027005c00084270026032c015c00b012e009e07c80488027001400b84270056095c23f805900f2004c013802d077a07ec147402d800a3ebc47c4027800a01f4020825708fe01e4163805b011a063447c802d07ce16fc0898faa8027001403e801700b201e401c8041084e00ac12b847f04620a2400982c700b6063447c802d021a044c062845f004e05340e44013800a005c02c807900720a241188041084e00ac00080531f661104312862300a2129c8b5801301c20b7c26a805e80a723dc2d081c90712033a015c00505a6220403192ba802f0114015807900b2014c0028017012d014e002845b08f2109c00184bb099a02841f6402b80fa001402c845b00a601e401f8479084e000c55c84c309760304050864320920fb4015851f094e05542ee8080807f033401f800480db001404f8f350115014e002807908fa146c029859112d6011405c806c80b3001402c8f35054a02da040c2df1ea21ba4810407f8bee18345ad407d8122001203bc45b046e16f43fd90130c8d01c60ad832880db055c5788ef91cc101360028097111e00a4869804c80d3057491f40638c46179202fc6e91e75016691e807c80af0364297403b812214fa005c00b0185002602b808701ee0aac01d8097019629e400087c1019a01b43f88f3501a6008400481e9065d015e20b8096809b31b4061403984ae11fc89f80ab222201640aa8294805f15f43ec81450111002e002800b000a013c0318020804f16fc1f38436804715f4053400b80022562002c0050015007e3a2846f0b061cda00bc0011e6a033200ac4110ab22ae47a1896725cd004605482571e1647dc2fc8a46801b0eec52382c10dca007a003c03906cd001600a866500ae004406680cb000a008400380dd00e1001e0538011019a001401080dd048d001600380bd0286001404b804d079a0044066824b22ea1f2c05f800c800f001400380b108ba003c03c8011012a005c39c8a35026a078c2c68899094a120482c80f2802f001404b804d0022033423980db01a1001600380b1001e01e401180d1000a005c053814b0022026c06640179f76117400b89ae800b008c0688011019a02f401390d30009009e00880cd00f2001c05880a7004e02ec02a80e500d1009e0538011019a11cc02f4023801e01e400380b10086009c05d4005804611cc12583351e1e200404e80050fc200ba039c2dd059603f415b40578092032c02b80210022018e33880cc80af01e400380b10466015405d8011008f19b40664039907e15ac28c86fd06cd004e25e80e0800f004c29180390026029c281801508e6001c8308013014e052c00a847320dd00e602b80c2800f0f2c0148011079a025c21680070026029c7e2865b25be03d42568497243e01cc969402380c61f2a00ac0110199004e00a90d3012e013401c8029025e004406684730a463fd405e807721a6025c216800f0022033403c8fa1008e1a5c8f785d30026008c3a69008802704fc00940158022033406180152176025a00ac011019a00e40148079002a01de33280ca807300e43e0807711b6030a03bc0390f96434c03b8096807300e424c882d07be108c7f780c280ef004486680cc80e3004406680211e623b7c06190d3012d01a611983350091017e2c1820c802f005c82c4053893e348a022c0cb0cca033201fcf35012d004e0688049034a0d82008c0c9007e02f40a1805301ce148c0098011012a01a402280970e92017c05980c3027203dc5478a9713da03f2034c03f00a600448698097008b013423683cd0002038c065403f807e030c07b8031008a003c00080cb0126004c03c801100d20e0c2b48623094e348c8b580490b5a07bc79080ea80d30004065800f00f200442208069007900fe008801300f2003c01f844100d2)) (q (ReplayFast.packedGroup 4 0x9a00ac0d501a20eac3858229069a02bc40e4013800a01e40078007007e0034008858d0a1e095c0048013089a00ec3118a690a8e04dc002858d0a1e151c510847d00e200242d8836b06e62fbc1478a1d239613e2009c007001a002c04b804b08b200a420b80030016005c831401180fa02b4002400d800a001c01f82570006032c00480bd001e01e40588127002a02ec00881e500261d44006859102821fac068813b04520a2c19d4015800e025c00180cb0162002c0258009017a07e443187c30109001e00280030196002405e800b008a095c003888f23b600a405188311e7e005405881270a0e3e6405d8591004900560018045000e032c00d803c800f0014001804504ae3bec0a08009017a003c03c800b014e001c2868019003a0054002825700263bec8de91e5018e03bc25d83b5074a019401b87ea803b006400480a7017a002c2c9802f01610066001801c802b109c01480a3256620aa003c2c92129000e03e8005001e00040668079007e3cd423c80070176000c00f845d0076015c8804003800a00640588023014e001c05d8001007e002405e800f019a01e4005802b01a24c142d38015009200cc0168003097602e2016c0050c3602c4237802907964a7c825882b095a01d41f04015800a4c142d382350e5e02c40078001019a) (q (ReplayFast.packedGroup 1 0x140538469001202f41e69014800b001403c800f000e00fc00680110176095c23e800b012e000c0658009017a004c05480690156037c0a0801523aa) (ReplayFast.packedGroup 0 0xc00080cd0ce20012001c00324a1001601080038006032c30b8007012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33324 : (runProg 6 (evenMask 217) (s33324,get4 s33324 0) p33324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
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
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h16 h21 h38 h52 h56 h70 h74 h80 h85 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,Z4526,Z1032,Z1032⟩,⟨Z1799,Z5251,Z1799,Z1799⟩,⟨(R u56 (R u52 Z2659 52) 56),(R (R Z6971 u6 6) u70 70),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨Z186,Z3854,Z186,Z186⟩,⟨Z1232,Z4704,Z1232,Z1232⟩,⟨(R Z2009 u104 104),Z5470,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7528,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,⟨(R u91 Z1427 91),(R Z4823 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,Z5990,Z2276,Z2276⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4276,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1554 27),Z5090,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2444 16),(R (R Z6719 u6 6) u70 70),(R u16 Z2444 16),(R u16 Z2444 16)⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1097 21),Z4566,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1831,Z5330,Z1831,Z1831⟩,⟨(R u101 Z2734 101),(R (R Z6991 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4756 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2148,Z5588,Z2148,Z2148⟩,⟨(R u121 Z2942 121),Z7675,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,⟨(R Z1499 u85 85),(R Z4858 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2325,(R (R Z6068 u6 6) u70 70),Z2325,Z2325⟩,Z3192⟩,⟨⟨Z907,Z4346,Z907,Z907⟩,⟨(R u91 Z1596 91),Z5117,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),Z6827,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z4604,Z1148,Z1148⟩,⟨(R u101 Z1892 101),Z5380,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2801 u120 120),(R (R (R Z7013 u6 6) u70 70) u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3996 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),(R Z4777 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),Z5732,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2974 121),(R Z7745 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,⟨Z1515,(R Z4886 u8 8),Z1515,Z1515⟩,⟨Z2371,(R (R Z6100 u6 6) u70 70),Z2371,Z2371⟩,Z3209⟩,⟨⟨Z929,Z4430,Z929,Z929⟩,⟨Z1654,Z5151,Z1654,Z1654⟩,⟨(R Z2588 u116 116),(R (R Z6887 u6 6) u70 70),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u85 85),Z4656,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1959 37),Z5417,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2857 u120 120),Z7113,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4032 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1394,(R Z4796 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2260 108),Z5773,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3052,Z7794,Z3052,Z3052⟩⟩,⟨⟨(R Z772 u80 80),Z4218,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1537,Z5065,Z1537,Z1537⟩,⟨Z2409,Z6561,Z2409,Z2409⟩,Z3263⟩,⟨⟨(R u91 Z982 91),Z4472,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1735 u38 38),Z5185,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2641 u116 116),(R (R (R Z6924 u6 6) u70 70) u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1039 u116 116),Z4536,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1813,Z5301,Z1813,Z1813⟩,⟨(R u52 Z2663 52),(R (R Z6976 u6 6) u70 70),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z190,Z3861,Z190,Z190⟩,⟨Z1239,Z4726,Z1239,Z1239⟩,⟨(R u121 Z2093 121),Z5481,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2924 57),Z7646,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4094,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1446,(R Z4828 u8 8),Z1446,Z1446⟩,⟨(R u37 Z2287 37),(R (R Z6031 u6 6) u70 70),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3172⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4292,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1564 27),Z5095,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2451 16),(R (R (R Z6723 u6 6) u70 70) u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1104 21),Z4578,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1848,Z5338,Z1848,Z1848⟩,⟨(R u56 Z2764 56),(R (R Z6996 u6 6) u70 70),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z349,(R Z3976 u8 8),Z349,Z349⟩,⟨Z1322,(R Z4760 u8 8),Z1322,Z1322⟩,⟨Z2160,Z5610,Z2160,Z2160⟩,⟨Z2946,Z7688,Z2946,Z2946⟩⟩,⟨⟨(R u10 Z677 10),Z4134,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1503,(R Z4865 u8 8),Z1503,Z1503⟩,⟨Z2345,(R (R (R Z6072 u6 6) u70 70) u104 104),Z2345,Z2345⟩,Z3196⟩,⟨⟨Z911,Z4360,Z911,Z911⟩,⟨(R u16 Z1620 16),Z5127,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2552 52),Z6845,(R u52 Z2552 52),(R u52 Z2552 52)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1163 21),Z4616,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1896 101),Z5387,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2805 u120 120),(R (R Z7024 u6 6) u70 70),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u10 Z462 10),(R Z4004 u8 8),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u91 Z1381 91),(R Z4783 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,Z5750,Z2214,Z2214⟩,⟨(R u121 Z2978 121),Z7756,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4180,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1519,(R Z4892 u8 8),Z1519,Z1519⟩,⟨Z2378,Z6362,Z2378,Z2378⟩,Z3234⟩,⟨⟨Z933,Z4442,Z933,Z933⟩,⟨(R Z1658 u80 80),Z5159,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2592,(R (R Z6892 u6 6) u70 70),Z2592,Z2592⟩,Z3382⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3749,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1201,Z4670,Z1201,Z1201⟩,⟨(R u37 Z1969 37),Z5433,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2862 56),Z7135,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4044 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R Z4800 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2264 108),Z5786,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3097 108),(R Z7806 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z776,Z4244,Z776,Z776⟩,⟨Z1541,Z5074,Z1541,Z1541⟩,⟨Z2427,(R Z6570 u104 104),Z2427,Z2427⟩,Z3267⟩,⟨⟨Z1001,Z4490,Z1001,Z1001⟩,⟨Z1752,Z5193,Z1752,Z1752⟩,⟨Z2646,(R (R Z6930 u6 6) u70 70),Z2646,Z2646⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1046 21),Z4548,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1818,Z5315,Z1818,Z1818⟩,⟨(R u52 Z2667 52),(R (R Z6981 u6 6) u70 70),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3868,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1250 u120 120),(R Z4737 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u121 Z2106 121),Z5500,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),Z7655,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z656,Z4104,Z656,Z656⟩,⟨Z1470,(R Z4840 u8 8),Z1470,Z1470⟩,⟨(R u101 Z2307 101),(R (R Z6046 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3180⟩,⟨⟨(R Z878 u85 85),Z4306,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1572 27),Z5101,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2467 108),(R (R Z6729 u6 6) u70 70),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3294⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3637,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1132,Z4586,Z1132,Z1132⟩,⟨(R u37 Z1878 37),Z5360,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2778 u38 38),(R (R (R Z7001 u6 6) u70 70) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z3983 u8 8),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1344,(R Z4766 u8 8),Z1344,Z1344⟩,⟨Z2188,Z5667,Z2188,Z2188⟩,⟨(R u57 Z2950 57),(R Z7733 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4144,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1507,(R Z4873 u8 8),Z1507,Z1507⟩,⟨(R Z2353 u38 38),(R (R Z6084 u6 6) u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3200⟩,⟨⟨Z920,Z4400,Z920,Z920⟩,⟨Z1634,Z5135,Z1634,Z1634⟩,⟨Z2560,Z6850,Z2560,Z2560⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,Z4624,Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z5401,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2815 56),(R (R Z7029 u6 6) u70 70),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4012 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1385 91),(R Z4787 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2252 108),Z5756,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),Z7766,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z761,Z4188,Z761,Z761⟩,⟨Z1528,(R Z4901 u8 8),Z1528,Z1528⟩,⟨Z2382,Z6533,Z2382,Z2382⟩,Z3245⟩,⟨⟨(R u27 Z941 27),Z4450,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5171,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2597 52),(R (R Z6898 u6 6) u70 70),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3388⟩⟩,⟨⟨⟨Z174,Z3756,Z174,Z174⟩,⟨Z1206,Z4682,Z1206,Z1206⟩,⟨(R u37 Z1973 37),Z5444,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7143,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4054,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),(R Z4804 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),Z5816,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3112 57),Z7836,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4256,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1545,Z5080,Z1545,Z1545⟩,⟨Z2432,(R Z6606 u104 104),Z2432,Z2432⟩,Z3271⟩,⟨⟨(R u52 Z1008 52),Z4508,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1761,Z5214,Z1761,Z1761⟩,⟨(R u52 Z2651 52),(R (R Z6949 u6 6) u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4556,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u52 Z1824 52),Z5320,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u37 Z2714 37),(R (R Z6986 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3876,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4752 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u10 Z2135 10),Z5556,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2938 121),(R Z7662 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z666,Z4116,Z666,Z666⟩,⟨(R Z1494 u85 85),(R Z4849 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z6058 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3184⟩,⟨⟨Z898,Z4324,Z898,Z898⟩,⟨(R u91 Z1586 91),Z5113,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2511,(R Z6798 u104 104),Z2511,Z2511⟩,Z3302⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3644,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4594,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5375,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2797,(R (R Z7007 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z3988 u8 8),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R Z1356 u74 74),(R Z4770 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2197 108),Z5678,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2954 57),Z7739,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),Z4152,(R (R (R Z719 u70 70) u74 74) u80 80),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨Z1511,(R Z4877 u8 8),Z1511,Z1511⟩,⟨Z2361,(R (R Z6094 u6 6) u70 70),Z2361,Z2361⟩,Z3204⟩,⟨⟨Z924,Z4420,Z924,Z924⟩,⟨Z1645,Z5145,Z1645,Z1645⟩,⟨Z2584,(R Z6860 u104 104),Z2584,Z2584⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z4642,Z1193,Z1193⟩,⟨(R u101 Z1936 101),Z5409,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2853 u120 120),(R (R Z7036 u6 6) u70 70),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4024 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1390 91),(R Z4791 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2256 108),Z5768,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7774 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z766,Z4207,Z766,Z766⟩,⟨Z1533,Z5014,Z1533,Z1533⟩,⟨Z2401,(R Z6540 u104 104),Z2401,Z2401⟩,Z3257⟩,⟨⟨(R u91 Z973 91),Z4462,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1712,Z5177,Z1712,Z1712⟩,⟨Z2632,(R (R Z6920 u6 6) u70 70),Z2632,Z2632⟩,Z3420⟩⟩,⟨⟨⟨Z181,Z3823,Z181,Z181⟩,⟨(R u56 Z1214 56),Z4690,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z1997 101),Z5454,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R Z7372 u104 104),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u108 Z600 108),Z4072,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1423 91),(R Z4810 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2272 108),Z5866,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u16 Z790 16),Z4268,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1549,Z5085,Z1549,Z1549⟩,⟨Z2437,Z6688,Z2437,Z2437⟩,(R u56 Z3275 56)⟩,⟨⟨Z1021,Z4518,Z1021,Z1021⟩,⟨Z1786,Z5221,Z1786,Z1786⟩,⟨(R u52 Z2655 52),(R (R Z6954 u6 6) u70 70),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1036,Z4528,Z1036,Z1036⟩,⟨Z1801,Z5258,Z1801,Z1801⟩,⟨(R u56 (R u52 Z2660 52) 56),(R (R Z6972 u6 6) u70 70),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨Z187,Z3858,Z187,Z187⟩,⟨Z1233,Z4708,Z1233,Z1233⟩,⟨(R u56 Z2028 56),Z5471,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 Z2879 56),(R Z7541 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z639 u5 5),Z4086,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),(R Z4825 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2278 37),Z5994,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4280,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1558 27),Z5091,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u16 Z2445 16),(R (R Z6720 u6 6) u70 70),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1099 21),Z4568,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u52 Z1834 52),Z5331,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 Z2738 101),(R (R Z6992 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4757 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2154 108),Z5596,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2943 121),Z7676,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4128,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1500,(R Z4861 u8 8),Z1500,Z1500⟩,⟨Z2329,(R (R (R Z6069 u6 6) u70 70) u104 104),Z2329,Z2329⟩,Z3193⟩,⟨⟨Z908,Z4348,Z908,Z908⟩,⟨(R u91 Z1597 91),Z5120,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2532 121),Z6829,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R u21 Z1151 21),Z4610,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1893 101),Z5381,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2802 u120 120),(R (R (R Z7014 u6 6) u70 70) u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3998 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1378 91),(R Z4778 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2205 108),Z5735,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2975 121),(R Z7746 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4166,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1516,(R Z4887 u8 8),Z1516,Z1516⟩,⟨Z2374,Z6162,Z2374,Z2374⟩,Z3211⟩,⟨⟨Z930,Z4432,Z930,Z930⟩,⟨(R Z1655 u80 80),Z5152,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2589 u116 116),(R (R Z6889 u6 6) u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3745,Z141,Z141⟩,⟨(R Z1198 u85 85),Z4662,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1960 37),Z5428,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2858,Z7115,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z544 91),(R Z4038 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),(R Z4797 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2261 108),Z5774,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3075 u44 44),Z7795,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z773 u80 80),Z4226,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1538,Z5066,Z1538,Z1538⟩,⟨Z2417,Z6562,Z2417,Z2417⟩,Z3264⟩,⟨⟨Z985,Z4476,Z985,Z985⟩,⟨Z1736,Z5190,Z1736,Z1736⟩,⟨(R Z2642 u116 116),(R (R Z6926 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1040 u116 116),Z4542,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1814,Z5305,Z1814,Z1814⟩,⟨(R u56 (R u52 Z2664 52) 56),(R (R Z6977 u6 6) u70 70),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨Z191,Z3862,Z191,Z191⟩,⟨Z1241,Z4728,Z1241,Z1241⟩,⟨(R u121 Z2096 121),Z5487,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),Z7649,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4096,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1447,(R Z4836 u8 8),Z1447,Z1447⟩,⟨(R u37 Z2290 37),(R (R Z6032 u6 6) u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3173⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4296,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1565 27),Z5097,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2455 16),(R (R Z6725 u6 6) u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1106,Z4580,Z1106,Z1106⟩,⟨(R u108 Z1853 108),Z5342,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2766 56),(R (R Z6998 u6 6) u70 70),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z350,(R Z3978 u8 8),Z350,Z350⟩,⟨(R u10 Z1324 10),(R Z4761 u8 8),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2168 u74 74),Z5612,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2947 57),Z7691,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4136,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1504,(R Z4866 u8 8),Z1504,Z1504⟩,⟨Z2348,(R (R Z6078 u6 6) u70 70),Z2348,Z2348⟩,Z3197⟩,⟨⟨Z913,Z4364,Z913,Z913⟩,⟨(R u16 Z1622 16),Z5128,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2553 52),Z6846,(R u52 Z2553 52),(R u52 Z2553 52)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1164 21),Z4618,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1897 101),Z5388,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2806,(R (R Z7025 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z471 10),(R Z4006 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1382 91),(R Z4784 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2222,Z5751,Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z7757,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4182,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1520,(R Z4893 u8 8),Z1520,Z1520⟩,⟨Z2379,Z6460,Z2379,Z2379⟩,Z3239⟩,⟨⟨Z934,Z4444,Z934,Z934⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5162,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2593 u116 116),(R (R (R Z6893 u6 6) u70 70) u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3384⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3750,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1202,Z4672,Z1202,Z1202⟩,⟨(R u37 Z1970 37),Z5437,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2863 56),(R Z7137 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4046 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R Z4801 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2265 108),Z5808,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3100 u116 116),(R Z7807 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z778 16),Z4246,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1542,Z5076,Z1542,Z1542⟩,⟨Z2429,(R Z6572 u104 104),Z2429,Z2429⟩,Z3268⟩,⟨⟨(R u52 Z1002 52),Z4496,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1755,Z5198,Z1755,Z1755⟩,⟨(R u56 (R u52 Z2648 52) 56),(R (R Z6931 u6 6) u70 70),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1051 21),Z4550,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1819,Z5316,Z1819,Z1819⟩,⟨Z2700,(R (R Z6982 u6 6) u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3873,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1251 u120 120),(R Z4741 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u121 Z2109 121),Z5506,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2933 121),Z7657,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z657,Z4110,Z657,Z657⟩,⟨Z1476,(R Z4842 u8 8),Z1476,Z1476⟩,⟨(R u101 Z2310 101),(R (R Z6048 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3181⟩,⟨⟨Z883,Z4308,Z883,Z883⟩,⟨(R u91 Z1580 91),Z5105,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2473 108),(R (R Z6730 u6 6) u70 70),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1134,Z4588,Z1134,Z1134⟩,⟨(R u37 Z1879 37),Z5361,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,(R (R Z7003 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R Z3984 u8 8),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨Z1351,(R Z4767 u8 8),Z1351,Z1351⟩,⟨(R Z2193 u44 44),Z5669,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2951 57),Z7735,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4146,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1508,(R Z4874 u8 8),Z1508,Z1508⟩,⟨(R Z2354 u38 38),(R (R Z6090 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3201⟩,⟨⟨Z921,Z4404,Z921,Z921⟩,⟨Z1636,Z5136,Z1636,Z1636⟩,⟨Z2573,Z6855,Z2573,Z2573⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1182,Z4626,Z1182,Z1182⟩,⟨(R u101 Z1902 101),Z5402,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,(R (R Z7030 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z480 10),(R Z4016 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1387 91),(R Z4788 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),Z5758,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7770 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z763,Z4194,Z763,Z763⟩,⟨Z1529,(R Z4902 u8 8),Z1529,Z1529⟩,⟨Z2388,Z6534,Z2388,Z2388⟩,Z3246⟩,⟨⟨(R u27 Z945 27),Z4452,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5173,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2600 52),(R (R Z6899 u6 6) u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3390⟩⟩,⟨⟨⟨Z175,Z3757,Z175,Z175⟩,⟨(R u56 Z1208 56),Z4684,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1974 37),Z5451,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2867 56),(R Z7146 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z560,Z4058,Z560,Z560⟩,⟨(R u27 Z1404 27),(R Z4805 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),Z5850,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3118 57),Z7840,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z784 16),Z4260,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1546,Z5081,Z1546,Z1546⟩,⟨Z2433,(R Z6624 u104 104),Z2433,Z2433⟩,(R u56 Z3272 56)⟩,⟨⟨Z1010,Z4512,Z1010,Z1010⟩,⟨Z1762,Z5215,Z1762,Z1762⟩,⟨(R u56 (R u52 Z2652 52) 56),(R (R Z6950 u6 6) u70 70),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4560,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1825,Z5324,Z1825,Z1825⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6987 u6 6) u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3879,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4753 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2138 u44 44),Z5579,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2939 121),(R Z7664 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z668,Z4118,Z668,Z668⟩,⟨(R Z1495 u85 85),(R Z4852 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2317 101),(R (R Z6060 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3186⟩,⟨⟨Z901,Z4328,Z901,Z901⟩,⟨(R u91 Z1590 91),Z5114,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),Z6820,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4596,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1889 101),Z5376,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2798,(R (R Z7008 u6 6) u70 70),Z2798,Z2798⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R Z3990 u8 8),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R Z1357 u74 74),(R Z4772 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2198 108),Z5705,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2955 57),Z7740,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4156,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1512,(R Z4880 u8 8),Z1512,Z1512⟩,⟨Z2367,(R (R Z6095 u6 6) u70 70),Z2367,Z2367⟩,Z3205⟩,⟨⟨Z925,Z4424,Z925,Z925⟩,⟨Z1647,Z5146,Z1647,Z1647⟩,⟨Z2585,(R Z6862 u104 104),Z2585,Z2585⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,Z4644,Z1194,Z1194⟩,⟨(R u101 Z1937 101),Z5410,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2854 u120 120),Z7056,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z512,(R Z4026 u8 8),Z512,Z512⟩,⟨(R u91 Z1391 91),(R Z4792 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2257 108),Z5769,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7775 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z768,Z4210,Z768,Z768⟩,⟨Z1534,Z5048,Z1534,Z1534⟩,⟨Z2404,Z6545,Z2404,Z2404⟩,Z3258⟩,⟨⟨(R u91 Z977 91),Z4464,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1726,Z5180,Z1726,Z1726⟩,⟨Z2633,(R (R Z6921 u6 6) u70 70),Z2633,Z2633⟩,Z3441⟩⟩,⟨⟨⟨Z183,Z3830,Z183,Z183⟩,⟨(R u56 Z1216 56),Z4692,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z1998 101),Z5462,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2873 56),(R Z7504 u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u108 Z611 108),Z4078,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1424 91),(R Z4811 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),Z5872,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 Z793 16),Z4270,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1550,Z5086,Z1550,Z1550⟩,⟨Z2438,(R (R Z6713 u6 6) u70 70),Z2438,Z2438⟩,Z3276⟩,⟨⟨Z1026,Z4520,Z1026,Z1026⟩,⟨Z1787,Z5228,Z1787,Z1787⟩,⟨(R u52 Z2656 52),(R (R Z6956 u6 6) u70 70),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1037 u116 116),Z4530,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1808,Z5265,Z1808,Z1808⟩,⟨(R u52 Z2661 52),(R (R Z6973 u6 6) u70 70),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z188,Z3859,Z188,Z188⟩,⟨Z1235,Z4722,Z1235,Z1235⟩,⟨(R (R Z2033 u8 8) u38 38),Z5473,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),Z7643,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4088,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),(R Z4826 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2281 37),(R (R Z6029 u6 6) u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3155⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4286,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1559 27),Z5093,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,(R (R Z6721 u6 6) u70 70),Z2449,Z2449⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1100 21),Z4570,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u52 Z1837 52),Z5333,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 Z2740 101),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z347,Z3886,Z347,Z347⟩,⟨Z1307,(R Z4758 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2155 108),Z5606,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2944 121),Z7680,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4130,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1501,(R Z4862 u8 8),Z1501,Z1501⟩,⟨Z2341,(R (R (R Z6070 u6 6) u70 70) u104 104),Z2341,Z2341⟩,Z3194⟩,⟨⟨Z909,Z4352,Z909,Z909⟩,⟨(R u91 Z1598 91),Z5122,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,Z6839,Z2537,Z2537⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3666,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1152 21),Z4612,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1894 101),Z5383,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2803 u120 120),(R (R (R Z7015 u6 6) u70 70) u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4000 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),(R Z4781 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,Z5736,Z2207,Z2207⟩,⟨(R u121 Z2976 121),(R Z7747 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4168,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1517,(R Z4888 u8 8),Z1517,Z1517⟩,⟨Z2376,Z6166,Z2376,Z2376⟩,Z3219⟩,⟨⟨Z931,Z4436,Z931,Z931⟩,⟨(R Z1656 u80 80),Z5154,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2590 u116 116),(R (R Z6890 u6 6) u70 70),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3355⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3746,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1199,Z4664,Z1199,Z1199⟩,⟨(R u37 Z1961 37),Z5431,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7116,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4040 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),(R Z4798 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2262 108),Z5776,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3090 108),Z7796,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z774 u80 80),Z4230,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1539,Z5072,Z1539,Z1539⟩,⟨Z2418,Z6564,Z2418,Z2418⟩,Z3265⟩,⟨⟨Z989,Z4480,Z989,Z989⟩,⟨(R Z1737 u38 38),Z5191,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2644 u116 116),(R (R Z6927 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1041 u116 116),Z4544,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1815,Z5312,Z1815,Z1815⟩,⟨(R u56 (R u52 Z2665 52) 56),(R (R Z6979 u6 6) u70 70),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨Z192,Z3864,Z192,Z192⟩,⟨Z1244,Z4732,Z1244,Z1244⟩,⟨(R u121 Z2100 121),Z5492,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),Z7650,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z645,Z4098,Z645,Z645⟩,⟨(R u21 Z1455 21),(R Z4838 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2291 37),(R (R Z6038 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3174⟩,⟨⟨(R u65 Z859 65),Z4302,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z5099,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2462 108),(R (R Z6726 u6 6) u70 70),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z4582,Z1108,Z1108⟩,⟨(R u108 Z1859 108),Z5353,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2768 56),(R (R Z6999 u6 6) u70 70),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z352,(R Z3980 u8 8),Z352,Z352⟩,⟨(R u10 Z1327 10),(R Z4762 u8 8),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2170,Z5615,Z2170,Z2170⟩,⟨(R u57 Z2948 57),Z7695,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4140,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1505,(R Z4867 u8 8),Z1505,Z1505⟩,⟨(R Z2350 u38 38),(R (R Z6080 u6 6) u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3198⟩,⟨⟨Z916,Z4384,Z916,Z916⟩,⟨(R u16 Z1626 16),Z5131,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2554 52),Z6847,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1173,Z4620,Z1173,Z1173⟩,⟨(R u101 Z1898 101),Z5389,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2811 56),(R (R Z7026 u6 6) u70 70),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4008 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1383 91),(R Z4785 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2250 108),Z5752,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),Z7760,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4184,Z739,Z739⟩,⟨Z1524,(R Z4895 u8 8),Z1524,Z1524⟩,⟨Z2380,Z6494,Z2380,Z2380⟩,Z3240⟩,⟨⟨Z935,Z4446,Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5163,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,(R (R Z6895 u6 6) u70 70),Z2594,Z2594⟩,Z3385⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3752,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1203,Z4674,Z1203,Z1203⟩,⟨(R u37 Z1971 37),Z5441,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z7139,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4048 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R Z4802 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2266 108),Z5814,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3105,(R Z7810 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z780 16),Z4248,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1543,Z5078,Z1543,Z1543⟩,⟨Z2430,Z6592,Z2430,Z2430⟩,(R u56 Z3269 56)⟩,⟨⟨(R u52 Z1004 52),Z4502,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1759,Z5205,Z1759,Z1759⟩,⟨(R u52 Z2649 52),(R (R Z6947 u6 6) u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4552,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u52 Z1821 52),Z5317,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 Z2703 37),(R (R Z6983 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R Z1252 u120 120),(R Z4748 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2112,Z5507,Z2112,Z2112⟩,⟨(R u121 Z2934 121),Z7658,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z660,Z4112,Z660,Z660⟩,⟨Z1477,(R Z4846 u8 8),Z1477,Z1477⟩,⟨(R u101 Z2311 101),(R (R Z6054 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3182⟩,⟨⟨Z894,Z4310,Z894,Z894⟩,⟨(R u91 Z1584 91),Z5110,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6742,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1136,Z4590,Z1136,Z1136⟩,⟨(R u37 Z1880 37),Z5363,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2786,(R (R Z7004 u6 6) u70 70),Z2786,Z2786⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z3986 u8 8),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R Z1354 u74 74),(R Z4768 u8 8),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2194 u44 44),Z5670,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2952 57),Z7736,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z707,Z4148,Z707,Z707⟩,⟨Z1509,(R Z4875 u8 8),Z1509,Z1509⟩,⟨(R Z2355 u38 38),(R (R Z6092 u6 6) u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3202⟩,⟨⟨Z922,Z4412,Z922,Z922⟩,⟨Z1641,Z5138,Z1641,Z1641⟩,⟨Z2574,(R Z6857 u104 104),Z2574,Z2574⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,Z4632,Z1183,Z1183⟩,⟨(R u101 Z1903 101),Z5403,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2849,(R (R Z7034 u6 6) u70 70),Z2849,Z2849⟩⟩,⟨⟨(R u10 Z481 10),(R Z4020 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1388 91),(R Z4789 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2254 108),Z5759,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7771 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z764,Z4198,Z764,Z764⟩,⟨Z1530,(R Z4903 u8 8),Z1530,Z1530⟩,⟨Z2389,Z6536,Z2389,Z2389⟩,Z3251⟩,⟨⟨(R u91 Z967 91),Z4458,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5175,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2601 52),(R (R Z6900 u6 6) u70 70),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3413⟩⟩,⟨⟨⟨Z176,Z3773,Z176,Z176⟩,⟨(R u56 Z1210 56),Z4686,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1995 101),Z5452,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7338,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,⟨(R u91 Z1421 91),(R Z4806 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),Z5851,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3132 121),Z7842,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4262,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1547,Z5082,Z1547,Z1547⟩,⟨Z2434,(R Z6628 u104 104),Z2434,Z2434⟩,(R u56 Z3273 56)⟩,⟨⟨Z1016,Z4514,Z1016,Z1016⟩,⟨Z1763,Z5216,Z1763,Z1763⟩,⟨(R u56 (R u52 Z2653 52) 56),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3598,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z4562,Z1095,Z1095⟩,⟨(R u52 Z1828 52),Z5325,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2729 101),(R (R Z6989 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3880,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4754 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2144 108),Z5584,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2940 121),(R Z7665 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,Z4120,Z669,Z669⟩,⟨Z1496,(R Z4856 u8 8),Z1496,Z1496⟩,⟨(R u101 Z2320 101),(R (R Z6062 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3187⟩,⟨⟨Z904,Z4332,Z904,Z904⟩,⟨(R u91 Z1591 91),Z5115,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),(R Z6821 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4598,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1890 101),Z5377,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2799,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2799,Z2799⟩⟩,⟨⟨Z406,(R Z3992 u8 8),Z406,Z406⟩,⟨(R Z1358 u74 74),(R Z4774 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2200 108),Z5708,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2956 57),(R Z7742 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4160,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1513,(R Z4882 u8 8),Z1513,Z1513⟩,⟨Z2368,(R (R Z6096 u6 6) u70 70),Z2368,Z2368⟩,Z3206⟩,⟨⟨Z927,Z4426,Z927,Z927⟩,⟨Z1650,Z5148,Z1650,Z1650⟩,⟨Z2586,Z6869,Z2586,Z2586⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u85 85),Z4650,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1939 101),Z5415,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2855 u120 120),Z7057,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4028 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1392 91),(R Z4793 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2258 108),Z5771,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7785,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z770,Z4214,Z770,Z770⟩,⟨Z1535,Z5058,Z1535,Z1535⟩,⟨Z2406,Z6546,Z2406,Z2406⟩,Z3259⟩,⟨⟨(R u91 Z979 91),Z4466,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1733 u38 38),Z5181,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2636,(R (R Z6922 u6 6) u70 70),Z2636,Z2636⟩,Z3443⟩⟩,⟨⟨⟨Z184,Z3833,Z184,Z184⟩,⟨(R u56 Z1219 56),Z4698,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z1999 101),Z5464,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7509,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4080,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1425 91),(R Z4812 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),(R (R Z5954 u6 6) u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u16 Z796 16),Z4272,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1551,Z5087,Z1551,Z1551⟩,⟨(R u16 Z2439 16),(R (R Z6715 u6 6) u70 70),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3277⟩,⟨⟨Z1027,Z4522,Z1027,Z1027⟩,⟨Z1788,Z5233,Z1788,Z1788⟩,⟨(R u52 Z2657 52),(R (R Z6957 u6 6) u70 70),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1038 u116 116),Z4532,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1812,Z5283,Z1812,Z1812⟩,⟨(R u52 Z2662 52),(R (R (R Z6974 u6 6) u70 70) u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z189,Z3860,Z189,Z189⟩,⟨Z1238,Z4724,Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z5478,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2917 57),(R Z7644 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4090,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),(R Z4827 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2285 37),(R (R Z6030 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3158⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4290,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1560 27),Z5094,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u16 Z2450 16),(R (R Z6722 u6 6) u70 70),(R u16 Z2450 16),(R u16 Z2450 16)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1102 21),Z4572,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z1846 108),Z5337,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2753,(R (R Z6995 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨Z348,(R Z3974 u8 8),Z348,Z348⟩,⟨Z1318,(R Z4759 u8 8),Z1318,Z1318⟩,⟨(R u108 Z2157 108),Z5608,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2945 121),Z7685,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4132,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1502,(R Z4863 u8 8),Z1502,Z1502⟩,⟨Z2342,(R (R (R Z6071 u6 6) u70 70) u104 104),Z2342,Z2342⟩,Z3195⟩,⟨⟨Z910,Z4358,Z910,Z910⟩,⟨Z1606,Z5125,Z1606,Z1606⟩,⟨Z2541,(R Z6840 u104 104),Z2541,Z2541⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,Z4614,Z1158,Z1158⟩,⟨(R u101 Z1895 101),Z5385,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,(R (R Z7022 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨(R Z455 u74 74),(R Z4002 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1380 91),(R Z4782 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2211,Z5737,Z2211,Z2211⟩,⟨(R u121 Z2977 121),Z7754,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4178,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1518,(R Z4891 u8 8),Z1518,Z1518⟩,⟨Z2377,Z6276,Z2377,Z2377⟩,Z3233⟩,⟨⟨Z932,Z4438,Z932,Z932⟩,⟨(R Z1657 u80 80),Z5155,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2591 u116 116),(R (R Z6891 u6 6) u70 70),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3359⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3747,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1200 u85 85),Z4668,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1962 37),Z5432,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2861 56),Z7123,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4042 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R Z4799 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2263 108),Z5780,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3094 108),(R Z7803 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z775 u80 80),Z4242,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1540,Z5073,Z1540,Z1540⟩,⟨Z2424,Z6566,Z2424,Z2424⟩,(R u56 Z3266 56)⟩,⟨⟨(R u52 Z993 52),Z4488,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1750,Z5192,Z1750,Z1750⟩,⟨(R Z2645 u116 116),(R (R Z6929 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1044 21),Z4546,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1817,Z5314,Z1817,Z1817⟩,⟨(R u56 (R u52 Z2666 52) 56),(R (R Z6980 u6 6) u70 70),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨Z193,Z3866,Z193,Z193⟩,⟨(R Z1249 u120 120),(R Z4733 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2102 121),Z5493,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2931 121),(R Z7652 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z647,Z4100,Z647,Z647⟩,⟨(R u21 Z1467 21),(R Z4839 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2304 101),(R (R Z6040 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3179⟩,⟨⟨(R u65 Z866 65),Z4304,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z5100,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2464,(R (R Z6728 u6 6) u70 70),Z2464,Z2464⟩,Z3293⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z1113,Z4584,Z1113,Z1113⟩,⟨(R (R Z1867 u104 104) u116 116),Z5354,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2771,(R (R Z7000 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z385,(R Z3982 u8 8),Z385,Z385⟩,⟨Z1329,(R Z4765 u8 8),Z1329,Z1329⟩,⟨Z2181,Z5661,Z2181,Z2181⟩,⟨(R u57 Z2949 57),Z7699,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4142,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1506,(R Z4869 u8 8),Z1506,Z1506⟩,⟨(R Z2351 u38 38),(R (R Z6082 u6 6) u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3199⟩,⟨⟨Z918,Z4398,Z918,Z918⟩,⟨Z1628,Z5133,Z1628,Z1628⟩,⟨(R u52 Z2557 52),(R Z6848 u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3692,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1180,Z4622,Z1180,Z1180⟩,⟨(R u101 Z1899 101),Z5400,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2813 56),(R (R Z7028 u6 6) u70 70),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4010 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1384 91),(R Z4786 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2251 108),Z5754,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2981 121),Z7761,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z740,Z4186,Z740,Z740⟩,⟨Z1527,(R Z4896 u8 8),Z1527,Z1527⟩,⟨Z2381,Z6496,Z2381,Z2381⟩,Z3241⟩,⟨⟨Z936,Z4448,Z936,Z936⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5165,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2595 52),(R (R Z6896 u6 6) u70 70),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3386⟩⟩,⟨⟨⟨Z172,Z3754,Z172,Z172⟩,⟨(R u56 Z1205 56),Z4676,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1972 37),Z5443,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7140,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4052,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R Z4803 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),Z5815,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3106 57),(R Z7811 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z781 16),Z4250,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1544,Z5079,Z1544,Z1544⟩,⟨Z2431,Z6596,Z2431,Z2431⟩,Z3270⟩,⟨⟨(R u52 Z1005 52),Z4504,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1760,Z5210,Z1760,Z1760⟩,⟨(R u52 Z2650 52),(R (R Z6948 u6 6) u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4554,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1822,Z5318,Z1822,Z1822⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3875,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1253 u120 120),(R Z4751 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2117,Z5548,Z2117,Z2117⟩,⟨(R u121 Z2936 121),(R Z7661 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z665,Z4114,Z665,Z665⟩,⟨Z1483,(R Z4847 u8 8),Z1483,Z1483⟩,⟨(R u101 Z2313 101),(R (R Z6056 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3183⟩,⟨⟨Z896,Z4320,Z896,Z896⟩,⟨(R u91 Z1585 91),Z5112,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2488,(R Z6771 u104 104),Z2488,Z2488⟩,Z3300⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3642,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1139,Z4592,Z1139,Z1139⟩,⟨(R u37 Z1885 37),Z5373,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2796,(R (R Z7006 u6 6) u70 70),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R Z3987 u8 8),(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨Z1355,(R Z4769 u8 8),Z1355,Z1355⟩,⟨(R Z2195 u44 44),Z5677,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2953 57),Z7738,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),Z4150,(R (R (R Z718 u70 70) u74 74) u80 80),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨Z1510,(R Z4876 u8 8),Z1510,Z1510⟩,⟨Z2358,(R (R Z6093 u6 6) u70 70),Z2358,Z2358⟩,Z3203⟩,⟨⟨Z923,Z4416,Z923,Z923⟩,⟨Z1643,Z5141,Z1643,Z1643⟩,⟨Z2577,(R Z6858 u104 104),Z2577,Z2577⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1184,Z4638,Z1184,Z1184⟩,⟨(R u101 Z1904 101),Z5405,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2850,(R (R Z7035 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u10 Z483 10),(R Z4022 u8 8),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1389 91),(R Z4790 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2255 108),Z5760,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7773 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z765,Z4206,Z765,Z765⟩,⟨Z1531,Z4988,Z1531,Z1531⟩,⟨Z2392,(R Z6538 u104 104),Z2392,Z2392⟩,Z3252⟩,⟨⟨(R u91 Z971 91),Z4460,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5176,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2604 52),(R (R Z6918 u6 6) u70 70),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3417⟩⟩,⟨⟨⟨Z178,Z3813,Z178,Z178⟩,⟨Z1212,Z4688,Z1212,Z1212⟩,⟨(R u101 Z1996 101),Z5453,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R Z7371 u104 104),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4070,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u91 Z1422 91),(R Z4807 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),Z5854,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3136 121),Z7852,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4264,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1548,Z5083,Z1548,Z1548⟩,⟨Z2435,Z6684,Z2435,Z2435⟩,Z3274⟩,⟨⟨Z1018,Z4516,Z1018,Z1018⟩,⟨Z1765,Z5219,Z1765,Z1765⟩,⟨(R u56 (R u52 Z2654 52) 56),(R (R Z6953 u6 6) u70 70),(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1096 21),Z4564,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u52 Z1830 52),Z5326,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2732 101),(R (R Z6990 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3881,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4755 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),Z5587,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2941 121),Z7673,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,Z4122,Z670,Z670⟩,⟨(R Z1498 u85 85),(R Z4857 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2322 101),(R (R Z6066 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3188⟩,⟨⟨Z906,Z4336,Z906,Z906⟩,⟨(R u91 Z1592 91),Z5116,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),Z6826,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4600,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1891 101),Z5379,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2800 u120 120),(R (R (R Z7011 u6 6) u70 70) u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z3994 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1365 27),(R Z4776 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2201 108),Z5710,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2973 121),(R Z7743 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),Z4162,(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨Z1514,(R Z4883 u8 8),Z1514,Z1514⟩,⟨Z2369,(R (R Z6098 u6 6) u70 70),Z2369,Z2369⟩,Z3207⟩,⟨⟨Z928,Z4428,Z928,Z928⟩,⟨(R Z1653 u80 80),Z5150,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2587,(R (R Z6885 u6 6) u70 70),Z2587,Z2587⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u85 85),Z4652,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1958,Z5416,Z1958,Z1958⟩,⟨(R Z2856 u120 120),Z7108,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4030 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),(R Z4794 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2259 108),Z5772,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7789,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4216,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1536,Z5061,Z1536,Z1536⟩,⟨Z2408,Z6558,Z2408,Z2408⟩,Z3260⟩,⟨⟨(R u91 Z980 91),Z4468,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1734 u38 38),Z5184,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2639,(R (R Z6923 u6 6) u70 70),Z2639,Z2639⟩,Z3445⟩⟩,⟨⟨⟨Z185,Z3835,Z185,Z185⟩,⟨Z1230,Z4700,Z1230,Z1230⟩,⟨(R u101 Z2000 101),Z5466,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7525,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z618,Z4082,Z618,Z618⟩,⟨(R u91 Z1426 91),(R Z4819 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),(R (R Z5956 u6 6) u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4274,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1552,Z5089,Z1552,Z1552⟩,⟨Z2443,(R (R Z6717 u6 6) u70 70),Z2443,Z2443⟩,(R u56 Z3278 56)⟩,⟨⟨Z1029,Z4524,Z1029,Z1029⟩,⟨Z1797,Z5248,Z1797,Z1797⟩,⟨(R u56 (R u52 Z2658 52) 56),(R (R Z6958 u6 6) u70 70),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33324 ok33324)
