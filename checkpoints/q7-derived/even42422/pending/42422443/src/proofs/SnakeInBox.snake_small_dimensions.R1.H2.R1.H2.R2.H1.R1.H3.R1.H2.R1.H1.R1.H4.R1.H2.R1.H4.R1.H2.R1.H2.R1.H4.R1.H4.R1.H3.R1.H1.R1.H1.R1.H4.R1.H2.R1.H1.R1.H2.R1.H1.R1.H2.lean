import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8781532981377116962864) (lf 57349)) (node (lf 101166412513416) (lf 1134993977180651550) (lf 101166412513416) (lf 101166412513416)) (node (lf 8412634141899923931268) (lf 1144052859924365436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399517228) (lf 8117288045344570212364) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1206988890263601156) (lf 3359091) (lf 1062970465587003472) (lf 1206988890263601156)) (node (lf 106114751783057) (lf 1144050654458658936) (lf 106114751783057) (lf 106114751783057)) (node (lf 184724396580936) (lf 98416626106394) (lf 184724396580936) (lf 184724396580936)) (node (lf 1859763) (lf 8191075022739054264334) (lf 1859763) (lf 1859763))) (node (node (lf 1677910025) (lf 878307491057238046) (lf 1677910025) (lf 1677910025)) (node (lf 12416622745) (lf 8265006128515753967656) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 135802839941188) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768221) (lf 7231970438291049119770) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 105014032031887) (lf 131954483085370) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 9150422829054728552500) (lf 8523341871) (lf 8523341871)) (node (lf 15101304993) (lf 8781370829800298774536) (lf 15101304993) (lf 15101304993)) (node (lf 141304358904001) (lf 999887084515360800) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 872488965) (lf 3195205) (lf 8117450201319434911804) (lf 872488965)) (node (lf 1351139265865973805) (lf 131952939237420) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 44535120437257) (lf 1153019920025387016) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 792710505600253964) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 3539325) (lf 96217938927759) (lf 96217938927759)) (node (lf 8855301943827497287824) (lf 9297969744653746339864) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 134705007206597) (lf 98417028759584) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549861) (lf 792711605111881742) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008776339) (lf 954870334661230632) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001394393243) (lf 9298167911833444024360) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520916) (lf 129754385449030) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345131196) (lf 1153006175592693786) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53330676293663) (lf 1008916280780783688) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567457) (lf 1080989267377553466) (lf 70922862567457) (lf 70922862567457)) (node (lf 134156258156770) (lf 846751501434454024) (lf 134156258156770) (lf 134156258156770)) (node (lf 9482761497348356702400) (lf 120958090969136) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 107757508804676) (lf 4764917767)) (node (lf 61026184060943) (lf 131954281414720) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695939) (lf 98415686500364) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017710) (lf 990868890010042380) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 97317584773261) (lf 109964250185800) (lf 97317584773261) (lf 97317584773261)) (node (lf 516153) (lf 7379454321087469649950) (lf 516153) (lf 516153)) (node (lf 15101255833) (lf 1466438) (lf 15101255833) (lf 15101255833)) (node (lf 8658034745) (lf 1152999578522927118) (lf 8658034745) (lf 8658034745))) (node (node (lf 6241624091) (lf 131954482970668) (lf 6241624091) (lf 6241624091)) (node (lf 68723839311925) (lf 1080966176693501996) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 1112518865097424988) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887615) (lf 107762877497376) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1008911880453079192) (lf 131955758227542) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171361) (lf 1080987069293789256) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040457) (lf 1062924286098538504) (lf 6913040457) (lf 6913040457)) (node (lf 3195149) (lf 122058944790596) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110510650499205) (lf 3440993) (lf 120952453726278) (lf 110510650499205)) (node (lf 131404458745999) (lf 1026938372449140822) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747535) (lf 12013649934) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 9445795892225754628108) (lf 958547) (lf 958547))) (node (node (lf 696373) (lf 878300893584719896) (lf 696373) (lf 696373)) (node (lf 2023591) (lf 9150611968144450551838) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227672) (lf 98418102501424) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816731) (lf 720660608143589402) (lf 17114816731) (lf 17114816731))) (node (node (lf 17044242358287) (lf 900827139937992756) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971885) (lf 9150620983040286703660) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332689952801) (lf 639585918575034376) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889590881) (lf 8117414157129253093408) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11745419427) (lf 1135033563021803622) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 1080989269927690336) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 5903651734897633214476) (lf 8255283307) (lf 8255283307)) (node (lf 3195163) (lf 129757136912476) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1071953475719970864) (lf 1106053)) (node (lf 15772016813) (lf 900812294115098664) (lf 15772016813) (lf 15772016813)) (node (lf 98531217821735768226848834) (lf 1112473779482869768) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091621) (lf 96766418878476) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112159850864772) (lf 3375481) (lf 1071978764487606352) (lf 112159850864772)) (node (lf 132503030833321) (lf 7895918115857467949080) (lf 132503030833321) (lf 132503030833321)) (node (lf 8043744303020015894674) (lf 1062947928685772826) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 96766553096206) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929289) (lf 1008913529518686238) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688377) (lf 7822320299542938452008) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 990899682174271556) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 882790194058133530) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7010483411371519295630) (lf 900827140743299136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575583) (lf 8412616116499787612212) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 9127378952) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751809) (lf 8191345248612301635616) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 9445615774628938547260) (lf 4630618117)) (node (lf 15906250925) (lf 864786795630952494) (lf 15906250925) (lf 15906250925)) (node (lf 13490495625) (lf 806229005090111500) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538449985582) (lf 846753701128798220) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 927828394321764486) (lf 3441023) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 417827) (lf 8486340027006813945880) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 1112518861070893088) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 846754799969337358) (lf 16443547829) (lf 16443547829))) (node (node (lf 119859250970779) (lf 1035935127954047016) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548349) (lf 9150611973642008690728) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 140749501890630) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 1071941381092147226) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 53330676293657) (lf 1117002671837872200) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288241712) (lf 1080987068756918336) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134156258156740) (lf 882780299124572168) (lf 134156258156740) (lf 134156258156740)) (node (lf 3252619) (lf 140749300564016) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 1071964470836248644) (lf 11208302727)) (node (lf 12819243183) (lf 1026930675867746376) (lf 12819243183) (lf 12819243183)) (node (lf 1925315) (lf 990890333708189708) (lf 1925315) (lf 1925315)) (node (lf 9372022478413690945710) (lf 1152998479011299340) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 792721505079378060) (lf 125357412974692) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1515699) (lf 7379508364282998194206) (lf 1515699) (lf 1515699)) (node (lf 15101239497) (lf 14765416540) (lf 15101239497) (lf 15101239497)) (node (lf 17249018041) (lf 1152999578523009038) (lf 17249018041) (lf 17249018041))) (node (node (lf 4093911053) (lf 878300895061114926) (lf 4093911053) (lf 4093911053)) (node (lf 4094074925) (lf 9150449846254446313516) (lf 4094074925) (lf 4094074925)) (node (lf 140202699514015) (lf 76974940848136) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881521099734106334) (lf 122056528871456) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1335331) (lf 1035951072684589152) (lf 1335331) (lf 1335331)) (node (lf 141300197728417) (lf 9150611991234194735176) (lf 141300197728417) (lf 141300197728417)) (node (lf 6912811049) (lf 8707863076682223829000) (lf 6912811049) (lf 6912811049)) (node (lf 3162383) (lf 655430) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110512261177481) (lf 3309929) (lf 140746078945350) (lf 110512261177481)) (node (lf 35737416622125) (lf 1135030261064368224) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302181903) (lf 98415820800014) (lf 5302181903) (lf 5302181903)) (node (lf 2056437) (lf 7231817309306648477710) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 954870333587488792) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 1144046257351671838) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 882808893070671932) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 107762474844186) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 1026927929504596020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1135012671898730668) (lf 9298276000423524368428) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 70925010313249) (lf 6936669400828223897608) (lf 70925010313249) (lf 70925010313249)) (node (lf 14167680482238421467232) (lf 882793493264105504) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 15503515783) (lf 139654084452478) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 1144046261780856928) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846266603) (lf 693631313126834188) (lf 16846266603) (lf 16846266603)) (node (lf 3408159) (lf 130856782774366) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1071953475720052784) (lf 1204359)) (node (lf 128655344124076) (lf 1134999474738790440) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646665) (lf 882803942382665736) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 9395896332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 3506553) (lf 1153052355081388112) (lf 1171471)) (node (lf 106114751733905) (lf 9297870665461944008728) (lf 106114751733905) (lf 106114751733905)) (node (lf 7852433477) (lf 12013797408) (lf 7852433477) (lf 7852433477)) (node (lf 8389566565) (lf 9530114062) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780617) (lf 131954482855966) (lf 10805780617) (lf 10805780617)) (node (lf 9150449853405299277976) (lf 1080973873006575656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510321749) (lf 1071964475467087940) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653533) (lf 8707745992987516633114) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627843072142) (lf 1026927930309902400) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 9298167918430513791028) (lf 17114325179) (lf 17114325179)) (node (lf 8634112179769926238370) (lf 129751499767816) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956250817) (lf 9445732852826087604256) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 1062952873400778812) (lf 13221601413)) (node (lf 103915728511117) (lf 864793392700719162) (lf 103915728511117) (lf 103915728511117)) (node (lf 876623) (lf 9395658764) (lf 876623) (lf 876623)) (node (lf 132507192058031) (lf 882782497476739084) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724190736521) (lf 3309953) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466531) (lf 8265006119719660945432) (lf 1466531) (lf 1466531)) (node (lf 14967038103) (lf 12013928496) (lf 14967038103) (lf 14967038103)) (node (lf 1040503) (lf 882783597659455502) (lf 1040503) (lf 1040503))) (node (node (lf 2214813709) (lf 1144021519011135528) (lf 2214813709) (lf 2214813709)) (node (lf 68723839311931) (lf 1135039058768003112) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451415) (lf 122057803939920) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634747998) (lf 9445723842328297963546) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 123705863954577) (lf 1026937276360065108) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228420168508112928) (lf 1080990367291850816) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7449927751) (lf 74772159971336) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 120958896275516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3490135) (lf 1062957271447371844) (lf 1122313)) (node (lf 105015240155279) (lf 1135017066924834888) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480325) (lf 1062947927746248716) (lf 15906480325) (lf 15906480325)) (node (lf 141303419347121) (lf 1071933684510752780) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 221203) (lf 16107724944) (lf 221203) (lf 221203)) (node (lf 2023609) (lf 8486313008707584557086) (lf 2023609) (lf 2023609)) (node (lf 14295834777) (lf 16577822828) (lf 14295834777) (lf 14295834777)) (node (lf 8389615675) (lf 9445732842930482954254) (lf 8389615675) (lf 8389615675))) (node (node (lf 761869) (lf 1008913530592428078) (lf 761869) (lf 761869)) (node (lf 106115557187757) (lf 8486403088396713525292) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161129118) (lf 8190984947447971807240) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9408965512754617893054) (lf 7231916398394055458848) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 1144037463741677664) (lf 1368103) (lf 1368103)) (node (lf 7121298999747529801888) (lf 1117024662405972040) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8120770601) (lf 9445804897225986129928) (lf 8120770601) (lf 8120770601)) (node (lf 3293455) (lf 15972810822) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7379454313395251101828) (lf 3260781) (lf 1153042459476590662) (lf 7379454313395251101828)) (node (lf 1369129474381430828) (lf 1135032460087623780) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040845519) (lf 12013748250) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 8781343811501069385742) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 1035935126880305176) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 7379481348182792060968) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 103366106153020) (lf 8255168603) (lf 8255168603)) (node (lf 70926889361469) (lf 122056126218266) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 105014166282395) (lf 1135014320561684532) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 8412616113201252728878) (lf 4362592315) (lf 4362592315)) (node (lf 12987084341976316379168) (lf 8191047997842755108872) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304359002361) (lf 9445615759235775758368) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3825606697) (lf 1035911486843437080) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115941660810297348) (lf 9150621013826612281444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958123) (lf 8781343810401557757964) (lf 1958123) (lf 1958123)) (node (lf 3457325) (lf 140753461313646) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 8781713125362212110384) (lf 1597587)) (node (lf 33538393350157) (lf 954857688666898476) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416071) (lf 135798813491208) (lf 5436416071) (lf 5436416071)) (node (lf 8855504637150434525356) (lf 130851279847436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105864873598986) (lf 3375485) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7084346957107568115856) (lf 1080958478769815576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 121510330785989) (lf 882803943993278496) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582645) (lf 130851414065166) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 878296496611885096) (lf 1269787) (lf 1269787)) (node (lf 12819341499) (lf 1080980470076440616) (lf 12819341499) (lf 12819341499)) (node (lf 139103053766869) (lf 16576544838) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527037) (lf 990876586591436826) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362346527) (lf 1135014321366990912) (lf 4362346527) (lf 4362346527)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 792708306576998408) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506747171700928) (lf 103365904662576) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 999902477678149692) (lf 4764803079)) (node (lf 1062952877965025420) (lf 1116994971833925690) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695949) (lf 1112485874379390988) (lf 1695949) (lf 1695949)) (node (lf 140203773485231) (lf 8707745985290935238668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 97316511015049) (lf 107214061830190) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675520925874) (lf 9298167903037351002136) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868629) (lf 16577429564) (lf 16711868629) (lf 16711868629)) (node (lf 2089207) (lf 990869989521670158) (lf 2089207) (lf 2089207))) (node (node (lf 499739) (lf 900827139401121836) (lf 499739) (lf 499739)) (node (lf 4094124077) (lf 9372080988917983051816) (lf 4094124077) (lf 4094124077)) (node (lf 105785658228184424664121374) (lf 135805658841168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985967) (lf 9445795899922336022554) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123708011454617) (lf 1135023667417153620) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 9371900862525073948744) (lf 106115691323553) (lf 106115691323553)) (node (lf 135255434215590) (lf 1071931485487415304) (lf 135255434215590) (lf 135255434215590)) (node (lf 3211529) (lf 140750105870396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083657170948) (lf 3277151) (lf 8707854102468317904964) (lf 9740205152083657170948)) (node (lf 12819226767) (lf 1035944472192270420) (lf 12819226767) (lf 12819226767)) (node (lf 15906480269) (lf 1153057303689166860) (lf 15906480269) (lf 15906480269)) (node (lf 1153054011731837104) (lf 8781641047976964751372) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 204819) (lf 878288798956634136) (lf 204819) (lf 204819)) (node (lf 1564839) (lf 1080966175753977886) (lf 1564839) (lf 1564839)) (node (lf 16711950489) (lf 16577839214) (lf 16711950489) (lf 16711950489)) (node (lf 16980599019) (lf 87971265249306) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 1080987067414741036) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051153) (lf 5903597689503081414664) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841345) (lf 8707655924293503942688) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11342766243) (lf 1135032463510175844) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 1080989269122383956) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361843262521384) (lf 639588118269378572) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3473689) (lf 15838576720) (lf 3473689) (lf 3473689)))) (node (node (node (lf 106507) (lf 3285391) (lf 1071986461069115462) (lf 106507)) (node (lf 132503030849709) (lf 136355549151352) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513262256791076936) (lf 1112492472388780058) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056419) (lf 7231844330904412749838) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 1144021517937393688) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 1080962877890134056) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 1062952878165819452) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 792718202181648410) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014166282383) (lf 954870335869190202) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 7822257255745224917044) (lf 4228341807) (lf 4228341807)) (node (lf 17248821471) (lf 720650711867850760) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969585) (lf 1062937480237989920) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 101716705222793) (lf 963857191340261406) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377247941) (lf 1117024664419237990) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792478821) (lf 6936696424625011425292) (lf 68726792478821) (lf 68726792478821)) (node (lf 3178801) (lf 882802289357127728) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 96762392526896) (lf 90119)) (node (lf 828759099802173576) (lf 1144001176435408926) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670170696942895236) (lf 806221308240166920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1639378441399468076) (lf 8191075021639542636556) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 95117487743109) (lf 3391859) (lf 1071977664975962192) (lf 95117487743109)) (node (lf 132504104607919) (lf 6641539518842936737816) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 135800021450778) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8707583856803861233678) (lf 1728691) (lf 1728691))) (node (node (lf 2214797321) (lf 900827138461597726) (lf 2214797321) (lf 2214797321)) (node (lf 16711622837) (lf 1080969474959999016) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 107764152664132) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768189) (lf 846761397039104026) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606218076303) (lf 1116999922454822970) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 9297996781644673400884) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474209) (lf 96766150443016) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358772929) (lf 1062937480238071840) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 73733) (lf 3227973) (lf 8191237177614407335996) (lf 73733)) (node (lf 11068532865974057410572) (lf 1116987275252531244) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 4899512329) (lf 1153057303420731400) (lf 4899512329) (lf 4899512329)) (node (lf 69826438291503) (lf 8117360102938608271372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855301943827363070096) (lf 7379535382582227583000) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1098999269653364932) (lf 1112510064977739808) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549845) (lf 8191147080333092323342) (lf 16980549845) (lf 16980549845))) (node (node (lf 120409073901723) (lf 963877533915988008) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 9371954888128416448552) (lf 12819325083) (lf 12819325083)) (node (lf 1135030266232520908) (lf 135805524607046) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9445872513900345000124) (lf 990876586591518746) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346521) (lf 1026930679290298440) (lf 4362346521) (lf 4362346521)) (node (lf 70922862534705) (lf 8412616123096857378880) (lf 70922862534705) (lf 70922862534705)) (node (lf 129757741859012) (lf 846751502105542664) (lf 129757741859012) (lf 129757741859012)) (node (lf 3162371) (lf 122057602613296) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 990899676335620164) (lf 4765048839)) (node (lf 11142328850567662002214) (lf 1135012668878323776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794255) (lf 135799081844748) (lf 1794255) (lf 1794255)) (node (lf 8855513644349823500462) (lf 999876089399001100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 97317584773257) (lf 116561319952468) (lf 97317584773257) (lf 97317584773257)) (node (lf 466967) (lf 8412471989217083588638) (lf 466967) (lf 466967)) (node (lf 16711868617) (lf 2023494) (lf 16711868617) (lf 16711868617)) (node (lf 13872528070710259515448) (lf 990869989521752078) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 270349) (lf 1116999921515298860) (lf 270349) (lf 270349)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 140202699612375) (lf 1071977669606621276) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358756543) (lf 10737991712) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1008911880453079184) (lf 1117010368419266646) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197728441) (lf 9371954905720602493000) (lf 141300197728441) (lf 141300197728441)) (node (lf 6913040425) (lf 1071931485487497224) (lf 6913040425) (lf 6913040425)) (node (lf 3244301) (lf 129755526299716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187370117) (lf 3490145) (lf 122052099571782) (lf 110511187370117)) (node (lf 8781505959783715618958) (lf 1144031962760986710) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465167) (lf 806241099852414990) (lf 5436465167) (lf 5436465167)) (node (lf 1007699) (lf 9445804899425009385484) (lf 1007699) (lf 1007699))) (node (node (lf 1237015) (lf 878304192119652376) (lf 1237015) (lf 1237015)) (node (lf 2023575) (lf 9298185920734395400222) (lf 2023575) (lf 2023575)) (node (lf 1117010369560772760) (lf 135801497845808) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816699) (lf 8117288053041151606810) (lf 17114816699) (lf 17114816699))) (node (node (lf 34636696870927) (lf 954870335466537012) (lf 34636696870927) (lf 34636696870927)) (node (lf 864795044787683500) (lf 9371981911925203976236) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 70925010329633) (lf 639585919246123016) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590849) (lf 8191201133424225517600) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503515811) (lf 1144040762276560998) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 9298185957018279116896) (lf 1728707) (lf 1728707)) (node (lf 8255299691) (lf 84671790792716) (lf 8255299691) (lf 8255299691)) (node (lf 3326235) (lf 130856648556636) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 990888681219424304) (lf 1204357)) (node (lf 12550774947) (lf 1008898685172187176) (lf 12550774947) (lf 12550774947)) (node (lf 98530627489893313900199942) (lf 12013600776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057823917) (lf 103363488743436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891648401540) (lf 3408249) (lf 1153043558988234832) (lf 918828891648401540)) (node (lf 106114751766673) (lf 8264852997332330070040) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1112518860668239898) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 103363622961166) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 1026927928028200990) (lf 10805780631) (lf 10805780631)) (node (lf 12416524441) (lf 8265042157312772997160) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 999906881429028932) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 882790194729222170) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191075032088930599054) (lf 954870336271843392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 1080973873811882036) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 9127460872) (lf 15772459235) (lf 15772459235)) (node (lf 141304224686305) (lf 8707854082677108604960) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 565253) (lf 3162439) (lf 103359462293564) (lf 565253)) (node (lf 12684992653) (lf 864790094165835828) (lf 12684992653) (lf 12684992653)) (node (lf 13490487432) (lf 1112473779751305228) (lf 13490487432) (lf 13490487432)) (node (lf 13503584176538181550126) (lf 8117414146134136815628) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 927837190414786694) (lf 3506559) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 417811) (lf 9150422813661565763608) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 1112519960582537248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 846754800640425998) (lf 16443416757) (lf 16443416757))) (node (node (lf 119859250946194) (lf 131954482937896) (lf 119859250946194) (lf 119859250946194)) (node (lf 35738222026805) (lf 1080990365681238056) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 140754065293382) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 1153006175592775706) (lf 2089087) (lf 2089087))) (node (node (lf 88521357598865) (lf 1135017070347386952) (lf 88521357598865) (lf 88521357598865)) (node (lf 96718788228421268288241696) (lf 9298167925027583557696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 8191237149027105013768) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 107764756545596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 1153029265336877124) (lf 10134610055)) (node (lf 11879702671) (lf 1035937875122503752) (lf 11879702671) (lf 11879702671)) (node (lf 1925339) (lf 1112510063635562508) (lf 1925339) (lf 1925339)) (node (lf 141303419363565) (lf 990868890010124300) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 792721505079378056) (lf 126456924602470) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1564857) (lf 7822230222052832739358) (lf 1564857) (lf 1564857)) (node (lf 16711950549) (lf 16577691740) (lf 16711950549) (lf 16711950549)) (node (lf 1153058410315284664) (lf 8191345238716696985614) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241394701) (lf 878307492130979886) (lf 6241394701) (lf 6241394701)) (node (lf 68723570810925) (lf 9298023798844391161900) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194702) (lf 630578719320277000) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106302) (lf 129753110380576) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1306097771362959395) (lf 131956429316192) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 106115288670369) (lf 9371972920119112007752) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121000009) (lf 8781650052977196253192) (lf 8121000009) (lf 8121000009)) (node (lf 3211535) (lf 14764703814) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 999920069864292422) (lf 110512261243017)) (node (lf 35737416622121) (lf 1144037460319125600) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449862223) (lf 990890333842407438) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 693632412638461966) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 963877532842246168) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 7379472340983537303592) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 1112496872717058108) (lf 6376104027) (lf 6376104027)) (node (lf 70926889607277) (lf 10335338522) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 86441664369572614550765582) (lf 1035935128759353396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1135011022429913260) (lf 9372062976718496792620) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 70925010214945) (lf 693629114103578632) (lf 70925010214945) (lf 70925010214945)) (node (lf 14167680482238421270592) (lf 8117450185926272122912) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 8486285992611741450374) (lf 1135043458626453624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910847266882) (lf 9372063005305799114848) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941739) (lf 693631313797922828) (lf 1941739) (lf 1941739)) (node (lf 3440927) (lf 140752387571806) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 8707854091473201627184) (lf 1335431)) (node (lf 128655344107682) (lf 1144006673993547816) (lf 128655344107682) (lf 128655344107682)) (node (lf 44535120453701) (lf 98415418064904) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127393965) (lf 120955675049996) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448981879698046982) (lf 3539321) (lf 8781650099156684619868) (lf 9961448981879698046982)) (node (lf 132504104607913) (lf 6862945483724127797272) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308438262509879364) (lf 10738393120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566549) (lf 120955809267726) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416458905) (lf 1116999920575774750) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 9150485872852442087464) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 1112519962998456388) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653501) (lf 8781532969282489057306) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140077751713934) (lf 1035935129564659776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 1080989266974900276) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069)) (node (lf 141303956119745) (lf 8781713116566119088160) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 107761535877253) (lf 3342663) (lf 1071960072789737532) (lf 107761535877253)) (node (lf 130304812916909) (lf 954865385248292922) (lf 130304812916909) (lf 130304812916909)) (node (lf 647179) (lf 12013633548) (lf 647179) (lf 647179)) (node (lf 140203907735759) (lf 882782498147827724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417992845) (lf 107212585435160) (lf 88520417992845) (lf 88520417992845)) (node (lf 1466515) (lf 1080973871932833816) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 11812134960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 8781532962685419290638) (lf 974951) (lf 974951))) (node (node (lf 4093911067) (lf 878300894926897196) (lf 4093911067) (lf 4093911067)) (node (lf 33539064504365) (lf 1144046258022760488) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938719) (lf 135804584968272) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634747966) (lf 8707863086577828479002) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123708011454623) (lf 1035944475614822484) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421873) (lf 1117024661869101120) (lf 106115691421873) (lf 106115691421873)) (node (lf 6912794663) (lf 990866690986786824) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 122058407919676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3195229) (lf 1071964470836330564) (lf 9740205143286557491204)) (node (lf 131403519221903) (lf 1144024266179592264) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758931085) (lf 1071955127001006092) (lf 13758931085) (lf 13758931085)) (node (lf 140753663541484) (lf 1152998479011381260) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403111059) (lf 136352529252472) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 1080962877219045406) (lf 1564851) (lf 1564851)) (node (lf 16711852185) (lf 15972810803) (lf 16711852185) (lf 16711852185)) (node (lf 8523833435) (lf 8781713106670514438158) (lf 8523833435) (lf 8523833435))) (node (node (lf 761917) (lf 1035935128356700206) (lf 761917) (lf 761917)) (node (lf 139101174472891) (lf 1080973873275011116) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 8707493781512778776584) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2105473) (lf 792721500045443104) (lf 2105473) (lf 2105473))) (node (node (lf 3154452519) (lf 1035953271707844708) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 1135039060915486792) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361843396968520) (lf 78074720927756) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3326223) (lf 17180917830) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7379454317793297612932) (lf 3309933) (lf 1062971565098647622) (lf 7379454317793297612932)) (node (lf 1369129474381414440) (lf 1144039659342381156) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14966972559) (lf 16577151002) (lf 14966972559) (lf 14966972559)) (node (lf 2023651) (lf 87970459942926) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 131954482806808) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 6862999535715749363752) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 135802303152188) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 129752707727386) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606352326811) (lf 1144021519816441908) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 1080973873409228846) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 8707556831907562078216) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002353) (lf 87966299504672) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3288670217) (lf 131951597060120) (lf 3288670217) (lf 3288670217)) (node (lf 11953940565910645915652) (lf 1117024664285020260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925347) (lf 9445426597056309575692) (lf 1925347) (lf 1925347)) (node (lf 3359023) (lf 7231970450385677025328) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 9445804919216218685488) (lf 1597603)) (node (lf 59927477755949) (lf 963864887921655852) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120453641) (lf 990890333439754248) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368015970476) (lf 140746884644876) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81605370723245044522893318) (lf 3391869) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8855301943827497320616) (lf 6862999526919656341528) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804037) (lf 87965628260384) (lf 14832804037) (lf 14832804037)) (node (lf 16712114405) (lf 140747018862606) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595987) (lf 878300894658461736) (lf 2080595987) (lf 2080595987)) (node (lf 105016045559963) (lf 1080981569588084776) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218709) (lf 120958292295750) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 999883785980395546) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830175) (lf 1144021520621748288) (lf 6509830175) (lf 6509830175)) (node (lf 35738356260897) (lf 1080973874214535226) (lf 35738356260897) (lf 35738356260897)) (node (lf 130307497681093) (lf 8117360100739585015816) (lf 130307497681093) (lf 130307497681093)) (node (lf 9482770506747171569856) (lf 107763951239216) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1062952873400860732) (lf 1543626759)) (node (lf 1433647) (lf 1135009370343440442) (lf 1433647) (lf 1433647)) (node (lf 1679555) (lf 1112492471449255948) (lf 1679555) (lf 1679555)) (node (lf 140203773452463) (lf 8781532961585907662860) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97317584773263) (lf 107214464483380) (lf 97317584773263) (lf 97317584773263)) (node (lf 1098981675520925874) (lf 1080989265095852056) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430150809) (lf 13154803780) (lf 14430150809) (lf 14430150809)) (node (lf 2023655) (lf 999877188910628878) (lf 2023655) (lf 2023655))) (node (node (lf 761883) (lf 1008913530458210348) (lf 761883) (lf 761883)) (node (lf 8389107771) (lf 8486313016404165951532) (lf 8389107771) (lf 8389107771)) (node (lf 140202833862875) (lf 140749501890640) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358985951) (lf 9445804907121590779930) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123708011454609) (lf 1144030866671910996) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744817) (lf 1080981571735568456) (lf 141300197744817) (lf 141300197744817)) (node (lf 135255904018598) (lf 1152996279988043784) (lf 135255904018598) (lf 135255904018598)) (node (lf 3227913) (lf 13153910852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 9445723865418042146884) (lf 84122371432583)) (node (lf 16040583343) (lf 1135023663994601556) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 806229005224329230) (lf 1695823) (lf 1695823)) (node (lf 140753663541424) (lf 9445723834631716569100) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 434201) (lf 878294296514854936) (lf 434201) (lf 434201)) (node (lf 1564823) (lf 1080973872335487006) (lf 1564823) (lf 1564823)) (node (lf 16711753881) (lf 1112492473865175088) (lf 16711753881) (lf 16711753881)) (node (lf 16980599003) (lf 6936696432321592819738) (lf 16980599003) (lf 16980599003))) (node (node (lf 18144022454287) (lf 1144021519413788718) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557138605) (lf 1080989266438029356) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329693) (lf 78074452492296) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808609) (lf 8781442900588476366880) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11745435815) (lf 1144039662764933220) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 9298185950421209350228) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925227) (lf 8117206980551277395980) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 15972810832) (lf 3490073) (lf 3490073)))) (node (node (node (lf 122891) (lf 3309935) (lf 1153051255569743942) (lf 122891)) (node (lf 106114751783081) (lf 138554572406908) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 882803943590625306) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056403) (lf 720654010402734094) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 878294296917508126) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 7084387486198430908456) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 1112518862949941308) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672121417788) (lf 8117360110635189665818) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606352326799) (lf 963877535123947578) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 8264979113515059462196) (lf 4228341791) (lf 4228341791)) (node (lf 15101321377) (lf 720650712538939400) (lf 15101321377) (lf 15101321377)) (node (lf 141304358969569) (lf 1071944679626948640) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 828759099802173576) (lf 1008893187614048286) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 125908377182341) (lf 1144046262183510118) (lf 125908377182341) (lf 125908377182341)) (node (lf 68726792429613) (lf 7231844329804901122060) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211569) (lf 8117450194722365145136) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 990888681219342384) (lf 548871)) (node (lf 101166882300040) (lf 810740301567524904) (lf 101166882300040) (lf 101166882300040)) (node (lf 8412670172895966150788) (lf 806222407751811080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057873125) (lf 8707583855704349605900) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 112711552868493) (lf 3424627) (lf 1153042459476590672) (lf 112711552868493)) (node (lf 132503030849681) (lf 7379409281792660979736) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430150867) (lf 990890334647713818) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 8781370833098833657870) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410057) (lf 954870333990141982) (lf 3825410057) (lf 3825410057)) (node (lf 12953526441) (lf 9298023796645367906344) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 135802840023108) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180253) (lf 846761397710192666) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218043535) (lf 1135014320964337722) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 7822284277342989189172) (lf 12953575611) (lf 12953575611)) (node (lf 17248821409) (lf 103363220307976) (lf 17248821409) (lf 17248821409)) (node (lf 141304224751857) (lf 1071944679627030560) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 8707746011679214305340) (lf 4630585349)) (node (lf 12685025453) (lf 1135001673762045996) (lf 12685025453) (lf 12685025453)) (node (lf 5436416009) (lf 806222408020246540) (lf 5436416009) (lf 5436416009)) (node (lf 13503584176538450182222) (lf 7231970430594467725324) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (node (lf 434227) (lf 7822257240352062128152) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 1112511164489383968) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 8707655914397899292686) (lf 16980549813) (lf 16980549813))) (node (node (lf 102265185853586) (lf 1008913530189774888) (lf 102265185853586) (lf 102265185853586)) (node (lf 16845856923) (lf 8486529186987256873000) (lf 16845856923) (lf 16845856923)) (node (lf 1135028616763703500) (lf 130853897093190) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445872513899808129212) (lf 999883785980477466) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509830169) (lf 1035937878545055816) (lf 6509830169) (lf 6509830169)) (node (lf 70922862469153) (lf 1080973874617188416) (lf 70922862469153) (lf 70922862469153)) (node (lf 134155788370116) (lf 8191201120230085984264) (lf 134155788370116) (lf 134155788370116)) (node (lf 3195139) (lf 129754184122416) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 999906875724578884) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 1144019868133081152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925327) (lf 98415686582284) (lf 1925327) (lf 1925327)) (node (lf 9372026984762365821102) (lf 1062926485121712140) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 720655664502898824) (lf 117660831580246) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516119) (lf 1080956280149180446) (lf 516119) (lf 516119)) (node (lf 14430052505) (lf 1466448) (lf 14430052505) (lf 14430052505)) (node (lf 17249018101) (lf 1062927584633421838) (lf 17249018101) (lf 17249018101))) (node (node (lf 499745) (lf 1135014320024813612) (lf 499745) (lf 499745)) (node (lf 68723839311917) (lf 8486367059599694495788) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612319) (lf 1153057309057876060) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824415) (lf 10738073632) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8265006124671624741008) (lf 1144031966183538774) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557105825) (lf 8486529204579442917448) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121016393) (lf 1152996279988125704) (lf 8121016393) (lf 8121016393)) (node (lf 3293453) (lf 130855037943876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 129749620490310) (lf 92919001391241)) (node (lf 1450033) (lf 1026943870007279712) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 882803942785318926) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 84671925010446) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 9371972897029367824414) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 1071955129416925232) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846119099) (lf 96767358402586) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882915343) (lf 963877534721294388) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 1135039059036438572) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313297) (lf 8707502788712033533960) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889394241) (lf 8781496943784004911136) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11745419399) (lf 136355549569144) (lf 11745419399) (lf 11745419399)) (node (lf 1859779) (lf 1117024664016584800) (lf 1859779) (lf 1859779)) (node (lf 16040960235) (lf 6936669403027247153164) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 140752253354076) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 999895880608383024) (lf 1335429)) (node (lf 102266259734690) (lf 131952670801960) (lf 102266259734690) (lf 102266259734690)) (node (lf 98531217785703672605851654) (lf 16577003528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091565) (lf 107761535320076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112161729937549) (lf 3424633) (lf 1071986461069115472) (lf 112161729937549)) (node (lf 132504104607917) (lf 8486213926217247342616) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933445) (lf 1071955127940530202) (lf 5704933445) (lf 5704933445)) (node (lf 8121131093) (lf 107761669537806) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893321) (lf 1035935127282958366) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 8412616109902717845544) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 1112511166905303108) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719069) (lf 8117450182627737239578) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627843104918) (lf 963877535526600768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 9371846808334429126708) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 120955406614536) (lf 15369789603) (lf 15369789603)) (node (lf 141304224686273) (lf 8781641058972081029152) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 990895278289109052) (lf 9463472261)) (node (lf 15906349229) (lf 1035926880006225972) (lf 15906349229) (lf 15906349229)) (node (lf 647235) (lf 806232303625043980) (lf 647235) (lf 647235)) (node (lf 140203907735787) (lf 8707709956493916209164) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927837191354318991) (lf 3539327) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1482931) (lf 9297996766251510611992) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 1153057305031344160) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9298276040562678857908) (lf 8781496933888400261134) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952621714) (lf 1116999921246863400) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026797) (lf 9150620980841263448104) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690001951) (lf 120958292295760) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 8191345245313766752282) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 106113677910169) (lf 1144024269602144328) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288176160) (lf 9371954901322555981888) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449927779) (lf 8781532959386884407304) (lf 7449927779) (lf 7449927779)) (node (lf 3326211) (lf 12617039932) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 990899676335702084) (lf 11208351879)) (node (lf 16040468655) (lf 131954818285640) (lf 16040468655) (lf 16040468655)) (node (lf 1053962173398220994) (lf 999897532962947084) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507192107185) (lf 999876089399083020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 792721505079361672) (lf 16107307019) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515687) (lf 7896017198347805163550) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 16577708126) (lf 15101239449) (lf 15101239449)) (node (lf 2056315) (lf 8707863079980758712334) (lf 2056315) (lf 2056315))) (node (node (lf 6241624097) (lf 900827139535339566) (lf 6241624097) (lf 6241624097)) (node (lf 8389107757) (lf 9371810775139363586092) (lf 8389107757) (lf 8389107757)) (node (lf 8265145767599913156766) (lf 630578719991365640) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099733975230) (lf 130852622024736) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 141300197695649) (lf 1080990367828721736) (lf 141300197695649) (lf 141300197695649)) (node (lf 8120999977) (lf 8781713103371979554824) (lf 8120999977) (lf 8120999977)) (node (lf 3244303) (lf 14898937926) (lf 3244303) (lf 3244303)))) (node (node (node (lf 6198790635083801870468) (lf 3195245) (lf 1062970465587003462) (lf 6198790635083801870468)) (node (lf 35737416605737) (lf 131956697333860) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989263) (lf 1112510063769780238) (lf 6375989263) (lf 6375989263)) (node (lf 2007251) (lf 693632413309550606) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 1008913529116033048) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 8412490009113151242280) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 103366106071100) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492573) (lf 10335420442) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357615255) (lf 131954483036212) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671898681516) (lf 9372080991117006307372) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 12987084341976450695200) (lf 693629114774667272) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14167680482238152835136) (lf 8707745996286051516448) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1384489) (lf 1144050657881211000) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 9372081019704308629600) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943843) (lf 8117261023746805940236) (lf 16040943843) (lf 16040943843)) (node (lf 3490079) (lf 130857722298476) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 8707863098672456384560) (lf 1597575)) (node (lf 128655344124066) (lf 837764098355052588) (lf 128655344124066) (lf 128655344124066)) (node (lf 4899528773) (lf 135798813409288) (lf 4899528773) (lf 4899528773)) (node (lf 9298240007368016167116) (lf 122055186694156) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 9445732885811436437596) (lf 9961593097067773902854)) (node (lf 132503030800529) (lf 7379454317788934766616) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832804051) (lf 16577200160) (lf 14832804051) (lf 14832804051)) (node (lf 8389566517) (lf 122055320911886) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393353) (lf 1135014319085289502) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091634) (lf 9298059825442386935848) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8389369941) (lf 1153057307447263300) (lf 8389369941) (lf 8389369941)) (node (lf 141304224522429) (lf 9445615755937240875034) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1318945) (lf 131954483134528) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1135039059573309492) (lf 17114325167) (lf 17114325167)) (node (lf 6778806341) (lf 140746616209416) (lf 6778806341) (lf 6778806341)) (node (lf 141303419248833) (lf 9445795903220870905888) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1105927) (lf 3457353) (lf 1153024867290366012) (lf 1105927)) (node (lf 130304007577741) (lf 1008908580776837178) (lf 130304007577741) (lf 130304007577741)) (node (lf 876635) (lf 9396215820) (lf 876635) (lf 876635)) (node (lf 140203907735727) (lf 8117450174931155845132) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316511015053) (lf 107212988088350) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 8265105198911463276568) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 16577331248) (lf 15101255893) (lf 15101255893)) (node (lf 974935) (lf 9445615749340171108366) (lf 974935) (lf 974935))) (node (node (lf 6241394715) (lf 878304193461829676) (lf 6241394715) (lf 6241394715)) (node (lf 4094124085) (lf 9298275998224501112872) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451359) (lf 135805524607056) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634616894) (lf 8781650062872800903194) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677861009) (lf 131955624009812) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421857) (lf 1135039060378615872) (lf 106115691421857) (lf 106115691421857)) (node (lf 135255904018658) (lf 999873890375745544) (lf 135255904018658) (lf 135255904018658)) (node (lf 3383707) (lf 129754989428796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152082650513412) (lf 3277149) (lf 1153029265336959044) (lf 9740205152082650513412)) (node (lf 11745419407) (lf 1008922874427998292) (lf 11745419407) (lf 11745419407)) (node (lf 15906611405) (lf 1112519959240359948) (lf 15906611405) (lf 15906611405)) (node (lf 1153054011731837104) (lf 8191345237617185357836) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 138551552508028) (lf 14161240211) (lf 14161240211)) (node (lf 1466535) (lf 9150395795362336374814) (lf 1466535) (lf 1466535)) (node (lf 16711950537) (lf 15973376110) (lf 16711950537) (lf 16711950537)) (node (lf 8523833403) (lf 9445795893325266255886) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241624077) (lf 131954482987054) (lf 6241624077) (lf 6241624077)) (node (lf 103916399665325) (lf 1080981569856520236) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371950412022486253726) (lf 8781280757807751200776) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841401) (lf 792721500716531744) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6912548903) (lf 131956697751652) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545760) (lf 1144046260170244168) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621351947657871400) (lf 7231763265011608305676) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3375385) (lf 14764703824) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7379454317793767399558) (lf 3342701) (lf 1071978764487606342) (lf 7379454317793767399558)) (node (lf 97318524526761) (lf 131956831551590) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714383) (lf 1112485875318915098) (lf 16040714383) (lf 16040714383)) (node (lf 2023635) (lf 6493974567954688507918) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 7084360464600666636328) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 990895284127760444) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419804) (lf 130852219371546) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521357582479) (lf 878307492936286266) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 1080987067548958766) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 87970057289736) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002337) (lf 990879885126320160) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3825541129) (lf 756691608480841758) (lf 3825541129) (lf 3825541129)) (node (lf 125908377215173) (lf 1135039062794535012) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056427) (lf 87970325725196) (lf 2056427) (lf 2056427)) (node (lf 3440943) (lf 8781496952580097933360) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 882808885755805756) (lf 873787397950718084)) (node (lf 59926672416781) (lf 1008900884195442732) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528713) (lf 999897532694511624) (lf 4899528713) (lf 4899528713)) (node (lf 9298226494919463764140) (lf 7231916387398939181068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365063) (lf 3416479) (lf 87420906365063) (lf 87420906365063)) (node (lf 8855234388183685070992) (lf 7084360455804573614104) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443482325) (lf 98417028677664) (lf 16443482325) (lf 16443482325)) (node (lf 16712114389) (lf 7231916388498450808846) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959676955) (lf 878307491728326696) (lf 3959676955) (lf 3959676955)) (node (lf 12685107355) (lf 1080987067146305576) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344076) (lf 135804450734150) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104127525053) (lf 1062934181703106586) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 35736342749209) (lf 954873085252239432) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221944865) (lf 1080987068354265146) (lf 35738221944865) (lf 35738221944865)) (node (lf 134706081079493) (lf 8707655911099364409352) (lf 134706081079493) (lf 134706081079493)) (node (lf 9482770506746634698944) (lf 11811733552) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 1071960072789819452) (lf 2617368583)) (node (lf 61026184060967) (lf 1008911879311720512) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794253) (lf 882803942651101196) (lf 1794253) (lf 1794253)) (node (lf 140203773255855) (lf 9445615748240659480588) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88520417976457) (lf 107214867136570) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152768102578) (lf 1135039057694261272) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101255881) (lf 16577495108) (lf 15101255881) (lf 15101255881)) (node (lf 2023639) (lf 1062927584633339918) (lf 2023639) (lf 2023639))) (node (node (lf 4093861901) (lf 1026927928967725100) (lf 4093861901) (lf 4093861901)) (node (lf 35738221977645) (lf 1080962878158569516) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 140754065293392) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985919) (lf 96767761055776) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 864779649745617040) (lf 1008923977362178134) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197744801) (lf 8412724213885960978504) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365720846502) (lf 990866690986868744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326217) (lf 13153992772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 84122371432581) (lf 3342687) (lf 8781650085962545086532) (lf 84122371432581)) (node (lf 16040452239) (lf 1144030863249358932) (lf 16040452239) (lf 16040452239)) (node (lf 5436465223) (lf 1112473779885522958) (lf 5436465223) (lf 5436465223)) (node (lf 140753663525040) (lf 8781650055176219508748) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 696345) (lf 878296495538143256) (lf 696345) (lf 696345)) (node (lf 2023615) (lf 1080987066475216926) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227720) (lf 882803945067020336) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980598971) (lf 7231844337501482516506) (lf 16980598971) (lf 16980598971))) (node (node (lf 52229017165851) (lf 878304193998700596) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472885) (lf 9150611975841031946284) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690051105) (lf 6493893499862860808200) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808577) (lf 7231970441589584003104) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11342766215) (lf 131956831969382) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 1080987070233313366) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 8190993956846249820172) (lf 7449976939) (lf 7449976939)) (node (lf 3522841) (lf 17180917840) (lf 3522841) (lf 3522841)))) (node (node (node (lf 221195) (lf 3342703) (lf 1153052355081388102) (lf 221195)) (node (lf 97318524493969) (lf 139654084034686) (lf 97318524493969) (lf 97318524493969)) (node (lf 184723389923400) (lf 98416626024474) (lf 184723389923400) (lf 184723389923400)) (node (lf 2056371) (lf 720654011073822734) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 878300893987373086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 1080966176425066536) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 107756837699635) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792886373586534460) (lf 8191147086930162090010) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122608365609119) (lf 1008913531397734458) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 8486340042399976734772) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 8117288043145546956808) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358969537) (lf 1153009474127577120) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 101166882300070) (lf 1026907586123563038) (lf 101166882300070) (lf 101166882300070)) (node (lf 8412670172896167502018) (lf 1135043461646352504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639378441399517284) (lf 720652910891106316) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309873) (lf 8191237171017337569328) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 1062946276331012144) (lf 77978150488493595035746308)) (node (lf 12550791341) (lf 837761899331797032) (lf 12550791341) (lf 12550791341)) (node (lf 56630687899719) (lf 806229004821676040) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091627) (lf 9445453618654073847820) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 94567664820356) (lf 3252619) (lf 1062971565098647632) (lf 94567664820356)) (node (lf 97318390276241) (lf 7822131139562495524888) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134419) (lf 1112511164086730778) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 9445453619753585475598) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598984) (lf 963877533244899358) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526425) (lf 9371810772940340330536) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 990899676335603763) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 8117414153830718210074) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365592719) (lf 1144021520219095098) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 107761266884616) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224751841) (lf 1153009474127659040) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 106501) (lf 3293509) (lf 8781532987974186729532) (lf 106501)) (node (lf 11879686285) (lf 1144008873016803372) (lf 11879686285) (lf 11879686285)) (node (lf 12101424440460528091144) (lf 1112467182681440268) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13503516619794991923246) (lf 846753700457709580) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 783713206245908614) (lf 3408255) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 483379) (lf 8264979098121896673304) (lf 483379) (lf 483379)) (node (lf 52232641470535) (lf 1062947929088426016) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547861) (lf 7231970431693979353102) (lf 16443547861) (lf 16443547861))) (node (node (lf 119857371898002) (lf 1026927928699289640) (lf 119857371898002) (lf 119857371898002)) (node (lf 9224227824150620029082) (lf 1080989266169593896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232471756) (lf 135805658841158) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9335178535360133824700) (lf 1062934181703188506) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6510092321) (lf 131954818703432) (lf 6510092321) (lf 6510092321)) (node (lf 96716463925156082222497824) (lf 1080981571198697536) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1099008066820260036) (lf 882780298453483528) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227907) (lf 130853695766576) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 1062957271447289924) (lf 10134560903)) (node (lf 11879702695) (lf 1008916277358231624) (lf 11879702695) (lf 11879702695)) (node (lf 1794243) (lf 135799081926668) (lf 1794243) (lf 1794243)) (node (lf 9372026984762097385646) (lf 1071933684510670860) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 792713258540826760) (lf 123158389719136) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104730989123072213014) (lf 1080958479172468766) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868569) (lf 2023504) (lf 16711868569) (lf 16711868569)) (node (lf 16712114361) (lf 1071934784022380558) (lf 16712114361) (lf 16712114361))) (node (node (lf 761889) (lf 1144021519279570988) (lf 761889) (lf 761889)) (node (lf 8389140541) (lf 1080969475228434476) (lf 8389140541) (lf 8389140541)) (node (lf 140202699579551) (lf 1153057309192093790) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 120957017227296) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1008911880453030032) (lf 1026943873429831776) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 141300197728433) (lf 1080989268317077576) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121016361) (lf 8191345235418162102280) (lf 8121016361) (lf 8121016361)) (node (lf 3326221) (lf 140750642741316) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110511187435657) (lf 3228009) (lf 130849266335814) (lf 110511187435657)) (node (lf 26941189365801) (lf 131956428898400) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 98415820718094) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 6493947546356924235790) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 900827138058944536) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 1135039058096914462) (lf 1515577) (lf 1515577)) (node (lf 1117015867118911640) (lf 1112519961656279088) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9372081034554964132026) (lf 103364428267546) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52231030431759) (lf 1008913530995081268) (lf 52231030431759) (lf 52231030431759)) (node (lf 1135012671898730676) (lf 1144046258291195948) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 53332555735073) (lf 84671522357256) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926620958785) (lf 882793492593016864) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503581351) (lf 138554572824700) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1135039062526099552) (lf 1613893) (lf 1613893)) (node (lf 15906726115) (lf 7231817308207136849932) (lf 15906726115) (lf 15906726115)) (node (lf 3359007) (lf 129757271130206) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1062946276331094064) (lf 1597573)) (node (lf 128654538801314) (lf 1116985076229275688) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217821735768159698950) (lf 846775145363636232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057627309) (lf 9395814412) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112161729912964) (lf 3449251) (lf 1153051255569743952) (lf 112161729912964)) (node (lf 132503030833297) (lf 9150296712871999160344) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241820741) (lf 10737836064) (lf 6241820741) (lf 6241820741)) (node (lf 8121131061) (lf 9530032142) (lf 8121131061) (lf 8121131061))) (node (node (lf 101715631349897) (lf 131951999082526) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 8486403086197690269736) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 1062957276212330564) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 8191237158922709663770) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627843104910) (lf 1008913531800387648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 1080987067951611956) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 122054918258696) (lf 15504007331) (lf 15504007331)) (node (lf 141303956250849) (lf 9445723845626832846880) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 999902477678067772) (lf 13221568645)) (node (lf 15906218125) (lf 131953476108340) (lf 15906218125) (lf 15906218125)) (node (lf 745551) (lf 1112477078286237708) (lf 745551) (lf 745551)) (node (lf 140203907735783) (lf 8781496932788888633356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927837191354310790) (lf 3211649) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1532083) (lf 7822284261949826400280) (lf 1532083) (lf 1532083)) (node (lf 14967038163) (lf 11811577904) (lf 14967038163) (lf 14967038163)) (node (lf 991351) (lf 882783596988366862) (lf 991351) (lf 991351))) (node (node (lf 270363) (lf 1135014319756378152) (lf 270363) (lf 270363)) (node (lf 4362575931) (lf 1117024660258488360) (lf 4362575931) (lf 4362575931)) (node (lf 69825498701855) (lf 135804450734160) (lf 69825498701855) (lf 69825498701855)) (node (lf 69826438225983) (lf 8707854079378573721626) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 106113677910161) (lf 1008922877850550356) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268019740704) (lf 1080989267780206656) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6913024071) (lf 9445615746041636225032) (lf 6913024071) (lf 6913024071)) (node (lf 3416479) (lf 12617121852) (lf 3416479) (lf 3416479)))) (node (node (node (lf 747680011046158471) (lf 3424599) (lf 999906875724660804) (lf 747680011046158471)) (node (lf 97318524477583) (lf 1117002668415320136) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 1112511163147206668) (lf 14832738501) (lf 14832738501)) (node (lf 141303419363505) (lf 1062926485121794060) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 16107307075) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 8264952079822667284510) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 15839158380) (lf 16711852233) (lf 16711852233)) (node (lf 8523849851) (lf 8781650056275731136526) (lf 8523849851) (lf 8523849851))) (node (node (lf 499725) (lf 954870335063883822) (lf 499725) (lf 499725)) (node (lf 106115557187765) (lf 8412616112101741101100) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 8117197971152999383048) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881518900173848766) (lf 140748226822176) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1859747) (lf 1135030264486920288) (lf 1859747) (lf 1859747)) (node (lf 141300197630113) (lf 9150620998433449492552) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778593321) (lf 9445795890026731372552) (lf 6778593321) (lf 6778593321)) (node (lf 3260687) (lf 15838576710) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7379382255801213173892) (lf 3244397) (lf 1071977664975962182) (lf 7379382255801213173892)) (node (lf 1369121227842879528) (lf 1117018061578109028) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7449731087) (lf 1062947927880466446) (lf 7449731087) (lf 7449731087)) (node (lf 2007219) (lf 8707556835206096961550) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 1026927927625547800) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 1080958479843557416) (lf 8120639541) (lf 8120639541)) (node (lf 6376087635) (lf 135802303070268) (lf 6376087635) (lf 6376087635)) (node (lf 70926889492541) (lf 120956614574106) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521357615247) (lf 1116999922052169780) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 1080969475362652206) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450596896) (lf 8117261021547782684680) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14167680481138641207360) (lf 8781532972581023940640) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 2751782921) (lf 1144052856904466556) (lf 2751782921) (lf 2751782921)) (node (lf 11953940559313576148996) (lf 1080990369707769956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846282987) (lf 8191048000041778364428) (lf 16846282987) (lf 16846282987)) (node (lf 3457315) (lf 140753327095916) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 8781650074967428808752) (lf 1335443)) (node (lf 1417261) (lf 900814493138354220) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 98415418146824) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167084) (lf 129751768203276) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593105863866925062) (lf 3219847) (lf 8781713150650979549278) (lf 9961593105863866925062)) (node (lf 132504104607889) (lf 1080956279746527256) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916741) (lf 1112492472791433248) (lf 14295916741) (lf 14295916741)) (node (lf 7852564565) (lf 129751902421006) (lf 7852564565) (lf 7852564565))) (node (node (lf 828750302635278472) (lf 1144021518340046878) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 9371846801737359360040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861204) (lf 12013142086) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 84667764621338) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214846489) (lf 1116999922857476160) (lf 2214846489) (lf 2214846489)) (node (lf 17114325151) (lf 1144046258828066868) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 7231916385199915925512) (lf 7852630117) (lf 7852630117)) (node (lf 9482770506747171700960) (lf 9445804910420125663264) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 990895278289190972) (lf 1006706695)) (node (lf 130304812884109) (lf 1026922979286351930) (lf 130304812884109) (lf 130304812884109)) (node (lf 12175328519692063621130) (lf 16577036300) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507191861423) (lf 8191237151226128269324) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 88520417992841) (lf 107213659177000) (lf 88520417992841) (lf 88520417992841)) (node (lf 103366442524850) (lf 9298122867041077215256) (lf 103366442524850) (lf 103366442524850)) (node (lf 14430150857) (lf 12617932860) (lf 14430150857) (lf 14430150857)) (node (lf 2040055) (lf 78070694854670) (lf 2040055) (lf 2040055))) (node (node (lf 221197) (lf 878307491996762156) (lf 221197) (lf 221197)) (node (lf 68723570860085) (lf 9372062974519473537064) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 130853897093200) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711701987074490430) (lf 8781713113267584204826) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 123705863905425) (lf 1117009268907638868) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744829) (lf 1144046259633373248) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720846502) (lf 1062924286098456584) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178761) (lf 130854501072956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152083657170950) (lf 3162463) (lf 8191345268403510935620) (lf 9740205152083657170950)) (node (lf 16040452263) (lf 1026937272937513044) (lf 16040452263) (lf 16040452263)) (node (lf 14832738445) (lf 1153019920293822476) (lf 14832738445) (lf 14832738445)) (node (lf 132507124990128) (lf 8707854071681992327180) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 945853788618670227) (lf 139651064135806) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466519) (lf 9297969747952281223198) (lf 1466519) (lf 1466519)) (node (lf 15101141145) (lf 15972884590) (lf 15101141145) (lf 15101141145)) (node (lf 17114833147) (lf 9445804900524521013262) (lf 17114833147) (lf 17114833147))) (node (node (lf 10478164998020239933452) (lf 1116999921649516590) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 139100906021045) (lf 8412724198492798189612) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 9445363544462503018504) (lf 1843297) (lf 1843297)) (node (lf 70927023841377) (lf 8117360113933724549152) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6912598055) (lf 1117018065000661092) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595480224) (lf 8412724220483030745172) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621361843396739112) (lf 639588117598289932) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3424537) (lf 14898937936) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7379454317793767399556) (lf 3162479) (lf 1153043558988234822) (lf 7379454317793767399556)) (node (lf 106114751783085) (lf 1135033559599251558) (lf 106114751783085) (lf 106114751783085)) (node (lf 130856783569038) (lf 846775146571595802) (lf 130856783569038) (lf 130856783569038)) (node (lf 2023603) (lf 6936696425724523053070) (lf 2023603) (lf 2023603))) (node (node (lf 10671546503) (lf 1135014318682636312) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 7379508369780556333096) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 1112510066856788028) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419772) (lf 7231916395095520575514) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606352326807) (lf 900827140340645946) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 1144046258425413678) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 7231844327605877866504) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002305) (lf 999887084515278880) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 97318121824393) (lf 774706006990356510) (lf 97318121824393) (lf 97318121824393)) (node (lf 125907571875973) (lf 1144046262049292388) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941613) (lf 6493974566855176880140) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 882802288686039088) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 882808886426894396) (lf 1089541)) (node (lf 59927477723149) (lf 1026915282704957484) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436416069) (lf 1071955126732570632) (lf 5436416069) (lf 5436416069)) (node (lf 9298240007367613317292) (lf 792710504929165324) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96216999387271) (lf 3441021) (lf 96216999387271) (lf 96216999387271)) (node (lf 8855301943827497320592) (lf 7896017195049270280216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443416773) (lf 135800424022048) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 792711604440793102) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897410068490) (lf 900827139132686376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16845873339) (lf 9150593959243499175976) (lf 16845873339) (lf 16845873339)) (node (lf 1008927827197329612) (lf 122057803939910) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 9445872513900345131228) (lf 1071941381092065306) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53328528793625) (lf 963880284506996808) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862567473) (lf 9298167921729048674362) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260036) (lf 8781442887394336833544) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770504547611443392) (lf 11811815472) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 8781650081564498575420) (lf 4764852231)) (node (lf 61027123601455) (lf 1035933477075992640) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925325) (lf 1112496869495832588) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 76971183226892) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316510998665) (lf 107215269789760) (lf 97316510998665) (lf 97316510998665)) (node (lf 134153036538034) (lf 1144046256949018648) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711950551) (lf 573491) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 1071934784022298638) (lf 2039929) (lf 2039929))) (node (node (lf 6241345549) (lf 1035935128222482476) (lf 6241345549) (lf 6241345549)) (node (lf 4362575925) (lf 8486340038001930223660) (lf 4362575925) (lf 4362575925)) (node (lf 140202833862863) (lf 1112511168515915868) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304358887647) (lf 103364830920736) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1008894837821472912) (lf 1035945575126450262) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115557171377) (lf 8486511190180933402696) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121016421) (lf 999873890375827464) (lf 8121016421) (lf 8121016421)) (node (lf 3178765) (lf 120959433146436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92918464454789) (lf 3375457) (lf 8781713136357328388164) (lf 92918464454789)) (node (lf 131403384938639) (lf 1008923973939626070) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376005711) (lf 806232303759261710) (lf 6376005711) (lf 6376005711)) (node (lf 1007733) (lf 9445732841830971326476) (lf 1007733) (lf 1007733))) (node (node (lf 5704687641) (lf 878297595049787416) (lf 5704687641) (lf 5704687641)) (node (lf 1368215) (lf 1080989265498505246) (lf 1368215) (lf 1368215)) (node (lf 1008923978503880856) (lf 98418102419504) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114816747) (lf 720660607472500762) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165839) (lf 878307492533633076) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472877) (lf 1080990365949673516) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329681) (lf 7231763262812585050120) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023611969) (lf 846764695573987360) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503532199) (lf 1117019164512288870) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 1144046261109768278) (lf 581699) (lf 581699)) (node (lf 7315742819) (lf 8781289767206029213708) (lf 7315742819) (lf 7315742819)) (node (lf 3162395) (lf 122060555403356) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155085) (lf 3482023) (lf 999920069864292432) (lf 1155085)) (node (lf 132503030849705) (lf 1135043455203901560) (lf 132503030849705) (lf 132503030849705)) (node (lf 184724396580942) (lf 135800021368858) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859795) (lf 8117288046444081840142) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 878304192522305566) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 7379562412976084877352) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 107764152582212) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768237) (lf 8707655920994969059354) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 87421577519247) (lf 1035935129162006586) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 1080966177230372916) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 8707583853505326350344) (lf 17248821469) (lf 17248821469)) (node (lf 141304358904033) (lf 990879885126402080) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 96768366002312) (lf 1116979578671136798) (lf 96768366002312) (lf 96768366002312)) (node (lf 7822338331541218279556) (lf 1144050660901109880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639370194860933164) (lf 720652911562194956) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3326257) (lf 8707746005082144538672) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p38551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c22d8573234146e685784311686180443688970ff61d4c22f845b237202cc05480ad001208ec8d382710e4a0e7c817902d237b15ec2b28a68a37310c45a1860110da225c42091b91ebe15ac8ddc425090146e62188b430c0221b444b87fb073e46be0f98272a343115c39491a11eee04cc78d50af9686118c8d790af1bad46be2188b430c0221b444b87fb08b646e48d791b51a9642be01390aea36b011405b80a8a35f46d402291af015d46e62188b430c0221b444b87fb08be116c8db8e271c860e7c138823b015e00448dc8e41028246ac6f451b98e5204e46f451b7804242ba8dac265019a02b48d7c23b04e20e7c1d28f5e9687118c22d8ebd20620e7c8da8b43016602a400491a7235b46b48364b4388c63af4818839f08b646d48d7845f20e61d4c13283d71ef215ac8d68a3d131e2d0c8368085234313d48d051b5a062116c722919f112e1fec138823b015e00440aa813d20da1ca478e51b3862646c62f88214a33f391422d919f008a052405480b71ef146be22f9073235a15cc83651ad82a640c28d5c501024d46a681a873f2065468e2189073234640ba8d3c457016602228d2c4311ef23d7c8d1c21b0c0146862a88ba90c5a19628cfc7c110da10c43008db71c8a46760108080a3371ff442251998ae61542857c431215d465e35e86b90aa9465635e86b90a95464e0c38395015d46462cc8feca31f0b5434085b690d321a41f7518d8176462e12980aaa31307fc5885177a2ee11748c485651fa5462622e8fbb08ba113c7e55183804201528c0c31d025145de8bb9183230146160aa8dfca307117423084632306159c8c2518782f6060c76f51859fa210e421e85570e7e1544747817b1e85460e227845308ba11842318557087a10e48378eb91c821cfc2a8817b03063dd40988f18a30345dc22e846108c6155c21e84391d5e412439f855102f6060c7b38f090ace410c22b81311c6145fe322864f047145f639f8550a2f700bc03947038e061c3c3425179863e1b9a857d0af010145de22e917588be3f328b9c3bd079a0b928b8c43b22df0acc158801ca15f42bc300516d8cae07cc58850d7804207cc86b516b8dd218028b4c7a10c6a1e6a8b3c25d01551ff642d87fca2cb05ec2a651638016458622c808ea1931154864515f82ea05e4172515d8ace12028adc85b10e5154e229808e8a9f154c221854ea2b31114225854c8c5b18cc316844ca2071ae41c891028e9b1ae43a6515786b21b743905155805e10a42015153861a080a15dc2ad06020aea8a8c0530f931f2444a87b6a29f0b3c1658192a29b15dc291483d907a10da8a5c82110814526014808108f644563e38813108d1eee44387ba9147445445151478f96451644b886ca2870e2c3c083d8862f0a9c08e8316a2830a9c18b513f859e0b2c0c4513d914a228a365c6b7061a1b2a89dc2db07b144de89b80809043225c4105139a1c20fba89bc7c7102620a2450c82f110e1f3240dc81b103a2282405c8a5101544d60ef85b88a7b1ae429e874d05b612ca899c6b70d9544c6088806ea1ff1adc87f512f82220702896c4950d0944ae1c483d8a2531adc18690fea24f19ec3915125872a190a891c30507160a4c1e9484da22a2132890c6a50579436e0b482c721b61faa88fc1531bd9447635c86d70e91446e6fe8dfb082637fa76ec13b1db94466156835d05fa1a9415d51178d76441288ac8a511111ebe3d7880d0629444e40b888d911e2232888c6a10e45443e08387b111210afe15682be831f0ab417e82ba8317062c16d818ea21b0a3c32e510b827637823d9c7b31035442609b8e548faf223c3eb51078d6e1a6c88282cd0d95220635b869f06061b2a3dac7b511021992882c5890b71440e371874ca203079c31885baa1ff1a6436550fd8cfa0b9287dc6a905791f6e07e82e48f631ec43ed50f9855e1ae4371868485730ab415c42bd855a0af287bcfff0dda3fea18ac2a7062943d6452884c95f71b5c3a5472989f6049a15bc2ad056d1c9639486690e492bd657a833515f543ce17a82ef15e943c63508727100319e42d0466b8d461c9a2d4c373075e0b1c40088148b471aec0f1858f0b6d0f6e2d1866b0b510f5e1ed82cb07ad43be16582d9040143b65d98bfd0eb22ffa875c031011143a6353859ea1cf1e0c1c5874ca1cb0c2c1014869904e17543d5c7ab10d1438e86690cf21c321bc411c8871045437e16c83d2a14300c485050dd848a0b1c3fa90db911e201286cc03108a6022a3fbc87f0fed08160ef85ba83ff07fc1668204a1af020486ac26f21a71f0444b87faa17b107485e50d1849a190a867c3dd0b3200941f747a981021f0c3d4882307dd43362cc85fea19721e442a50c98bd61132863c5e5089943161178618863713f43424171863605c409250c38482025a860c5eb045e186a85fc5010899020603c8080a17b00e402a409780f6025a85dc24b015542e618383d8905722544154801914a200285bc03f012d2d462d88b508eeb0e5c36b8774a16b22543e450b382120b92858c7e1112e1f2a857c87310b61f12856c50f0d261be2431c86510c542ae1b882a7065a0c52854c48309551dd635c85410eea1d32853c6bb03be0b92852c3910dc60c9a851c475015d42862298400a13f1ae431d85bd83ce16f284ecbf90b862cba84dc5c117a1426625980f109cd) (ReplayFast.packedGroup 6 0x47e475d9175a34e02cc8ea48af915e45d28a6c4fb1bfb15fc29148af90e6115c23184330dd213d44578ebd0dde47ec76048af88c221cc21986e91bfa061c0c188af0dde46fc7bc48af88ae099422d88af229a3df40998f20a39341f4226514d89ea15d439f851d0a961af424284b9093a1e6c1e882c9059a41f422683e50b720974324507d8bde17b43424dfd88661ba443984611bfa1bbc83c84f520f937f627a8dfd20fb115c22d825d239137f623084f508ae47ec83e48738866116c8e68873229a4764231846108be37f48c291d723d205ec8da91e7004202043e088970f72116c12e80af006a10948e5520982f645f2903c6ef0de241b28ecd0650de641826fec43310e645340a48dfca30b3af43798eb8a29b39143798e409bfb46147ba4873886637f4439914d23b2419471f86ef20d2160c90184fb027a3c5a8ecc45f20e61bbc83b8583240613ec8ec5205842a004c05752038dd2148a8a6c6e91cd713d48a64873a39a113c735887320ca480c71f4873a39a10c422f8e4320e621cc8224e6b889e37f48e684311cd6419471f904110e700a44395203a08200a4900c43110e721cc0404e6b88b6118c23092031cd63af483c817b233139ae2308463087a10cc22d86ef2402375c75f8ec122fa05cc09e8e6aa4073f3c23084630aee10f421986e908b61bbc9008ebf1d8245f439f81af0a96148425c879aa403116c23084330dde05ec7e88b431fa547fe0f98db0a3fb0f840178429080147ee2ba852290e71f1442d8873219947e68fb906708d6418a8fbc46108be41d28fac173235547ce0f98d88a3e3006422651ef8626084a8f6c501025147ae0e78214a2fb15f48be47478e8e15428f4c15520d5479e6a581551b65479636e8214a3c71cfc32251e187ca1a128edd1db0111477e18283d2a3bb45cc0e251db887a049a8ecce43027a3c6a8ebce4702aa41ba8eac00922cd474e005812aa3a33dcc0998f16886710cc7e451cf8a0204b26fec14f028a37f28e6c21b04323912438c8130f8d10ce231887108663aa4231845f1d76051473d8173027239aa6b5c0ff00a5349624d851e886721c422f843302f605bc81781391e35305600980aa886721c422f8433205e3d7c0c1812f1e0510ce8ba8433147a21c40c18c15073a3494099845b08623c746b58601008a02c443680ab112e08ec8d6c7fb04e1469602280b122cd34960a48d24a30f17c411c8210982b21c40c18c1508b635e48c3804504ba02ac058813d1bf910ce21991ad1e8542be0a6906c90a7225c429443390e2060c8578a3d182a10c42198601234a46fe0998f1c8fbf17c4322443388ae21ac44a81450fbe13d40ac845b086610bc8c3825d237e034408f51bf862646862f8821500361132857ca3d215e3de40a48e44a15f46dc6fe8d25826637a260ac461115f3dec0998f1e90e3118c2308a3d08be116c43888af1d7e3aec7608ea916861cfc75c814d1cf615f42a88501028239aa457c461147a21c422f845b115e40bc81a9031206633bc67691a9168640b40a38f5f236a15f46d085510a9e46dc27f90af1c4d22be2308a3d10e2117c22d88af236a34946da8db9182630546dd91a10afa1cfc6d985510a9e055427f8d4b215f02cc05480ad1a4f0134025826122e6349a692c8af08c228f422f845b215e34948399075236e390c8d1c0b32333097405650af88c2117c51e88712346099439291990166197453d4d2588c2117c51e8871115e468c22d857d215e02cc05480ad009a012c12e8d249a4f1af40e284c702261e6c172866f0e4d34966938d2522e6070a857c46108b642bc39f85510a0246fc722815520d9472e0f98054a37f46dc72081411bd1468e22d8edf215e46645a19073236e390a8ccd07b236e3922857d079236e391a76fc0b3234e002405448af88c6118451e887108be116c8cc807f23823b7c45791a1237d3b7e51e845f1dbe0e7485791cb234542be76f90af235b10c451e91ad0c020e748e5c86d112e1fec8d750af9dbe0e742308a3d10e2466422d843108ae13d4857907d20f6180443688970ff609c411d91c9815e00548e3c5f1089942be22d90af0e7e3f4276fc461147a21c422f845b1efa3ddc7bd873f1dbe47162bc85509dbf116c22f8f7708c23dec39f90af1eea14040a08edea33f13d42a8519984ca116c8cc839d233e225c3fd82710476470e05680af237b0114066519f886221b4300919ea34336d46dc8dbb168713d439f8b42a333117c230845b1efa3ddc7bd91850e7e3dd4857c4f5168715d42a84a3d9f5a086c7e748af9cf637f48e08d7890e310c45a186010ea6117c230846304ca116c85791a11d7e3aec754839f10e235844578e7b017a28f475c8725237928f62bb91c2915f118c22f8ebb10da225c457845b0ad61dac3958a3d029a3ae251ec4f5233121c6231845f1d76118475f887110f221544368897115e21043a9845b085e014451e857b23863ae439285650a2e12043b78a691756122c20886bf036a139a8e1c45709ea154428f85230e8a46e63518720947b1d4c73d83d7019615ac5218a3d0ae61c928d0d0af08622d0c300886d112e1fec3a9826508b646e48e08da1073e09c411d80ad01660f5c8d051c1808a02c405451a18ff6099422d839f04e208ec05680af0162004400a8d79234246fe0a68db2a34335e42b5845f1b6a)) (q (ReplayFast.packedGroup 6 0x487608881c6a43700bc22783e1093610a41ff52198796483a90bc6dd0425485603d87b90f96014c04a80ff02b206fa907c047241d484e0608457044e0232908c0bd23d1483e02482e4a41b1774314520b8dd2164c301520983924732903c44f018243aa900c2c7100a223c8fdc7f5048547e623884f50aee15328f5c3ef21c343842ff51e988ae479e0168088a3b3014c3dec8130f79475e22790eaa3ab106423e51d1883611f203bc23b041d01d603a800900ed47362f8824d041d472e01c918284bf013412f80aaa39305fc17251c589ee1a12770d1f908ca119c8444809858e207440447e1912e1f8251eca3d028205347704a3d947a3dfa8e1c5f323d546be172804d04aa02ba81cc501030640e28d4d1a91bf2379409a8e2aa35346a4098814b1e0d46a67b0813f1db5468e0f98056a2eb1ee43e0c8970f8133d667a8cf705c944161f1844ca0531bb45da5021a0421bb481450d38042349a852c2af214940f64c7899b0eb6265a42ac85510f2209281dc635234140e60938011015140de81b8e55028237ba81bc13d02aa3cb280fc6e10e993aae37986009c53434c1394b35966a2c843ad8b389bc3434c1384da384b20b92679c74104c21912193c2af071e0c9a677ccef029204cc0a68dec99e309748514cef99de05540a08de099df380409e8ee28bdf19e42f785b90c9121ce157832690db09742f8820e8f8f0e74138442d8bea1a1202cc05908ce11a4232845d08b621b46778eab207240ec81e817b1c52117422d84691d56119481c817b236a368c10e8021236e020437487c7102620a42168151206d10b622e845b08d23aac232903902f646d46d18467207a33cc678842d0aee13d48828521203e122c4394e29a34638a2677c05908d21174748886d00b2119c232845d08b633bc8d4817b02de42247929175028241fa8d4c45b00b211744368cef01663b7c23380a9001200448ed9199210605047944cef90da0164232845d19de05ec0b78f25027a3932818c5f1042133be02c886d19de119422e845b236a40d4818814f1a9940d60a781531c9540c681a9031029e3932818d1af08b613d45a19031235146be0a78e4ea06340c422d84310dde18048db8875235e1ffe40987fea35f40c4138823b015e004409391ad827237aa8d4c14f1ca540d622d91b5073e40d46a68dbf1b8a05545a18dbca06b0d1c1cf903108b646a481a91ad236e055484051ad9c96394c0a092090a0237aa8d4ce4d236e421a81ac45b1686394c8db908ea063086c7ec4cef88ba119c7ed4485890a1a12436c05910da33ba693c1f3217933be22e8fae9107220c332486d828a21b2676c011025921b602c845d10da054c7bf4b4784ba17c49024a3d82663c8a3f6c8650fd921b602c846508ba3f5c2b9805908d21174693903108ca11747eb845d1fb205144364873882e0fb2436c21b10e6117422d84311f0e1bbc1cf860110da225c3fd8cef238246bc6bd487388d2117451e8ced08ba13d481a88730292393a439c45d168e060c4394b4784360e74132846708ba116c21891c30aa208ec5a386ef0c0221b444b91ac968f0f5c8488635168d40d60a78dfe9a4f0164234845d1a4e40c60a28e7c9a4f119422e8d271fad40ae6db86849a4f0514233845d08b63e145a18cef830604e47704a3d88ca117451e4873829221ca676cdd9029239f251ece4d02923e02439c1331bd510ce01485990f5101664399031086640ac22f902f00b240b437690350af228f4439902b08c2117c81790310866016481686ed235240d42318ea9206633b4677845b238a02cc0bd9209015a02a42a784ff1a4d471681681471ebd46164368897108128f6439902b1c4e118422f902f00b2118c7549033147a116c8c2817b236a368401080810f82225c3dc81f321ae109402a823b006a428a8c2ce27205a052c7af405990e640ac22f902f08661ba402c857308ae453627a852280b321cc815845f205e15cc02c4b4784722d1a02cc8732056389c22f902f09ea118c7548461206628f46768cef206210cc374845b00b245348829185203944162279104a30b116c22f902f08c63aa40bd91b51b420084900514da06a40ac1328f5f07ae0e942b5865d1751016627a845b24122d0c7af818302623c0a02bc0590002015a89cd0cd0b3244e2882c3e10a3a128424c91c8a15f009c0158e309e332234430484f911e213a6dbc3e50be61132690c5f5115f17cc342487388661ba422d8873115e41948ec86ef20d234848fc906308da3adc8ba86e908ae45348e84d21a0d2115c27a91fa9a3b004c10648af90e610cc22d846308c2117c45791851e3236dc90386e9016605ec05680a9009a012c68e86f31a46348483c90af20f534760bd8d1b1a3a41bc83890afa2e609842be873f0f36071418782e49e3341ac37990729b6f10cc23188af230a36dc0c18f19215e3de278cc6f31eea04cc78c50e3808a02c40554db78866118c4579185240e28f4439845b238247148718f7920da36dc1ce9104a33709743ef510583e61094139919b22b9438e37990711b661184837873f1a3a116c218825d015e00540268579001215442a7844b0c92441421290e32086100425b8404a38b116c9038461087a471483c91bf20f5471621e846108b61bcc8379071237f1cfc8e248af88be118c43984330dd2116c22b88af1cd6) (q (ReplayFast.packedGroup 6 0x4cde1208098a62700b498950c388de430a99ac45701114cce12090b70f9a20bc91953318a46147c35186d90d094cbe24583eca65b1b8c1c8874aa65700dc01592e9245a4a460159290a65302fc993c23501154c962fa9278a647141428193218b361674342531f8072008c20e92e9263b1edc98dc82b24654c662fa844ca62f089c04753158062114c989c0bf2623089c045530f8ae61472986c4550c314bfe2ee85fea177011485d52bb805e0f84228918f07fe166c95d92ff24f14c2e08a810d05c94c2635085a0a60f13d4864530588d6200a981c91f0b9a26a26d1c2551b454c060c2818705c94bfe282844ca17702e485d52fd8afe147297dc04b009a0b928e4c18123914be6963844ca5ef41f485f52f582b20252979c46d02be0252978c5e5217d4bbe01b8052a5db17c485f52eb8f764ba60818052a5cf156c28b52df88b24b7a972c031045e154a971c20f001a023a970c02d017a022296fc22f011d4b7622c80c1046a023296dc1cf0b214b2696490b6a5b311b40b28098a5af1b7419351b582f611cc8da52d5816e11d412f915f23694b4e05b92d1808a459e23a9166a59f160c29152cd839a00728c6c47523194b2e23385b108114b263e587c101014b1e2f492c58bce1a12958c45525614a6e2f282172536186c35091cd2587073c2d252c18ca21c4430d52bf881a08ec2d58642a57b146430e52bb8bd2179c93c52b9a38a1a142f4844ca56f097410a52b58b260fba959c3e108a21132958c6190c3a1c4432d52af8a0a0c9409552ad88da42a2955c2290c314a76236929c9143103445090b6a55346748ba9182a54f17ac114820ea54b044c0e352a382de02ba950c5030d09441638b8705238a4414342529fa53e434a8ecd1d910654a7e8ba919ca53b059404a529b842e17ac30c529988b200b405e9297845e022a94ac30d03f94a4e452806ca523123c1f6528f880a0bfc35582b8a51b030411a90d8a5171e843cf86d70ea14a261c886e30ea148ce2339232a50f10e42228618a50b02a402582e4a50717943268618a48b11bc92252818b26186293fc3dd0072105c3d6882907d949f60f9842300aa48b41f6527b822201b293cc497093e1a12859c10f216549de415881ea4eb0e34439527388a2167430e86a3080949c641587b680ef072403b526f8e7e152a936c6e5064d49ae0ac881f24d342d404a52678d4e128a932c6ed0c05498e41090cea4c30304113925f001a021a92fc227239949760e491b0a17f11c485f525b812e1f443fe826ea4b31a9c2d0525788520ffa92ac6ed0c01494e91683eea4a310e4044524f822201d2926c5850385492e0609248a1d7114c8755249844e4362923c3cf0385491601b90c2a487030c1e781bca48315ec2a6523f8c92153c91ec5ab094a103a332c443049602b22cbc5970cc948ee1e7864f054148e6006820e910714044415237891e0fca084c109114948d643d8626a46716c4206523190f620c290cc077216d47de1dc9218a3ab091c17251d1806e02528cdc21d233945f605d825308ea02b2854c037012d426e222820ea133206c37c50398f823b86013808099e7020400080969687090485b48b18bba090431448a583ee07e4172489d806e1efc85a80969137113c8c7489788ea2d1a434c3dd10d117be33885ee8f5300a43d448958d7a4262447c45d23a9221e22e91d088670f74219488588ea33ca441c47122f91d1e238874687db0f741f643f187ba0fc21f9c3dd07e50fae1ee83ea87df0f741f744ab8d6a12aa43fc6b521511b0e35786c2895b1ad425647358d621cd239bc6b10e6d1cc635887308e671ac4399440f87be103a08fc07d023d10261ef8408881b0f7c20648778b7e426a04cc07b0131024e03d8092813701ec04d409580f60252205c3df0815212e4258ee090cf11d48cd486588e640e2425c45d23ed20762388b428fbb20743ee4665911e19923f7c88f0fdd204e447884a8f5b204c3d647e390261f8a3e9c8130fa5201644b8804800f225c003485190ca21423f2c8650fc9072e43f81ca8fe321fc3f8483590fe20d242dc89d1105215e44e889a901b227440647f3914a1fca3f3c8a50fcd20ee42d88b08f4f221c3d34839910e219a417c887105d200e44a88028f4722543d14837912a21da403c89510ad19964428664886f20ec21b4805907210da401c837086d0b1e40382c68fdf201416347a590060b1a0e5c7ef0395001e3d280068f5b1eb400347a78f4e001a3d1c7a3000d47ae1ee84230b3200948f550b788d201ec85b518f805e10028aac3e122a944d635d913495f71ae457d51018d764402891c7812245439e35c90e6a1e70be487942058d760812867c423219d1d2635c87488ea31ae43a8474b8d721d2a244c3e309110ffe1f083fe8e9f1ae43a740d78566035a2dcc6bb0b7116f635d85bc8b6b1aec2da45b78d7616da2ddc6bb0b7516461f2859087fb0f841fe440587c21012201c3e1080510061f0840089671af4259425f88ea097a33bc677231d48be3c29128a1430f8485048798916147a42cc87910b148b641087b8a45713ec914c5811a49471627c91c49a4b113c69252278872110c28f5225817605bc39481c30022034c1dc83cb014e093c172487b90b621ea911c3e109361012910c72d0c51459623984f50aee459290fc47504a6190a8c5c4752315) (ReplayFast.packedGroup 6 0x13d42258c09183a47140e782390425307660e82710ff61fe43e090b51dc2309c96c8c4e983b04dc61c4c098896085c10981cf238a302410d821f1c11302666d821d18752b6e27d844b087a2b6c573d1c515ce4b6a56dcc7518f2322c56d821b25c209c461590390ff52b6e6048c5d19062b662128037275d16460e084fb09f24f040df84f5089610f422382b10d022b6c10982392422020c2d081fd22de00d42c88c8118b6301c21293ae8b2316442088c61275e04e47d7459188022c3c5cd8591158605946028c6908423192561cd31084a30722c8cac30ba22b8207ec1c10bf22b4ca0a84fb09f20f249e083bd079a06fc22584430f2e190c35c825715b203f42c882129913009493e47a987ba1ea22c8c7970d7207041e483cf037e08e490880830b212b6e56d8c8898ef4ebc6304591889633e48e28c770b2133e622382d7009e45ba63bcae70a412e8613880590ffa4d72573c49b07b52b6656987970d7213ec27c83c927820f3ca094ad38896110c3be87910c7d17e6a0a8521038213ec27c83c927821aeca10941f09721aec0e0839907920f341e784fb09f24f04a0a844b077a508407e8213042e17e48e282ad0a42507c267863115a631dc644849b0b3e2b9a569c6bb238a2b6c2908ad30936167c35d91c50a42126c1568ad91737166465d4ad38a423ebc24d8ad3083e33a256dc13919f117e635d9421283e18c411d852109f613d42c4849b099e0ae42fc8adb15a62e6c3e887fd04e2401c20c900e9737503c20c90b71d892b6e77f8e6f1e3a09c49a790b6921f05944874ad39736047456d45f989f62e842fc8f0515a604e47534f059f5e3ac42cc8ad897432b9c7828ad31e012b9e56c85991dd12b665fa8ba1066e2e4a2fcc1390bf12b4e20f9422921f2b9c569833715b117e603d84f509d23ebc231902325b205943e58ae715be243c2fc5023a05e408c20c94238b322f1aa10d1b123860ac48e2541f8c7618c43cb5415838213ec27c83c927820f3c0df844b08861c4428c870d0f121ddc3c6863f282a138207ec447002e004c00680fd03c15076a0e8b2f0b9e2fcaa0ec5d10b962c9aa0dd20f00e550665888bc70b9a2f42a0bc00b001203f2a0ac6bb282713dc27a844b088e12cc16b80fb01ea47140e78213003a50460418238a81f41cc78e92d91d79503635e84fb09ea03e40c9926d05a60e4c8e191c4a72f13e427d843d088e110c12e9397168e49b48c391b1001a469a5a3c1c127822d1aa05c5dd08c2200aa04c21d0c01501e0ac854ca80b00b405e806ea7c74f8c2099403908250064109290a7ff13ac22f8804a7fb1f0c3e0882310820fb423d848b0aae1482293c03f08191486290843d0a4d4fee225812304294fe619183250e954fde037807103b64c2a994c02d26514fd63968538a7e708c404653f1878a0a7a9f7c03f08154fb628081730a994fae11793e98bd6084a9f3c5850792071a9f2c17d0389445688a847ea7c7104c9b6529381864a4a9f0c43f087a0c749efc12b27bb005c10953db8072102a9ecd14b07d94f5e037807101da2292928c02d24a2438a9eac31d02554ca622c93288c3f11d487146178c2e10fc30f45bd8c6216f29e9c1db03f9078600e916f03c20b929e8c0e5033e041a36cc6d90db611329e7c3810e654f36130817901594f2e209847aa7930f84227844ca78f115c28f53c587ba10843d453c38daa45029e0c38510e54efe34985150df14ef63678732a7771dcc1ca863515f54ee63ac837707554ede317874e979f0dd41d54b0f979e2c4c58785bf16192f3e5e785cd0b8e2f125e7cbcf0b862f229dac37527671d8c17a86c32227444c1d553b1908611f29d7c46308fa211c04b53ad8bca186a9d5c6d70e994ea6060808ca74f13d4238844ca6d336149b48faca74b4db49d1c8430f764ba29d0c64d08ea190a9cfc46108f94da69b48f98886f0f7c21b539d908e42da9b4cfaf08564da4208822721b203049758f3ea737156423c5397849617c423a918d22fa1134009816f272d4da621593691f5d4e6601c939524654e5e93691b0a6d310449758e0b26d23cfa9cac82b107e221a9c9c56508f14d9e2bf9366a723142c2fe538f83d6457a9c6c51f0a4e13a4374938b900621ac3005159888a45642a583970e954e2605d817b03894e1e27d851ea70b08ec85b53838896147a9c0c57524dd4ba601192e8a6ff125424e92c6a6fb4dac23d537b8226042c172526f88e249ba934d2690f6d4de60b781bea58b187c30c86d925894dde239817b01514dd60b981c2a6e70f3c0e35371879e0a8a423c7d3108d4dbe0ad8094a6db159c23d4437a466177421b536b8f7a211a9a8d35108194da609b81511dce48ac7d853678e2214729b2c47926c720bc421536188e615329afd185111d4d76422847ca6b700844479359a22a02029abc4ed10094d560bd917ca5d7008c01c888f25d6210a9a9c02326a3170c85e534fa16a1fe289cc3dd22714d3640f90b526754d2e0088072a69314040c853478d520ae295bc5f1256d4d0e36e8872a52f116494b50dd816a4d0a1bcc37921b94d0e1139342a68b1ef402a4185830a02a29a1c24b011602ac21f93418026083a99fc5890d094c6627f9318a67b13fc27e93209013202444945f98bf2201299dc03f08d2025221bc82f086d47068e0839321c54ce623981872381)))) (q (q (ReplayFast.packedGroup 6 0x10142d08673039e16240758cf909f6112c2219421214a1922075c44701de03ac00e4cf9822650d2602c70d0e2250c427c84fb089610f42218c0519f21012602c70d0e2213e427d844b0886003460286bb281a508410790a522fd5036126825b047221cc1094cf98b42073c2c48c05980a18fc32190a528553016327877304721924109825b10e5174e3d091690c96461a1fbc05f0222301433782af01fa097412682b10896084c16a82d7158613dc27a84b3009e33e401885d30472503448783f709b9301633786810b4a3012a1fd14b08f550f61158faea87700a40404c058cde0abc07e824d05aa017c602811121c950e62318096a867020422f9426a2a300dc8a88096980b017c0888cc528223012a0fcb0f0c62316aa08c41f084a3042602c4f509f6017c56182b108960abc109866f01fa0934487825d05ae0b4c0c98111088e301401a916f0ba650440e1941f0a421e34a198a6ca86f318401b8c0aa83f1464268941f161d174e33782c9055e174a602c05f055e19bc07e890f04ba08ec07f8cc528723014a1b80530f722084a1983ee980b4ebc6025439a75e3192a1bc02519752b0e35b86c500be0c3c27d844b0886042c2698ac3238a50c4a1a91c3214a19143c28520945f28bc66d8d611b5150d612b825b05c950c638a852095871b1434082af00be044426d84d32862169427a810b09f60b4c07e825d0326148438887850ee250cc5e38bf717c22b7c2978ac2a8672e6c66754318d0210f41fe85a10e221482487c711121d50be10e9022a85b095c12d90b2a857084c1268238a85320fc23e54278f825096420847ca84742949e0879aa82b0f3c32787a0a827166420f83eea81f192c9d6539780d207fa9aec6bd0d6e13825a3d22d2179128607a801c84170ac40e791c481fb4d74a10405f89f213ec221805f04ba4d741059397168e1c44487926d01fa5082105c05f229e13dc27d844707921c5411581c70382148405b809d02ea503c35584a106ce035c019820b0039503e38a8521045609749ae94210416503627b84fb088e126c06b803300394d7622584430d761ae4324514f84ba13dc27d844b0886083c10880130562073c05590a3035e49b438a836d0a421aac8e290f90d6e1e6a880c6ab057940be10f8f98a0473e94615c2191f692eee5738e169717133c3d04b73a38a1c34559c49d0a41174e1e4871507f70af41b340fd8e1a1a9c2904093806e024a071c393071e46c2030c49d2389017e27a84fb01fa112c223805f0a421c4438a870d24da5034030819305ae0b8c07b80f3238a50840e7824d003a084c27087892822071a041c52b10fd018616e83932841017e07e84fb09ea127402f819305ba0e4c1c7942080bf03f424e83fb0936071c28c848b09ea13ec223875301c60b5c17180f901ee03cc8e281cf003a01843d084cf229e020c00f819500660af4061805f0ba630ac1b38207282a2e2c1528bbb174a2acc58886b505e62dcc716c26b03a616a2615c21702b2112c21e926d047246c430a823b0b2630ac716902f1f5d38b6a09940f26ba38b2615ca2f07e2408c40f940f216a2b6e23180988ba7112c2e940838896020c15e85d384260db49364061888e03cc07b82e305ae47140e7801d0916112c325806101060f6c107863125b5018622380f301ee0b8c16b91c5039e0074327864b003e03e427d844b018e01841ed84e525b61afc2d59101041e085ca0a8adb1856384463a882710461eac42185d308fa223c2cc84631d792b6e56d8e0d010204dca0ec7c11e125066420888ea82b28bc56d9413883238b671881371e112b6e78581371c6528be20f841515b50fee24e851901fa13e427d84f50896111c1e483bd079e4f04a06819305ae0b8c07b80f3238a073c109801d145e00c41fd890f047128be21e81af079e0f341e482b91c5a4b8411c864b13e6036c517540f9ba604dc732535d9e0a1f2c3e0882107e2020493ecde7026e04e471250239f5e2b6c811881f07e240be09c8f0aa04742d47828e6d026e3762782c03f08d2026a716c42b09ca1e445268da799b635846d484151b613586211841d2081336e20f8419084a369a07ed4150a42127407e4c8388c611f263cd14b08f931d601583ec98bb11f401593d898b75074a0c4c3983e63642573c21d0436382a487c44b087a192c30a40fda82a070427d84f907924f041e783cd087a03f432593ad045e17e4a10823b121d2b4e4058898921f13ec27c93c10732192c21e93ad042e0ae4225843d0c2a164c290848b09f613d424d8ad3121e2b9c61c8ee895cf2b9c61ccc2b07d6209c41187fd108609c44478e20985700a489b83ec95cf2b9c13887f90ffa42d442290b71d62302622e847c95cf04dc70e490f95b6243c1f5882710461ff4421827108fa118c74f4ad395a62b6c20f890f9d5e4114784890f20392b6e78b81371c7d2b4e20c84151f5e3c2c827890f1d6117e622584430b231aec35c863e81fb50540e083c9079e0f3422584430bf22b4c07e87810c9208ec12b8521038213ec27c93c1073206fc27a859115b630240638c1d042e2b9c13887f90ffa42d44228c2b1d22223c61c847d084a358261cc45f1d2930ae96c8fd7216e118c23e84251b692b9e573813919b52b9e2258ae6984f00dc02a4c1d889610f4047800d0425302621e92e1181204dc09c8e2c9813) (q (ReplayFast.packedGroup 6 0x42403855118092011c85988a500e9543e112831904920832a86c5eb06320842999c03f266544c602280b72261542e2d88868aa1308ec9ce52518b6229d28e0c045005a022492884392381541e00d820eaa0b00b411380bf010d540e09384430151485601b9214aa03115428f539b88be4e6a986c5eb261953fe01b92f2a9fb1ed444c86f8a9f711348f0c3e323c153e610e8432a68b108c0f99345219d4ba601b842325d14c9605a918a885f10bc23d517587c211346db9324a1a70084869917528a153de1ef84eb08ca200aa7ac5410e9910de20e8436a9e7210c44354f18ac21202a77c5eb041d53b641487bd234549b622b93868247048c93654eb842e083a9f7c41727dd53a6018849b2889539e231936ca9cb11b404a54e3a2c61ca29a2d34510514c162759304a9c3106491954df883a48caa0fc0450172462a7b1c5ef10e5191e0d6941e8c83191c22286408c7b12c42a646398c7218f42264edb9db605947b154dd8da21be28d4c1370276395a677ccef23510aee35582baa9b71a2436154d981f2064a40dc2f50d120cc436883ab10361bda15cc6a50571511e3479446a9af0e543a754d58eb2534e3678734a9a31b0c37c8857111518a62378628a7671a249d954cf8aee0702a66c5250b26122c1f954cb8e2a148a36ac6d50e6900f617f90fa807700ec01e87eea9930c0c34f82b8a57f11a495f54c78ca21c4c30d54c58e3a186aa61c8c70039476e0b791db0112004421c80a8a7ef0e4c9fb54c18d361b2a42ec7d310b952fe0ef81fca97b223ca2c883ea9771caca5cc39f0de21daa30fc25d0c3d4e769ce888ea96f09bc1788270a04b409410c8e38a96b08ac105518388c600dc0f99182a96713ec9ea54b18e361a128c0c4fb230152be1728da306320832a14d0b5285130662368c18a95b1a1483e83e5274d52ae115808ea953109423e54a78ace11faa52c4490c91528e20d92e8a90b00e420d9485110d3b7e239817b1dbd0ade18082b6a943210c3dd810300ad527e2f886488c5318a404b524f8186493aa4ec03f2465526e21f8212a933112400e50dd844e4372934d26900a5525e01b8021292b11f441f8843216a1eec04a805302b203fc0e05493871611cc3a75491806e4ba2314c7d110f618a2a47c5890b695236106948b802e04aaa44c425290f118c01b847d290b4dac02a5183884a11f49b59182a907106c443936b23954c7601c841d263a42f2a40c04503f207dca3fd15f014d51f61e281c6a8f708c4043416d81a605b4093547985fe0adaa3bc22b010d46fe23891bea8eb02bc0d880aaa8e71564a38c45f08fd45de23e917709014176230845f20b951be0178402a8db1184948914b27254d460128841107e210c410882b0f764d441f7546b88c211faa34c31d042147c6282832123e151662349458a8cf179422a93a7203e1132a32c8a90e69518e20f8c7928254afe01f90b510564afc04b50dd816a092c86e808b0012003484d80aaa1bb092c21c843f24724372a30c459046e0232a2fc39d04e5495e016845324ad5176012842107d947068e093f6a8b700a41f65459905642d401f93ef012a1294a03545788aa112c3038524a8ab00e420654538dd217f2a28c21d010151362cc944c90ab0fb442a8516a89f02a40e2804b009a45caa26c82722b617f2a25c7130c2d512627a936788aa4d9a43fc0e910fd1cc63678730a88f0bbc361544588a60ffaa21c0650616510416f8202a88301941858116a85f060c096542d88ba509a9d8c03708c6014c3dd93b0a3bf0a448ef542b806210129bed37d00a5508e423847e912b225426e4b858072105c0294aaf8502083a54eca9d01ba036c5c24a9d953a03845575421852e316aa0fc30707a947c68f8812aa82b108423d540d889e10129e0c46319b545fe2c093c6a29f0a2c1eb50e581be014a6b0c46927dd33e63e0884119b7107c23e4c1982ca4742602c44f07f92eee5238a5507d22992561c45701192ace38e871b0b3d28be34686c2921f146c351871e8fef150428cc3970e9d0fde74685991d2d082e22b808e81fb1abc17d80e50fdd03ae01b926900a9017ea178bba806700cc38a870d01fa03ac388805f09f213ec27a844b0472453c1fb851904160b8c16e81930386174e08880c681fb13ec2258443049a193c07e90a50c891466a06820e87ef1c3438a84f909f6112c3c693c10bf2082c10940ef8fee2062075d21100661c5428c80ef158613dc27c84fb09ea03ac43982db0966174a075c0330e1a0fdc561805f01fa095c07586bb0c7618c4517879e81d700cc3868ac30e22484428c80ef07ee112c07586bd0ba710ac26e403381de0fdc561805f09f213ec21e94150a4233e401992112202174ca118c1d045e243c0da8089001a46c412b81fb1566042c26891730ce6169ca0f8cdb1ac23062487cac30a4200cc27d84f919f244042e9942322d2127407e45d387923012019c52101de0fdc561844b00660f243d0879b0c961ae4317849d01d747141ed92da806733e42908ac301de0fdc02f84f909f6508c2e9864b121e17e43539421041650b4a1a803301d528be08591728ba72b0c27d84f9284650548c3825700be174c29080ef07ee044408584d121ca45cc33990e9230e13ec517941e99f3044c02f4c0584560db2077c49b0a4250c41fb805f087a1c443868c050062) (ReplayFast.packedGroup 6 0x557c0574c73abaa31cca76c10329da433a639d5d518e6221c7e755d98436517aaebc4af24dd5756aea8d74aa4f549c94855cd80fa5732aeacd912baa11f422e8d88abab00ac4208845228a208441d83ed2522122c6c695d71b261774aea8d85043618043778d95025e15fc9368d66abab56b4aea8d8f0dd21c542b08d95074a1cb43b555d784ba17c497181451b09575622b95112ba704bc6b355d1805644e2ae7c21b0de655be2ee8600aa2b0094a4fc45d28c533ee70b826f1a9233ec8718e1899f709bc8e08d49019a11d412e80ab19f6383a8d1c02528c5438e012846128c5350622e803907d5348e03e956e99f700d4654c88708ba4d42639c8430f76040c8d143eba6a2221a137c26f198e09bc8e083eb196a325465491a518e6118466c4c73805a0f7423e88450ffa336467d823b0f8e32e460e822b18e6082cad88cca99f700b405890e30872022c11591e9197205346654ca9805a02c46548d2308ba469467d822b041654546a04cfb99520b741688cfb07a20e7432b8a40a367086c86651a588ea1ae435d825d293d09beae791a504dd033e00b80cf236509be1378e10ab9f09bc7ec55cd89da502a137c3eb234a09baae5d413104e207c411887b1056210c31284090a5611e299cc82722b6180a8d2c61f016246461f383db0cae166453650798cae29b2839c5990c0509be1f591c104dd29d6230845d20f109be7a58a751046210c13794f1111e41ca137ca751046210c016847321c608ec8c881ed234a09bc9cf9018a34b11cc8d2426f9046210c41387fd08fa09bc8ae845d042e082c836519188e6438c99c802d0162011412a95ca94eb3f3c30f8657005a02c41f395cd040a29d41ed8a6d0b624642ae6ca4d008a01b450684db14f21734ae055cb80da333c98543eb87d6385aae4c04519e1571e18f8214977b03b417247c784361f1a1f5d1c107d6383c22e888f04ba518c41f8e1900024c6a1f5d1c11bea16641f383db008a383c22e888f28c6210441f8001104220ac205840d07d654cc25285ab0916386423a85f10156190c324865d0ef21dfc39f8e150ac22ef403384e0ab4302ac220844508e6007410a80a701e65682ae2c45d2b8700aca3155c180560fbaadfc5470f3547068e0841f082a3462755c21b1d5556f616f81fcab3b107cace51b3a366047a8e0d1c12b77107c66255b9882a345aadbc555098215429c5c5dd27154b8e22b822b25c509ce1398602ab6b004422b8729013a0222ad9c57f286156c603e84ed294e56bea05883eab5b15ccad5c45709ea147a8e9c501030611cc12e80af0022049a3fdc4572a2109ce3fd8272983b08ac18e93e1183a474c04747fba28a1feaad4c80d0f49569e27d8128ab4b15fc030556d80fa55b2998d33108994706208841f2b3a567c05891c0ab470c740c655a1871e04840c6559f882a108c6d8559d882a38faacdc0610a3e1c6c8e240618a4601842905599888610e429284c90a453b8e09b814302a23b8aa9fc0452a7d0616025818499db060c67690a2ab2f05247b0559588562302ac9c3c506d9564621e844b0c35563e0b78128a8af115430b94570c393d860a8814f1ec1563679a855f1e75562e05d825102f2029aac4c46108be424aac3c46108ba36e2ac2c27f290136d622e845f1b6903de05d82532aa24f342f284750c9a191407b829f0cfa0f3c3a6558384661c7430b558180524d669ac847ca55717ac955557fa5223dd2abec46108ba3deaabdc5410a8e13827c8c5590aca3e42abcc23329894ae622a92b8aaef115430a844b0a3954e621c9538aaeb118423c557388ce4f6aab8c03926a154c6a9894f0aadf117cab6c4f3100555ae2f5824b042155a62f5824b28d1559e15982af025555967a3813f1db142562b0856b2129558e209847caac3104c604555f82b21cac29c52a18a0a4a82aaec14f1f5d49d61099275041d51c62b09470aab7452c240551f8bd6547aaacc0170249555e21e955588961872aa9c84128e55546239817b0159553e23980aeaa9b10e4222861ca74319a433c85a4a50b457c94240f784a611d42f293a12316191414e829f015a03dc1cb8305214d552e35e80f905c94b0e2f592c30425552622a871d1cd54886235922097f716c43968bfaaa8f1a842d255458e5a29f2aa1c029111e104ca98554187de452c9cd553f817202aa084c0c30211520605b94809c5b0bc4716527f804a49fa679c46319e5206e3b1881aa76b1a249da5399884a4e629c9c46127254fbe23493eea05f08748174c2b843a30aa019c583006554f618693d2a743094c9d041cb8552072a91bc02b246d5436116950c8c8f0e2432351db8166476aa6ac37729a951ee060947a8a4f11a429346d586fa1b52a9dc58328614fce22b93f2a7870df49e153cd88ea4f32441c1731105438687083eea32711cc8c9544580625112a15c45328554b6e2f992daa2030c048805539888a186aa9bc41507dd42c6858811eaa6b54c423e54c588aa5312a99c415246554c68a583eeaa5f13ec291552d870e098aa95c46328c554a620f83ef2a4f452c9cf552588aa1c74a91c5eb0c35548620f939eaa3f0c749ee8124aa3b1aa42cf551b849a51a2892d1250c7d54662b2847e90f321e4a2d5517843a3b822a9c0310aa55456a01936caa27117420d9454a61f13d4987551189f61492084d51100de))) (q (ReplayFast.packedGroup 6 0x33b2090c12101ad09be53a826f1f3d47762cc91dca5a300a42cc9536a3bb00a420a950aa3b70f240e050cd8bba43328ccc1371dd9464627d958ea2ff567c219516b83e64c7286ad0e10bba3f6a84bc1371e5140fe81f820ea12708746d1c599082a1ea2137cda304de00a4a2887c3104629d42cc83ef20f310547e4503f863a08e22f1c41520cd13c62f184f11005405e25894169b473f6453ac41f14e9367635085a69a834354a284a7594ea368c6a095df1b0535066ce8d41200d368e13794f914ea36446a08fce99cf0bf41724a7594ea368c05b919125a6368a53ac26f1b464b4c53a811108fa2104410945b016e195c6734ff5a84e3b826d1c26f1b463fd480b8f9ca03700a4a3150178052527a7fac1431eb1368e13794f904de33e60a18f4a99cf03744f94ba1855e0ac48d8480599f20202205d42d010109be2058ce704de10445d088052b3d35ae84b91da8e8f15dc27a874699cf102c1378ba119ce35ac84b8eec9ae3456c97f4d6b99ce09bc5d0840b23b63bb2673c26f174202cc6b58ce7081635c4004801f26ee029c054843908ea368c09d8fd49b4702cc5618581042e06fc7fa8113021634dc69c8da29ae301f41378ba10166339c20583dd234e35c47ea84ed1f3e51dc7d780590de6086c9c58fda9ae309bc5d080b31ad611d48cc4d6b84de102c6b5816f1dd935ae09d8ba11ad6007c137817b19ce02cc2058d711faa1604561821708ae3f6c7fac07d07ba17747eb846b2ada4e3440f932e9ae3002413792d1174135ae1378ba1081604ec8d38fd499cf102c7ec4ce5903e433a654c44b02512e862058e10968f009486781f3168d102e20f840a900b00b4898440b84de102c6b880b32bfa2e844028ca90012425c9bb8fa308be50fc67285dd1f4d33967d18fa108be0f7456184570b02085c772807d2ada4e3440f848b28b932a640291a7195231cc7d04ca9a34e476c4028ba12bfa02cc1ee9477195233942309403272611e42ab8ce720f23bf2673c0b308e605ec9bb81852aa246cc0268259196235ac7d44ce599ca339c80b8ff508e605ec2bd9377030a5544379804d1b46044c849865920361c942b28be69953469c7d04805974257f405983dd1952002484b9377100a117c23e8841107e4514410945d09164a44059903f0bba55b47778ac30b02085c8b58520a07f02cc7f18ef5158608ac09c8fb6900b0f747f48ef108c217749cf807d108220fc40288212b9a13a4a2e8fdf091645fa654cba12bfa0094aed80b328ee476c8ee9503273e32a481f81411e69540ea0191dda1c6469c7f14ba19f4a02cc5d0800926ee3f9c84b845f08fa210441091dd25223f828eec0b3158608ac7da81391de5425e004800b016605bca814ba19742117c23e884110424a448ee4d6ba6f6424a5d0d5fd004a47745d09527212d2e86059947702f615ec9bb95512bfe29d401a823b042e11f45d08843073235aa8eed1a71fc135ae0e287bb1ad532a6059817b0af64ddc01a8ca9280611f424080590aca070c1e48fd2a12716148ee5079ab9a369640f92909ae309bc2058d711f4a369405991909b9316641ed8a6c9b4b41e46c14d71816636946e48fcf2126561c6b8509381660f748da802d2422476ca3b90931f964e6c41f8fd12b9a3baa849d06b2bf63c6a6e4cda520f236226d2c0b308ba372484995fd1ae335c400493771b1e36946b8800b1aa202cc561822b1ace372e09c8d849ae302cc1ee91db234e51dcb0095ff1ae236966398d8c9ae336946e58d711b8e086caee55ff8166022c21c947723b605ec2bd9377002657fab00c3dd042e36346c98d671b0a577603e84ed2bb957fe045843d087e154410986e324e957f60598475279a097c12e9167015a0024009816f28ee46c47b1d0a51ec546ce35e86b90a9d424e05983dd008a46d4088802d2422476c03690790cae0814a3b909323664e6c420883f228a57f42ee95cd1d563b9aafecfb70b3257b610d95eca3673bbc1ee807d09e63f8c2ee940b10d646cc7d85093a1263bc4afdc3dd1fd21774ae6886b1d563eca849c3e7212616642d883db17dd4b4605991669b9337249688d90abf316c44ee52d1a42231cc7f05165816645926e4c0b307ce4b4432b95f91b9210ac6e693770b6201342dd8bccabf346d47f352d1816641e46e4916584ba554283cc0b325a1102e20f840a8bab16c42ea4d4f8aca1202205c40b1c2e468c22e8e0e881741e42058d4f2522208c421847d08ba352a839d14520e5354e3bb8afa9aa305bc394440b84de41e46a9802b0816576c6a8440b8b0211cc0bd916509ea1544252872b1a961174ab18845107e21ec415840b006a02bc11d825d241a3552a1fd43f252157de1b6820706cd50fe2ac943eabeb4b4c32b50799c2e16641f383db04de02dc9699078abe7461430155f1870e0f4aaf7c3db0b32287aa76c6b709c94706410941298e7156422f95d484df47041378c7329da3e7aaf6c6f30c0557ae2ee9138abd30e7c7c355e78dd21482931d2630f711ebe3d787a4a9db3d146c594ed1fb157962ee84671005578e10d95dd8de64e2a67dc38b0e9d31ce13791c118e633eaaead40308f131ceaee95d518e6577aaf0c23b0c8153ce41194f2abbf468c22e8f9ca95b1c0438694acabbb31cc6c155d59f4a31ceaea8c731a823d0aaedc45f28c5557e23a825d10ce) (q (ReplayFast.packedGroup 6 0x3bc2088cb9169e0114ac580a702ea56ec088924f114a1af433386750d6e138c272858109452d3e07787f3883e567a277c423082a36ea077cb4f012602ec07780451972029c0ba953f088a562ca0f8d330fe60c9e1e780bb008a029c0ba816f2a7e1114ac5941f0532089493d800d042a0c9c338867909de16d40f544ef9a660b94859806d001a1b242774b4f969e024c05d80ef008a32e4053816f283e2fdc01495eb026e3cea5a7c093017603bc0228cb9014e05d4a9f84452b16507c2fb82171a661fcca3e8299079e194a3f9c1ed114a33648ee8cc289df085418883270cd20afa122c16f025903be0498bf7048a505c12983e70856188404881950bee0f6c2cc8b4f16e22f1c1328289051a2c340778ba2848b0f9c0498cb9085613bc5fb8091032a09942fb83db0b323fc45b883cf17460dcc0778b0d040a2f140eb82450fe620541d783ad05d20bd41948b8929922f22077c37303a60bc412280ef075d13be27793909a670abc15882148b5b055409e8f2289df13bc65c8093017655440148fd11fd21194a318fda89df024c05d8cb92aa2212c5fb8217043e0f9c21585dd0bee00a403c83dd07b616641f79339178e209c40f865322b621ec3d5930509e2200c1e7810f265e13bc14c81ed10d247742ec85ad197e1a24a7e4cb98496024a5fbc753012602ec2fb83e7197248e486a841122fe01148da941f2b16194c1ed85990e9e2d6c5fb85e32b72493c39681f703f209d4699947ea1ab48e465c809322fe507c014859921a945fe65c923922fd4e4601495eaa473024c10b93911972087c7d783c5042e1d4c04980bb0bee194c6dac24b053d32e620f8093005232e46da91b5283e212c9ac4db59972024c05d80292472094caa88db50b324f1291cc5f707ce0f6c3a986530b3210ac5e34cb98ea6024c2fb8217043e542ca0f865328fa07dc0fc90bb049632e422292389973011405d90bb04961104053829f22de0f1465c915eaa17085c3a98093017617dc1f3842b2a0629326dacdb526b1540e9c88652a71302ecaa882510af605ec8d99377009a11cc9bd928507964e2299ccfcd1fae363c99c81ed290551f610b80bb04960a72a1fc0bb04965542a16c55f08f1505e10b9391a31a004c8e6533981763ecc1e2824b053144861b4912106c54ab62368802a4d7072411291cc9ae335c43e25269802649a2049c50d012549a6006806ea4bb4ce41f747a98b020444061947c821f17742fe4093821e1ea42198c6d043e024c1e28fae812731b410f8faf012631b42cc821724ba17c409b951b1dd949762fb83e707b617dc3298a6c812700a4636859907de20a43de881f043e085c2fb807907ba030c7d78d8b02a204dc01b92ef1faa3bb406c8093063a1e8c142925d0ca5487601b9268a41b1ae432040938b02024a3d4ce910bee0f9c1fb920d0bee0f9c1fb87a90bee0f9c1fb821700520fbc4118843273e04dc74c8e650be2546a906c7a9043e3a2a89cd5af273d43862c08520a12f05448425079855a0abc1b14ec7886a145a6b1c6ef14f5043e087850d883e41e2218c6b70d721e7a087c50d018600a403c83dd021e193c2188ec7042e087c63685991fb63ebc1f785dd08de209c40f880322b617f43748d631faa4c142768fd7293e3bb26b1c58328fa358ca9d4ec7879e00a4636859907de438441385dd22b6180c374814f1f5e08941b4831d212d10c6087864f0a1a030c2fb802900f20f9c1ee83f707de209c40f882322b6210c2188217043e3a647488e8b0bba4e44aba85fd1d26155c374947d0a42358e8809592886300a42fb83e707ee0fbc4118843021e193c28680c3079e438421885dd1d8e11e42ab921c9717118c9ac410f8a1a030c1e78029021e10cc10b82a3053e07b411d8c6d0b320fbc12688271fb6456c43d87ab0bba11bc90685fd0bb21cac37486bf0f31043e28680c3079e17dc01483e707ee0fbc413882322b61eac421810f042e0a8c14f8e9103da093474c95750aae50b2087c50d01860f3c0878b8b0b0631ae0a88ec29717071c0a8814f1d863ebc38a9416821f00a42fb83e707ee0fbc4118843104e456c1ed850d01860f3c89c8603178e10c437484790aae144c0e381c3287e1e74035810f282e0e5c63582a08a1b2e2c6b1959f0b324ab43278d8b00520fbc4148871104e456c40f807907ba00dc8ce8217043e3f6c93585dd08de3f54401850d0bf94ab66c580290b320fbc41487bd10e2207c85a83cf006e467402a821703da024c14d857d04764ab47eb549f82e60c748f6543fa87e071a049c59900520fbc41487bd103e42d401b805300aa03fc0f681c101260a6aa0bd4170a41358e0a88b8b1ac610cc10f8217079e3ebc761871506d20c748ea543f81da070aa16c5dd0bb217f435f86e90f41509e2ee91ea9ac7108c6b1541789a61e825c5c0292a562e2a636c0292a552e2e2fb802907ce107c1fb83ef1046210c63685f707ce0fdc1ed841f079e193c9ec85830f52087c7458bc72a761c545c553d982a23a4a9c8c5dd2aea4e44a05539389164e369ec847ca71705640e1526b8b060f3c7d78fdb0e2a54ecac9846f091644041f6926b0381475609b8e6c8127056411d809298db4e7c74c4879904221e2635cc6b18da4752896c49d22594cbe35886b30c4910b610a91c30859454e230935899db076c8a94a758a02) (ReplayFast.packedGroup 6 0x8a4ab55235863e4c8285dd0bb0872092c20083ff296249620c0c181064f0114ac580b9283e42ec1258445014e52040b7832724f60034aa382152c02194c43982a10cf20f2c2da938e821300bc214810882eb02e401783e1008a562ca0f824b014e52040ba816f00da42cc0e6801d03d6035c33f85b4830343740c051c1a4363f2a338c841273d0e3e222843925810606338838f030121a690d8e12871f085c05c802f008a42ec1258445014e08441c79234830302e4338802f008a21a48e08df50496029c0978de3030248d621493d6a3834704919c1431e85470620c846126b20004701cc0926c648ca434ccf51c21175620c85d48ce3043c70681431e8109d610f8faa840b461497f410f8a1a043c102941f21ba3862087d0dd021e081470891b5040a3854235802b04ea385c2ee8e0f0b62572a087d0dd040a384412580450ce221a405c80ab088245bc23984430872029c102810f030205fc7018c371149380e01585dd252601c403684d109ae110c21c851d0dd25134a09410f8056504c2cc88271046456c421810f2aea1ba42ab8e030a4657f2434c4610bba081400f88690476383c91a941290d308146fa8045017202ac2398e1529e24704420467184ea081470b429d883e1054832418588e6061213ac2050ce24ca4102959d186e30cc707802b0b625824022829d2b1602e40f681f903ee5204ac28869250a09d42c99286ac1b37c409d8e588ce719cc2d256098172011414e927b001a551e12592a696c70f9421d84490c36551c30c429da17611cc21c845b2652081402280b9283e567414e81ed1c3238447078df51c2a00ac2d894f110d2092c422883f0b26029c43d8807255605643289608853b092c102932916c60a747084b63840a19c6994941f1c310a7610293292b3a116c23980450172029c0ac8b63042e0a743288671107e201c422887b2c13383c6fa8e151c3616c42b0872d0c4a581e21a85389c07159c2ac8e02abfb38040978deca52737d4783c1471c252d8e9948205283e42ec1258229254e55ac23985a3251238647078e150b622d7c5b186510e5a386a72fc46108be3972338c4790ce253c42b58e5e8ce3381ca168e028bcf186c30b85e70b4910b609b8f06840b0814949850d17ee5782102c2050b021ea40889293008a562c8da80b92176092c21c8443014e148c0ba81c7088a34cc21c858107960f3cb0395fd093a125433886dd21fa07342165293840a054494983c504661ea4b04560b82de06f2b04c0b9049617ac14f82991a66332cac25293840a0444022958b0172092c2f58229254e029c6998211001a05d40b788730ce24a4ab03c581079643fc28f84e109ee12ca921c1112485449e3369126abbb16045f4517f8e3a11548bf51c980522084a2b517faa221324b024a4f8466293a84dc57f0e221e725e4c87b0c49191e076818c840b02e4022850d17ee092c85d844508e6029c1028217213600340e6864703f2050c1258bc91a6632548e44cf582863d12323c21704220e3c699829d053201b418380ed031a0b94a3486470ca23342102d0bb0496011405c80a70a1a08140fc81f704961114699845b00524d6466391c92331081612580b90a1a2fdc022820500da00349538cf8840b081412590bb008a02e405384730a1a2fdc268806309ae568400b81cd19ea0e2414c822902a2050c9138f8a99eb0454076818d088604ac913831d19e9426e85d824b2135081610280450172092c053816f02ea42ec222958b2262493c00681f903ee580410a90fd10e508161258204949f19448bf42058a1a0f9ca0f95dd2c0e081405c80450156111469994b10cce19cc35b85a51496293c2df8a48ac0f577402280b900e2003495356058e3a54baaeec50d2bb952c602280b9014e08a4ab594ef071e00349eb47098e1252c284ac5672129580e2b4907eac03089410750fd8ce243f2affd115010157f62218439244e46e42914cf59ec2565c0a58cf4abf72f445e685c7162157860a88fe0a7c34d2409548afa7c222bc5fb8fd900522e2aaefc5ab21a14e469c883eeabbb050c5fb8f4a8913125424453e197ee3a5a457cbf719f22fdc457814f1f6922be1e28bf7042e41e46688151026e3f844578ef28237046c00352c3a7c24b0c30c545787de0fb42c9848b28ad4f2e22e93ca83cb07840f282e4ab9b1154ac88522969f00a45a7548d863a5232adcc0dd07d922be27d831d06d204ac384871b002e03544578212a58717ac9615217a42e49d2ad7c233282d39b6114861a82bb0574736559f8466512aac3c44b0a4955b62308eceaab70a2413f820eaa7f073410a553788da4872961c31d0c361c6496155278b264aaaa85d55b07dd2d3e5a792aaa9171c7422a861ca8ff08ec0f6829aa8fb42d485453f588de13cc0b293f4a82f1c74a2b53c582be4cea91ac5b1246a209a9c8d31b103d4ce6a958e8aa56b16acaf0526f8716191291ccc61216e33028eec12b06b254425fbcbf7086545fe1e382a2a1ab056499d50d18be243425fbc14301262fdc7a24ff182a23f5279dc31d28d20834225948a99cf0ab46734cd9849a46c265cc57924dd1f7e39f824d0fbd2d3e5a7884097ef087c10b80930052166479f95291e9a17c4a8d8bc9826e3b625c4d13d0e692d3e41092b481df118c41f8843216a1eec8e8819725dd024e1f380930176))))) (q (q (q (ReplayFast.packedGroup 6 0x463c1ff86a70be5553e23886490c861cfc32e54e5848209c2a53c26f018d4ff611b820aa7d74e8430a53e38a0205cc093800b25bd17ce2f985a0a7af05cc39453c1830615423efc4710fbd4cfe27e84ff089611c439f864b281e186431f870b267d4e5611b8713281d4d3e022954e8b1f078c2c785b8a473056c99d51e3817a43aa8dec791226506760ce8bcea2ef3e6c10c8faa9bcb38ac09d8de4a2e300e422e83eb88420faa29fc3e1089e4e9a29dc53f0a7611328aec4550e22503a81cc0c127e5121e24380f501ad34ce11393a89a2315fca654d0f806e5392685c09d1a05333e9ca9512994f10646604c7198c20274612809305620abc1598463190620fc85a8cbb194e4ebc04a823b02b234cc106844b044a04b465b813d18e1329e01a93d7286d327623190a898df11c48f14c5f8e3a1482628c421273e211c9224c4981021f0442093c0985b179422a93a6984b333c5028ccf27d632dc0a78c32983f02e41374c09855e0ab411883c506c52e8611d85eb1a65291611d8ba094870abc159816f024902765228ccf183e09945228a4304de0274b078cba813b307c04e821d181240e44204c09983e099404e821d148a290c1378c2d0902302423e91770aae117c6128c9d1826347c8ae91b71a361ba427a849b0a3930b644784251825309660f8265148a290c1379411181233fa04ec09d1865301615882af256d290e6308c050476307c15882af14853016522809d183e09945158217180a31446538c2518dd30166028c5f273a3272614c841107e1f0485a8cf2980b307c1328a2b042e30146308c2588c6309467980990f8a1f043fe884104e2068423f4c258fa242d43fe883f04e2069c23f4c05813a0b4c16b8c2d184a118c6148099216a20fca53847f1892342c6024c29984a056c6144d0bab0a0622522ca051489324623a8c91214532662dc8648992346f40564af5904231d2558c02927fa0202522ccb7028a3242502c22d013f0ac415793e8813b4fac04f809d183e09945228c991a1e33fc22e8a0518ca28ac685803f0456025467487d10ffa1f1c15882af047609048d88d10940b3264016826505a60b2402280b122e245bc045822b1409291660f826504de318460f8cc1082600fc15882af275e08ec521c2412362335251fc45d27c528161e88ce9073a22fa04fca050456307c132809f1455281660f8a3f1816099416982c907a20b540fd8cb703e60abc1568a05140e0cac57a4a3f983e0994065809fa7d6027a518c39d126d027e60f8265013a09bc65d409d983e099404e961b0456027c0228a2b85aa0b4c15882af041a084c2f882629453008c104c1f3290904ce0cb819b156102769f58c1f1922099416982c907a2586c9a785f1196e02740228cd5026648e204ecc1f0be2112c132809f0412335460f839d04ca02740658a2902670904630409d873a099434082d5055e0ab42db809d145228ac5188a41147e0cdc32c862314861dcc522409dac360abc159809d025a04cc638409fac360ac415790d9041a027c065534fa7d6307c6488cb705620abc10a823b269e333c60587c70ffa21144438cc0a69f08ecb0d80452473333c91c934f0f8d4fae15882af27d52bd615782ad15e9321685a883f111d307e6588c1f190a3242b0dc3e1006245ba8e7c021084a4d62642cc850262473ab0cc413115d473e8e78c70a69300fc6604c85825e4d248e7814719094d26619812f2b0a33646038c7d25d7106c9754cd988ae4c4a629c463107e529a626c2b1055e3362602d0b5107e1f2c8a2856b0ac2315c626881d18a631042ee939f082610446028c3c9853056415782b3184a30a40af812d0a0231328e7c2d305ae0abc15981252692559a685c2af056605640ad815f18f6473c685561785620abc11493e8ac2708ec8d84c1f992232c4b099617084a307ab0bccc125d602e40a18c02ac2743746584c1f983e0ac41579612983f02e460f94131825585612984750bca1934321561384a646c2b08c4250832304a9d2c45d083600e49d2560f808a4f5ab04c2c10629572e11b9160ab0b13ecab3557780060014a05557588422fdaa0fd4130286383a602c44f09364c3ca0f8c04aad71aa4342508ba10a15748455569883e2fdaa99c1471c69537e2118bf6a963092ca46c22502e94c6e0109152979357ac8668001263621aa418cbc9106152062218524a8274374a09448981aa12229b0c50103064d82993c651264d4dfe2bf871108aa55dc9bf8614a8a71154b02544d90825052a09d4130172362c98f8f44a83f164ca29541381724e646a481431ae94c9e3888616a60f00e4a6f513181a2001c0e49546995711cc0c18caaa17717ac9594d1d88e64c1a60ac31d28d208342228c149957092c112831d1a3a02ba62ac459264d292e1199568886f00e42338436864f00e4a999277219d05d627d948c821f1a9415f40b9821e507c0ba80b91a260c9c0c08caa864f05d405c941f21ba050c62a4181805e10a489840b982ea330c1938181017205d420c85b10d7610a45254327998e05d20c0c175021e32f20bac10f008a507c0c0817527ae34420bac32702ea42ea9c7d21b1fc542ee19380b9008a00bc12595a1039e10a485d4327a83e043c0c0832721ba38ea193d41f021e06040a183271edd06060c08045271e4f5e1f0802f22dd4e3e0878cbaa583) (ReplayFast.packedGroup 6 0x295450383b114ee29fc2e38a10940f227c44c888d1016281c9e18a811426520452e4a079472281ca408a32a7c3018c5874f2d86020adc1ae835b0c2e0b64b6195870222450c1a78f2d0016018ca4c82bd09ba555433684b29e5b0adc1ae835b0c2e0c0416c81d92d8604448a1941705c20ab49079461069e01c42628f2d002e4fa2796d49927c255544fc8a551e59078616c82e103c13cb67c48e5502623cb2b65c1471bf55b2621d84490c3907860f080aaad8f114420256c5809a02a2aaad54d140655542a84feb9fd63fa47ef8fc128da3f5a0ecc2b706b6076c0ec834f041956062109580ad8706e43ca83d8862f0dec18b56c18a5e0e0ca6956bf8676537278ccf190ad9529622094a4ad7b011405356bba27a1b52a40c2f9145d2fce00b821497c7285c51185cb143d2f5e5388a7f0b96294243bc87717e529a621c948094c7298c288851317b5298e5eb851517c5295652a8a6894bf054c7d74a03887210f42a849f994be298c501852b13f140de81b8fb294c714b42978a62a93306b4b5a4de5848e0734a4c8214965b10ec223851e885b2cb46f28151085937965968de4ab0f1e444404d79a82635e2535c43f2b0d21fe29b887e94bf29ac52f853713f55ae635b86b90f2d5adeb5b90211f695ade37886ef20b157ee1f0859e97f32fe4afd85c50ba22caab5ac3892b415ace1f096b18c12167ab57c6b90716339ab47c3870d76079c6734bf9abf62fe42e48b2eab434f840c4487790ee56845e6567d8602045a88fd155022d33de033811697e333dc4f24b2d829e04e488f4b258eaa2c8a587cb25161d2ca62cc8e34964b2c942e085cf0b962cb2592cb250b8a17245944b25964a17445f84bf3978e2fbc2e28bf2ab43172c5fc53e1a7c2049284ec449204b006c10a4cf78b9a24aa651d67d213a2fca64bc5150a2626ba625c1cd009a568252ac5150a26295261dcc3b165617045884c3b8b86173c5e64c2f992e30bc625814d1875325e64b8cf70292328a64bc14b02aa325a127c04d049e029a534ca5b0a2229a2712d0250436087471241dd83ba5a3ab1bc1db014258dab56d4590f6d5aae20c888f26c63582b54c111085201d2b53d2911046210cab140ef804203bab52c5f12a9d538601f94e0ad47118c0fbc48f03ed5a8627a9228a44700c422b9222ad3f2104ab1540780f642d4401809509d2501aa9bc15f2a6d59d601f84192cea53829a8c03926a24e6ab4ec457046a023c92fc00d24bd314e231815b012a42d4629569b805a02c4045569982be4cdab4bc463103e208c85a882b10864cec6b0852d08f55a568818640ad273eac7d796932b8a40745fb8e26ad27106420f901cad230934818420380d60c2c13f8202ad1f076400e568d8dbe1d22b45c45509ea1c4429151f783b6098a863c41317ed405e23a90c683ef108463c945c82fb044492781f903ee405c0be81772a9653b44525017a49e044406191b3038a47dc1dc806f202e2292b44c743072615429c1c43f27055a1e88183970316064480f80f302555a162f582108dcb1b9493a48018cd220025d5cb9106562eaab41c3e729f55a062a0818cacff43bc150567dacfa2c9c2df8b2aacfb17342e38beea9f753ec7a54edb9db639daa7dc5991e814d1616c82cb03f54be601b8717804a4d12382c3e1267a4be2303c7050c0e1c5ca7d567b8bca11c495956798ace46eab3bc03f2ce159d69b18c82ace70814a35563180a621e43dc50a3802e04b237ec07500e20124985426184c2428a37dc1db2c610ec637d865f0df90eb61d882c1075958d622184450dcd58ce3ae8b2ea1db58d48769633176d59c6a78884725e54ae61f0859b257159be979884728e159b6229966b8162479ab34c48b0a2d0f362c283ccac6b1cacb1a52cf88aa4b3a0cec2f303392f2620a8bc896c70f845b1551f845a547a7c8c5671f21565e194959690370dc440d48b188de22c2ad5c5772b5546f618491bca72b11649ca448989ee1222acfc6512b3d1d1e0be8746ab6b0024ada551b8be2546a650c09d194148fe238923ea6a3108c9a856678dbe1132b32c423115d598e2608554a37f14040c191beacc3056439456558a5a3eca450c03f0e7e11c4322863f047616ac45052a580725952942c25f279a4a121e6c3cd254957961ef95e4acbf00a4209840aacbb00b496f565b845e1872b2cc65121b71c44ac892ce82030dfc17b81d30202436ab2bc0b504dd5956011810326f9594e23191a2ac9311d4b245651a42e18729bec45d08364df28a3d1471685593e31f9125203d59361d28fb8a8131774a04564b888a1852b24d1670be209740098015089a02b409191b0a66f11bc99b5571882e55c2a8dc2252a35591e017842900dd5916231946300024eba8afc2ad05fe457ab21c3e9143148c6a4e92312c8316c42ee84670c4d58fe31a83950e95408e8179022ac7b004c0068070ac7708747f05639ac6643b2b1ad0ed2c6658d2b1bc39304c558ce3ae9632ac6b1d545da56338ec63002b18c3932a9558be13d83052be1448616583b5071a44826eace31007e3752b16c21d1f354f4e13f93d2ac570e148ef56298456154ab13c0b323ad589605891e8a59f1c449674dfd8e2237f2b11d3470c29588625984e0ac3f164ca15561da856154c3088524a6ff126c9bf859d0b3647149b3523b8176094c91d45f3805e)) (q (ReplayFast.packedGroup 6 0x18c18080870b46045c15b835b146e447c4fd811906ba28d450a8265076e035e06b96ca876f17ec37683b7142f5b0c28a8bd8876f0edc0a38e06942b0c0415b80630232168c043811706b628dc50a81471bed28561ad8a37069e0ecc00581251427051c88540878b460adc1ae81b914aa0adc1e285a30232017402d835b069e021c52889f79446388a043c2b7035a168c08c806300ba0d6c1a78087142638d420183fd001610f450a89f7025604746f64a13942e590c50f4087a1d6021a4fdc5a30232017402d82b7142606e451d4087810e0234005843d025627ea51dc35b069e0d7451d8a51810e294c0464a3b94aa395a509c5a30232017402d82b706b60c0408b8a13146f00b40434a258f2a1972509ce05028e395a2d1c301036a510403182b706b60d3c15e869f0b465a3c58745a3841a40c42d18b0e8233018c02e805b056e0d6c1808813023206d45099441223e28dc5128a1b82a2286a51bd42100fe28647e14a25886616645ae85d115d928660668c1f0191284e0318813023206d402e815114a208740da944128423e8208cc15102311bf6512851514310ece15683b3057a199c45286fc823304640dc805d02863d1a08cc81300c60adc1ad8be3056e0d7452a811883c3288c7d0411980c6017451d811908063efa08cc2b7069e0d6c02d805d00c628ec52b821d146e204c1ae83010016049452d8a131e1a0f1c08c81e120b5296e88f83c51f41295e82c840307fa294e006949a946f28ec409806300ba016c15b834f06ba0ca418081ad146e447c82c4a37946e17ec5eb4a3794ca29bc52b8a3714a629c251dc81300c6017402d82b7069e0d741948bbb01ae28ec0d68a510bf629bc52b8a3714a71d8434486d12d7e227c44c888d101658245174a5180ba016c0a18f8a94770d6c1a78329147617ec5288129024a112c9ee4a5180fe289a51dca6f146e27f43b086890da20c5c56996be944f46a47974a13a0b208747fd49fb942e287c50a8a1913ee0fa408e8f0c90270c0434f82bc80c7136c15b835d09ae284c52a82b710260f14031835b1426021c208805d00b627ec8aa80b9144e395c6ed8e351c9628ce23195c2944f22bc50dc1431ed5284e409806713f70adc1e2967c90270c0440989f9836a33da409c4c509ae017415b835d14aa204cb5789fb035a0ed42a789f91a7e339a4fdc2b706520d741a7835b09ae131452a88132d5e27ec51d805d00b6018c0438a2293f7286c5128a15143a28cc5098a27113214acb5d4813856e0d7426b8a551476131402e805b06b60d3c194830105b227ec03183d9010e1d4c5118a1f1436289450a8a1914261ad42418691054e1b4444f94fd1026165424949fb86020adc1ad805d09ae13141ae8a5505b206b41e48a5102220d3c5298443025227ea529c301056e0d6c02e84d7098a0d7452a82d9035a0f245288111069e5b1452993ed13f707fc4fd4a5385b2104418080ff14a627e43a686690579294e6e38e5520fe3b2c01093b094a3023415e8439087a19a42a6874d13f23f7a51dca3b056e0d7402e805b06b6135c7d08a511f42294c6c140638602018c08b4a5380ce2952528c05114aa033406596570aa63e6a51dc4d700ba016c15b835d036a0f240888a551b36008c80590050cba521466785c314d928e61378ffe946b0d7452a4a338ec21d5c5b54a23ac76384a509ca25142a288c34494dc942329cc52e83e914a5035e52d8a7107d2294202ec2b706b6035c266835d14d60d3c9ee805d0cce283e18082bc80bb0adc1ad80d7037213341ae8a6b069e0c042bf805d141e0f62503c02d0415017615b830101ae0d742668a0709ae29ac1ad834f055a0ecc673920f114a284402e8de4942358f41094a0f870e0842503c0d7037259f206bc2b706ba4404290405b856e0d6c1ae955700b6505c22a84cd0a45016e15b835b1422121c06b805a890f00b48b040d786020adc1ae834f06b6035caab81290712284a02dc2ad06020adc1ae835b2a9a555c06b96af069e28445078a071466185cac38487052e01940338b0f2d1e016a243c2b706ba0d6c06b96af140e0ab4180954d2aae0d3c5088a0f090e28ce1c4954b0a960632243c2b706ba0d6c06b96af140e5554519848719cd28ce35e89f9189e34fc09f8c8680b7032402d80ae940f0adc1ae835b0c2e1e54156834f01ae5abc5088a0f2aae553450380d70602284e67386670579283eaab81b9036a06b41da90b3079204a4aaa8a0e9423035cb5782b706ba0d6caab834f2cfa06e40da81ad076a0f24094955519ce283e35b86bd13f2321c6a381e10231281e1c496630b0d121e1c3950c83b30a0c95340d7856e0d741ad80d70c2e0d3c141968481af440415b835d06b6185c18082d901ae06d41ec811700ba4584064806705c20ab490787912d86555c1a784dd03b2121c09480a12d0928060a189ff82a23d1a0ecd6c92599035e0ec82b706ba0d6c30b834f0602561c06b9101282e518430b82d92d86555c08b81ad079204a44fdc9fb14aa35bc7988efb03e628445078761141527ee08c81e10761035e88080d6876304ec09b8e5a83c3078408e8a3b0ec228d20f0c9fb0ec2280208cca39023a27fa06bc2b706b60b6418082e1055a483c1ae86172b0e5b0c0ec96c92a9a17dc1a7832902220f648a187531e5a02acb4793e103c20af433680d70232) (q (ReplayFast.packedGroup 6 0x456c01d88370ffe211445882710ebe51aa50ac4212851284e20a8bf694234fdc05448ab80f64ab244dc2fb0d12534243fc2f503322f3a426c68d10fe213436147518ece1d42428c309226520f61c5901e9067069c289909927711d4617a81a7222628ba341c393177919f60738106894314dc1c1887f29a6214445543038d3e0c0c15e40fb81f6128233bd68d223a186a332c425273d169e245961e8a17118c2308dde85d309e41008cba8567169430a427984f23092158c5dd08de20f213cccc5196209e486e8cb1013a024c6194279996202740498c3304f232c415882af044e083411d8c0b0842284a13cccb105620abc13c8227142909e613c8cb12c2e309415986210172080402786810cde16642d2867717de16c462095bb115d0ace1008c250bee32c468580c3009e1a0433785a7173629b213cccb1189a3352100ccb1040209e405c921b0566054469642b3994e31c2122c16f22f90806658820104f2226c66242019962013c340867d05aa0b4c164824504a6142c9aa85b90c821d34100923a848b32c4122809d1a6e504c68b424599620ba413c8079184a1a0c3a88245027e0aca122ccb1017605bc33282448ea3346c60d93991a850ace6038c7d27323232122c2af05660912341cd2d0d0628442758d308d07305c68b84371a6d0ba6658804f0d0219f433782d505a60b24227849b148a02ec2dc82e907fe0ff400482010b42462c9bb8bf90ea244cc1e7909a85d332c42088c0b148a126c05d827905620abc174824b041a554410b8a3485d3008434082d50b7202ec1568d1705d200e498385b1106628b452c87bd21c9142e04e8d1728260ba66268d3684f33314619924b0139013e0278217013e09e402782171446195a13cd617009e09e4662866f0d02168461282170cfa1a0c04e80c118120ba45618b9b1976128c3938cb719921bcc2478bda84f3309402782170a16331413c809c942b526c989450b9866087c65b42e98182436213cc3c520f1013e0278c2480eb11cc2bb817b233d013e662850b0bee01d4329804f142a0ba41478279051a02e452d867d05a60274aa88751142e5844605931b1865285e340867d0cde08c42298031240e168420084050e4e133c2c2879a8a1717dc03a804f142a0ba414782790cee02e452d86810cfa19bc169859f0a165044215809d2aa21d445cd8bcb178a188c5b842e9942a013c05c8a5b05d2142c86e94110bba285c5fb91eb1805285e61e931b1821142e50a804f0172142c68142e9809e331450a8a17186601d433b8a15009e02e452d82e9143e304c212931a943f10645a842e98bee01d43298a15013a0f3c0ca87530cee013c05c8a5b04ca0abc15684112636304c2d88b3f16762d141b8832b05d20ebc607881706ca22343c2944716c1285e05a90d8913b22748ce404f809e3312285ca5b182e509c612404f94b63094285804f282232ec01595ea809f142c50a889b18660b5416b804f2c35226eb088c708a17296c50a8a17143e3094619807918e2104477087c50f7e1f048ad884125fe55bca3585931136332428595e51981287e50b8a5b184a177404e8a151976024c50f4a1794b630942fb86810cde168450b8c2517364bfc435882b147653846604a5b80ea335252ac02122d5294e6b8919c947731945e48c668da70904237925a81331084a43403b88c217744358837265e21d43ff90b5048222c4861809904e252dc1bb95770a6a00ec3699464942b01d461285f70cad01d603a8c0b198a296c15882af14a501d603a8a2b142a28ea03aca5514b601d405e8a45813a331203ac075082229149a493af198901d613282d5059207f403a8cc502220272530c8d714bb1d744694a5b980a318252acc0514aa318252bc45d08323fd252accc5186629546538c8294ab0ac415796131851294eb098ad894a3118c8e74a3b989a0ac41578ce118c6337cb09939c946b00849ad84252866347a515c5f71849288e6028a2a943f30f420f95d0942b02e450a4a1b8b8a275a50bc4292141285660f960f19b9284ea1b8c7694230abc15984e909da50bc64049fd80424d624fdd18508fd27de3e286fd22b6122caf386028e0b1674382481388424ec2406c5650ad23da23f5c6430e951fa61f083e50b491bf6014913707e5198e1f183e10876148c25145e78dce47822d1c5e707b50ede1c3828107b10ece1c3828307b10c061c5874c80b7016c18090fa86bb0e2c3be83d8856f286ca998dfa82333b8c50995fc81af379c09d8e3480b7440402d408781d214b40b487eb0fd2213c40684ab0cc60c5a031c1471db9017623184212439016e08c805d056e0d6c18085a313f6021c08b911f146e035c71a859900b60adc1ad85a30602021c08b8a3700ba046406b911f1c6a38040318813069e0d741d98bbb09820edc1d98bbb025e29846f6812923da14148738e550a6e28421dbcae115c604bc6f68adf025247b43ca850521ce396c3aa8ae48767066c4fe405b876e0adc1ad85a30602021c08b8a3700ba046406b806300b60ecc4fb43b7810e017415b835b0b460c0408b811901ae447c4fd8a1f146e2ca206bc5a3056e0d6c1ae86fd0602021c08b89fb0b46018c15b835d076e0e241d980d70bf6285c53140d780c6168c1808087022e0adc1ad8a37223e04641ae80d687670adc1a78301076602e40059498876f) (ReplayFast.packedGroup 6 0x25bc44fc0db11e91d160978de68df318d437087450df115260d7838b052e1e041ec8309152631c41af8cfb0e961fdc2a485450a8e19a433184e08df30634095860f802e46c22a4c6df0dc20a5c3c08cfb0a92183a347cc7106a20a5c1c587810c8a1a3c37c889f01b62e0254dc22d0cb1227e37c829707161e0463883510c8a227c34e80db01ba2de244fc78110a11be66388351052e0e2c3c08a930c8a1a3c555889f0df22a6a44fc69d23791be60708aa48d1f0a5c1c58781152631c41af83510c8a1a3c3a6874b0a5218bc37c81950376227c55485c515464e5c63f489f85f6036c5c18b7b0d121d842898f190d851be61c58781052e2a4c347874b0c5e31c41a8864507b20c1437c862f113d2a4e0da90b88d1f19e46388351052e0e2c3c086450d1e06ec1ec82cd060a31f437c889f9526171c55446f981b62bcc2e38b7c8d1f31c41a8835f052e0e2c3c08645154e0ca43668c7915362ab434787610a261be444f8c85911a511a553cb7b01b62a9a63fc5c7152531e606d8b8311371d84289889a98ef03940b44c71852e0e2c3c08c79229e06bc638865b0dc218d43198c77234131f631785b68c1f1134307865898f30a5c1c58781229e06bc63c874d18e258fc3a58c770c1a39ac8f6822f085931e614b87810cb931de042860f230d31c63719103214a1d2c8d585010032319e3168c658c1e1972322c2fd06b60f4a0f3c63f03ce1912631d3192055318622883fe969b163c2dc83e500392d265a48b4c989f1af4a7649fb8aca27ec9324c41849a580261ec5f1236258047b1468383b61a0a60dc22d0c35305e0bd81c09827118caff4c1197ca2f9c3b18ba89817126c8704ae195c204dc6058d66981f160ca654c0ba3322da64018143026e3b645ed814f0f523b9a401cb69181628b409b88031de5302e5b4880317b604dc013921b1e225074a284c09a22a51425b4c80317b604dc0138eff1812399c231946316d1302660f8b689007053c09b81431db22f6c401921b1dd12da690d8ef690073b9c013841f16d1001685a85dd100600148614c078e5a11ac418c5b110624c1a570cae12331300e030959b092a1c225f6c5eb045a53125f5d1c526612f8e374940897b705445ecc1371ddd2b8609b81511dde04dc0a78ee7028604dc76c8ae10936438438e86e9245213d4212802717b62f6410e8ef297b304dc013842502863b64570922909ea126c87086e90e3a2f6c5ec8ee497b74d6422f91b71e652f662c083c517b2126c870871d2a76085c73283c50176540c6da4b6d8066148a570c425028604dc76c802715c23ba45b4d5490e3a1604290848b271a117c7784ae1828604dc76c858116d204dc01381431db22db45708bdb1dee3bfca958e6697b7009c09b821d1e2239bc5ebca7328ba03749d84ae180a201fc5b680c701021f045708e69086639ba5b6c26f1dee3c4410e840b1e112da60a181371db2009c1128b6916da1c545eb8425078a1604a8188af1cd22f66231803729292f5e5b483c5084a2f5c05d8db497af22bc7348bad806e4ebca3f948696db0f14ac98b69084a2db45d68253231a45f405d8299009a07b48af948518fd2eb64578ee896db3ba45fb8f3708c24e4c8704b69878a1154119871d2a925964ac9836922062dac440842516d24e7c42091c91e1e3c542c0855f0e5a2fac5f6876317592dae32693ac96d33c4c79a958d2392117ca264b4b86160c342724b4996d22d2c3aa8b4896d31d743ac8b68969b2db45a6876316d52f2e389822d281d2f1699e967a977b0f841ed4bbb870a0e1c10a4b9b889210ec11b8b718e0e186a5b0c6ff0e164782383c7070e3247825aec4eb0dda4b9a5a8c1cd04aa53ba5a2c22f0bd611d412e94ef0422004c00d80af024629b259fc0b328c12cee118855296531b648dc4aed81e212ca0b4c37b228205a43f6c7ed10212b961c4819086e70dcc9d94ae3817635440b78011014d10be41288232196210c217851695c3118c90a4a81a50248da02ec05d2a0a361202ec05d1f622a040a38f3e95032a042298fab1f5e108422c8fb500ba3ec49488025084232dc411884327363ecc9c4933895033eb49898d8515023eac7d7841b08ba0174b538fb080bb01749098f3e80bb43747458faf00ba02fc6c2822715c1017686e8e8b24263cfc5718ee723d24cd46c290eb0016007c081805d1f552b8e909812f1e7d2b865708fab0206008c0978ee70416002c7d7805d8e52056402e4ae18062082a569c10300464ec2540cfaf08a609949258f3f21ba3a2c01f93131b0a4da4a74810300463ec42b3937c82fb15ec0be4875843a4bfc4358875216a21c4861800128a129fe20c8e02871f08a41c790c894ef4dac6134a7388c6108463c4a71a42e186a537cc85267529b62f58459089929ae3be874a94d31b4418b4a6582ca306427990b094c707cca444a5b8826207c41194591086155c9e54a5984de032a24cc2412739027e10e8f4b0432099410b8a590bd6027c52d859b0b3a325479f8a6302a23d1c38e91c5279212645344a638bd6325404f9321063e084c00b84510e0e186c2ce836b06d24abc17e91432aca58d495c4a5b8b263d047a295431e85296610b821913fe17aca458f3e8aeb15d4b454a3b8ab22c7251ac22f29dd28b620f94f8943f1164117969a942f00dc61387c921851ffe120886b10ea)))) (q (q (ReplayFast.packedGroup 6 0x34ac63f8449087611040978f2123e244b2653c0b9045a09ba646cbb907ca0f8c6948d2b0e1231fc21d9511025e3c82643cbf31772085c223843b07ca0f8c6438d291a563b048348463191a41c43848ca72292155c2914ca7990e41a420f8bf2991b321c760906918fe085c5f9943b0f82210420f94e6990f321c10b8bf328761f0c4118bb9045a4b4476a4c8798fe085c5f9943b0f86208c3df90b5177204c499d815915ae08b49688f3895af111c56b4c7f87d63df410b8bf328761f0c4118c7f25a23e5263fc22d177131f61f0904b0f822104447905498f3171c4694a11801e005422080a1142131de22384412b6d319e1f581431ee131960109150987b44d43214befa26a24725dcc3eb1fba085c1f08bb917de3df4b2f8f7097df2ee40a48fb89773386c087c10f1fb92eb61f083db1f5207fc5dc8bad124d2ee60f98d94975b16647f748e190861eeca48480382b629ba087c8031f522ee405f810f08920f8400d8bef175a412c6d78eb5083600e44704bad90063ea45dc80bf09de2fbc08784490036083c14282811d3636540128bac97df200c1138fa886672fbc49b833312bd2fbe196832b126523fe47f897d033e238a571c44915c52ee64018c3c821f10ec0078015088202d4055808b04ee081c11888bf117a3ee4198832b11aa043c45d48e1841e08ec9d7480390060994470865c973710ec007808891c3003c96f48dd805654d2401c3eb013a0f8400788e1100623749fe8b9b1a56345451f8d4490070fac5dc8e871006269c1f088d1016210aa5dcc3eb07c23dc47be845d100611242209563107e42d495f8b431f2d23861f58f4f11c2269c13283eb11ba23445f9826f0196019c479843b001e00640478197034624444ca835117065ad2470c80311ba10ec00794aa91bb09941f58fb907ae0e744ca480387d60f847be84131ee10fae5f98bef07d602f47ee8c651fa50fae1f58e1a8ba7009453983ef0b86333a1f5cfd31fba0f845f785d30186319c0488bf309de10ac457803f14fe0fac6e8864d134d0fae01f846307d5174e2e98d3b1a7a2fbc223843b07ca00640a78faf15c2054409390850362300a2e9c5d317de2fcc6338bb918e201fc04880c708263ea422380191006053c07080dd02563ee447088e7069e0d5403488e511ba09b446d4c71882611a4014938c8ba701fc63380910ba62fba5dccc6720d2118c6958d291f522fcc014841f26b254d45dc82171592164c38396c896d3112421d8441029e2da48f88fb898cf3f4c5f98bef1d3602dc7ee8c65a2e236525b8c449087608cc5b84c3d9f5210ec007931098770f8461e4bef87c22fbc61d8c3d9b4e565261dc43b25c2386a5f9c3e11f8d2fbe1f08fc717de0f84277959497df003c00a927b1fba107c460806b11663f4c014845d01ba4e325dcd4f920f52e460f98a16864f39246ab8e63064e39825c6c97506762662382c4510e092e0e167913a970342d490c4b7d9bd604ec72545f3887e17ca5bcc24d18792bce2f5831d045a428c1094ae38036084a56bc019024d2b560b7951e95a30c7411693de959f2d0c423939e90ab13ac2ad8854951b117ca164a85951a05145424acd83ce445c31f4acb8d6e1372564cfb904323ea232fc65f0e692ae661d8bc7164e17245f74ab783d216e255acbf302552ab61258ae28da70874369824100023502555c25b0be20854107831904712a868a288530aca1bb476392548d0735245fb8d9086170c2c3414a9f8dae1a643b88720810714ac89e90f529a60b140414a91860a0a4c8a14a8f8eaa1b3c9df403b807655ba546cf61150a054c70047278dba1c9a545c69b0b3d2a264ac876312ad2a1e34493b30d860b148874a85950a050c0a38e2a950b3d846fc4a838a0211cc9e0489b8d121d84361487f870e09ec1ec483d8f122142347c661237a2f52330c69d17721a7c0708b8c8c670bf41ad83d0810f03a4296876710fe0bd440b888d109e021a2a1c69b237912ae24d852082d310a48bd4087895619843614063871631c4042862d0f0220f42a186e10e9618bc031852906be10f4735850103760654347829715260ca43228633017a05a444d808715162a445468a890a262a9c1d88761151e2b840708e41150e101c2678a84810f04745538087156a144c55b4087823a0dec0748aa50da2021c55c489b953e2a0c0748aa082d3036c0b48ae101ba226c08e8aa71be615946f5489b95a22b3456b8acb0da2144c44d8e4115aa101c2678ac882d32b3c5c8811d01ca05a2319cc71010a0f0431687810dc2018cb1f8633052e08ac0634aa98d3a2142319c78107161ae40278a750c66524a553cae11bd9055e570815695432a0c5538aa082d31b440b44aa78da22a9608e816894eb4bec057462d852e0e2c3c0864518e20ca41a8835f0d1e018c042862d18ce0a5c3c0865a8c5b06ec14b838b0f022a4c3168cfb0e9619a4366866314e92a6e06e89ae94eb14a40ca8549120a23a437cc11d18ed18b621d84412075152607080dd11c10216638822b052e1e040318c7101922a6c31a8c9080c731c41a8878107160a5c0d783d9059e152403195a115ca00642a2862d010a0322031c5490c6a06bc1c582970f020f641678c7106be0d4437c874d0a8a150453a8c6500c51d1657087451bf5018e316852307c2046411b965700c63dac0978f0c9547) (q (ReplayFast.packedGroup 6 0xb646538bf11a8226541ec83d30e0e13bc0dd88d08d8f20343638cad1a8a20343638cad196216ac0ec89d513ca26541828d3d021e11241f0844113ce1d549d081fd13d20b640ed87ea997711242208591197532c665889e4995b329c18489948d8f20340878d470d6e19bc6538d430d8e32b46a889d5125618442e489e7134e1d9426a89ca9aa3170c4954d47901a35046a2c5bf13c935066a089e49a870c346534d418732043c35f887113aa34f63088b629a771ae436b91e09a6f265c698c5bf1321347eb17912329492d26224843b0e0e08b430e480d83b2347c0ff8b49101a286c03488c919ab16fc4694a1b99aa286c4d14cd58b823352406c1d91a3e2d2418681fd05b24f4c365869d0cd248bc44081ff0b56043c21d865b294a1d349878d311a6e34ec69583e10222136440689c69a770f842e0896101be239c08884d9101a268269bc99d0b8226c2698c6cb0d3a22040ff806900d622cc45d80df118534ae4b48d299a5226c268fcb491a3e170c2e385c913ae268c44084cf12d226c426d8d2981be23ba68fc9270b8216fc48f892d099e2204673c91b1242136c6734c23867a3eaa5a4cb491a2a31e45a48d1507ca0f842d286a90d4e308c2e38ce112de26dc215806701be23d2611c5ab07c224b448d89210b8a308c215806719cf037c46d4ce18b8e17244d44c7d87c201a42154b4996920f847dd4b4983b207fc63e94c10c12182c2d5810f089210ec1f0800f0882338467386492c5e2d24689808b00d233042e284191a523eba689d1771c19339e224801b0c6a083a670c3e107ca169435486090c16112400d820f27a60c141b64cc1935226ac3aa89ac98fb076432d4a899512252a5a3c3e1200216c47fb41d9803633046738d1319823384304860b07ca31f42da8b47021e34540ec8bb9191a347c2e38d2897732ee44974d2993d60d144cb4c7998f222da0ecc01b03b1347e1f0901d0b62409a689ccc119c218241f28c7d0b6a006c68992a69a3710ac26b806c9a2b0f941f08cf69a27043c1f283e105062eb467bc69b0b49338666083e518fa16d45a3810f0892006c67089d319ee5b2490b820f04264fe413f828313c624a44c9875f0eba173c4e489df09aa269267bc28d051218344c98929175a27842e78765134a13544e44ce784fe4a9a670c44908763384114861c99c33304087844900361834107828504fe0a0c9dd8ce1124e26444ed85c70b921d7c4eb89a309aa271a670c3e1001e00542e085bf0b86247c4968cdf8856337626d806c99ab16fc4d44cc184522d8a65dc3e50b6a0f8468095f91a2532de4f289dd1963171c4954c7d98fa1104224864d0b2210ec1f283e10cde329c16686c70b72478431f86d7056532b621d83e507c20f8c2d292c4994f112421d90ff22661a6c30a466f859219bc8994c7d88821934aef8b4704ca0ba422084490c9a164408783e507c2277489a85b917e20b3416c81e713aa31f427788712742439c2bd83d498fb112421d83e50882441436b9110968f043c22483e108822d1c63e8d130c9a164263ec3e11a021ae435b82e30d76111c22080190b62277c4f187550eba1cb44f089931a1a0f141a9919728265ad25a3c44900362d1c63e827f2c012eb65d689e098fb11245a383e10036003c00a8c7d0822369c03882852c0131f6119844908762d1c02787070c3a0f841f285a50d3619342da8c2318fa10aa646c943127e171c48c4c7d809e112400d800f002a083ca878247050a319e985806c9703320c5c0883e9847247c610c9a917e7171c4d24bb9923a1d8c4964bad93be1d8c4c94b69931226a43b189aa968f09941748b70946327a44f2875d13292036406904d0ad63daa438c9e713ca1d8c4ca44ef9396279c3b089e487d7259c3af8972864f112400d82290425043e5f98b69021e0c9c6ab8fd322e2394a193cb6909de00a41938fa910e20fac5a3865c87d70fac7e98ac91462102c7c34b4796d2013c0148fd317722d1cb648d950e0e082469e4b478052164c1f788290f7a349c6ca487196d20c9c7d4802909de3f4c5dc844908762d1c30c861b0b260fbc41488710f7a50ec6938ac9184630843834b4796d22eb4193c32718fa2da427789a6864f31f45b484ef064e3f4c1f28b470c9a16d44d285b1212245c46e84b47a11e45c46e7432796d22d1c1938c6709de2fda633c3e118ce0c9a63ec3e116d210aa193cb471772006c8e683e1021e38f45b485f7064d2d1e7e98b69021e0f847d48c7d1c7a2d1c6ab4c7d9f522da41f08c8d1b5e31f48cd4c8d96d213bca7c8fa896d33f4c0878b691c3531fe90b930e96d3050c5b44a31959228c25b4cb691f72043c1f5814f1c0d2da61f5810f1fba0274223843b07ca0f8c63f8e07195a32347c7870916d244b42924c8d821e0fac63f81511c0d31fe1f5810f07c2050c71e8c8d18fe396a646cfdd07c2043c0a18e3d08261174b4f83e1021e38f40158c5907d6027441083ed0916329c0978df294633ea45dc83eb1f720f5c5184c878036003c00a8019298531fe7038a3f1ca52ee60878e1b1772111c21d801918fe321c24591dd17e6323410b965f212d329e21d83e507c61c24a884c7f98fe323410b8bf328761f0442095611e55321e5f9821728761f0c411945b190e2ee465384ee98ff04c463f4c8d98fe32340a59070991b32345dc83e51a52) (ReplayFast.packedGroup 6 0x1d2c62083b703b2043c32e88709e1b25d4223843b07c2047418b8f0d102214943f28157032e416e26688e4a0b3085481dc22b21492abe223801902562abc0934daf9b5e1d8c3ae89eea0570ab43528d3b08760f84007808f01120d8414789051ae206c448b4ffb876e043c15686a51a76266c3ad898f0032111c0ec83571fe704ac3a24f978d721b5c02791e09ee3043c1db8f951ee2266c3ad898f0a363d8a7cac04f13293dc636b86b923c21a8c7b1c0e1131525e608783e507c20f8c3b3875d12f21a8c251851b1dfe272c35c86d7009e44b24bcc9791ba13d8622380191ec204ac8fa91029ba30764392843b07c2003c6e881d90e4a111c00c93d49ec30f8421d800f1ba352ac06b4979888e10ec28f8f61088e0f8400c8d3d0eea049c85288fd120a25740708978920b0cbc6e848fd91fa03844824f61888e10ec28f83e507c20f8c00c871b1a7a1ae43ba90f90e12049c0278c7b122204744c04f39821e0edc4cb8f330a3626dc79c8f4f81ba23d279cc6a5141d0d5e35286dd06ae1c8279ac44900360d841094f339dfe273435c86d71e12013c8f086a30d4a3cc64db80e112dd3cbe1f283e12a393cb64e58f098ece2792780c5cd12493bfe77f89d10eba273277fc7670ebe27b277dc9e90ebe272a54fc66f0e110fae34c86b707ca0f841f1870923c22a7c36e83eb1f560cac4be875f130d3b8e06f84d911e53b761ca863523ed3b2e00a8441015202ac31a87f695170f941f08a8a9d6b0f94afd4e9b93ca27a43aa89e69cd31d6c4f24e67888e1a743314e618892006c6a34387889211041c3926e9caf006c8e64e2b8876003c044828b011d380e1468e029c4b1124a834e238876003c0474aaf8a82440a3a2c3e101ae16043a243b7876e2abc702c28d0892006c701c283041d355e1f28d56955f076432e83b68c1331e446543b791a20f941db8aaf051632ec2dc81d91c062774224801b1c0a58bc30491de9c0b354465889d50d362142701c28b0cb92abe0ec8aaf1c030a5c32e4aaf8892006c55783b703b210ec1f0800f1282023c7128e1d1ffe087c7f94bdb925e26ac2e789d8877f25044ea85fb13cd0ede5ed81d9088e10ec1f0800f1c02023c1db8297077e0a445de8bf110a243fc34e8525056d2fc65f889d4876f38045ed84490036380c7028e07076e083a703c3e5059a0c142dc8cb69c0b076432e4e0391020c2487f836b070a0f621a9c10f0892006c1078213076e18d41a983091bf138065ed8019088e0d4409583e104561d125edc1d9088e10ec1f08019078a06bc0dd812717b60d7c29180d7017a19742158da7134d2f6e21d800f011e0064223812707c2380406bcbdb01ad380621d84470892006c2918353042537ee224801b045a084a6fccdf91bf627443aa89ce9bf71d6c3b089ee9bf327ac4f68757139937de1a782128df324244be86f911d937b6131820e929f1a8c25149499292237c06f894e9bb70f942de4dd1823a3c026e7cdcf13de1d7c4e74dcf8eca1d644e847eb8fd627ac3b389ce99ef112421d83e507c233dc30a4db5899226d26d7c9ed0eb227aa6cdc10f1332265c3aa876113361fdc4c74d719ae23fcc1d28f5c9ae30e7c1d08f509adf0f4c6a3c35306be084a6a2c92b060a2652406c761131d1fae3b1876513991b1e47a876311c91986224801b2be20f4c304c385042907660ec83e50d8e1fac330880d0c1a18c43048d450b9a172c4a1c9a5226a247a318c3e507c2277c4a185b5226a18c4496895704ce3e6a6a2c7eb101a183402786c703b20f9430485cd1a8a1ae43838d471aaf18bc2da4d4788760f840078929127e07fc689806901153516027810f195a1d745f78d451252351ca52865a9a8f0c149e94d4587ca1aec2dc870719770b3486f4cad87ca278c89a893097df0f945f789928c131824027810f07ca274c35d85b50b7218bc38382cd05b2276c1e9875d1321203633087eb0d8e076408783e507c220340f68cad0b6a16e43178cbb1a8633042158d450b9a27643aa89da9a8b0b64166810f001e00544f589ed0eb21d5c4cb89cd07b206ec93d4d438b9e17444eb4cbb8892006c1f281d90d8e1fac330880d195a16d4318860b041d32b60f6810f07c2003c00a89df175a27842e887550ec226944f189c90716135c21584c911e201b44d981bb07b2037c17e896a901b19843f586c703b2043c40689df175a278449487550ec20c144f189c9228606ec465480d87ca20342da4ca787ca274c89a8926901b0f9489a862f125a24bc3aa89308cc31fac0ec810f07ca220440685b5226a16e42de862f220e0b3416c90ff22661a743308ca707b2438465d8cad123603844904cad8b9e32b44d589711a8326e426d80df11ed32ee4d880e112d132b62e78cbb195a1d5c69ec9bb01c225ca65dc3e1133a14547df4cad89aa136c4b388ed01be26ba653c999123a26444cd85cf0eae262426a898e8cc3043c1f08ca70cc225641358f9a8cc3043c3b2875913a2276c26a85cf0cc1329e49787591261308e1f08faa901b220435b87eb009e1b1c1f0896b101a183434c8707127e20f46118992901b2204363896b021e278465389e30eae2032653c6c713c21fac224843b194e264c2a1861d00c6232a653c88112d6043c3b2880d9392136426588f101be26ca3f5c10f19761b1c0ec83e513ba44d42dc82d5059a))) (q (ReplayFast.packedGroup 6 0x6d40d683d31226049c29180890a260fac4c1811d154d0fae224801b0dc60d44b1f820e854b0adc087872b07d637e474d87ed0eaa265c4b382a505d706ec46942a5821e1d544d782a5070a25bc50783d8854b043c3aa896f0d9e1ac42248447003600644c1837d135e04ac152892d060a0ecc10a42a5866e0a941758a8912ae074c50783d90712244c18b811d101e3b643f7819701c203a447a89b70976270a544c3b3141f0c1c44f496787d60adc08787ed0eaa265c3958e9b1bf2112400d82fd12ce0ecc4bc8214935f0a5c469497985fa0e141a783d492cf0bf408787550892111c00d8019032a06cc0dc8913024e23d4072896713060e141a78e0307a5259e367833b062e047455288110a6e1f944e181570a2a12d44db49059372037447b45e78892111c16e83850bcd1fb615b8999021e0fac3958e9b1bf224143f68966920b24144f083eb13d6171c4974967856e266408783eb0e563a6c182829303f924161f582b71332043c3958e9b1bf20f942dc87ed91aa0b64166829703760f621f5c72b07d61fb447ec2ad12091fb608787ed11fa132c4da8ee312d9250e06f88f291fb279c3ab89ca8fdb23f43f684db099e23dc44089b901be25c23f6cd1511fa1fb44d548fd9a2a013c1f5872b021e1d5c47e89c7120a136468a8969099634a247ec10f0eae23f426d84d5099e23b444089af01be259a47ec10f0eae0fac47e894312f22aa44d7497989960f942e78921226a17044d949439342132c4ce48fd821e1d5c0ec83e911fa2682482c6b70892111c34f91e10dce0d3ca6448fd83b20fa426c888111ce037c4b043eb8e560adc0ec810f07d6132c4c58d1509aa26441f48988856f07640878399056e1cac3ac83eb1b5e13542658d15135626e41f489d8856f0adc47e89eb021e0e644828b69128617445dc494393d6043c5b483e5226a243e2e28bac920b0adc47e89eb021e0e6443889ef1aae2eb42e38bb918fa235247ecd15056e22044b887ed1356133c6a047ed93b2076420883e913721a743658bda8fd722044b64775935a276c1f489ba8e13182c54546eb87ca250a0eac449003653aa0e8c1d10c5e18d45d681d7151107460e8810f10e20f942db8bad03ae07545448bb9072a535c13f852904c602440b587ed06291b1e1cb94f4876f27541f489b4856f0adc440810f0ec60e640ec87eb1b5e2abc57083b70a9226dc06e86c7141e1aa44eb83e909ae2da22a4c3e107c61aac25143b7821e1fac6d78aaf07320764223843b07ca0f8400783e30a4a1aac87c89830b0215cc26684c911ea2da40d18ed9223604740448913031602c43f942b7821e1d941db82b7072213644b380e1135d0ede3b183990fd625bc06d80e10d8e13344db43918a92258c06d88e886af26d4070896c856f132c73341d9821e0edc1ab82b7072207641f586eb099634f2375c10f03b21bac1c8875912e21c2406d88f68e130d5c08782b703b20edc26c83ea8dd70d5c1c883b712be036c07088e509a6262a1f5cdcf133626643ab898e83b30e4415b8357076e0764087844708763744375851f09a61c241f5895f01b623923a2cefb13291c260278efb1f291bae6e883570d6e0f941f18a9f0e8a374428d835709b21a641c883b703b2043c223843b07c2003c00c87210dba04ac3848089153a1bac6b880b50ae6062a3a2c5811ba11c26570927c8dd70064223812707c22a7447e890512ba036c47142b786ae22041db86eb056e257c4cc835703b2043c1f283e107c61c24b5b836721f21a747b146eb86ae1a64337c66f1a750ade1ab81d9088e10ec1f086eb09a6149415b839106ae1bac269897101c226e2375c6eb06ae1c240ec83e1056f0adc7e14709888e10ec29184cb0a490ade08786ed068e0e441db81d907c240847b0836d056e3dac11883a521ed1bae1c888f701b625c21c8c88106af0edc08783570dd60e44438890f0fd600642238ff287231bac1ab874513061c2400c84470256043c1f08f330eea244c08e8c7b1a760e443528c408e8b1bac384874512f20ab43528d3a8e8b1bac0878019088e0d5c09583b710e21fac48787448dd71c2400c844706ae04ac1db81d9021e0f941f08997156621c44cc8b8d1f86355c37586ed0ec22eb44c78f0d12020e5c2a0874d0cd2167c69b4ab3876e265c3848f951a761a844c885cd0b7e2fba384c019088e0d5c09583b707c21c244ca890f01ae0edc3848ab312be265c087899b0eaa3dc44cc4ab3821e0edc3848995121e265c4cd87551ff62662487c1d90876003c047910d01111c2608783b7101a00642238357025607641f080151b5e243c3ae898713d20cbc0278fc31dfe1c2448289170ae6160432e96930ca64c940c5470987ca0f841f1870915661aec4ed85bf13c53bfe4bc810f0eba0064223835702560f8481580d6921f043c6d783b7101a0d5c48783911e6a31061f083e3129e3cc2487c1d90e4a0e4679c851b1e610d5e1db81d9021e0e444068c411b5e1b741ab890f12f23cc2620c10f076e0e4440681d9132e266c3aa89990dba0d5c4878f6312bd203677f903c87230edc08783e507c643e4881839118821fac4cb880d133131060ec844708760f8400780190d46147c3928359011e035c8fa82b687230f8c1f290f908760f840078aaf214a0e4438d8359011e035a1c8caaf214a112400d86e30722) (q (ReplayFast.packedGroup 6 0x80a2f1c27d2c6d172634c883c8a83313451144f18716354a042c6e9010909fe13f8edc87d7003494b437b88d222821bcc43d267d0d5e21492ba86a7115486d434f889e587218bc195283d0a3623584f08507107c2f141d1ab0a4892072c085056e266415289ef03b2099413c80e513cd06b61f2913482af021446a40e587161ae41f0801b002a0a5c14182930c5e07ac0728da7085626aa072c00f002a319a042c157021e06b40e884ef010a0a5c1464085810a043c0d681d109de37e40ab80e50892006c1eb831706a64cb41094317821e06b40e8828d8036003c00a801911a61d84a61408582ae043c0d681d11bf213bc072844708760064146808507ae148c5cd829186a204ac08c41d1862e135c0ab80e5054a074447c829112f2036c4b94291854a03940ab834f03a223e4148837915c60f5c0ac835115ae04744c341d1869e056418b829102ae03940e883d706ae02141a88ad71166047445e435781ca055c148831703a20d5c71241d195220f84007801503a10d3e1a78aaf069e0c5c148815701ca0a940ec891706f20f5c1bd8a25054a055c07283d7001e572c06488d686f709bc0c1917f0b0d0d3e148815701ca0a940ec800f069e245c1c4837917060f5c0c4818d04de572c2b9811886f30a5c46b434f862e0a440ab80e507c2003c00a8a9103a20d3c1ab909c83a30a5c0e84291862e055c07282a5002a27a425e837b0d5e27041f582650b9225b44bc8981155e0a9c26b88f305f6039c08e89110fee150431096870122462c129829112aa24ac0e98378823b065c08e8ed88b930c5c2e484d711e517262e483168c7b037c4da45c981be36d21f5c157054a06b44f4838b01ca381c1ec437b82ae0a940d689e9071603941bd83d9059a0c141f28cb10b72277a1bdc1ad11a60dec0ab83d58892006c1db437b835a055c1bd828111a50dee0d68157054a27a41c580e507b20f9484f89df060a32c218bc1ad062e0dec4f243b78516083a1bdc317134e0dec2e8892a86f7055c07282a513d20e2c15b89a7076e0dec1ea8449003621fcb0043b782ae0a944f4838b01ca0adc1ec837b8ba2351218bc1ad02ae0394152810f07ca0c5c548913513da33042e289e2862f06b418b8d5706f624b448f83b38b8a24a21bdcd571842355c2e885c913bd0d5e8a182cd0892006cb1f86350dc654b410980851d950c5e0d682a5021e27b466085d1126106e646488c107d2230a0d6c157155206b40dc89a701ca055c18482a513d20d7435b838b07aa0764132827916e22a2c1db81d88373136c26781ad0fd606b44a189b4835b055c07282a5035a06e418b868f09b6133c47c80df13750c5e184914315220a5c460829707c2003c00a8cde83a301b421541b982ae0c240dc82a5110225ca0dcc15701ca0ecc224801b0716450cb0083d4835b14340ec4157854a0adc4cd8157132a34546ab89911326170415b8157037223940d6895f1312133c0d94157856e265c08782a5133606b44af88710ec2263c0e8815716d109de0b28ed883a3135c26481b311c906b644082b7021e21c4152899b035a1aa46ab8d37175906b635c82ad23c221c46ab8bad1a6e0f849d041579aae243a072c0e511020adc0728157035a06e668a899103b2134c4c583e909b626220d6c95f11ca06b40d9c0df131506b668a89910d3a133c36589890b9e24720abc0e502ae132c0dc88810721055e07282a5088e0f8c220815705b60b4c1c58389070a179c1da89d1130e245c2a8869f096625cc4e283372ca9055e0ab80e506120f4c0d681b302ae08b432e41b381ca055c7118d152d920a9422484470876006c10983eb0a4627444a3851303c106b60ab80e506120f4c223843b035a148c224801b1bee112421d861b1c460a944f480e500320dac8818a8b1cce47d44a089d5192e17ec51341ad82ae03943228e6706ad055e0ab82a51c0a27a41dc80e50612003c00a8019035a29ac3a781b31bca43f20d9c447088205dc31e41ad8892395c13b902502af0a9470289e9078a111c00c90a5220605cc09340e5821e018c0728157035a1d8415281b3190d055e14b81bb09dd0396031810f035a1d8415282b707ca0f84438899b131e03946cd86c70c5e19343348bad0b3e34c2072c2b7035a043c3b0898f01ca0a9415b81d11335018e08781ad0ec20a9415b80631336263c0ab81d18af6440a0abc10f035a1d8415b8063131e055c0d888be82af018c0d680e5832a0064223812d056e24044ba86d1021e1d844c78b8d062e047440788110fca055c28a898b20b60dec15382a5056e266c087887101ca074407e4063821e06b43b08195054a111c00d800f002a00640d98df909de530c1c58063035e2a4c49d8909024e23b41a6834f12fa0a9c368837b14d21be4407852901fa33ec9db86351392075c4a841b3832a111c00c81b3037606e409388d1116a235c459889f069e22f244fc0e50716234415386d106760dec18b8aa5101e14a407e8cfb276e18d446581d711711fb630583da869f0fac85242eb870a0bf41a783d2835b0a9415b84490036265c4f6838b035a0bf417586451bee0f4a175c2b7132e043c4d782eb09dd06b615b8997035a26bc4b782b7132e043c27781b9113d06b615b899712de0bac0d6889e8d631a9c30e41ad821e13bc4e682b7132e0a944f6838b088e10ec0078019060e) (ReplayFast.packedGroup 6 0x13c61f296b285273cb44ca427f916a231a0e3c21b1e950386037806b01c2071c278827f0e1e2a1213fc4f100de038413f81c7194201ac22384411a76231c46b860905264654652460987ca0f8c38186090d0913c6463810f00de03840e3827f00d6234c3b388d50c461d7c03784f1194201ac4628d3b1a7a112421d83e507c6110415694c90d0a47c408c48d5821e01ac35188b491a701bc45f48c580de01ac7848f97101913c635b86b91019038607084f1116f013c46844f1803600640078015298613c445a810f00de22fc194806b07ca0f8c3818d3b0d6e235c46983770ea218bc46148b580de22fc035875f11a219867cb88d689e301bc45f806b0e1e1a64087876711a50386037806b088e00642169567255e22fc27888bb067e146c35180e11185146e00d8019001e0054a61806b088e0f941f184411a761a1446b919505263eca278c01b0032003c00a94c300d6111c1f283e308820aec35288c31a761a1428888d7232a0a4c69f42e184de38ca13dc98d0a56266a08ac115126101be0359119116a01ac13d88c30d460b84007801b002a0064317851b298601bc45b82cb0cc101be00d8019001e0054035827b11861a8c037862f0a36530c28488bb032a1d4c3bb88d705263c6427848b7916a01ac13d88c30d460b8408783d305920c2469d88d30eb6235a45ace6100d518be1f083e3094501be035827b11861a8c170843b001e0224224801b1a8e0f941f183d70c12128434282c900dd128616882dd07a10b8603582e10941182622380190dba1c040958cee8943099403581d904f218243518d3b11ae128431788c690ff39a44e548718d3234ea317c06b07c20f8c304851b129d182613d88c289e301ac08794470f12234a1c3c3e5126616d213dc27b00d60e1c278860911a1188e34c88d28c1301ac36b86b903da0f941f1804f0c5e1a14465869918f10e1e46b88d100d60f941f083870d425ac21c3c48b070e128446381d904f607b41f0800f002a346c0dc44d183b2345426a81b88943043c035875b0b92234a1c3c06b05c31e344684293918a22d213dc8b704f6234403582930f1a196a13dc8b700d611241f2801b04f644d43c68d471a3d09ee45b8933070e09ec182806b0892006c3bb8d6e84f711241f28441052609ec61e415793d2188c4ee4115924614bc47d407185c20b545b0406f85a60f42035c06b116e23440358c3b001e0054036807109ae136c0ab806f0f36355c304406f80d6003c00a8c3b00da01c4262810d022a044426d84d711aa055c3a988d110fe1e0402d806f09a221c417c86c31112222c42b84a101c225940418972894326f44e884a112120e241e88329151d1346035800f002a30ec036807109a2230a4a1c9d70b8e274a492c9250b86271a491c5290a561f54491494192b2376c4f04927925a16fc49348c58a5214ac3ea88c49277112421d962290e321c4469493793b225a41a08990916b14bc45a49338892003c00a84410032079c5a6863e90e301ac438491d87ca0f8c156956a836723940d9895e922324dc1a0893291e71adc35c87988c7b23cc31e896c921f27944ee85bf13a923061f285b8917309bc82848b38d521fa2035c8d100d6235240dc2f5145d1f561f180f909651ac6223844102e6154234ac3e507c21a1c34486910b3e275a141c2fb0d85080e17d82f3132d01be34a868912dd01ae04287530036003c00a801904061cac3ea806f00d606542c2879b099e130ca6188c3118a14ac287808310be15b2035c06f00d61f54101872b010a111c21d801b001e0054220801905061e6ca61827f099e130c28e88c3118a152c287852b1f110a0e037806b1166132406e88c280df080c1f29135009e1cac22483e1001e005422088cb118230ec03786b110360c2c32488b90c460a0c471d0490832414a40dc8cb0e560f841f188b518ee2bb446284070a6e411420f90628d631adc35847d5810a0f9489a879110361f5245eca1b194e26942e589de903702143ca8791060a080c367875307ca44d402783e10036003c00a8019085601ac02888cb11a6530c45982fb11362224448913d0f6219143ee88b511721bec46281a50cf91f7631193ce8407021445e808507ca44d410188d70ef21dfc13f87d500d70f84035427f8036003c00a8019103501ae035842a8407080c46b80850ef209fc46988bf11720dcc194834128f222ea3eac8cb11821ac62e288d28407080c46b8441002a02a4055804f0d72284461d420390fe243c22080150156076c054808507c2006c0078019040610ac02888d70ef21dfc31a88a109c2195c2fb86b103fa0b9c3ea87dd103722fca6181a911651f763ee898d1386206c4bd47dd8cfa2394471881b11e91f5604287530faa1f74405889329b6265c18a89828d63112421d83e507c643e410386b0921f021445ec78111ad0c56368837106620c52450c2b707c603e425985792b7d0ade15b808513310a9604282a513dd227e334874a90ff21fc46884490036556a43fc87f11a621c661d800f002a21c243fc8d5010a234435f83e50c9e16d4304487199ba01c241ec52d1389204622591588bcf0e2c2f3480f8bd62b423fbc0251709020e3ab80828fd728145a447e5846e505a37cc233298d1b1e18396c284ab0954625469f873258e2347c02907dd19163ab96c086bb0c241ae420383b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8c27884e309ce15e425982cf2b7913c635387e889bb0b741698b6089a30b4c2f344c1932e262c4c6899b120243cc42643e980b60f5615d89e4876f1a843f4438385920b4c1c143af84820eb601492c8875721fc4f4437d8aa212ca149c2930f3e043a1b9c3e51a86286c45e8ca7226a172c4964315862a274441e8916862b0c54484852b120d0c56297853713790bee4e888f9122e0bec9e840e187ca0f8c07042bb87ca17442e282bb12550ad615a834b12210aee89a89dc823b1e0c042806b03760e2c145835115262e0c557898511ee0474b40891484ff139c078c4470d4e198a076c6a11a75016e13f89a100b626244d380ed01e226a43b382f5021e0aec3b989ab062a0dcc40b888d11350dce1a383ac862b069c4c442f38142083a15dc989134203c44d48767021e1e6c0d389ad06ee26844d48767021e0bd4027806b07ca0f841f183af102e2234517899d0d460aec17986bd16c21c0c7cc82950b3e0df2179c815227a205c44689a9133e14ac32f86c285770edc17940f19312068407889ac8343013c0d040ed934e013c02d827f010e03b40d0c77910e20ada076c27f00b6269c0438989134226a43b382f5021e1dcc4d5837106e6226c444889310161ecc0d080ed12062f3c194834105762582076c27f1342016c4c489a7010e26a43b3810f0ee626ac1b882f51136222440580ed00d606ac18a41a180d606540d0890301da0c56a20891f04da09ac49c894d040e0c544bb4373935226ac4c482f513421d9c4ce850f145e224443183730342240c45084dc86e726841f1856d0a5222521b8c4e7131226844d48767021e1dcc4d583e507c60dc41a0833112c225dc35590f886e326844d489890ece043c3b989ab0d12239c14188930f6606a417a806b07ca0f8c9da83730756240c4a6837122d225dc2f190f90d4e0df2043c04f131226841f283e1135a1d7c1bb810f01e226a43cd82f507aa021c47384e703521a8c1d58817189e22345b082830d16167c4d14087934226b43af810f00d6111c1f283e308820fa44ce84bb0a96267c0d3852b010e3ecc4818703035632921f4c3770ea10f564d089ad01e2013c17983b70652111c21d851f067e0d0c1978961127225dc352860d0e4d0ede19482bb067e2582179c3e507c6139c3518c4f0d0a1b74197897681e31d7c0878785135603c4194834129922582078c75f021e1e144d580f1115a1ecc45388570d9e42b44ce82f3277206a41db42f385e60ede26988e681e3535432285290a56240c3ea899e80b709fc035805b01e20edc1c587771526269c0278d3b0d461a6427343b780b609fc4d089ad134e1e34087875b0b9226a21d4c06b0876003c1af871307920cb60478a1881e303c4035428185020eda078c28101e1016e4d5808500b61e044d340f187aa01aa02dc9ab010a09fc02d891f065a03c44d2432d865a26ac04283a9135a26844cf852b13561b3c042875313521e5c17c8ddb11362534444838117110cb64d589ad0d9e02143a989a1065a26941d489a90f2e0be46ed889b129a22241c0913d0e6a191429487d512050ea63c88386865b26ac04280f199c21e444d3405b935626b436780850ea609fc4d081ed060a269c02787910dd626a4344832d00b6222489e87dd0c8a253437d890280b7511c141896111ce03c402d432d935202143a9899f0a560cb4454888d288e286c01e8960865b1b3c042875300d61f741968731129a240c31085e284ff09fc4d3438384f209941ec432d870614dca69427f87d2247c19689a905f213043a987950f161dfc4c489ab135a0ddc34486c311261ecc98189a3075209fa260c3e9065a02144d5806f06fb26a448f85cd13450cb648f806b009e0f9400783e3002a1adc3c784d9097e02144738073133e26ac17b80e70d6a1a6469d8685135a1b3436e8977054e0df42608989065a0a14147894d1272074cad490aa865b02144d586b7009e0f941f186990d0a1b744bb865d0c1a1c1c49c826d065a3e62260c06b0876003c14b81bb07ae03341af808e87d30fa44d4878f245e02144d543e983da1bac35f819d010a26ac0378a1a833b07b4375806b0ea61e543c5877f131226ac4d682f50d121b3c1bb86c31112224c89e87b329aa1ccc3ee8621129a178c4818537133e130425a88e7133a067406f832928f225821d4c06f135602143ca898904d625346ed8bf284ff0ea41a28341127225843058f2e837317dc874406f8d4213c2036c33f12dd01ae13f806f037201b446188d1009e01ac3518d3b11a609fc530810e8373132c268406d891609fc0ec806d00de0fa426c866103710fa6036806f0a3612fc29e86610916234c13f81d9021e23243ba83e90eba26a229ec27f00de01ac1f186d70a791986469827f021e2974468806b0d42198228dc06d091609fc03784d109c501b603784d509ae01ac036851b0d42232228dc8d311a209fc087806b07ca0f8428d875d2d62275a28dc8d1009e01ac69d851b13b501b61f283e1001e0054215806d226a33544654623932e34dc4c885cd17dd146e46884f100d509fe037806b0f162342070c2ad0d4a1a12037c06f117e038403584470876147c351827f021e1c54380862311760cfc45b851a8d1b0cf449a462380d60384380870d0e2a0f941f182ad0d0a0b4415c40e1801e10ec04480e08c13511c361868d12c5) (ReplayFast.packedGroup 6 0x2eec15e80ed00da04cc14981190752064c1e882cf00d60c9c250852f14b201a4137818902561b748f086a117e104ae22383e30882006409595a10aa212cc18a8fb3034f05142604189857a03b40368133052604640c982d304f20b2413283a8826704641938193057a14bc035844700321e2409982af05ae0b4c13c956719420274640826514b209bc0338c692b420d8c0ad81a511b104ce08c87890d6e01b40c982bd07ca0f8c37587030dba272c4ca8981034e0cbc79f411980da064c15e80ed0a5e01ac223843b001e043c1d587450d6e1a64346838323c2133c047851f023101b619380ed00d61104027806d0d321e1437591330ca6197416682850bdd01b61938193057a03b4035843b001e01b4087880d0d1a0a5c196406d809e0c9c0c982bd01da14bc035844707ca0f8c00c82dd0e061ccc0338c1f00da038436e87010256111c1f184410a920ae427082cf227e0df2036c2dd009e0af41f2806d165a1c04896406d8a5e01ac03383e3009e0f9416e87030f1a064c15e80ed088e110403682db0312081c1c9838d2d1212cc18a81b31f660cfc0998900840f01b416c806b01da006400783e3009e0f9416e8703064e00545a694a50cc6195a0d9c4c11f6506262238019064604aa036c52f00d6019c15e80ed0fba1e341888019064e307c1f1804f07ca0b7438187530326111c00d8015088206cc25b83b705f614a42a884b10312552cad0820703d616d4310806d2d0625a406d88ee80db0d8c1cd806d1f5e159c7d8406d80da0bcc87988a30c110e6e0d3899a85e71cdc1cd83811295081e0c9806b050a081c17942fb8a5e03b415e84b700d6019c00c8327183e01440c984470faa049c2178fb300da43cc3048889112244f43d882fb0daa13049a188fe898304e476c442f888e0064093842f1db25a0c7398165121510be1b185610ad90d8e47681a3131d06ce297806b00ce0af40768019064e307c1f1804f07ca0b74381878d0ea61f740c984470882152c0d98363062906ce22384410a9600647d981b306c7062c09586dd0cd613820d9c019088e049c1b186690d4606cc439833e86c70f841f1872709460cfc26042dd8a5e0af4193819301da111c220919505ba0b8c35e806b06c6595c0c8831519990d8e208806b14321ccc05c88af186d0c9e0c9843b001e0c9c027860d011e0d8c3888713185e2d821b1c363064e013c0c982bd01da01ac087880d052e1a941eb87350e0d0d8e29783270c1a10ec02784110dd2111c22086b70f0a1bac30387070b92220408786dd06c60ccc2178fb0864f064c15e80ed09ba1ac40878a2b064e1d12358c6b70326111c388871316c2559c04e856c89bb064c15e80ed05260eac08787110e2613741648b61094238ac61742c9859209e413283d08d57174ca42419387c214bc03581930cc302f42154193857a14bc0c98b2d099e01ac0c9862f018614bc330852f01da0af4352810f0e222cb435184110d5630dc65a94f919a11a96352880c8d57112421d83e5088244148f08701021e19741d5466180d601a433046a58ea60eac027865d089210ec1f28441220a1c7416882dd07a518be399852e83270af4076852f00d61a940878193036a136c40641938a5e0f8421582bd0a5e03b435286ab032607042238019024e043c03580690186172433083ab0cba18bc9ae87070859064e087806b088e0f842208019035e1d14406804f22661bac261842b059e0b2c36e854b016e04ac0c946ab857a03b4352810f00d6111c2208699101a06bc2a8806b057a03b408786990756203414b86a307c6138425982cf05b60f4c38c865c8d4b0af4076852f00d6112400d86a50f1a1e14355873300ce030c0e087310cd21a8c387823909c21f5435892748e631a9415e852f00d61ccc033804f07ca0f8c39887030c5e4d72398c447003214bc15e86a50d561c9c37dc12b08591aae3c2804f00d60f843858b6108561af4033862f09c11a9615e80ed0a5e1aac37d86a50e2610b237dc06b07c2030c21546ab80d6111c00c95670256049c36e81af0dd60a4a352c52f00d6529c03480ed070e0f841f283e3196e1adc34c859f13aa10b42cc8c250e050af6398852f01da1ecc37d91190d4a0ab41f283e306060afc15e8a3105a21aaa37dc4d7099244643c584d5021e1bec405875d1e9d202e06e88f88fbb31f403547b38e6214bc26b84c92232239406e898a8eeb17344ed4751932e09b449647359996051c64a47318a5e135c398473387c210aa398c52f09920e421b1c33306c63eba37dc9bb136e1d744c542f38876003c04784470032049c035844900360bcc06446eb8d6e1a648f0468d86be453a199c33312ea1a344ae46ab8e06043a345c3e507c2367219fc33f065e2572036c06d132d03e61f184e1038203e4abd84b28cdf20ec3b5442f891e4a442b2842e868b3fc470840ed80d6112400d80ed0ee64eec1a2820e8cc7030c05f8a84868b183488640ed8a5e01ac63e83450cc203b45f84661801e005400c82d5009e2d3465b43458d321dc4337433d888e110439d854a856b0cf44cc82b512bd0cf61a28971067a25121a2c3451221197e9e98648864f1adc34c83e507c61a1436e8707064e0f5a08cc4490876110408c91f1150915b651e8fae8a7b0f8432883da8a5f143402d451b86a2023a13fc06b0b0a1e6c0da827e89e3)) (q (ReplayFast.packedGroup 6 0x269c03583e1001e005433486d701e227943648da70b3e24cc1c3818900e606cc0ab81db03d709f40fe415782ae25520d9c05b07c2238a0c4c3e11b4e01ac032811481e30aec4d3408f934e016c1f080f119fe023c1f2800f002a0aec0f581891b4e3d9c4f281110d3a01cc8f091350366277487485c113a907ae02d83e101e233fc04783e509960dcc35390e9036647820c4c05b07c203c415d8cff011e076482089e50d3a12e48f0833d208a15844e540f180d60f941f080f109a6369c0328189026616d45fc4189811e016c1f080f11b4e044468584d303124782078c3e11b4e106407841b380b60764224843b07ca0f8437f82b28267016c09981d881e30f8421d84410366016c681800f002a01cc0f6808f00d6112410181eb017a030c05b8e331ff23ac401380f10c2a4144a2886d30f7e414c85a90b7047606b432141eb87c2016c68181eb0407016c0ec83e107c61a8c251870123c107ae02d83e11ed2340c0ec843b07ca051cad2904c8367016c0ec83e107c6132c2bf84a303131a9c1b941338e7224ca047c05b07c234044d384191a09016e035805b0c5e01a4297408384fa33b2036c45d2796018e9b1840c80b7023c041850d00b6018c26a8bf080c701b403182b7010623cc04783e50f421e7436281150b7216d416a873923c104564ea8d5113b9020e08a81eb0266018c08a81a10d6e013c047806d056e1d4c36291e10d9a062404189bb136224844dc898b0d220bc40d9408381ba020a0d9c347106506260368063056e04543c78a9b010504ce3ee852e810701b403182b7022a1e3c0d0808f0ea614bc26d84c3099e23dc47688f911de23ac47486930a1e020c36788990b321bd208ac08f00d60f8429787dd0856019c0c48063011e188c29787dd022a018c03682b70f36355c0478133035224944e4413380c6080c29783e1085601440998207011e06ca103c06d00c60adc3a98347150d04ce047806d026506ce08c892c822b14bc03583e10856019c3ee808f022a062647a88ef0b9a236a099c92f040e27aa08ac52f09921f7404780dd136226dc2e6892081f3009440940edacde4dbc778408f80da018c15b83e507c234542d2852f0d4e1aa404787a109ae18f2047c52f08220f941f085a50d520f6c2c9806d00c60adc325860b056a023c425836d11ba3eba047c3e507c2169435386a91a2a14bc035842b00ce01b403182b7088e10ec1ed92fd0c1615e43cd80f906da023a042c9b70a1e27aa031c3e507c2018c04286a70b4902161f081b3010a04cc3c8852f0856018c25b81890fba1e0403684470876148c14080ed062a04540c48447036602140998781088214bc031806b096e152c14b83e50b7216d416f864b04de2b92076c189088e01b421d852301da06cc04281330a5e062422387810882018c25b854b1fbd03b60c481b3010a04cc3c8852f0fba144c0764281888e11042a5806b003206bc1e480bd062a049c81b413380c6062403680f10a5e04cc26780628367018c03681b313d607ae267852e836701b4031852f0fba24bc0d981eb040f17344ec41eb87c20f8c93341b380c601b429787dd125e0f941f0849d0b9a16944ec418980c6132429740e5a1f20852031c063031201b40728783010a06cc4f3411d992e26e428889ce81cb0624031811d01ca1df43c0810f977a04ca072c38b00da043c0d984ef06ba2144072889e83673804035411d80c601b408e83c9078a021432e89e6823b01ac2238019035e049c036843b037614740d9852e80c70624036806b088e064c08e80630c5a33dc21d806d0312111c0358193023a018c3168019035e049c0dd851d0a5e13bc08783c9036710b403583e10cc1018e03581b50876064c224861b0c3a1e042a180631209064e035844908760a5c145861a823b0624036844908760d7429787dd023a08bc0c9861a823b06241ae806d023a064e3c08d57010a24bc4f585c713c104760c4835d071601b422484470876186c08e851d088e0f9400c8cb70b720b3414883d0823b1e0c08e83d6831301b403582a503121e4c3ca852f18fa0e1c65b41898a5e01ac1f08189031f019c215418980da111c21d851d07c2063c0c4842a831f01b4223843b0a3a064c9ae806b054a1e5c14b804f089207ac0c791e10dce01b4035844908760d440d98a190fd218720c7c1eb031e0e42047c43b001e023c54241eb80d601b41528447087614740c98797052e112400781eb0d520bf4103835b011e187450c420780d60a943cb8297088e0f8c22083d105b60e242a8962083d701b41528447087614740c9879707c21ab40f58a8507b601b4356843b001e182c04741eb80da111c21d851d03260a943cb86ad09c2164c333806b052e1f74027841108820f0c1038a190192192ca4781eb0142154442588dd068907ae00d8015088202bc0f593010fa9081e03686ad036637ec5de419380da0a9439981890d8a104403682a50e661e44035819306121adc224844709a20f4467b8a1903661b9c52291e0836710ec007851a832701b4035844908760a2c05f80b90c362a2c1df88af1c2d0626152806b088e006405e83c9035e049c216413387ca243c89a8bf082570abc36e86ea822b03b408a8119928617342e189de81db271c78089cc80db0af4076806b0892006c036813305260a0415e80ed00da04cc14984490036) (q (ReplayFast.packedGroup 6 0x1c407289c900de016c0ec870b088e0f842208b611a761af48ca89e3137e14ac68640e5810a01c402d81d90f162772038c06f00b6076403888c081bf01bc02d81d901be1e3403880e5035a445c5f840e580b6076406f878d010a277206fc06f00ca016c0ec806b032603943c080df272e32da06fc0e500de016c0ec878101be1ae4032806b07ca003c00a80190b6a2d3439c82df05aa0b348f0819d13f20e42072c06500d60f840c7806f00b607641f280e50b6a192c1c340e581ca021447880db12d5039603781930bee021402d81d90ea601ac1f282fd01be192c3ca85b513be27844f188f113921a2436782831112222c89e88570c8a1bdc4868329071206bc1e840df85fa112421d861b06b624ea037c06500d60f941f0842b00ce01bc79790e9072101be087806500d60f84037842b00ce1aec02780df01ca080c1c840e5821e01bc35d80df1bb6112400d91e501c1037e042810f00ca1f7402d83e100de10ac0ec83e50b6a193c04380df01ca055c4a040e581ca021408780650fba016c1f0806f085607641f285b50c9e021c3108d571bb61d4c34a81191152223436182f50c45046602d81d90ea604644ad894b06ee4ef208cc05b03b21d4c08e86cf279d0396042810f00ca1f7402d83e100de10ac0ec83e50b6a193c0438ddb01c9037e06f806500d60f84087806f0856019c028800f003200545a682d900b607641f285b50c9e18846ab8ddb0fba1d4c3ca8119125a27ac47a89cd13da255c17b86cf279e22a43eb93d1122606bc3198aa2823301943ee811913b21734497411980ca01ac1f0842b00ce016c0ec87dd0ea61a2408c86c305060be446d4119821e016c0ec879500de376c032808500d60f8421583e50b6a019c02886211aae04643ba8cac823322443d88889227a016c0ec87530d9e4ef49e782c1058a254446f81a5020d037e087806f1bb6019404287dd00b607641f285b50c9e07545de86311232173449e408780ca104402d806b07c23fdc7fc845d08fa20fc41585271d3a02dc0588f5102863872037c05b07c2043c032806b010a1044043893f051e01bc7fb8ff908ba333c23e8d97107e20ac293840d1d3a0004058840b1c3901be04289df00de2784344810f010e01943ee892905f21abc02d83e1082207643a984470876037c1cc87950f0227244f185230a26410c8268d0708ba11f4422883f0ffa20ac138840d0d86074c1c080411011037e042806f00d6043c043893f051e01943ee8929132609ac4a980df0c6a195a06fc085132627844ef806500b607644f1879b06ee135c47881a3068e4eca037c10f010a01943ee892900de0462043c05b07c23f0c02781d900d611241f2801b07c6085c5de89d30bf6083c65e89e1050a1c0c06f40858312021c04285ab00ca06843ee860b19190686032806b16c632c41439396833b112421d86a30d4e18520c4cbbd010d055e497826b13310476498826b13350216042808681bf016c1f08f9b04363eaa043c5ab00ca04643ee8926810b085c02d81d90892111c21d83e507c2021c0f68bbd01be047430d940f0a7a2d1c3a88795139a16943539367010a3efa08ec08703da01bc65840df8b8e021a047c05b03b21c4c1f08ce919d62d82043c06500d60f941f087dd0856019c46d85a50d4e1aa449080df12350196047805b03b2055c032811d0f221e3c043411d811e0f9408e913503da22f4037811d011e055c4d4805b03b206740ab89a9023a07b404783e5226a22f41f087ed11662584177893913560d2c3448065135a1b3c035829500b607643a9827f0d86222c42b94430dee06e4273406582ae023c08e806b052a016c0ec87810ef21dfc1b8806503fd055e04783e5023a44d40f6815700b6076403583e107c6369c20c806503121e043bc877f0ee622f427387ed0d4e22cc87c82b506ca40720c4c08f00d6047414a83e5226a11242208189061a068432f86568343068402d81d9011e06243c28449088e013c1f081570832340436291e10dce1e4408e843b0c3a06cc1aa94c88367016c1f08d0107ca44d40f681b30fd640720d9c9370b8227844b5834117dd068668a818987c2047404781ed07ca44d445e805b00d6369c032829509e2076208ec11d034206240d985d119c2277a0d9c3b31259068602d81d9011e06241b9948f0c962ef20c4c08f00b607643a9891f135233842e689a51346376c6ab948f129a26b4310864b07021a2c79789ab12c24ef464288a8823b023c02d81d90f2206843c7808700b60764047878f0f0a055c223843b07c2003c00a8da7083201cc26992fd023a410a0abc05b07c23ef2078c6c523c10396496895704d6265a047c9a707aa09f404789a700b607640358449088e0f84007801500321adc36286c909b212fc3bd878723c2369c1c389330dce01cc0d9815703b6178c1c687da811f023c02d81d9040e09f407883e90d8a4784072873d0bce1e72072c3e5011e081c13e805b03b20fa436291e1026616d44d381b30892006c1f1818901ca055a0c4c08f040e09f402d81d907d21b241f089a71b4e01ac007801503124c2c0f58072831309f4047820700b607641f486c523c20f9407881330b6a0f844d38da7001e00540ed807319ee167c0c4427d934e016c1f08cff0832340a103c6bd159503c64d380f123c21bac350837281e3016c0ec83e516c2) (ReplayFast.packedGroup 6 0x7960eb845d03ca3a1473c82a9038e2f2474142a988ba39e4209822f0bd600aca9a85932561080e1018285983a06260c48f468507123c015841f2719080e1018f3c84ab3d4c0eb8254840f29fc7ad42038406075c065820704a60a0c04ec00f1e8e0a142318453013a3d2c1528c9f1ebe071c37982a908224284a2285930d4e27ec3018f7d22b62114a39847f1eee155c28095d725ed0aa600786f308c6114c23e884110a6451497686031d563ddc2c984350ab259a4a1542a58832118c229847d1082451479f81c70de6180c2c991fc850b075c73d8e7f1cee3a0c0e39419001e1bcc2298853228a3aac30184350b264bb4a158e810916156428b42839e8e0a0c14a8f67083e118c142847c852b3cfc7a584190de6071c231847d10824514a7d86028507075c73d8e7908ba0a0a129c2950522326c7bd8f5f04a63dd2148c291052b075c73d8e7f1cee3a14741935f2b9d094e1298f78852710647a3888f108220849488f408523223c41f90b516863d32145c1d71ce50a1642088212afd0a0e20996a68407075c06582030503597476c81d7050209fc0a08f5e84ff3b640a08ed9050600fc2f88a6f08324e740318edb047609fa141c1411ced0a06b2e8ed903ae3dd473f803f14de10649ce806302ca08ec2d596a51f1109fe2d5954e84f7179413d427d8de61664af98cda84f7192c1bd420383ae081c1018f5304ab3d6cb3a8e74840755f40eb820319363dec7af8f751ef239ec129d5cf04361ffa101ced900fa0f7c10184ed04a659d473b95e31d05094e0a08f64840f075cb2e80ca840739fc24c8f8c83d72b3c7a641e98dca084a0f2ce771eca3d745a188472ac5075e86e81e903ae114c0f281d921b1075e0f4861f03ca07a402d8d7703ae09ba0f4c1e521d607a42fb826f1e8107a60f281e900624a5c12a8f791f26195c2dd925083d3078c50f8c1f1ed9079605881e380b635d20efc5ab243d0766115964883af09741f58a3483ab17ac53841b98d7648320d9c231041506b623884f50ae651620c7ce810abe3a1a07ec00f0072106c41f8843257e06b43dd844308e218e436b805503da0a6c3bb830080af2b64537837f199e16cc01c8a7f110e210c3dd88450f561acc20d8015048607d43fa805701fa176202dc18f04ca3d0c01c8c8f192606e46fa8a7f00b639cc56c9483199e075c0d1c1f50029016e7a18039037237d453f8f4d26b6085c64a81a3031e027402d825308ea3d2c10f96910be247340d98f3f0b1e193ca8d8649220614fcab241b99926323c0c782651e8606e431081d51ce62b6466781d7002a07d4011948483ab43740c741b9807229fc7a641b3abbe333a0d6c039216a20aca1c92b52a2506a639f8acc83473d0c8b88f40834313d49c0419d8c964dfa0c9c09f0815063e7a18a291e79062609d8ed880b7003c228928316d6094c23a9615202e2f1436c911726420b7c16682d90a06016a072c4e701ca13920abc0b91af23602099c31d2b1d04ae12e8cf10be2225c009903e823b0aa415587a282330d8415c411583be445a087c00f071d03c638895cd042e2ac2072c6a70909038611590d881bf02cc875408f891651ba043c41f1a9d021627d950081070bfc9a34071997654b200ec00f03c607a400e406f801e0e540f2406b801e407cb33874c80c71174031888e80cf1a6c24f946e80cb316c88b8bf880b7063453a401b987216646c3401594de5aac9ce80e90029006618e9559042900561bf9200801f016c0ec806500de003c3c284cf1a2a006a007c0150d0e00642fb8eb5001d006e00a801b13b21a5c4dc401b802a1a4c34889b080330054343806f0d6e019402d81d9184a478400c89d51d6a1bfc26789e70d2626d200cc01500de019434b84cf13690056037805b03b2005400c87890f0a265200cc06f00ca016c0ec801900361df426788fd0721006e00a8999003601bc35b806500b60764223843b07ca0f841f184cf09aa1b14261851d1316263c3ce898d0906143c87c86b50926410c6848d0712ea21248f086d10f6a04cc2d785b51325006e037806500b60764223843b07c2110426a87910ef2263c4cc84cf098614744c5827b0a96143c82b401980de136c0324015802a01bc095806500d6112400d806700d20062033c06f00b607643b88785070e0e6408a806f0d3204ac35b805b03b23ad437f808f0c2203841994015802a0c0c037400f80ca01ac63e800f022900660418214802b0e64037806500d600543ee84cf00ce01c4147801919cd019e037805b03b211242238779009e1adc362917923c10066032806f00d6133c399806707320f9403880190b5616f44a4826b010d01c602d83e1056a3eaa00cc06500de133c035805b0e66019c3848d2b0b8627844b58341184500560378065099e136c31e400f80de1adc02d81d907ca003c00a8019070e2d342da82d50e7203c2037c06501ca01c406f805b03b2043c3cc808508761124037861509921aeca47873909ae247431e410f810a01bc02d81d907ca192c2da40e5810a01c406f805b03b21e846ab879a810b01c406f808500ca016c0ec875300d60f844ef89e113261a2417a80e5139210ac361805100ce224447887b103524f4433e890d114226fa072c08500ca135c47884c901ba26ca038c0df00de021404780711326039415682af12d60cac4bf40e5810a)))) (q (q (ReplayFast.packedGroup 6 0xf9617780ed2422359a177ca2900fa117416b847d107e17dc076921104ca0f7c1778d5b234e3b7c059826f001236ac8b384f3281636b2177c45d08fa20fc41590b5007e0aa499d8d61253a056425295c5081236aa16bc0ed2422115c22e8c2505de10bcb138553042e10d46b98c8b1cde00e42c092290956110c22584f7244607cc99986a105ae496c79b85890b1a08ec1f24435a5ca10be17780ed242210bc6b991711e2110be17780ed2422099421581ff1ace00e48b881f300464c7402a8b111e261eec32581e510863c54787855f23750bbe17792e52c5204e47da42ef81da4844177838d9f8645c46c842ef81da4844215826503fe0e348b881f3141202cc1778e8c871b03b4908838d05de356a1c6cb3f1b950ab6076956122960ab2177c22f25be00342f58b8083ab17aca6281d4855b4b7c006801f045e17aca2b838d242d03b60768eef085e0ab4b3682ef00b6200c0768e92885f0bbc02d80ed07274bac6c642ef855a478c156924b01da36345148fa0855b03b41568fbe81db03b4177842f00b64c541c993a51acd0e4e1c9842f85de492c07642ef855a04ec77440ed81da04ec77240ed855a1174447883f216a20ac21a842f02763ba422991e300b60534773822b2d36399401f9333273a149c07682ef1de910d6b2e842f945204ec6b34393826a016a156c45d0056518c156842f22e236347498a1f1fc10ab621782ad00b61174777839319b510be1568a3f00b50ab6ae282ac883753cc94842ada2e20ab2205c42b14110ab620582ad1ddd102e205813b25323f82205c2ad1b1910268fc8dac87d308bc2f583eb2ca1006e5248a0903e6006a135c03f07ce10ac1ed81ff1b22360c2cc93af00c62f1c586826b0b5619745d18791161d06a623881a887cb416432443e39aba09bc6cb431b8bee0c6c7df43e18de63b1c75543d588a60aca1e8c50119710f0e23a82b48757113c1d543bf89f6203a1dbc5eb045a522a1bdc37b1b0d0eceada9324875713d415a43a988ae17c41524315862a55821d0c22b140d0e6e22b8d108727211c91c42ff85fe3ea41d08f98872313d42398202871f1d6453e438d8e3a08dc9fe801f28ad0e2e22b871d22990e2699d90b702b208ec1bec60f0259095e818821304b6095c1be4387826a378a1c1c45d07be3864ad88de287030acc7d9437da61649a21b9c14d007e314c51f83731dd10d7605f835c86f73a3405c8f9a86c7053409a836306ca307c1b9cc1d1f550dc660f8e9486cb307474543639cca307c774435d846228da1aaca3f1f850d2e74b8c1f1f850d1e1f38599067f0f6c2158a48867b2cec06590ea866730746c2432d8d661ad4204432b88e217e48ca4327820654da18fcd652826373218dc26f0826363474980250d550c66005934a85f311c415582f8862b00e420993a28623164c186c4590bd643120f5cfe31f4207ac74942ff873a593217dc25d041d0be623885910636080a17bc6e921810bd66e9803f2ce24afc2388e1485e701f49ab428188e20a0202dc05b1e85078e0148804813b13acaaf405b813a016c0f18df5243627fa178cb5304662a12177c23b0b565a9216ec159047648fa007c00f18c50b5e0078bea859f003c59440fb801e03ea164c00f14d9077600781dc858b003c80b42bd801e4bc215dc00f1a390ae6007853a856f003ca3342b5801e471a159c00f25d90abe007916e8557003c36c42a5801e4e9a140c00f2631095600790be84a7003c8644203801e11320e3c31904b208420c9c00f045a2f2c2f28475202e0974a86903129de0c7c0e7858f0d0a192427e806a8247003c2f2804508ea405c12e8cf1024646c42c786430c92192c1cb854500d5016e02d8203038e431c7a041578b26237202dc05b0406064c0ab82531ed9055e02d81571aee064c140820304aa3dbc32685e52af205447b541578826080c140815705171c7414841578406064c1408157017200a4119828b0c9a075c0a88e7e85273e447c7428b8406064c1408157017200a4209845d2a864e342c9828b2b3e59d4743946d1cfd055e02d81570c9a1794abc81511af9064e7a582810406106422e81930e3a0a447a8809f1fe90a4614882172cbd0a468e488412ac1064e7a08029032605447ab4203813a37d20abc05b02ae080c6c0428b891e3e32142c48f27190a0604e8df504ff053c79f4255817259d473c42539afe081e05c961883cb003c61641d78bca104c22e95612a6a20fc2c99287257d071e04e8f3d1bea3d0404f965e813b027422b81e523ce078a04ec1e5038e49240f281c721b208ac0eb8f53038e078c12a8281055602720ebc1e5038e436411581c70516078c15581d71e8e0a9479e41d78556081c0e381e303ae3e2c7ac809d04fd081e145803f040e094c2fb829084a7078c01681e5252e094c7ac41c78516118c0f1802d03ca071c62a829305090a5632787de850b3d9cae18f78838f0a14155828b08c60a547a98f671ebe3dd47bc81c704f90a5679e82ab05160a547a342558556094c12a42ada8065582155c1e3005a079494b4203acea35620f2c1e5017e078a0f2cf3d0406075c065802d296a0792154c241275d079610181d70196486c7a18f41001e075c10181e505160aa422b85f1274e104c7a58f492d2e1664ae042a9819600b4117820a83d72d0c423956083cb07940f584131e81) (q (ReplayFast.packedGroup 6 0x6e20c82ad012a006c17781a30036015410280ed1ad6016c6c19171263e4002076c2ad00aa03b40d1838081db006c04a80ed040b0ab402a84fb069e006c7d282ad034609acb1392230b26016c2a9821700364bac44782051b3d068e00d8095055a0bbc00d8095055a015427d845708ba068c16b82bd058a3a8c6ae8e9d1bfa0c547d48e750abe160423d851f1082122c57a42d78346006c04a80ed87c603b404a801b05ae015422e8d6b2b863a7200dc01b005a4b7c156801b2c4a10bc04a83f0803710bc1d482ad00aa13ec22b801b06c6016c0ff83931bfa196a1c9c42b055a1174588839303e616c46c38145179a31746c2948f09161f921b1c2ad1ad60d8a00dc42f0752015420d8d6b003607fc215916c885f0ab402a84fb085e0d3e24d834e885f0ea4156842f00aa589491181ff09f6195c21d8c3923120fd46928b1909ae037454b443b855a015421796250752488c2c98553042e13ec22b888f1082451497f85ff0c060e4c2ed86e923125664101442f84d6486c15643a987520254156842f005a4844b12805b07e24ff40a28e8a87e33a5c22e83f0885f0ea4156805509f6115c2178d6b058a016c975801a885f0ea404a83328837025422e838d07e3570c74643a9855a486c0d1c2ad00aa43ac27d845703460f0c06541a3855a48ac02a40958346597415680550122068c04a8380872707cc6c9438188ae08bc1c0836389f608bc164916327ae11da04ac1a32cba0d8c0d18055055a00fc22e809108ae08bc04a8381819602321b1d2e50345025627d92cf08ae179410182bd045e4b7c5619163003e003439494ef02b206c431b80950a3e4c343e590b50916164c410883f07e23f1c5468fc083470ab40d1921100b60d8c7d2803f266659c47f682ad07523f9a1b1c363055a01540d1921100b600fcb388a7f08ae1174ae1844705663f021b1c2ad2436068a135c2ad00aa13ec1b141a381220ab402a84fb14de0564093800b266a032c0d1826b2456361a1b2c82f0a5635821b1d0eb2452032a18dc0d502590ab620c831b055a01547498d6b00b60d8c05c839286c70ab418d8e9306c63efc8b8826f143e36321b1c055055a0c6c7498d6b00b64bacb368d8c86370c6c156845d06ca0d8c1a5929900b64db44208821143e0dca1b1c36500aa17dc447884110420dcc6b5836300b50dce9488e8c86cb01541998d6b00b64e9451f8d8686673a348b88d5a86370ab418d805506660d560a3805a868f4e9402d43339ad6478c74b8d5b251a28a4744431b80aa0ab418d805b029a17dc1aa92eb068e195c1998365016210a45264355967601721a3c3470c3e015418d805b029a0d921a3c0550636016c975843a863735ac8f190eb01823a245148d5a855b0154156805b068e0c6c1aa8fe108b20dca0f5c1eb1f7d0d5601f8a7f06aa28fc7e2435588ba4db44208821007e59c402a835508b20af49488fc086e700fcb388a7f1fbe0af47f14347855a016c22e831b06e6570c7df431b88a60ab401f8a7f06363f8c156803f00b659c402a82b31fbd0c6e02d814d007e29fc02a842f029a114c01f967100aa30741c042ad807e0ab406092dd21d629fc1a3841b1fc20c6c6e6835d02a63ed220dcfe108363f0a1a3c0c121d64b741ed8a7f00c611049309505068e36b2220c88f10861eec028842b26a6292218dd261055b0ab401f8a7f08ba110418d8447ab863f1218dc441007e0ab403185ab275e08ec5378159111e20fc2fb844706364b8405e8439087e4afc324865d0f021dfc0e1444780aa1174ae18c1d02a63eaa220c1a323c611048f18d8c8883015421dcc1d02a636120d1c03f00c616ccb5586b5111e210c3dd8a7f145232bc01181a321790e261928388885f30747db42ad885e0ab4514939920324b9402a82ad14524f8c21d42ad885e00fc220844725c2478c156444794fe367a220d3331fda4a646c942ada53210e421e82ac885f10bc220803114524b7c7d2444180a20e3402a8459057a28a421dc45d1f423e6c9a88fa2885f10bc8f192e51b2110be2f8842f007e0e3444792e1017a4e74031883f087208ec2d590b5257e192499d865d0f021dfc9c5442fa5be0034a848a34855b404c7ff92912d2e296c80a40eda5d6016a02ac2ad01da117402a842f111e55c477492eb240e016a217c055085e3364076442f855a359a02ac0551dca0ab609780ed08ae016c69982ad00aa58a409c8f98855b10bc02a82ad2a2a3e6a21ac5ed180510be076805b242201546c143e5a63e3aca156c12f05590bbeb128e88855b0154076805b055a481c9728fa4855b03b402d82ad02720bba156c0ed2422015409c8f99055a0f948b88fff167e3a721f2c3e3167e3572156c05502723e640688fa501da52d4006822b2422015415685eb2a923ff46cb821306262992177d03925ba3ed216bca391d490156076805505de016c97582d707c910260f995d885df015422e82ef00b6570c0978ee880370f6c132842b03fe006c52c8d8685df28a417743e5a436359a177c2d71ace3bcc02a805b01da0bbc50f8e6485df00fc99996711de2079477a42d780aa0aa6097805a80ab28a407680552422359c90896271ab6117423e883f105642d401f82a92676358494e8159094a364c8fc8d8e80ab0b5c17783e50072117423e88430f7617dc1328ee904de009473285d300a9) (ReplayFast.packedGroup 6 0x45c47e28fc304ea546c570410980aa0084104805108ba3e6c80d838c80ab054402a812704ca0804042811b14ae04246068d8d03c2075c6c841e1889e085c32685e526fe18645b5859d0b360934953858f03f1075e10f8d852a3604dc6b34109824e015490d841b007e332c017842914ae085c042811b04ca080420c888f273a018c41f823b0b5642d40848fe108a219342f28c610c322dac32084970dae4c82084c12700aa486c20d8a57010a046c1328201043e3ec4084951b00b648e4777412782a20154042811b14ae049c6c18d8d043a08646c88d850e3a0efc60582a91acd049e10b801b243610a40178cc91f42332c0f0888f043211442f28c61107e3ec48c79273092e42d40c98ae12642049c749411ba71e364a02ac45d05f2015452b8217052200a480d82070c9a046c0a5805b03ae0842145c58526e5084610b80f71ab607ae061834a8237015417c845d0522406c103864d0052295c10b821103ae106a02ac21105f201541458a57052207ac22e841900524e34aa182170bca08641a7811b07120ccc6c6825d027e51a46b343898712037208dc88f107e20ac85a88451076210403c841907be00fc9ce933b0a4e08ec13485bf0236159428a876e8237085ca7794690392046c777438982a24b4c749434f82a23ec2145c2f900aa0844145821705220d3caa1859307120e4e0a88fe48713192ca25434f9592192c1a78fa1070305547cc434f8052085c10c81d71f62052c1c4805a852308440a88fbe8517597c1088fbf1b0e3f1c145888f029620fc02d813f216a0f242c28ee9225e05640b7933b1d190156108801b00aa05440f04055883211740f18f9b00aa3f0a145cfbf02aa3eaa108c2f904220a2c103864d08aa4a6c52b428b8422099417c845d2036223c1bd8d87107e00fc85a8a5704ea546c3d48ee926de016a103cfc3040e3642108c21105160e4c7cd428b85f208441c08a57111e21043e0801b05220a2c1a742918432223c41f882b216a211441d845508323eac6c282912a86048c37481e51d163ecc9ce96ab2676149c29682690b7e1dba1c0ca57042e45747e3828b1591084617c841908761d4c32e888f107e20ac2178fc30702597c9ce8527042e08ec2f885ab0422553cb4a443b88ba10bc7e18fa51fde0e040f1857f18e230ac2459430885f106422e901b2c5a3fd217cc0851f8a021417c83b982a23f8a17cc08508ba406c7f6828b0513053c7db41f9849a5a4417c9694821310a492781f90882011c009824d085e473408490a7051248321b9c0bb08750d2e326824d04524734b48829f0b1e0ee41e790d10c8211c4371874c84c30e5c130431fa22e1922042c08501bb050c02d4085883229fc000845d273259d400d83df010a03740a8841a81bb0f7c22e801b083259d49cc8a7f000202149ac831f01ba0d2c9ec81811b1a04fc6b3816f1b060864a8f8d84869736440c08e9681bb1174b3a9399083229fc00083df0036021406e81eb82a23e8206ec45d2cea4e6420c8a7f00024d6418f801b07be02141a58381043207ac06e8d8d1b0a04fc56a8d6681bb1174b3a9399083229fc0009359063e0e049cf884110420fb42d880b70222085c3108b510b7603744f841eb88324e7c42088212cea18841b981ea86973efc6898e8d1f8604fc56a8ee8863f406c10e962d1d1206046c14085a73e21043e09359104218842c0844704ca112418f826506f60fb4245834b010a2b821a5c26506f60d2c341444980f2406c89c837b09d23492223c581042e111c22684492436126c6c18d9118be08646c2444d87da0fbc1c0848b0b264e0c9584449869e3f0a223d01b043a0dec90d8d828883030c0889646887745f48c693cd04be11d40b7801316f10ece11483b2885f0ee408880c301c606f220dce9301723632084c265040204221f8c23327e10f96a4f8ae087c7117423e9485107e07b485a938505350ece05d92c12a8e092c009829f0156029c1e2953902de4b5a1d4c1d115c10e4e145814f1f310a2e209828a87133a2c23a85e504ba219c17d9685214a004c951438184de3a5a1b1d3ff2aa5042e089810b235d0d3e7708d13077e2b8218fd22b15c10c560c08d5485df49c4ab942dda5a6016a02ac02700a90276022809c85af0114aaf42ad8be233c444b8013009a0bec555823906a24dec0e042878f7e11c401f90b51056025c99d823b02b2190c91e91f8834748ac02d41278a0a0e22076c03f216a20ac04b82dd2675023e2b2847f108227ec5508593011d022637684a516ba14dc24587690d7e138a02ac21d26b1006e00d82ad08ae4c4c0d1808901da049c02a831f046a023405a8d5a80ab45c402a412781da015400d82ad08ae4c4c01f8a7f22e2364a076c2ad08ae081400d40558112068c076801b055a115c1438055016a504c046823520bd015614382ad003603b40d1805b0832115c9898055024e0f946af4287855a006c07681a300b6106402a812707663a32093c4fb08ae4c4c13582870f9a4cec0ac8127051f002c98b42878f7620bca4e94911b5909ae22b8205a4be4c5a044c45d2b86068c2fb80ed07b6022420c805500360ab474683b328263f12044c88f107e20ac156841900aa13ec00d8457262603b42158a6f0a4e05642d581270016082c044828f050e2ae20d1c01b24260ab2076c2ad003602560188457262d))) (q (ReplayFast.packedGroup 6 0x29bc9d796ab0a4e05641bf80e9047612942d585b301b247e4395873f1c26386c2b286ed0ed21dac2df86c10c061fbc13491fa80c7006c00a80031c2e117403195c31c19018e00d8015008638640018e17111e211441d884110a610649698dd314de5aac29b852d094a044490d84291c26022470d8585178213943bc8bc28087006c00a80031c2e223c41f882b08320154a4e8e15236a374a001c09d00b6006c00a80431c32018c70a8561254a000a021c003013a4c7c02d4003802a006c001806300863852031c0150036018c0f28e128087000c00a801b013a016c0318e1308aa10642b08481107e42d49e28dd3058a13ec020c12f1bc5000e00a801b1a92018c7098e190006385453f803f0576374a001c01b002a38642d8809d00b6018c7098c31186a106422e83df0ac259dc2408dd324362104422883f2826383441087fd10f620ac704806d02d24b2c000800300860104253953107da0a342f585930d2e165442d83b725621e94705821703e2517a04ec0150036027470c80631c2603f40f28e1481fb006c00a80fd1a9245c470681091ba6027470c80631c2630dc6198419033a48ac70d8de3151a211c60c40fd803600540848dd3013a38640318e130832049c07e8e14824f006c00a81091ba600fc0318e1308aa10642c0921b1c1a5584b4b883f216a4a746f19387091631d2084c015003604246a4809d1c32018c70981e51c2a115416284f709f230dc619841922e2383424d819d2642386cb638a8d0012007c421918d0f76349c7044109803600540318e13013a386422a82c509f6378c20c845d0b02486c7068c5d0916317c09c8e0a813b005400d809d2cea374a04ec0150036018c709809d2732352204ec5b1003600546188c35083211741ef91b50172385470485810222486c706952118ba00ac2468a7f108a20fc24584912a6a000c021804110f61eac415828d0b2a05a4965885b094a1e9427081f10d7e175a031c01b002a042404e8e1500c6049c08d8346824f018c02881090036005404e8e1508e2179420c8dd304f6386c6a78565273a45c4667883f047638342d592bf0c9211443268e0903fe031c0f982b91415046e9aa8a291c11018e00a801b1a92018c02d8109013a385451f8e0d08a204d415e8de280c7042400d8015013a385423885e5083246d46e9803f04f6386c6a78565273a018c422883f047616ac41d92bf0c9219343958e092972382ca4f813b1bc5027608485e5003600546188c35083211749cd8559108a20fc41d90b51056027470d812702363524a2a93db03de07d40f985ab0b8e12a470496150c9a374c17a933b02ce14dc3f7876d0ed2205c37883a6824f005400d84192736210c3dd811b024e352208dc11b06a9007600e8b4c8237005400d84192736210441081090a124b4c6e981d71c12046c0d141d78036005401f8419273620fc85a929d1bc620ac6b0933b0a6e056404e8e1b108a20ec2ac94b92a3e382a04ec419273620fc41590b50ab204242f2801b002a30c461a845d0ea6192c04e945527b616ac2d984a903ae07d40f98e092c2a374c17a90b700b616a42c283cf1751075e20c939b013a210c3dd8127804642f204ec1090c96179400a801b1a92049c00a801b0ab210649cd883f100e35240eb805b05ea117404e41d78ea610649cd883f105642d42ac801b002a30c461a819503ae374c99d90b71ac2149c074823b1c5a16ac2e38585175219043be8be4824f04243258419273620fc2ac85e5002a006c0f082f500b616140938a6700d22f020f0c1090c9610649cd883f100e13ac2ac845d05ad075e00a801b186e30cc96a80b70799042600a8419003638649cc8a7f273e352401f8845107e374c41d882b01724b2c70484a5021238548da847300b6159c0eb8e1b026a378c280818315e61554a5d8e0a83af006c00a8e1914fe00fc6e993991a92042470a8419273e20fc41592cb236a016c252857926c20e1a084c01b002a386420c939f2732352453f803f1082208408481a3a52238320b4c23f0e5e18aa093c64b0b0a2c7208dc0f70b3600bc2148c6108a2193401f85f7184a106400d939d00c6293411d85ab0186190417886b9042e49e436b8b6a821300bc20c939b108a1eac2ac8015003610a407b8c610b26523c0848ddf062a0d52084c429083216c453f85d5177e00d40f684cd02d103f627a84710aee52f207bc45123f90366238855508961922042d2db24f10156447883f1056211443d841908ba16c42ee8a7f25961894298957680a711542f2864d049a08a495594ef16d64574350858f039e07e200ac15100aa03f400a808501b20424029864d26b6085c01084190286053c02d8fb101ee0f141f18e928213008410480531f4103667f180538286068c570401580aa1174a5480550072008420c88430f76014c41f801502124d6c10b807907be036490487a2802b042407e805500420824174935b042e021465a8caf19663e84811844f0be214fca418ccf03de07d42d580151d1211d412e82fb038e19249e481cf00d615fc5b9410980aa0084104935b010a334c66b8fa71fc63fb410f94831f6e07bc0fa80151d3252c457040fd82a2046c084805526b6085c010808508ba52a48b88ccf1f8a3efc2d585e50c9a1154b0a861b01fa3a3208dc055004208248b88f9a8213042402a935b010a) (q (ReplayFast.packedGroup 6 0x2bf419a832f06762be45818b3105fa0462103c207057d07860f08b00857f1864888959080a703640298fc884870e5c9d541e196421d64591405381b2383c0648d890486014c7ce91831d1e078457042bd9f4608647d940538bee309402940c98192048e06c8fc88193032450f812284af117c0f1412381b20324707825702463f2a12bc14b05b907ae22f953482b7056c0af8ef0837315ac2b09076819303647e4965d037207ac06c80c91d1e016c2fb8c250bca118c15e822d1986383c12b8fbb0052107ca9a814b0b26522c7e54257842210a407b822d0bca48d412b42bd88c6016c7078277057906e62fb8c250c9a0934114969103724a9c2c781cf21a219042389539250e1b8c881870b0b4a084499042bd8296078c7e5921b1f7507ae94c81ea8573056456d42b78432078a156ce8b04323a22148c02918910a367d082191f6109de7ce82191f5907ae06c8fc9048603640f582771c1e3eec01485811f3a3a3c286846317164e3410c848b18be3eb213dc1511f9509de90d824381b23f2c0a880d91c1d08fe22f84631d7508460178429092e3182104c11127cd081e2f2847106f2080a100d59d1c6507e6333867283c3115427d82c482131164117808c81b3042413282e900a603620b4cf7f25e641fa0a0c1411bd5042606c81e1021205a40018e9103e3179412e92e31689048e23a84550bca048c12e822d17960edca868b51056e0c7a084c0031f3e02440f08003021207e40ff816702d2080406590eb03e108060b381ff09f616049e3922b28a612742158da71f5e0afc57b8349040107e6b2e8168821311542f282a5000607e40b381ff0122081c0c580cb13ea07d4084420780063f5c0fc85810006059c0ff845503c217940b482071b4e10ac5858209042e4574105800d04221c74a62948b18be148c9d0849d088616942c4823f15e21924134830115fd08fe01f8469047658fc04b8b1706ca1f32108c2171f5e0d3490b8b148413000c0b4816703fe0802103c553095618449114201a5ca08bc6d3842b15d507e600181e12cba38420eac455045e4b7c00681d483eb057c13b41f19b4e102a0f0c1e1000633d20f0c0d90b02036422a8003029e3ebcb028ae0825328d400692de824f14b46b040d981b2000c7ea410980063f5a06cc1510212000c06c81e1251a3842084c15101b204240948da70006297c09392dd03c3000c0a38f44824f08cc32685e5000638cc015848f024e10e423895390df2393437488551ca504a6326803f0bca000c9948e33082a4a44093881f088611c485a882b1c9a42dc99d8527028e4a7411d81590b5637fc6f586412486440c09440d981b2000c7cf41098bee054408440d980063f5406c92e503c103660018fd501b207860a8816881b30784001965d1b4e0c342c98fbd01b2362a0f0c0031faa192c0f0803f01220994001965d0856369c0ff81671412032c0f88faf1f7a3f746c586f1073e322458a8aff091606d40dd85c909cd07c600195cb003e003451a823b216e1f343dd8d271b1507be1d28569175107862fb810900fe000c1a241d782963d120d1cf45026a3bb2095c12b1a91049e95f8da48213046c0848126833b3ebc17f95e91ea90426084816882cf059c6c54109968a08dc0844193802204920b4c0031c21059e0f98f9e825707cc704412780063f6208dc0031d21042622c82c50bca11d412e8541168a469417d819328d2004c2c7866d0cd2141c67885450c9103f616c91172249036601292531a4d033e22c969a813b17a48964089889e0aca036c58128a5018e5708581270d015ea2c87b71a4d01560b2802301d5010e2458c5c80370c840944015a80220b2001c01b002a000c6a48039111e210c3dd94a30085000e021801b002a000c70b888f107e20ac85a88451076106402a80571c2a11c40318dd3007e29bc9d792392d56149c0ac823b1bc612942d580d90a021534395873f0aae386c03685731c2501b637681990ed5018e02a801b002a015c70a84710006307c70680630756384a031c015003602e402b8e1500aa000c447884108ba018c6f181830255018e60f8e0d005e011405c87e107be13b417985db2b9209740ac954f019e007202bc04300360054001888f107e42d49e28dd3183e383443480150036223c41f90b500864f146e9805508ea1584403845d029a13ac1c385f12b9209747058159063a14e48e1953f0e56326202ac043003600540018e17111e20fc415884510f6106422e8e1900aa590453f949d1c2a08ec0008dd3269e518c0c18e0d070621a2021c01b002a000c70b888f107e20ac422883b0832117402d80431a9200e49cc8ccf27b638642d584a500ae385408d8dd314de4ebc0ac823b23f20364709872b0e7e386c2b286ed0ed2171c011948680af006c00a80031c2e010c6a491711c1a333c2d593991c32223c41f882b083211749ed83df094e018c6e98a6f02ce14cc45585e11452006c00a80031c2e00e420c93af199e16cc2d79399186230d412180570b2e1fd2031c529100e30dc61983df08ea018c709922b0b02378c69185db27920dcc12e82ad09f200cc32481790e99018e23a8c37186611742ac84eb0be20dcc12e86490c861cac32e85390b0a05641564043803600540018e17111e20fc4158845107621048a28c31186a10640218e1900c638548da8dd3007e) (ReplayFast.packedGroup 6 0x52e41088e0a851b157c6098151051a084477742e79f42054470442a380a60a861dc8e18842308b42f592c281af4b741088e110422035c70a855f00a6386439684550ea60a84aee421180a61d4c06b8455054208447eb80531fb63f245fd948f2555084e10b86772bb9084602980d708aa084410980291fd2549ca94421388aa107c5a78a8c84233f04108821285435a343a4911d27d508461088fc484273f041098fc50e5a117c2af8fab1d1a361c01094a9182621141a683430cdd084e22a87530e3a55e4ac18233078a5a342d1869b21d90846396821083cb07947d742118186084453e40e580a63f6a06bc0e500a6035c1094223a512535cb4242138422385406195451c31035e072805301ae08441098fb302aa3f7a109c0c32a8a0ee2108c0c30ea633ec3a4911d29ae19a417c86cb0541035e13282e90ea6035a0dacc1910ba4fd2072c75304ca0ba406b80e507320bf40298383036a107c2408841108a210c3e0882110761eec1088dd31c16352470c8e151c26009461395290e5a1bc42e68768842350ec34782170b26185c374876b042205547ef872d1fc508467d9872d1f6d039613282e90ea6035c07282fc83cb05547ea40e581ca1d4c02981e50e9e1d2416c90ef0cf24e842db8ca283cb03943a9826505d2035c0da841f085611ea0dacfab1f7e055470640e580a61d4c224826505d2035c35b838301ca06d4893869921fe4b1c39182cd0cf21b7436d85b703ca084c00b86fa83cb1d4c34c87230dba44a4a6482170c261844155845b08fe21043e0943b03ca135455c41e5891a382a0dac31509aa107c1a440e580a61d4c13282e901ae532435f838320ba11fc422883b0452039437486990ed21c8c36e83351f661cb481340e580a61d4c224831509aa369c1a440d780a6039488e83c5036a079417d81b10422014c072911d078a06d40f282fb036208cc1328329032a547c029911d01ae000c0f285570dd2107c23d84bd08ba3174242844d1fd61cb45ff8bb715d22f7c2e685bf06ea120c1114221960658cc5994211aa3e0cc20dac0e5068a014c11983c5225243fc15182e704ca447419481950bee000c1c181b50362547c1c341b597522d645f48377074e20643f8822081cb039411b95392b220b22072c053042233ec19c836d06021244249831f037606bc0da82ff01ee10a4197859b189e4c8c00d80e48927019c4284491818e07fc0b38a0c8603014c67d800306020c7c0dd82ff0707157c2b28fde860311444288aa90b3a019c1fe80c709aa0e0c533421180a60ce41b6849108920c0406386b708a2084403392c71835124602990ed2d1a1d24370847725650db622882332a450d265e98ba50eb22f5219cc05306920ce417c8cfb063d0d260298339045a185cac893a1101e1d2487681bb065e0bfa19cc339045a014c30b869b0b4a44cc2c6858b059a0b2c6f6433980a608cc1e2861727421d24876888106d90cd619c8b3d066a2d0219cc34906722dfa246cb9d066a2e3a0f2c1e5091a1d9c3af8bfe891b07945db875b1765121623c88411042570406b447b974a2f443ae8bd488bb56240a88e5e889b2b84b0644498e9e1d2416586692265111e21c964a888315e4aeb437f895e0dfa1c1c38320c2156c831443b94ce29e43ad8a7c885f11d4942441b8886593a205c46710610dfe239837e83d3112c0f443e388aa37f211fc45d047d019e2148066879b0084b1843b188aa4412002c07b00090eae20f9644871f014caa7438d80a64ac21c4c7532d6d0ac603d82b081eb08fc831846d1d6d0076272887701ea007204cc02501310e1e5708340870715942af906a8703389c781813f20590dfe0bd924086f341a4760904b052239221b5c05b1ee50da6713836582a240b21a7d30b0d92506a1a5c11109c90d1e70f838120090d06720813b1bd10cde0a89004866741c40a88e4884af41a4724904b04ae41da07dc0fb0965036606c8333066e580c7c0415d83ea057473e42ff97ca0bfc5f3433b966a1d5c3b08b3681b303648458f86866f158c2ad8f7e866715ac7c8855f1f11088e2fb8481108221143d5883b0bae1dac36083a7102e206442787f10666088c5aa8ac701d212b2199c7c10bee0884a1d432f865e0cc65708b7c865f0c842b2855f22122a9a190c3b115c237ca18fca7914fa1d5453d431597d22f9c3ac8ba8860329041c78a7a85ff1d545f442fb85f6290217ed0351f5d0bee53c875d14f90be653d8a790ec62902091c1231f710bd682a943b1ca50bc659a8b25163d0b761cb806a85af172c5d7429385262eac5cf429385260d0419b8b9885272dec1988b86840f552ca6c854703cd05067d785ad0282392a0f8c73f0afa1e7a0f2cbe917ca1d745d44123829e054c72d40d9a12a0a4a029c0530245032604b82cb070a43ec1b6409786d60da417e90fa80ab00dc2368c270f92025a029c0d900a6081c0f28fcd08be03246c484252d3a3e740f981f11d1e00dcb38805b05ae015477542d789f64b3c7e980230abe29dc24041eb9f4607ac7cd41f180a607c4103c053019203641038fcb1b124e547e98237084a353c42088212522154c7dd42c5825e3baa103c0d9019236240298425168a3a3c01b8207057e3e72103c5f7184a081c7e6967125ba016a15fc02314c5081e22c85e508e2080c140864d046a1644103411995de))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c2038fc885f7075c90d82fb1efe04ec76c8c1d14bd0bee90d82fb1fa9075e0eb80cd06020c446a64301854e075c180849b03ae03340ff8a0d23fe075c10e80cd14420a9c180929f1b8a56cc11c4301819a0c046a68dff1c7e392c20e855d149a299c26b810313e50c0606683011b620c460f981ff14190c0610e929f1af60c046de41d7a4363f540eb8e10861b085c2a943078bba233c98243018296353217fc5f122ce0974442801300963244ad191b085f70534a1e855285f3087470842eb826e3c6a164c1f3294259e2153c23d1fad0a8e0138c088543122ca9d8fb4847b000c7e642138bba090423788750da6170c313403380660ad20f5c7d3056107963ad8b030b922cba0eac0531fa105e6029813d80063f42021c753008504a601284212a6903a602d8f8081cb08bc046c4fb08aa121c046916301961ca405182c881af5a343a486e1040501c622a80292876085c30b9591299901b6a308237090e032a021cbe919f644742248c108003035c7eb807108aa035c000805301ca35ac0368e5f1c6e05e42c08043270d01b603880e501ae01b40a78fb281cb01c406b80e503aa3852072c0d70002014c0728fb301d208640018fc128761f04420952120e903a67d9813d01d103965f6807181ae3f5c00080711ad6035c02980e50252395472e946d02f335ac2098e428253035c0948fb302aa000c835412980022b5403840e59ad638dc0a8905680e3035c00080e500e240da074c3b31df9039606b8001167e2b8472a8b3f027637ba06bc1790252039406b826501d21cb4000875300a64644996806d1f5e0e7c5db82eb070a0f4c5cb830701b62afa0bcc12915c22fb409480e91f5e07548d6412981d205e4094800114be01c47254179825203a40008211167e2df2094c0e90002079456a8ae081af03a406b8f9e81d3039439680010ea6014c2af8129042607ac3a792890e92535c16d836f02f219ec36684b30b0203a2109c26d02520394000875300a607ac3a792892d1a4474a6b821302f20a842af872d000651ac6d98845107652e4a868da081d31d4c1518b9d16ea2b745ee839f07460a9c11e86b501d21eba150c46b004a1084a9a8593088e48120f5c26d01ca1cb400082a103d60af60018d8885430144210842b17a909b60018fba842702dc13641eb816e29f2094c1290002035c0388e08825303942af846b0e5a00043a980530252084c0f583b31b0602dc13695dc83d707ac029800101ca1cb4235855f0252084c048837a84db1d3ca6b81792d79084e3a9802108fe210442287c11076020410b82131f3209a61a683430ed5084e05d8a7d19f6535c14f412997da04a40f5c0e500020ecc7d0841f28d904a6072872d00021d4c0298f9b01760fc4a6b8a7c81cb014c7ed80e50002014c0948fc50abe117c0f580711c3107ae23f88410f8250ec10c8fb682532fb40298001167e0a82072c0531f4e035e1d9800080e302cc084400180023f5c00080d70ea6014c10980e50e5a07ac0388bed1f5e0e7c09494d7045e04240ea8bb722c606bc39440718e5a1d4c038823b146a0bec00695ca80e31d4c02982691f5e0e7c13694d700e22eda136cb7719f62dba134c75300a609a42ad8fd48427000407281eb042609b4748824117da3ebc1cf8e11051b086417c426d80020bf47088fd5042204fc776421380023ef20f5c0d700023e7a072c0e50003035c029800103d6084c9088fe91f463a547e08c511b1d084e0f58e9504da014c00081eb1fd23f0494c8461042654649cf84211b8d084e420883f104242d492282131b8d09b606b8fa303d700043a980530abe0af4396826d17da07ac1468e8b073e1604151428d97da484422f855f04820a3423f8845107e1ff485a933725b2056417f839f04e2359c10b94e285ff48446b4822f29c50a36a11924483d7035c74480d7000209b414692111b060094210831103d50a3606b8753000209b490882bd0e5a157c22c80531b2e06d477b822f02120a348b182f783621ca2136c2bd0e5a157c000875301ae014c17f830104d21cb422f855f08b2000c23f884510763aa41cf82f70ed509a622c9461046e09b433b8be916ce06ec1348bb686031cb422f855f0ea60904136847f108a20fc41d90b5248a116418094b925c23632180d2991b0909b622c9461046e19dc5f48b6716ee06ec8908bb723ee09b459942ff81ae00047d08f9b28e62104410821384260c3215ec001057a014c908845f1f8a364c0128421062254d215ec00100a60af474c42fb88b208bc2f5830d0c365a1436e9110857b01ec7e28fe307ba51cc1b188410bb6208415e81531f6d0af622c82371501084e2c992368003084c70a80d70002084c0298fe91f463a541208fc117da3ecc15e839f05f33784a1d42a397d233ec5d4428d97d24474a97421380a6035c000828d04260a8c173c0031c1d0a8e22f855f08fe21043e082a31d1a50ec2f58217298a0ab2151c45f0abe11fc41f90b5108a21ec42087c1000609046799221042e176ca62827684270a34396855f08aa1d4c7cd8e091d1200a41098c12851b157c7d38e191f8a3a640148c13042e0864a928fb68003000470a8fdf02aa04fc7d982111de100060008dd31d26055409f8e8b04223992000c0d705461cb422f855f05ce090423f8845107e20ec85a90c325b200041468e131bc6) (ReplayFast.packedGroup 6 0x87490d8469050e0bd2091c5f108e246d439f888318de048c0f3825b028220740d081f115c231120a0c883028103b623480ec8423110483e4207808e081c09181511ca5081e28482fc83e305dc2bd832b08e2081c8b986c903e1048e2f8857b065611c439f8c6f079218fc0f3912f03e216e40bb86c90d0250d2023c01d2532011a07bc0031c8d019e231956c808f0074023921b01ee166c2ce80670726316462b812306424a8440740678852060490d811100a617dc2c28c4f08ee019c1088c2500060d5c1a04211a43631141ab8b7c80cf17dc612805308ee0d5c570404780ce011c10880031c91084600e800304ae2b241088bed1e4204fc8384067803a011c18687130b0a0f243d086c90d8a014c033879c861b09b418c830c81e31614078431985ce1614029884b083e03c2186c30d1f32000c0a99004861b0c340018e2702a63902186c0531096000c0a88307856e40b2023c01d1fba011c70883018b0a1154388952f15c1019e94483fa808f1614088805305fa0f24389804700cd0bfe948927729390bee60e8f98803b0074176cf9f05bf000c7ce42d58832107c7fb42a18b060f248978159269a4b42090c41d27b501264fb943a803b048400e804904d9011e023879c8243012409041eb8006107c72281e300520864150938c809301240f58118808f0c0c02341fd84820eaa0f5c1eb0091068e08885810e52569c897962b063105a606d8b3c81cf0c0c073415d81b62e4a024cfd9054e00740b481a31fba09bc024815d1f5e05147a2415d88ae16641ed857f0e2a54bc0c5815d15bd068e0d18169242207f472982a3805251443e2915b043a166430186fd0dd2122c87041fd803a07f40b441279c7e08042cc802b07de207c85a882b024e4cea08dc11b1d6d07f62cc83db24220be45ad82392a76122c37e8e1082d300740b481fd04c509ce212967084c74144001904683fb05a47f082a703fa117c14141fd82d23f620a6c14d1f5905a60b481fd003a09b20fec16903d70a9c0eec45f2b8506963928a7a82d300747de8169034700740b381ff07b616645934169803a3ef413781a5003a068c7619061007e07740b487cb1042166420a95c0834706940f581fd183a068a0fecfaf029a3d120f5c1a5003a077605e8dc8834b0d1400e81a5039a075e0018e30839b000c0a89042834b0d1451682e6825707ac5a14121803a3ef2073c31d06cd012650c8dc8800b039c002401d8092007408cc0031f9d019e3cf928b072e0702024c0492436019a07dc05b0006051c7e54049809200741538067244603ec02d80031b1251c442287fd0ac200c40ff81f3163a5764a5a857f1f7103ee2c9845308be154c10b81ff000603ec23f96731082451430186e9023236ec6dc858316d9046600181f3163a160c7e940fb88be155ca748553042e10441fa847d230a03ea033c01d00060a9c0249629020e1564a39884110a645140338fac820f000c7e540fba856482c29040e7916214d499b4067abda169c1f04049854e007402482e708be0a8c90d80030ab23f2a024c01d054e012403380031c92000c06688cd00b6352c2b0947114ce20fc2bf90b51c8253fc183814d1bae391c17f8e2680cf00740248003019a0a9c22f806700b636ec0dc80211811019e001845f00b615840a58c0914ce00842bf8db28093019c70d8067003a0a9c6ca845f0091019e00e82a703fe16140018067093654ec11c8ae723e62bba033c00308be019c208847d10821f04073821d233a3622073c1ff1c8204ac51d406788be000c03380030ab22f0421281511a95019e6d98e41009308748e7401d803a3f62023d28906cd007600e816703fe06940ca8047061a012428494e92446126c2c084ab0822164c58c81d70dd215c4139860310c221bc446883910361762024c30d03fe059cb148faf00ce127c7ea86f300922cc2033cfaf02ce07fca1590f116621bcc7ea40498e4e0462023ce11003a362c8698fc8803b00bc0d284290222007405e9257280a5aa49348497009203ec94a82fb09c900760d2921b00ce0c7c24b8111085200bc17c80e7008e2d6c5a9801d0b9e1704577810716bd011e21480e70be60694088921b00ce0c7c6278497005e08e400e834b008e1a040e792db020e01cc0248fdd0b762aac1a74107969652fa023c429189e00bc0238073156e2ae2023cb4b03fa0b540e681db2b8e49e200ec4b90966011c00e40e785f210a42f98067034a496440085890b1a486c18f8497022210a40178051032a0f9c07d834b060604845aa8b5315322cf45af80e705da101c0838427106a1f62090d21b03020c7c214802f0b1a125c07d834b0d020fe40888c4f0472098c8ba84771556048418c941b0d924f5418041218472530494a953d07920b7c0ee8215024244ba131c5890d020444283831d238654f40398319009205c41a7841b04c50c7e2c290971ca50c067299085027e3caa033d155085200bc0d2811105f6137c27380670b4219fc2c680fa85f716147ee41d783fe059c58e41a59e8a0bec0eb82a7060253a424d81ff02ce0c7c198926d065e069454b432f898a2c6c295852d16662b141cb864686030bec153832f06010cc60ff8167063e2c72197c16703fe0c7c58e855d1fa90c7e26b8a970206362a180c2fb03ae00c48509445092e07fc0b39259162216342c480fb1656)) (q (ReplayFast.packedGroup 6 0x297a0a0c65d00a6196a047d5f50001020617c8fd880e3199c33a84a326b9011e74880711fb5000600082df00023e7a01dc0031d1d0006023800100764a64001921b028100ee000921b008e4a641a24001808e014c01d80010302023c9089549236a000c0408dd71d5e3afc7548461056d0206aa481a3000648447078241000609dc01380810f8a1ff4138839f1f59068e00192112a92391c819904904320a420c0c0472532023c0b4c0030283383c08dc00304f5023e023803b000246d4029811b1fb63ef4038cfc90a1a4cca023c0472436011c8f1808f00e2000c722815120d9023e7ec8071808e478c047807105bd023e7cf807180e2023c173412388c6117c6ee408f808e486c214818100e200ec10e80031f963a3c231808e80e3011c90d8344808f048c01d8071008e484405e802d28ee1d4c1c481a4808f02f40234123824605047d2415d8b32542a0a0c1231f36048c7048c1f00e2048c6368e88824701c408c812304da01c2091c123183e01c4095c00304ad048e51680719f3e01c401680bd28ee01c49088123210200ec3a98faf0de24844392812a824701c405e8123005a51da095c0bd14f5048e03880bd007648443a98faf0e4a358a038c071024622e4762412380e205040ae812b0b0204441378123034504ae10e8eb10b0204aa0aec0710282557410e815d23aa09bc0a8904c82bb044401d8c6b04de02dc82681692c1505061708dd8824702dc9bc407180e2048c72783e52aba393a091c2f9035201c40a08e3f1c66079c015857b02ba1ba4870848b0af6453421f8439024638ca0aec11102ba07040ac933b20e61f2a0f3d49f16f906a60a083e500e1068e09b8f0a82d31bb40ae4141807601c43a98faf04361bbc17e955d1c6600ac0a091ad0af604440b981a3037d0506208814080e301c47ec415d82ba0d7c88c81691531057655e8b6501b60d6c5ca41418b324972038c07115c23842091ce3f04020fb4999881f257e3942038c071024605040ae8e332082545c3df90b521aa46020aec58105463934093859907b62f820a0cfaf0282053c71941419f5e01c40918581029e39347d7821b024e08e45ac412b8b320122091c0911c964134830821d0052514409b812b075a1efc7919083047642d42f8933b02b2006417e40718a12044401d82fd02461bb41ed82f900e22d6c5fa8abb06c20572091c1511c9d01c62cc81511c6500ee01d91e300e104260018eb880e300ec05e810900e103c605e820880e3048c01d80bd00063eec023cdc9023100ee091803b00063f4a01dc03b0bee309402380f10246000c038803b00a6011c8da8e9f1c3e40247fb802905aa54a42ba8b8b0b26085c30b8713068d01c6023803b0bee309403880f18852114401784010b3631842be8111189e49e439d86ff0f2e1e7436484b9077a483c2a781af2c8d01c6091803b00a6000c0388e31008e46d4285959d18ba122c24794491c8101c609180030076014c02391b5028201c40a885751d7101c62318003215e04442be80f126b2320c0b991db043221041b4901d0f82208438880708283048c001841f1f7503c60018463190620fc85a80f104824cdc6148159042e08641a9912f07920e02078c00320923c7c078813f20dd00ee091803b03d600ec09180470006387c001814124360cda0a0c003236a3a7c23195c31fed00ee091811902460b9c091803b008e000c8da921b028206860a88eb88283486c001814102a241c20a0c57b0852486c00181512a2e1f143df887b216a084c837873f0be206a4637918f04760ae4501403b8246011c01d81a10006411c00191b520f6050483641a18246011c8da81a10006392410e83788343011c09191b50006096c0918003008e00ec8da81f1208633fc75795170f8a21ec109904908e21cfc4418747103a06842f881e683e328b409141e783ce07c201dc1230076000c0a88e4480771424091803b00060cca01dc0470af6044409191b50a12000c01d8207070d096e71882579466375a103c17323b500ee00180590076570c718403b8a1200ec441842c80770164001850906d2087401d41eb8006401a0aac3c1076a0b920a0cebd08c607aa01dc0030076411c0f18e448077000c379827d19fa3abc01d90488247048c05e802d28ee048c9088a5f1fa9048e7088123008e0504aa4955c8283011c1f282fc825741841d78ec28247011c8da8123025605047d4900f1c42404480590031d42486c7fc82a124363fe48178bc8828304ac0918047236a05047278dd91c7e392c72882412436080491841418256048c023857b236a55740a0908f212242148348ec9043a486c1d79054828305040aa8ec520ca420490d9051053a4cca0aac3c9043a05547e482410bba00fc5a186290f961cac8a28be30f390506846821d028105567618eb724362f247584141a11a419c841921b1b46414a095c123008e46d40a08fa9211e42448348e531d920f7c0aa812b1f5e13b4a4f8f2a8283050409180470af646d4a4f83c9225e056412b900f2022400c7508ef90bba0f7c23382072675095e023857b079244bc0ac949f024646d40a88e4f1bb238fc7288deb08d24cdc1ef85dd040f0bcc3e5414182823ebc0aa8e2082833ebc0918047236a05547278dd91c7e39448a395ce8247011c2f88123040e011c8da8fa9211e42148348e531d92) (q (ReplayFast.packedGroup 6 0x115c9d44047807601f403b80472426016c08180f880c7115c73595ab0d4615dc27a8471054a465410882ce808f01dc03e84210136021c4578053008e018c06280ef01e23a14a7885611082452410b91c902921c7475640f1884222bc0778053008e0094a9495210b26210442295811076085c99391c90e3a03c40a18e871cee1cb413440f18ac2063a077c053008e10847408ecf2a422104ac082172392052438e8fb2818b00942108bd680c710844578053008e1154012938d0916018a043cdd3013601f40438037084203ba043c09b00ee01f40438455006e048c01284210b0211f49c6883f091642d49c38e15253a378a05ec45501fd021e03e80bd010e01f404d80f0817b438c70b409b80ee01f421082e7115e000c029809b1d7e108422a84f52a4221042b9887881371084457845509ea0f9c2318037142a474404d80c50ae60f3402d842b033e291a04dc42108c622bc22a84f50aee21e4a1240879c2e014c70c406f8d7201ba03bc16921ba02f4029862100fa1084084815d0302051c94880771046210c9cd80871d9a3b5409d8883013506060ae8109017a05a403e802503020744aed81cc83a30304029802508420f9c1fb83ef2a82208c4218d4f1b92193c768418180fa05a405e810902ba0604060805308420f9c1fb833e839b051c740418180fa108401283e700a60fdc1f788231086353cb3c82951d0d05760c08109817a01f474980532ca63f8205ec10702d201f4210810902ba02f46398ece82bb02f40ae8ed325ba051c742415d804a10840e68e850ace05720e6c0c12522208c4218d4f1dae04ec1e7857d26ea39c20c0d6a300f9042603e96a3020d03c609191a2817b11840fb4095aaea0b9a03ec2df057a02f403e8109012a09ac078412788ae0a9414085730bda44b493640958302025409341a590021c82093c00321ba3ae2084c07d21ba01f405e826d0212481c02d80031d1e000ca748411093600dcb38812720ea15cc936812f1e3d04260848181a49606020bac28f0e5101f603e82e702ea0dcc06e4191889e0f0a0bac26d05ce01f405e81750322016c01d8207006e000c1398fcc832305d41028e9282eb041c01d800300a629440ba922b026e3c720bac217049a07c40ba81cc81df3854b388df480fb02f40c880ef00fa000c07880dd1a0216041d4407d9c6a38ec03e94131c6103fe3888651034901f671d8c3f01fe38e42c081d11bce01f471883df00724c1c4168023226103fe61f85dd01fe38dc2c081d11bce01f427984371c6103fe03a8e310e56102a077c1911c1a03fc07781431cf103be0778f4081ff02f40c88e0d1f7e03fc7598463084a16040a79027078a525a07fc0bd03223efc706858103d603fc570814f28a63a9a07fc4550b020824119871d0a465644212803708c200849cf93b1292e20fc07f8297216a4bd40df4209829e3eaa0f5c4251d1a4e7c41f90b5004211849ac8217290e07b464e823b03d60f14a4b829b0b06194a0f5cfc304ea454a0c8c0bd0322041c17381eb00b6000c18b8fd0832302f40c88107040f13d42b98d24840b3d1c077c42501de320a100c1732b4d064605e819083e3087c7d6419180063a3c1738107006e08f40c881eba456079e00181cd826e3baa0c8c27300b503ce8c094b3049203cc0c840bd817a0b7a0e0d4e108324d920d4c453040906962f58e6c8347073c1074171878a02ec0b7960b049e4decac5801102e1060602d842515a5049e470866481cf02ec12582251829029e12595470026029a05ec26d02a20b9c9258354813739c40298e6e80ef3a0c0298e8480930004024807723c60b9a024c001009201da047c23b0b560e3a024c151009101de03b800123c6384203bc00124363fc2024c0032381000600082df0091019e231809b108e11e2024c0011f3d011e22f80668003011c05b8077017a48440248e0b000202f49088047016e01148b380490cae050438884550b0654bc09c8de2809302f4024800106020502024c08f008f011c13680bd008e012490882e681030c949ee92ae809301242f58047017a000c0148081042e09dc1c695490a1a164c11f95348103000c0148c491d1d012602481a4808f3ef40238049809209b47de804980a6012402fc1191fb1012605e8053009201dc908805f034501de00082090281012605e807701ce0124001921115c2383a03bc0bd242201240018e0f009202f4908805300be014c02c81e2809301dc05e921100a6020407380532422012472781371e4d01262c092110b32012470840e78b0200048c081af028213ec2f8831d156a1c54073916880ef02f490880530472017c093818107ba17c40298e4f1d8a3c9c8328079005250ec06883ad007e1f0c03b87a6830302f42c0921100a6017c7d78599009246b2093c0bd00a6484411c805f0302049c7ec41818002220c0a041278b02014c90883db0b322d5c0248dd9024e3932078c003208502f60c0826d0302041c0d480bd005a4a5c00081a9028203c40c08059050506a60d4818103ae06040e681a9800205040d4826f00a646d40c081c12b12384c05b800304120c1a0e0c1512b3a06a48da81812522208c421939b1c2906a60d4826d030106a60c0810702a206040d480530a160a0a0d4c1510302000c6eb8a331c89069632b8000834708e4af74181868a3f5401680bd28ee) (ReplayFast.packedGroup 6 0x16600181d500b9005e02c8001000602ac00b4059802e0004001805d029204c4014cfad077e3baa00bc05900b9001e22a80948003001c00b800108c600a479e809f03c500a60008007002e00a4231841f271a122c500805d00a63d3401495290b2656bc13f4017813200047a04015879e029a000c0070236026401a80010f52005402e805305110056091858100ba115420f807709f62b82003c017000e00546fa401780ba597401a4015813200d402e80012652014c70c8099006a01740009329002a118c7078e131c2a15640e0401580ba014c04884770b02026401a80010222017422a85eb0452094c00a81f9257a4d7200ac05d04a613ec04c8035000208a43d481e9039e17ac2c084550bee30941d88060800f016c01a805d0132000499480c30bee3094029811102fa15ec208800704660f143d49375020e0714038815902ee229452782990476005cb068e13002a51b47244017813202446ea8e3500ce38f2003c03500ba026400093291c1e001c084803500ba17dc6128099000205f4208932908c6014c00b8e591c5e575409c85651be203bc7314017806a01742fb8c25013200040be841126520056a4e80151c25001e01a805d013200049948e0f00ba00d404c80012652014c70c810900ba115401a85f7184a0264000817d08224ca42f58229002e00fc1ee807b293a378c416802b01a2208400383ec8213017404c803500024ca47064007800e122c0e48c7e80bb017408c41078af64f9207dc02d28f5017602e814300ba048c0838035183e03ec0848a2d1ce9042602e95690245041e04c80350126000207dc05d08c6406c09140f78a1a2fda03ec4572a5d017602e812303ba28cc1b8803480bb017403e8107006a01241aa405d81ee03ec01a815306ba017207dc07d020d019e2b2806681df05cc921407d89ea01f423880ef05cd03de07d8035017204aa03ec10901ee04f401a802d296a048c137800309ea01f42b982df1d1e000c22b8cbf0ffe480cab74123813209b207bc109013203dc0018e1f1c6209bc0fe8dd6821300d466c82e681f702640eb40df80923cf204cc0df013102ae0a58fca813302ac17380fb013204d40018c1d1dd503ee01a8003005e52d47e540ab8132000c0a680aa81f317c429f8fca813300d404c804900b5026604c80df82a202ae00191c10069026601a931505cd01f67ce821b1f59016600180352652383a023c72d013900d601a82bc807713d498784412959001685a8004806b00ec03e8003006a02648c18e8e806b016401d807d0006011c13281f3084a026410e91cf21ae4aa422d845f047600d405780ab019a05ec95182ea81330b9c02cc09900b200ec03e82bf01bd0166001836b084a03e4018803b00fa000c02385f7296a016423e88450ffa10247d640f9807601f415f80f901bf000c06f8e8e81f3000c1b580031f9600ec21282c900f9011e0018d89023203e402980031fa2109401d807d008e026422a80530006309413281090b3a166c07d8bed077e196c0f38c431bd2471460782a881f700ec03e800301f5042601d807d00060edc07dce0f08c2000c132827713f9011e02380f9a5ca026205ec0b326ed011e023803b00fa000c0838e0f00a6212c00182650296016c8c191cf1d1e09dc09f8ad51dd5011e02980031fa200ec03e804700063a3c04c800308e642ec2808386813300ec136408d84ca0c42023c42503e6008c50b403b808e118cae1803b0131011e04680bd04ca09bc6ad803b804a011c531803a81df115c15a403b811a011c132826f0075031610b956e81370e7414640999b22023615e817901de011c04c80c5013611840948593084200949c6848b0fca164c22a82650bd608bc07c808d242e003410540ef8132031404d805b0006014c72384610252164c0a283b71c4d026e173805300063f44012842108c24e7c094938d1082164c24588210fca026a062c0fb018a042409180030842014c75f80ef20dd048e02380c50212000c012842108c231449c6848f1d7104260018053167e35ac0598109206604e478f410988c204a42c980ff88b20fa2062c0990006009421080531c8e031472040f98bd6596a04dc4550bd608bc96f8ac30136515a077ca732521031623082848133011c001802500a603bc04c80c514c63afa04cc00300a603e404c81a081f3000c012842122a603e2077c04700060094210805301de03fc10c810920660edc15d8593109654d2084c21704ca118409485930bd60e3207fc05301fe212cac040ff857603be023800300a603bc07cc15120dd03c60ed8a7481df01fc00180250842454c10c8365070e547c0b79232818b09940128421273e31448a98841042e472438e82ac813310842318c83013220fc133947c817b011c15e401784020c8c9eb80170aee05cc8d984f502da4a9c123937b05ca0f2ca6740a7a6e20a2c218829f0616070a04ec6570039026e8b1800d242e0bdc9c340478006011c7ce407790f219c2023c04721ba01da04ac6510e224c9c2bf861b2b225ae428e858b013901de023807700fa0094210809500a60aec04d8003109602f40dc9415108220841f683ef0916164c17381492b5e3eb204dc05b07ce02ec12582290bd62ab410792c1014e004c0e780ab0886160404d871d25ad026e22a861d0a3a12742d24095800601f404a8fce810f)))) (q (q (ReplayFast.packedGroup 6 0x3e400a408982a604d401080530112081c0be80a7a1a6029a044c1350296014c0b1808903d5058e0c58469011e14040a98135002a08742f8853f0186466c44e87bf047642d40b1933a81130224047418b8042023c04481f882a701c40a9814b0269058e0ac828b02c504d609a807082c305040464135831604d40b0418b80c2023c1ea801482c300840478471002a05840bb817d243615cc27a836b014e0626011805682c3058404780150be20acc29f845303e10086038814300410226044801482c7052412b4021802a00840d4823c8043051c01081618546023c00a849b2b5a0102010c015011e058401081a903e10086047850100a611c400a80910ae6041411f8109083a00820b0c0530852486c0f884530be60952047c0710286023a0a9c0152436019a095c07101bb051c033408f811e0aac06e4127854a062206ed293011f005490d805301220184a7481050822062c13e80dd0196023a06ec015023a00c40d9825704fa03748e887cd0f7604e4a488ed8823b574c05341058936486c911833d24da1fec350857f0349040610e8fa081eb170420740dd812211a407a408f83fe059c4fa40639042433c1254025804a0a8200ac0530029015e20e805680435ab4a4840158132017c0478021002a018c049842308660f948174063a5f2050c1564021811e005403180511b4e03742bd802102124be493080ee80434cac238802081bb4a4440f882b265600941ee803700f60dac9f792f9094a05f406e8ed901a204e43d1926b04ad03762479291104e456c41290cb0b32037440f90b508e214041e8854d02f20564376828d1e0a180c0a985db0476085ca34825681bb155c2bc81790dda0a3a031c0511b4e0374080806302110406033857b08e213d4a2c8ce481bb01446d3847119ca040427a857301ba46541b58109025e049c0954101853205da06ec0511b4e06b2010c4172522207c41593ef094a11a419688290f7a009401b807b07ba047485a848f0a524cec85b87f7184e0084a03816302c2074c08280d10bbe0b1c0e5927e80c703741248063020d008699d90b725de04046134015802a008404782870126054497c81f8802b023c143801503c6498414b4015811e4be41438021011e09e400a802903f2054c09d8284802b433c41290cb053a123c0a9813b16ba095ca8d8233027e0304118864f0b0a005214ed26103e10a1e010828701d2051c0f342878042023c97c8423050e00941938188850f0094193817d02ee054c1434021853a023c97c807f00a2050c1568093294e06042368581219e108c4108020855b537c0be429d811e4be4047829d05d90a862118326853b0a9c0309213004a108c19380708533498ca4840f78272095a031c57b08ae018c21a8298811f01dc04c808f01ee012467c80490286037c849836a81ef03dc047429b94260daa07bc091115e03dc14e408f8536023c1508049055701c414f82a9983a0a961518135826a0572151c12f02990a86047804900e20e8414fc14504ad023e024824b047a00ac084803f2b3a16641f7881f0be242d441592f3216e149c04781e285370a6c030835d04ae054c033427d82b609f214dccd900c10a6622b82a4852f074497c8180852b166404c42918092026a10fc21f050d0a3e763828d8dda17f2145c31d06f90a2627d820281fb2b3407e93aa850f546c12b428585f604a2002c837000903ce079948c82db04c40b6402180424852117c5eb045e0fac93a400588de0012046c0510119049eac2812682e3290c0b840818bea0202141c4fd06fd0a06155871e84ff44743a486e10a39006e282801a84fb07d4074427b9e762b8213bc02508462e4213ac12f02b9000600082fc82cf00040b3419d80020672139c0010ad909c60008b7c84db000452f426b80025572134c0012119099e0008d3484b70004697425780023eba129c001188909360008e508497000472742498002345a123c0011f0908fe0008d4c847b00046ff4233800237aa114c0011ca508960008d38843300042b7421380023702108c00120c908260009086840f00047c142058002403a100c0011ff107f6000901083f3000480541f78002338a0f8c0011c9507ae000908083d3000469641e7800241fa0f1c0011c9907760008dbe83b700046d441d7800241020eac00120990746000904e839b000482a41c380023da20e0c00120a506e60009088834300046e1419f8002420a0c7c00121210606000900c82fb00047aa417980023e1a0bbc0011efd05ce0008f0a82db0004793416980023ca20aec0011dd9055e0008f24829b0004791413f80023caa09ec0011ad904ae0008f168253000477c41238002419a08dc00120c504660008db0822300047e44109800238fa083c00120c103be000900281bb000468c40c3800236f2055c0011b89029e0008d7a813700046cc409980023ef204ac0011fb901de0008d8a80e300047a2406780023f52030c0011c2101760008fda80b7000466240598002331a01ac0011c6500a60008e20802f000462340039d2200060018001006a02e402480dc8007017401a8001143e0b9a000c0031d1e016401480170002000c055402985ce00d401680170002000c02e8fcb2b96053200bc05b0246005c000800300ba0b7c1208131013600a202dc12305ce107c00b846300ba17ac11781570719) (q (ReplayFast.packedGroup 6 0x9c0498015000a49b40ab8037018204bc0744037804e024c00a800527e63ecc01380050272055a013c027007e024c00a8021000e17dc048803700da0264b50810504ea01c2036c02b082a4e4201bc093002a001c2c992230529009e0778027006d011e09a8202806f024c00a80070bee02441b5803703ae04140554037802a024c22b802526260462013c0eb01dd009600390cf245a4ba2010c021004e093401081fd000a00840dc8015000e00842fb8091024600940e096a1020a031a012c00700421054015859907de20a43de8cd9034252449098246800b001400ac0f500cd00160498457006e008400a802d004a091c1d08257034e082c989821701be025c002819d0dd215fc03e40258126005401694b50042017412b8093002a009466c82ec804b001c1ce80f2802b01dc00a803700e10056012803701260244023801500a2032c8eb8098802b011c01b8093000e01ec00a81c3040209040369699025e07343e881730ffa13ec3e38116808f00dc049804700f633640ed407b800e17dc048921b020a0472023c023012600dc0238327082253a404c4047800e17dc04881c3006206cc12b8105098100de0498047006e01ec9098529000e00840fe815d0bba1cb420580ee80f74844909809a806f011c040809301ea07e40a68037018603ec07b403781ea011c0fc8081004e00dc04781d4806f008c01b808101ea053406884f302ca001c010819f0126011c0fc807b07ba0ac411387e30f5a4ea408f81c9087e47ba023c265000e17dc2948021010202d4023800704ca22c443e87d301f102060498529000e00842fb815301d61964040801d00ba012400385dd0e5a022403b40eb827a024a040c12904f2001c23685f701ea0a440fc8fa9006e115c2c093872a5e125424e86e9010203ac8ab92f52b4d03ae105800b2cc2343a040c007004207f42ee81f70f961f448a2887b0c02040410b823b010203aa094c529000e00842fb80f502be196400e8129040248ac0fc412981ea057c0248007004205840cf80c30bba04a20b0d22b0131057e909924b03a9057600380210bee02720a9c52901261d4c00380210bee04f404e4005800e55bc002886a827b03d49098066822f0e6c12b40f38436025e00394e5000a1fe2036d699048201b204ac2e305a2045c9ae406d8f9e21643e8887b08de1cb42b1815f2c0e4882003c00700be01b4013806101ea019c2b9838b04ae0514038406d8042009c03080f500ce017496e92112d420bb409e8076800f03d4013802100c2017402f82a700ce001c2c092dd24220bb403b806d02ba48ac09e406d88ae04e4068825714ca1c7411b83130a46025caab4007804e0184048800700e201b414f4007854e01c4010805d01ea019c02d802700c20244994823500ee001c04a8563036a05740a280f304ad04f6011827722d63eea09dc547265a47b209ac8110a9604c627f86df040504a639680888203177491040f581ea024a07ec14700e103e61209245266e4b6409e804903e903d61368c1d01f103ae69081a30d09031e123812f02d102ae162836a8127009c0304089806e09043144059a43601da013c027028601c2013c08901ea009c05a8ba1048208ec0a8806705da016422a8581254e073c601826a804f03d401080ab006e009c13481c101261c5c0fe4027815602441208027018e599413140c781260262013c46f01560144013807f01220814063820101d6433c21185811042485207ac0ab016a11bc04480f5013102260a8808915c1005600a81c081d711bc013842302a203ac809823b2bd6085c13d902e81eb108c0754019863a32a400c40ed8bba301a075c027215231943e588212b7102ae05580770132486c067c15100cd02d6010805c815701dc02480ab0a1a02d403382ff022102d63d4826a81570f9c00a805c814f08f418b824c80af091ca09836a80ab08dc0674029816a4fca010c029026e0082014c05502b9008600a802101565a84053805704da03d40144057804215ec238804903f2030c0118107083a015c693844b0f6e4afc076873f028102ae05380290042015400a80ab01ea095c07580f98276057207ad629002903ae09c814c8157114c01885810936503491393830a4200cc0a080fc805300840538055002a08cc0148049047e024406381390276095c0f88c0b0e2a0582047c1f1029a00c4a3d80f680ab014c010805501d6012404784710af614040558205042608440138056815701540a88021002a48ac02a80eb011e11c42bd88830a024fb425280ab03f2040494f81068157012414880c3023202ac10e951708d200fc3e287bf22b620aca2c80f524c9023e02a8021002a48ac02995e100aa054402a802101d60054915804900fe023c0f381f9020211b4a8b889d0f7e08ec85a85f123a2056407c40eb802a0154010922b00fe546c000408f82a2030a02ac01500aa0f5401080a700920154238857b0a0200a40848189047d01560888015004248ac04780a700aa58a41364055809211a40f18029047e008c0f9841d01d601542f88159047603e600c8000814f008400a924b00c1023e00a8021011348ac033402181120dac09a80530112081c010817d02a6029a044c1350296023c044813500a605b40448153004204d407c813121a604f207cc13102510226044836b026a052c044808f811e) (ReplayFast.packedGroup 6 0xa00ac0150111001e0038002809b01340014037806e000a07bc3910005016e02d8002813b005404e40f5802a44aa00ec015003903ce130800281e310bc00140ef802a0672075c10b000503a60e3800281cf04cc001401f803e000a072ca830005038e8d7800281c3589c00140df802a0e3a06ed361000503465218002819b000c00a826e8197474c00140c9a2ce000a063d58f000503168c98002818735ac00140c1a95e000a05fd475000502f69e680028177097c00140b990ce000a05bc897000502d600a80cc815f02bc00140b388ea000a058c015028102b600a86568157097400140a9802a0f5a053c01507b1029600a83d28147096400140a1802a07ea022c0450005026e00a81fe812f00541764095816e000a049c0b3000502460568002811f02a400140878306000a03cc16f0005018e051800280af02c40014055802a1952021c015059a0b641ec403990da000a00ac039002a2b8201cc05500c1005602a80610072015400a82570086014c02b80990292024202bc2450005010e0018055002a010c55680008087015c001403980aa00540008003155a000c01c84fb089e0f0c02a80928073005412b80552b2e051411e4015aa3601540018039014e546c00194b1002900e60738002802b000c03f801504b605c40474015800632ac00180e700fe00e42c380d900f2194c031801500861cb40a5824680f3292c0014063800600e40bc8317031d017e608805f0eca1d845d9405f976a1d9c5fe4015802a000a01cc00300be15fc02a8039017605bc92340398006017c2bf84fb04ca0ba405c807700f21c34031809909360254043823d014e040c23a91bf00464f240f1907d091204242528039083a11948ec8120810f000c02b800300be13ec0318191013101e602f84fb010e0264031c07900c6024611e829b040d021e24d844f25f9018e0a18003017201dc0848103000601e405c80770fee018c3dc407980be13ec087405f800601540488087012e46fc02f8079000602e403b841d0221017e0488087012e014c02f407980c2087c00180b900ee01e48ce87bf10560a9c033811129ee00e4232840d0bb6077a043c00304ca0ba405d816f079e16141278431038a021c9bd409780aa025a02bc14300ad0246001864f00aa02441e38097017605bc92640978006024e0538093062e015a049c143048d024602a8000811f000c0bb8317033d022ea1584cf2141021e00180b904a20eecb3f404b8006012c0bf80a880eb2194001406f8786000a032c21d14a5016e4368359256d01360c1831a80431a84202401f84ba459c2f881d926810016001805b02f600142bd8091016602f40c29551002200240378113037d0016002943f028205ec2bd854f0962007c01082d9009a13142638064809b01d40bd857b0a9e12c454191b300b606fc60b80b302aa10b2010c02102f615ec2a784b12366016c049402180ea15ec541817b022606fc60b80b3078210b200fc17b0af646cca1f805b236a11cc9a2801f02260c1460b400580b6001200fc0f105c900168da8005010e05ec2be84bb287e01dc8d98473289e02cc026808a800b50fc2be8753236a05ec0ca85290136007c0b381ff0856369c5898ac116162c2410c886110be22343f38a2f05820b0c002401fa87e01348da801f08a6023a00fd43f236a059c04d8087050612940bd857d23660134239809725ca1c14b63807707fa007c208805d0142008408440a182220bbc8e540978142131404b40a18cae07fc1fe948f17f1026ea1f808702f615f48d9804d236a11cc2638097a89e02cc047409388e646ba043c17b0afa46cc2398087289e02cc048c04d236a01dca1f808a811f01dc045c11101130bb40308a5500b902161fa8084810f05ec2be854f0e8611cc8d9810a809b4594029804c81032b84138404da6aa05ec2bd91b319e2225c6028013009a21b4555823906a24dec60b403f807e1d943af8b3880db09748b380ad0026012c07193fb031901263a5818700d90106020804880fb00a4030407b88e6000a014c02904ea000c01492e5001a0ca403880b301fe4e841174029800635ac07e802900cd015686e80028053000c86e80031ad60392006c00d0062572c12b400d80aa095c11b820b001a000c59f84592cd600a4a308257076e095c5f680990e3a1814064820f014207fc0b387f308562b0403881990336065c57f8b0b0d8e2a52036c3950159015612b8003167e04aa020c0b9000500fe5838757160900b63518280804b00b412b8077000600940588055183e038404c402580c200b412b8077004a033c001921b01320efc60f4037ab0a13ec18e91811a422ad40528288805b01dc06e802d02920182016d62500050016002816a805701840a58070804f0094570823c804b2b840204003800a000a010d31d0499005607483170371001e00992b6800b00540498007000a13d42b98d250131001e0888021000e00fc38b8021000e02d4002857308ae45345a186e90f9601dc8a280c5140d001600282a68043008401380050301008600a80370936122c013809308ae0084002800703a2166401583f3104e456c8668217010e03a401281dd005a02fc0454037802a024c22b9313004e00540498457004211bc00280370b0203a40ee806d23a205640ba815a80db009c01080050f9a20bc983811a806f))) (q (ReplayFast.packedGroup 6 0x25c0f581ef0ab6082400282068013002426584b5003e013401d800b176a2ecc5d3803d0422101c5d8811505ad00f6001809703da1bb40838407176204548508baf004e00be2fd8e292a2d007e00180cd00da40a40ea40098112013401d801100565114004840307fa00bc00f8050801300440058753298200f48768009265a0d9a004c75329822ecc004863b0b8a2ec2004c0b3288a00ac00483ff087e04540814009801200bc05f8050809b2e9401dc00b0056006e03b80688023000c0088001000600ac04982728023000c01d801b00561d4c00885868077002c002803380ee012a00dc01b01ca03743a980cb0275006e001801b00161d4c0199103006e00a412b80d901120a4c018845301064a3a019c7530075006e001802b0023024c000400f80f2001400d801080171d4c05880030056003c04a80970126001400587530002020403c801b002243b40dd81f30065004688187490e9a049400880f2801f00ac00780fb009a00ac3a9805100aa02c45814055800600a404b8753074a05dc10386ed01622cc2026c04b0056017402880290aa60222025c02b001f015c01b400b80561d4c005800f035e0162007c0030056002c0078093007f01e4040400f8006003c015800b00c6025c3a98089009a00dc2c3805708a6012c01f404d8016021c032400f80a60124005802b0ea600140d885190075002e3a9800b001e440c05b8753001e11240054037806e00aa024c02b005200de0288024801f000c015800500aa002c03d86b70ea6022401b808b08a61a6c8838067265a0124032804d05a614040074067815617c406f4037800a022403d86b700560144022802f023203141578073021a0c3c071400b801600dc032c003000a049a02ac02900a2033c05040378a02039425f80fe80171d4c0058019816202e2005c0250016006401b403b816200ea00cc02b0126000c000808100320c0cafb403780060094015875300a2161c014805500750096001802b004a019c020805700dd002e0328443088a000c01587530016000404980a8801700ac3a9800b006e0174074400b8006024c005406580060c2435b802b0ea6019401b80a501260204068831d01c6034c0924065800600ac0518385015e00440098215041a112c096805d0126020202ec02b0ea6014411580a880b30c2407a404b823e035a024c06b01fa1d2a01bc309014d00ce19d82f0805700cc0158053000a012c3a98223006e02c453e403780a60a9c396805c806700dc015802900ca00ac014804b0ea6000c0198075010100ce001858701b22872015c00300920164019802a80df054411e4065828e027a019c059006500e601c8013019100ce00180010066020202cc04b21b20222025c04b005243ac044404b8006012c000808100b2051c11e803380f20c740c9803280b30544025c003009600a411680008097000c024c753019a075487581f1029e095c0248055033e02040a1807502ee079c00d872d0e9229f2024c003019a075487581f1029e095c12d81e9016602ec0408143009605dc0aa80f100f2044c0de4007800e032201bc00300cd00ce06380790886023a013c00303e21bb4125401f800610f4005c0e70101000e0378003089e0222001c097003e000c3a9805900de00cc2c0808900aa002c2a9822b00ee07cc05480ef1605002e037801f00061d4c01980550b020164028800b015203bc520400b80de00cc2c080890936007c02c802709f6149404b94b30e36002c06a8405006e164c133822500ca005a019c033003e000c3a9806f009209fc00f8003019a00cc02c849b03a201b40e080ed03ad0126037808900de007c001875300aa012201dc03b062a1d943af8c008093025c0018059095601dc0f9804796662c743af81e480770c545db8757176900ce27a807b00de00cc22b8db70112126c9879309285500ce037808900de007c001875300aa15cc27a800500f60164227809700a203e40238049098610ea00fc06f019a026422780b300061d4c2f880f70162048a001c003003e00ec0198179045248ac09b813e806701bc0468005013a007c2278033011b00ec001805900de081c11e810506d500ee001801f0236126c070803124da52d40d38256803f01bc04440038006016409481950132014401894b5053d000e0a181290132126c227801f04a608a400b808d00760654001408d80b2007c011810e803f115c037801f00b202b4046412980de0332091c0b9023f0b7488180b680b301bc0668059013101be03784fb00522b84030411d804a01c2037c3e3016201ba087c24d021e042201fc1f3007d01be5f6806e823715fc2c0817880df00a413580608007000c03740b580a20286012823c80a3014405a409b80a2028203bc051013501ce039807680d301a403b4119885201da086c10d00ed01060208076805f00bc03b4095812a01da02bc05700ed01160228076801f01ec007404780f6011a046c08d012d045e05985ee8093012406b40038886000a019c0b30065043e07d931c821703ec85e409f813e025a00cc079003104168698096820702cc32141018166192207fc07b0aa90136280804c81fb01ec098401b80f2006a07dc1f3012d01ce022807281f30144a7480b5011901260988048813f027c11e4089819a0262036c0cd04c500fe01f81e0800701b400140498092) (q (ReplayFast.packedGroup 4 0x2cc003801703c600d40058095004602ac084841d08ca042c3db85851056515409085f10b56129408087410e721de400684e5010a1382006c1ab01d5002e0558003016600fc04840078126030c05d8007007202f4055903b0456045c4394009800601c400480b300a605440f5800b020e04140228095011d002e001807917b10026038804100fe00540884001800600243a9800b0e4a00a4000400b80160094194800d016600243a9805b0156004c05782430031002e015800b012a0472005c00b001e00dcb148088801f000c0158093019e0182005c00f0016012404b802b0ea602c40f98011037606dc1108a971102036c57c4011808e0022006c003000a01ec004802b0ea60144006808908a600c4140802d0041003e01586b900121d4c88e800515f60b6c16982d905960314009805104560302005c02b003600ca004c02b0012025403b800a80131d4c004804300160c1404d804a80130024014800b0056006c01b4009801e025c00483a5001600ac008801b80ee0252008c00313fd003e005802b0036002c3a9800f2982007c030400f8ea602c4004800b00561a7c007807700ad003e001801100561d4c05a800f010100263a980b10011007e85080888013002400f803b012e002c0f6875300be53048508bb517522ebc013802f0006) (ReplayFast.packedGroup 1 0x1800500023c1c000829f00060aa400040058006033a000c071001201f40008005019a007404e804f0162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38551 : (runProg 6 (evenMask 217) (s38551,get4 s38551 0) p38551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h14 h18 h38 h52 h56 h74 h82 h85 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7650,(R u1 Z3 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4782 u8 8),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1761,(R Z5871 u56 56),Z1761,Z1761⟩,⟨(R (R Z2777 u38 38) u56 56),Z6940,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3833,(R Z7805 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z1235,(R Z4902 u8 8),Z1235,Z1235⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6262 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),Z7077,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z567 10),Z4212,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1423 91),Z5366,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),(R Z6536 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3187,Z7343,Z3187,Z3187⟩⟩,⟨⟨Z764,(R Z4500 u56 56),Z764,Z764⟩,⟨(R u27 Z1571 27),Z5595,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2474 108),Z6791,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3299,(R Z7463 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7691,(R u1 Z36 1)⟩,⟨(R (R Z1117 u18 18) u21 21),(R (R Z4809 u8 8) u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z1831,Z6026,Z1831,Z1831⟩,⟨Z2806,(R Z6974 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨Z1252,Z4989,Z1252,Z1252⟩,⟨Z2160,(R Z6318 u104 104),Z2160,Z2160⟩,⟨(R u121 Z2977 121),(R Z7110 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z656,Z4280,Z656,Z656⟩,⟨Z1483,Z5401,Z1483,Z1483⟩,⟨(R Z2378 u78 78),(R Z6590 u99 99),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3206,(R Z7369 u99 99),Z3206,Z3206⟩⟩,⟨⟨Z787,Z4564,Z787,Z787⟩,⟨Z1622,(R Z5694 u56 56),Z1622,Z1622⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z6830 u99 99),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3316,(R (R Z7506 u18 18) u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R (R Z7733 u99 99) u104 104),(R u1 Z103 1)⟩,⟨Z1158,(R (R Z4855 u8 8) u56 56),Z1158,Z1158⟩,⟨(R u101 Z1894 101),(R Z6066 u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2854,(R Z7003 u99 99),Z2854,Z2854⟩⟩,⟨⟨Z393,(R Z4012 u8 8),Z393,Z393⟩,⟨(R u27 Z1363 27),Z5198,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2256 108),(R (R (R Z6366 u18 18) u82 82) u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u52 Z3070 52),(R Z7144 u99 99),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u14 Z681 14),(R Z4356 u56 56),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨Z1513,(R Z5450 u56 56),Z1513,Z1513⟩,⟨Z2418,Z6664,Z2418,Z2418⟩,⟨Z3246,(R (R Z7401 u18 18) u82 82),Z3246,Z3246⟩⟩,⟨⟨(R Z826 u78 78),(R Z4636 u56 56),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1644,(R Z5770 u56 56),Z1644,Z1644⟩,⟨(R u52 Z2650 52),(R Z6860 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3373,(R (R Z7526 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z180,Z3760,(R (R Z7770 u99 99) u104 104),Z180⟩,⟨Z1194,(R Z4877 u8 8),Z1194,Z1194⟩,⟨(R u37 Z1961 37),(R (R Z6114 u18 18) u82 82),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2917 57),Z7035,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 (R u10 Z478 10) 14),Z4072,(R u14 (R u10 Z478 10) 14),(R u14 (R u10 Z478 10) 14)⟩,⟨(R u91 Z1391 91),Z5300,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2272 108),(R Z6462 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3143 121),(R Z7299 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z735,Z4432,Z735,Z735⟩,⟨Z1544,Z5500,Z1544,Z1544⟩,⟨Z2444,(R Z6739 u99 99),Z2444,Z2444⟩,⟨Z3276,Z7438,Z3276,Z3276⟩⟩,⟨⟨(R u91 Z973 91),Z4704,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5839 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2708 37),Z6917,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3443,(R (R Z7554 u18 18) u82 82),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z7658 u99 99),(R u65 Z19 65)⟩,⟨(R u85 Z1072 85),(R Z4789 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1786,Z5968,Z1786,Z1786⟩,⟨Z2790,(R (R Z6947 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3858,(R Z7810 u104 104),(R (R Z295 u69 69) u78 78)⟩,⟨Z1240,Z4929,Z1240,Z1240⟩,⟨Z2112,Z6282,Z2112,Z2112⟩,⟨(R u57 Z2947 57),(R (R Z7083 u18 18) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z596,Z4228,Z596,Z596⟩,⟨(R u91 Z1427 91),Z5373,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z6546,Z2329,Z2329⟩,⟨Z3194,(R Z7353 u99 99),Z3194,Z3194⟩⟩,⟨⟨Z771,Z4516,Z771,Z771⟩,⟨(R u91 Z1585 91),Z5611,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),(R (R (R Z6797 u18 18) u82 82) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3303,Z7474,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z7696,(R u1 Z42 1)⟩,⟨(R u85 Z1125 85),(R Z4815 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 Z1859 108),Z6038,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2830 u56 56),(R Z6984 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z348 u69 69),Z3883,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4997,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2188,Z6340,Z2188,Z2188⟩,⟨(R u121 Z2981 121),(R Z7119 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4296,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1500,Z5405,Z1500,Z1500⟩,⟨Z2382,(R Z6598 u99 99),Z2382,Z2382⟩,⟨Z3210,(R Z7375 u104 104),Z3210,Z3210⟩⟩,⟨⟨Z796,Z4580,Z796,Z796⟩,⟨Z1628,(R Z5734 u56 56),Z1628,Z1628⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6840 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3322,(R (R Z7511 u18 18) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R Z7739 u99 99),(R u65 Z117 65)⟩,⟨(R u85 Z1176 85),(R Z4862 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1899 101),Z6078,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2858,(R Z7008 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R Z403 u104 104),(R Z4028 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u91 Z1378 91),Z5237,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2260 108),(R (R Z6378 u18 18) u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u108 Z3097 108),(R Z7151 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u14 Z685 14),Z4372,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u14 Z1517 14),Z5461,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2428,(R (R Z6717 u18 18) u82 82),Z2428,Z2428⟩,⟨Z3258,(R (R Z7406 u18 18) u82 82),Z3258,Z3258⟩⟩,⟨⟨Z830,Z4656,Z830,Z830⟩,⟨Z1648,Z5776,Z1648,Z1648⟩,⟨(R u52 Z2657 52),Z6875,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3382,(R (R (R (R Z7531 u18 18) u82 82) u99 99) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z186,Z3799,(R (R Z7775 u99 99) u104 104),Z186⟩,⟨Z1203,(R Z4887 u8 8),Z1203,Z1203⟩,⟨(R u37 Z1971 37),(R Z6138 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2931 121),Z7058,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4088,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),(R Z5309 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z6494,Z2276,Z2276⟩,⟨Z3158,(R (R Z7310 u18 18) u82 82),Z3158,Z3158⟩⟩,⟨⟨Z747,Z4448,Z747,Z747⟩,⟨(R Z1550 u78 78),Z5506,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2451,Z6768,Z2451,Z2451⟩,⟨(R Z3285 u56 56),(R Z7445 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u91 Z982 91),(R Z4720 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,(R Z5849 u56 56),Z1726,Z1726⟩,⟨(R u101 Z2734 101),(R Z6923 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3462,(R (R Z7559 u18 18) u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7665 u104 104),(R u65 Z25 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4797 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1818,Z5990,Z1818,Z1818⟩,⟨Z2797,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z300,Z3863,(R Z7817 u104 104),Z300⟩,⟨Z1244,Z4935,Z1244,Z1244⟩,⟨(R u10 Z2137 10),(R (R Z6294 u18 18) u82 82),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u57 Z2951 57),(R (R (R Z7087 u18 18) u82 82) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4240 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1446,(R Z5378 u56 56),Z1446,Z1446⟩,⟨(R u14 Z2342 14),Z6562,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3198,Z7359,Z3198,Z3198⟩⟩,⟨⟨Z775,Z4532,Z775,Z775⟩,⟨(R u91 Z1592 91),Z5636,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2537,(R (R Z6803 u18 18) u82 82),Z2537,Z2537⟩,⟨Z3308,Z7482,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7702 u99 99),(R u65 Z68 65)⟩,⟨Z1135,(R Z4838 u8 8),Z1135,Z1135⟩,⟨(R u37 Z1880 37),(R (R Z6045 u18 18) u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2839,(R Z6992 u99 99),Z2839,Z2839⟩⟩,⟨⟨Z380,Z3891,Z380,Z380⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5005,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2203 108),(R (R Z6354 u18 18) u82 82),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7129 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u14 Z673 14),Z4312,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1504,(R Z5413 u56 56),Z1504,Z1504⟩,⟨Z2394,(R Z6610 u104 104),Z2394,Z2394⟩,⟨Z3232,Z7387,Z3232,Z3232⟩⟩,⟨⟨Z812,Z4600,Z812,Z812⟩,⟨Z1632,(R Z5743 u56 56),Z1632,Z1632⟩,⟨(R u52 Z2600 52),(R (R Z6848 u99 99) u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3337,(R (R Z7516 u18 18) u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R Z7745 u104 104),Z141⟩,⟨Z1182,(R Z4866 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1937 101),Z6090,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2900,(R Z7014 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4036 u8 8) u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1382 91),Z5242,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2264 108),(R (R Z6392 u18 18) u82 82),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3112 57),Z7166,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u14 (R u10 Z689 10) 14),Z4396,(R u14 (R u10 Z689 10) 14),(R u14 (R u10 Z689 10) 14)⟩,⟨Z1528,Z5468,Z1528,Z1528⟩,⟨Z2432,Z6726,Z2432,Z2432⟩,⟨Z3263,Z7424,Z3263,Z3263⟩⟩,⟨⟨Z936,Z4672,Z936,Z936⟩,⟨Z1653,(R Z5783 u56 56),Z1653,Z1653⟩,⟨(R u52 Z2667 52),Z6883,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3388,(R (R (R Z7537 u18 18) u82 82) u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z190,Z3814,(R Z7786 u99 99),Z190⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4892 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),(R (R Z6238 u18 18) u82 82),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2935 121),Z7066,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4104,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),Z5330,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),(R Z6502 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3174,(R (R Z7315 u18 18) u82 82),Z3174,Z3174⟩⟩,⟨⟨Z753,Z4464,Z753,Z753⟩,⟨(R u27 Z1554 27),Z5545,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2461 u44 44),Z6774,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3291,Z7452,Z3291,Z3291⟩⟩,⟨⟨(R u52 Z1007 52),(R Z4746 u8 8),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1736,Z5854,Z1736,Z1736⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6930,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3531,(R (R Z7566 u18 18) u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,Z7685,(R u65 Z32 65)⟩,⟨Z1109,(R Z4804 u8 8),Z1109,Z1109⟩,⟨(R u52 Z1824 52),(R Z6000 u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2802,(R (R Z6957 u18 18) u82 82),Z2802,Z2802⟩⟩,⟨⟨(R Z324 u8 8),Z3873,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1248,(R Z4962 u56 56),Z1248,Z1248⟩,⟨Z2148,Z6310,Z2148,Z2148⟩,⟨(R u121 Z2973 121),(R (R Z7093 u18 18) u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z618,Z4256,Z618,Z618⟩,⟨(R u85 Z1475 85),(R Z5386 u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2361,(R (R Z6572 u99 99) u104 104),Z2361,Z2361⟩,⟨Z3202,(R Z7364 u99 99),Z3202,Z3202⟩⟩,⟨⟨(R u14 Z780 14),Z4548,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R u52 Z2553 52),(R Z6821 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3312,(R (R Z7501 u18 18) u82 82),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R Z7707 u104 104),(R u1 Z92 1)⟩,⟨(R Z1147 u82 82),(R Z4846 u8 8),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1889 101),Z6056,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2847,Z6998,Z2847,Z2847⟩⟩,⟨⟨Z385,(R Z3996 u8 8),Z385,Z385⟩,⟨(R Z1355 u82 82),Z5040,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2252 108),(R (R Z6360 u18 18) u82 82),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7139 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u14 (R u10 Z677 10) 14),Z4332,(R u14 (R u10 Z677 10) 14),(R u14 (R u10 Z677 10) 14)⟩,⟨(R u14 Z1508 14),Z5417,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2406,(R Z6624 u104 104),Z2406,Z2406⟩,⟨Z3239,Z7396,Z3239,Z3239⟩⟩,⟨⟨Z822,Z4616,Z822,Z822⟩,⟨Z1640,Z5760,Z1640,Z1640⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6854 u99 99),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3352,(R (R Z7521 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3754,Z7756,(R Z167 u8 8)⟩,⟨(R u85 Z1188 85),(R Z4871 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1941 101),Z6100,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2909 u104 104),Z7025,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u14 (R u10 Z460 10) 14),Z4056,(R u14 (R u10 Z460 10) 14),(R u14 (R u10 Z460 10) 14)⟩,⟨(R u91 Z1387 91),(R Z5254 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2268 108),(R (R Z6396 u18 18) u82 82),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3136 121),(R (R Z7293 u18 18) u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨Z1535,(R Z5490 u56 56),Z1535,Z1535⟩,⟨Z2437,Z6733,Z2437,Z2437⟩,⟨Z3268,Z7431,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z964 91),Z4688,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,(R Z5803 u56 56),Z1657,Z1657⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6893 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3436,(R (R (R Z7543 u18 18) u82 82) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3823,(R Z7794 u99 99),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1231,(R (R Z4898 u8 8) u56 56),Z1231,Z1231⟩,⟨(R (R Z2032 u38 38) u56 56),Z6252,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2939 121),Z7072,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4120,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),(R Z5348 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z6522,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3181,(R Z7335 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z758,Z4480,Z758,Z758⟩,⟨(R u27 Z1564 27),Z5589,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2467 108),(R Z6784 u99 99),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3295,(R Z7458 u99 99),Z3295,Z3295⟩⟩,⟨⟨Z1032,(R Z4776 u8 8),Z1032,Z1032⟩,⟨Z1755,(R Z5863 u56 56),Z1755,Z1755⟩,⟨Z2758,Z6935,Z2758,Z2758⟩,⟨Z3545,(R Z7644 u104 104),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R (R Z7652 u99 99) u104 104),(R u1 Z8 1)⟩,⟨(R Z1040 u116 116),(R Z4783 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1762,Z5954,Z1762,Z1762⟩,⟨(R (R Z2779 u38 38) u56 56),Z6941,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z285,Z3835,(R Z7806 u104 104),Z285⟩,⟨Z1236,Z4924,Z1236,Z1236⟩,⟨(R u57 Z2067 57),(R Z6264 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),Z7079,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4216,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1424 91),(R Z5369 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),(R Z6538 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3188,(R Z7344 u99 99),Z3188,Z3188⟩⟩,⟨⟨Z765,Z4504,Z765,Z765⟩,⟨(R u27 Z1572 27),Z5596,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2477,(R (R Z6794 u18 18) u82 82),Z2477,Z2477⟩,⟨Z3300,(R Z7465 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3635,Z7692,(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1121 u18 18),(R Z4810 u8 8),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u52 Z1834 52),Z6028,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2824,Z6976,Z2824,Z2824⟩⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,⟨Z1253,Z4992,Z1253,Z1253⟩,⟨(R Z2168 u74 74),Z6328,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2978 121),Z7113,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z660,Z4284,Z660,Z660⟩,⟨(R u85 Z1487 85),Z5402,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2379 u78 78),(R Z6592 u99 99),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3207,(R Z7371 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u14 Z789 14),Z4568,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1624,Z5711,Z1624,Z1624⟩,⟨(R (R Z2590 u82 82) u116 116),(R Z6831 u104 104),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3317,(R (R Z7507 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R Z7735 u99 99),(R u1 Z104 1)⟩,⟨(R Z1170 u21 21),(R Z4857 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1895 101),(R Z6068 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2855,(R Z7004 u99 99),Z2855,Z2855⟩⟩,⟨⟨Z396,(R Z4016 u8 8),Z396,Z396⟩,⟨(R u27 Z1365 27),Z5202,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2257 108),(R (R (R Z6368 u18 18) u82 82) u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3075 u44 44),(R Z7146 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u14 (R u10 Z682 10) 14),Z4360,(R u14 (R u10 Z682 10) 14),(R u14 (R u10 Z682 10) 14)⟩,⟨(R u14 Z1514 14),Z5457,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2420,Z6666,Z2420,Z2420⟩,⟨Z3247,(R (R (R Z7402 u18 18) u82 82) u99 99),Z3247,Z3247⟩⟩,⟨⟨(R Z827 u78 78),Z4640,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1645,Z5773,Z1645,Z1645⟩,⟨(R u52 Z2651 52),(R Z6861 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3375,(R (R Z7528 u18 18) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z182,Z3762,(R (R Z7771 u99 99) u104 104),Z182⟩,⟨Z1199,(R Z4882 u8 8),Z1199,Z1199⟩,⟨(R u37 Z1962 37),Z6122,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2924 57),Z7036,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,⟨(R u91 Z1392 91),Z5301,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2273 108),(R Z6464 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3144 121),Z7301,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z738,Z4436,Z738,Z738⟩,⟨(R Z1547 u78 78),Z5502,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2445,(R Z6740 u104 104),Z2445,Z2445⟩,⟨Z3277,Z7439,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z977 91),Z4708,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5841,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2714 37),(R (R Z6918 u18 18) u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3449,(R (R Z7555 u18 18) u82 82),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7661 u104 104),(R u65 Z21 65)⟩,⟨(R u85 Z1073 85),(R Z4792 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1787,(R (R Z5974 u18 18) u82 82),Z1787,Z1787⟩,⟨Z2792,(R (R Z6948 u18 18) u82 82),Z2792,Z2792⟩⟩,⟨⟨(R Z296 u69 69),Z3859,(R Z7811 u104 104),(R Z296 u69 69)⟩,⟨Z1241,Z4930,Z1241,Z1241⟩,⟨Z2117,Z6284,Z2117,Z2117⟩,⟨(R u57 Z2948 57),(R (R Z7084 u18 18) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4232,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1428 91),Z5375,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,Z6550,Z2332,Z2332⟩,⟨Z3195,(R Z7354 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z772,Z4520,Z772,Z772⟩,⟨(R u91 Z1586 91),(R Z5613 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2519 121),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3304,Z7476,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3642,(R (R Z7697 u99 99) u104 104),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 Z1129 85),(R Z4827 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6040,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z2831 u56 56),Z6986,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z349 u69 69),Z3885,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4999,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),Z6344,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),(R Z7120 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4300 u56 56),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1501,(R Z5408 u56 56),Z1501,Z1501⟩,⟨Z2388,(R Z6600 u99 99),Z2388,Z2388⟩,⟨Z3211,(R Z7376 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z808,Z4584,Z808,Z808⟩,⟨Z1629,Z5736,Z1629,Z1629⟩,⟨Z2594,Z6843,Z2594,Z2594⟩,⟨Z3326,(R (R Z7512 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R Z7740 u99 99),(R u65 Z125 65)⟩,⟨(R u85 Z1177 85),(R Z4863 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1901 101),Z6080,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2887,(R Z7010 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R Z404 u104 104),(R Z4032 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z1379 91),Z5238,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2261 108),(R (R Z6380 u18 18) u82 82),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3100 u116 116),Z7158,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u14 Z686 14),Z4380,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨Z1518,Z5462,Z1518,Z1518⟩,⟨Z2429,(R Z6722 u99 99),Z2429,Z2429⟩,⟨Z3259,(R (R Z7408 u18 18) u82 82),Z3259,Z3259⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z4660 u56 56),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1649,Z5778,Z1649,Z1649⟩,⟨(R u52 Z2661 52),Z6876,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3384,(R (R (R Z7533 u18 18) u82 82) u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z187,Z3810,(R Z7782 u99 99),Z187⟩,⟨Z1206,(R Z4888 u8 8),Z1206,Z1206⟩,⟨(R u37 Z1972 37),Z6146,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2932 121),(R Z7059 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4092,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1396 27),Z5317,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z6496,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3160,(R (R (R Z7311 u18 18) u82 82) u99 99),Z3160,Z3160⟩⟩,⟨⟨Z749,Z4452,Z749,Z749⟩,⟨(R Z1551 u78 78),Z5507,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2455,(R Z6770 u99 99),Z2455,Z2455⟩,⟨(R Z3288 u56 56),Z7447,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z985,Z4724,Z985,Z985⟩,⟨(R Z1733 u38 38),Z5851,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6924 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3463,(R (R Z7560 u18 18) u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,Z7675,(R u65 Z26 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4798 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1819,(R Z5994 u99 99),Z1819,Z1819⟩,⟨Z2799,(R (R Z6953 u18 18) u82 82),Z2799,Z2799⟩⟩,⟨⟨(R Z321 u8 8),Z3864,Z7835,(R Z321 u8 8)⟩,⟨Z1245,Z4940,Z1245,Z1245⟩,⟨(R Z2138 u44 44),(R (R Z6295 u18 18) u82 82),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z7089 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4244,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1447,Z5379,Z1447,Z1447⟩,⟨(R u14 Z2345 14),Z6564,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3199,Z7360,Z3199,Z3199⟩⟩,⟨⟨Z776,Z4536,Z776,Z776⟩,⟨(R u91 Z1596 91),(R Z5639 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,(R (R Z6804 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3309,Z7486,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3651,(R Z7703 u99 99),(R (R Z87 u74 74) u82 82)⟩,⟨Z1136,(R Z4840 u8 8),Z1136,Z1136⟩,⟨(R u37 Z1881 37),(R (R Z6046 u18 18) u82 82),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2840,(R Z6993 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z381,(R Z3976 u8 8),Z381,Z381⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5017 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2222 u99 99),(R (R Z6355 u18 18) u82 82),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7135,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u14 Z674 14),Z4320,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1505,(R Z5414 u56 56),Z1505,Z1505⟩,⟨Z2395,(R Z6612 u104 104),Z2395,Z2395⟩,⟨Z3233,Z7389,Z3233,Z3233⟩⟩,⟨⟨Z813,Z4604,Z813,Z813⟩,⟨Z1634,(R Z5747 u56 56),Z1634,Z1634⟩,⟨(R u52 Z2604 52),(R Z6850 u99 99),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3339,(R (R Z7517 u18 18) u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3743,(R Z7746 u104 104),(R Z163 u8 8)⟩,⟨Z1184,(R Z4867 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1938 101),Z6094,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7015 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4040 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),(R Z5243 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2265 108),(R (R Z6393 u18 18) u82 82),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3117 57),Z7170,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u14 (R u10 Z690 10) 14),Z4404,(R u14 (R u10 Z690 10) 14),(R u14 (R u10 Z690 10) 14)⟩,⟨Z1530,(R Z5469 u56 56),Z1530,Z1530⟩,⟨Z2433,Z6728,Z2433,Z2433⟩,⟨Z3264,(R Z7425 u99 99),Z3264,Z3264⟩⟩,⟨⟨(R u27 Z941 27),Z4676,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,(R Z5784 u56 56),Z1654,Z1654⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z6887 u18 18) u82 82),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,⟨Z3390,(R (R (R Z7538 u18 18) u82 82) u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z191,Z3816,(R Z7788 u99 99),Z191⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4893 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1999 101),(R (R Z6240 u18 18) u82 82),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2936 121),(R (R Z7068 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4108 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),Z5340,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),(R Z6504 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,(R (R Z7317 u18 18) u82 82),Z3178,Z3178⟩⟩,⟨⟨Z754,Z4468,Z754,Z754⟩,⟨(R u27 Z1558 27),(R Z5547 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2462 108),Z6776,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3292,(R (R Z7453 u99 99) u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u52 Z1008 52),(R (R Z4747 u8 8) u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1737 u38 38),(R Z5857 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6931,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3536,Z7633,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,Z7687,(R u65 Z33 65)⟩,⟨Z1110,(R Z4805 u8 8),Z1110,Z1110⟩,⟨Z1825,Z6006,Z1825,Z1825⟩,⟨Z2803,(R (R Z6958 u18 18) u82 82),Z2803,Z2803⟩⟩,⟨⟨Z326,Z3874,Z326,Z326⟩,⟨Z1249,Z4979,Z1249,Z1249⟩,⟨(R u108 Z2154 108),(R Z6313 u99 99),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2974 121),(R (R Z7094 u18 18) u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z619 14),Z4264,(R u14 Z619 14),(R u14 Z619 14)⟩,⟨Z1476,(R Z5393 u56 56),Z1476,Z1476⟩,⟨Z2367,(R Z6578 u99 99),Z2367,Z2367⟩,⟨Z3203,(R Z7365 u99 99),Z3203,Z3203⟩⟩,⟨⟨(R u14 Z781 14),Z4552,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨Z1609,(R Z5668 u56 56),Z1609,Z1609⟩,⟨Z2573,Z6823,Z2573,Z2573⟩,⟨Z3313,(R (R Z7502 u18 18) u82 82),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R Z7709 u104 104),(R u1 Z99 1)⟩,⟨Z1148,(R Z4847 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1890 101),Z6060,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2850,Z6999,Z2850,Z2850⟩⟩,⟨⟨Z387,(R Z4000 u8 8),Z387,Z387⟩,⟨(R Z1356 u74 74),(R Z5043 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2253 108),(R (R Z6362 u18 18) u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7140 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u14 (R u10 Z678 10) 14),Z4344,(R u14 (R u10 Z678 10) 14),(R u14 (R u10 Z678 10) 14)⟩,⟨(R u14 Z1510 14),Z5438,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2411,(R Z6626 u104 104),Z2411,Z2411⟩,⟨Z3240,Z7397,Z3240,Z3240⟩⟩,⟨⟨Z823,Z4620,Z823,Z823⟩,⟨Z1641,(R Z5764 u56 56),Z1641,Z1641⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6855 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3353,(R (R (R Z7522 u18 18) u82 82) u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z172,Z3756,Z7758,Z172⟩,⟨(R u85 Z1189 85),(R Z4874 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1958,Z6106,Z1958,Z1958⟩,⟨(R (R Z2910 u104 104) u116 116),Z7026,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u14 (R u10 Z471 10) 14),Z4060,(R u14 (R u10 Z471 10) 14),(R u14 (R u10 Z471 10) 14)⟩,⟨(R u91 Z1388 91),(R Z5273 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2269 108),Z6452,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3137 121),Z7296,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z726,Z4420,Z726,Z726⟩,⟨Z1537,(R Z5495 u56 56),Z1537,Z1537⟩,⟨Z2438,(R (R Z6734 u18 18) u82 82),Z2438,Z2438⟩,⟨Z3270,Z7432,Z3270,Z3270⟩⟩,⟨⟨(R u91 Z967 91),Z4692,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z5805,Z1658,Z1658⟩,⟨Z2700,Z6895,Z2700,Z2700⟩,⟨Z3437,(R (R (R Z7544 u18 18) u82 82) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3824,(R Z7795 u99 99),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1232,(R (R Z4899 u8 8) u56 56),Z1232,Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),Z6254,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7073 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4192,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),Z5352,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z6524,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3182,Z7337,Z3182,Z3182⟩⟩,⟨⟨Z759,Z4484,Z759,Z759⟩,⟨(R u27 Z1565 27),Z5591,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2468 108),(R Z6785 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3296,(R Z7459 u99 99),Z3296,Z3296⟩⟩,⟨⟨(R Z1036 u82 82),(R Z4777 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1758,(R Z5865 u56 56),Z1758,Z1758⟩,⟨Z2771,Z6936,Z2771,Z2771⟩,⟨Z3546,Z7646,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R Z7654 u99 99),(R u1 Z11 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4786 u8 8),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1763,Z5958,Z1763,Z1763⟩,⟨Z2780,Z6943,Z2780,Z2780⟩⟩,⟨⟨Z289,Z3837,(R Z7807 u104 104),Z289⟩,⟨Z1237,Z4927,Z1237,Z1237⟩,⟨(R u121 Z2093 121),Z6270,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),Z7080,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4220,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1425 91),Z5371,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),(R Z6540 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3192,(R Z7345 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z768,Z4508,Z768,Z768⟩,⟨(R u91 Z1580 91),Z5599,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2480 108),(R (R Z6795 u18 18) u82 82),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3301,(R Z7466 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7694,(R u1 Z39 1)⟩,⟨(R u85 Z1123 85),(R Z4811 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u52 Z1837 52),Z6030,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2827 u56 56),Z6982,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4993,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,Z6332,Z2170,Z2170⟩,⟨(R u121 Z2979 121),Z7115,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4288,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u85 Z1493 85),Z5403,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2380 u78 78),(R Z6594 u99 99),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3208,(R Z7372 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u14 Z790 14),Z4572,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨Z1626,(R Z5713 u56 56),Z1626,Z1626⟩,⟨(R (R Z2591 u82 82) u116 116),Z6834,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3319,(R (R Z7509 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R Z7736 u99 99),(R u65 Z115 65)⟩,⟨Z1173,(R Z4858 u8 8),Z1173,Z1173⟩,⟨(R u101 Z1896 101),(R Z6070 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2856,(R Z7006 u99 99),Z2856,Z2856⟩⟩,⟨⟨(R Z401 u104 104),(R Z4020 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u27 Z1372 27),(R Z5204 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2258 108),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3090 108),(R Z7149 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u14 (R u10 Z683 10) 14),Z4364,(R u14 (R u10 Z683 10) 14),(R u14 (R u10 Z683 10) 14)⟩,⟨Z1515,Z5459,Z1515,Z1515⟩,⟨Z2424,Z6672,Z2424,Z2424⟩,⟨Z3251,(R (R (R Z7403 u18 18) u82 82) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z828,Z4648,Z828,Z828⟩,⟨Z1646,Z5774,Z1646,Z1646⟩,⟨(R u52 Z2655 52),(R Z6862 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3378,(R (R Z7529 u18 18) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3763,(R (R Z7773 u99 99) u104 104),Z184⟩,⟨Z1201,(R Z4883 u8 8),Z1201,Z1201⟩,⟨(R u37 Z1969 37),Z6130,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2929 57),(R (R Z7054 u18 18) u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z5302,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z6486,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3150 121),(R (R Z7308 u18 18) u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z739,Z4440,Z739,Z739⟩,⟨Z1548,(R Z5504 u56 56),Z1548,Z1548⟩,⟨Z2449,Z6745,Z2449,Z2449⟩,⟨Z3280,Z7442,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z979 91),(R Z4712 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5847 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2729 101),Z6921,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3456,(R (R Z7556 u18 18) u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7662 u104 104),(R u65 Z22 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4795 u8 8) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1788,(R (R Z5976 u18 18) u82 82),Z1788,Z1788⟩,⟨Z2794,(R (R Z6949 u18 18) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3860,(R Z7815 u104 104),(R (R Z297 u69 69) u78 78)⟩,⟨Z1242,Z4932,Z1242,Z1242⟩,⟨(R u10 Z2126 10),Z6286,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2949 57),(R (R Z7085 u18 18) u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4236,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1429 91),Z5376,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u14 Z2339 14),Z6552,(R u14 Z2339 14),(R u14 Z2339 14)⟩,⟨Z3196,Z7356,Z3196,Z3196⟩⟩,⟨⟨Z773,Z4524,Z773,Z773⟩,⟨(R u91 Z1590 91),Z5616,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),(R (R Z6800 u18 18) u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3305,Z7477,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R Z7699 u99 99),(R u65 Z62 65)⟩,⟨(R u85 Z1130 85),(R Z4833 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1878 37),Z6042,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2834,Z6989,Z2834,Z2834⟩⟩,⟨⟨(R Z350 u69 69),Z3886,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5000,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),Z6348,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2998,Z7126,Z2998,Z2998⟩⟩,⟨⟨(R Z670 u69 69),Z4304,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1502,Z5409,Z1502,Z1502⟩,⟨Z2389,(R Z6606 u104 104),Z2389,Z2389⟩,⟨Z3219,Z7383,Z3219,Z3219⟩⟩,⟨⟨Z809,Z4588,Z809,Z809⟩,⟨Z1630,Z5737,Z1630,Z1630⟩,⟨(R u52 Z2595 52),Z6846,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3327,(R (R (R Z7513 u18 18) u82 82) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7742 u104 104),(R u65 Z126 65)⟩,⟨(R u85 Z1178 85),(R (R Z4864 u8 8) u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6082,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2889,(R Z7011 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4033 u8 8) u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1380 91),Z5239,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),(R (R Z6384 u18 18) u82 82),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3105,Z7164,Z3105,Z3105⟩⟩,⟨⟨(R u14 Z687 14),Z4384,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u14 Z1520 14),Z5463,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2430,(R Z6723 u104 104),Z2430,Z2430⟩,⟨Z3260,(R (R Z7409 u18 18) u82 82),Z3260,Z3260⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4664,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1651,(R Z5779 u56 56),Z1651,Z1651⟩,⟨(R u52 Z2662 52),Z6881,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3385,(R (R (R Z7534 u18 18) u82 82) u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z188,Z3811,(R Z7784 u99 99),Z188⟩,⟨Z1212,(R (R Z4890 u8 8) u56 56),Z1212,Z1212⟩,⟨(R u37 Z1973 37),Z6148,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2933 121),(R Z7060 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4096,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),Z5321,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),(R Z6498 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3172,(R (R (R Z7312 u18 18) u82 82) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z751,(R Z4456 u56 56),Z751,Z751⟩,⟨(R Z1552 u78 78),Z5508,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2458 u44 44),(R Z6771 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3289 u56 56),Z7450,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z989,Z4728,Z989,Z989⟩,⟨(R Z1734 u38 38),Z5852,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2738 101),Z6926,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3465,(R (R Z7564 u18 18) u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,Z7679,(R u65 Z27 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4801 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u52 Z1821 52),(R Z5996 u99 99),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2800,(R (R Z6954 u18 18) u82 82),Z2800,Z2800⟩⟩,⟨⟨(R Z322 u8 8),Z3866,Z7836,(R Z322 u8 8)⟩,⟨Z1246,Z4942,Z1246,Z1246⟩,⟨(R u108 Z2144 108),(R (R Z6296 u18 18) u82 82),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2953 57),(R (R Z7090 u18 18) u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4248,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1469 u21 21),Z5380,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u14 Z2348 14),Z6568,(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3200,Z7361,Z3200,Z3200⟩⟩,⟨⟨Z777,(R Z4540 u56 56),Z777,Z777⟩,⟨(R u91 Z1597 91),(R Z5648 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2544 52),(R (R Z6805 u18 18) u82 82),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3310,Z7487,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R Z7704 u99 99),Z88⟩,⟨Z1137,(R Z4842 u8 8),Z1137,Z1137⟩,⟨(R u37 Z1885 37),(R (R Z6047 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2841,Z6995,Z2841,Z2841⟩⟩,⟨⟨Z382,(R Z3984 u8 8),Z382,Z382⟩,⟨Z1307,Z5029,Z1307,Z1307⟩,⟨(R u108 Z2250 108),(R (R Z6356 u18 18) u82 82),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7136,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u14 Z675 14),Z4324,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u14 Z1506 14),Z5415,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2398,(R Z6620 u104 104),Z2398,Z2398⟩,⟨Z3234,Z7390,Z3234,Z3234⟩⟩,⟨⟨Z820,(R Z4608 u56 56),Z820,Z820⟩,⟨Z1635,(R Z5748 u56 56),Z1635,Z1635⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6851 u99 99),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3341,(R (R Z7519 u18 18) u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3746,(R Z7747 u104 104),(R Z164 u8 8)⟩,⟨(R u85 Z1186 85),(R Z4869 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1939 101),Z6096,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2907 u116 116),Z7022,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4044 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1384 91),Z5244,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2266 108),(R (R Z6394 u18 18) u82 82),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3118 57),Z7171,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u14 Z691 14),(R Z4408 u56 56),(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1531,(R Z5484 u56 56),Z1531,Z1531⟩,⟨Z2434,Z6729,Z2434,Z2434⟩,⟨Z3265,(R Z7426 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u27 Z945 27),(R Z4680 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1655,(R Z5785 u56 56),Z1655,Z1655⟩,⟨(R (R u52 Z2670 52) u56 56),Z6891,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3432,(R (R (R Z7540 u18 18) u82 82) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z192,Z3817,(R Z7789 u99 99),Z192⟩,⟨Z1228,(R (R Z4894 u8 8) u56 56),Z1228,Z1228⟩,⟨(R u101 Z2000 101),Z6248,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2937 121),Z7070,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4112,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),Z5341,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z6510,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3179,(R (R Z7318 u18 18) u82 82),Z3179,Z3179⟩⟩,⟨⟨Z755,Z4472,Z755,Z755⟩,⟨(R u27 Z1559 27),(R Z5568 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,(R (R Z6779 u18 18) u82 82),Z2464,Z2464⟩,⟨Z3293,(R Z7455 u99 99),Z3293,Z3293⟩⟩,⟨⟨(R u52 Z1009 52),(R Z4768 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1752,(R Z5858 u56 56),Z1752,Z1752⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6932 u18 18) u82 82),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3539,Z7641,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R Z7688 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z1111,(R Z4806 u8 8),Z1111,Z1111⟩,⟨(R u52 Z1828 52),Z6010,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2804,Z6972,Z2804,Z2804⟩⟩,⟨⟨Z331,Z3875,Z331,Z331⟩,⟨Z1250,Z4980,Z1250,Z1250⟩,⟨(R u108 Z2155 108),(R Z6314 u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2975 121),Z7108,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u14 Z621 14),Z4272,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u85 Z1481 85),(R Z5399 u56 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2376,(R Z6580 u99 99),Z2376,Z2376⟩,⟨Z3204,(R Z7367 u99 99),Z3204,Z3204⟩⟩,⟨⟨Z783,Z4556,Z783,Z783⟩,⟨Z1620,(R Z5689 u56 56),Z1620,Z1620⟩,⟨Z2584,Z6826,Z2584,Z2584⟩,⟨Z3314,(R (R (R Z7503 u18 18) u82 82) u99 99),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R Z7710 u104 104),(R u1 Z100 1)⟩,⟨Z1155,(R Z4852 u8 8),Z1155,Z1155⟩,⟨(R u101 Z1891 101),Z6062,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2852,Z7000,Z2852,Z2852⟩⟩,⟨⟨Z390,(R Z4004 u8 8),Z390,Z390⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z5052 u56 56),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2254 108),(R (R Z6364 u18 18) u82 82),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7142 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u14 Z679 14),Z4348,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1511,(R Z5439 u56 56),Z1511,Z1511⟩,⟨Z2414,(R Z6628 u104 104),Z2414,Z2414⟩,⟨Z3241,(R (R Z7399 u18 18) u82 82),Z3241,Z3241⟩⟩,⟨⟨(R Z824 u78 78),Z4624,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1642,Z5768,Z1642,Z1642⟩,⟨(R Z2646 u99 99),(R Z6857 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3359,(R (R (R Z7523 u18 18) u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z178,Z3757,Z7761,Z178⟩,⟨(R u85 Z1190 85),(R Z4875 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1959 37),Z6108,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7029,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u14 (R u10 Z472 10) 14),Z4064,(R u14 (R u10 Z472 10) 14),(R u14 (R u10 Z472 10) 14)⟩,⟨(R u91 Z1389 91),(R Z5294 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2270 108),Z6454,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3138 121),Z7297,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z728,Z4424,Z728,Z728⟩,⟨Z1539,Z5496,Z1539,Z1539⟩,⟨Z2439,Z6736,Z2439,Z2439⟩,⟨Z3271,Z7434,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z970 91),(R Z4696 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5819 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2703 37),Z6896,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3439,(R (R (R Z7545 u18 18) u82 82) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3825,(R Z7796 u99 99),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1233,(R (R Z4900 u8 8) u56 56),Z1233,Z1233⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6258 u99 99),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2941 121),(R Z7074 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,Z4204,Z560,Z560⟩,⟨(R u91 Z1421 91),(R Z5359 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),(R Z6533 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3184,Z7338,Z3184,Z3184⟩⟩,⟨⟨Z760,Z4488,Z760,Z760⟩,⟨(R u27 Z1566 27),Z5593,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2471,Z6787,Z2471,Z2471⟩,⟨Z3297,(R Z7460 u99 99),Z3297,Z3297⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z4778 u8 8),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1759,(R Z5869 u56 56),Z1759,Z1759⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6937 u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3550,Z7647,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z7657 u99 99),(R u1 Z18 1)⟩,⟨(R u85 Z1070 85),(R Z4787 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1773,Z5966,Z1773,Z1773⟩,⟨Z2781,Z6945,Z2781,Z2781⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3854,(R Z7809 u104 104),(R (R Z294 u69 69) u78 78)⟩,⟨Z1239,Z4928,Z1239,Z1239⟩,⟨(R u121 Z2106 121),Z6276,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,Z7081,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u44 44),Z4224,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1426 91),Z5372,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z6545,Z2325,Z2325⟩,⟨Z3193,Z7347,Z3193,Z3193⟩⟩,⟨⟨Z770,Z4512,Z770,Z770⟩,⟨(R u91 Z1584 91),Z5601,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2485 u104 104),(R (R Z6796 u18 18) u82 82),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3302,(R Z7467 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3639,Z7695,(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1124 85),(R Z4812 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1840 u44 44),Z6032,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2829 u56 56),(R Z6983 u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z347 u69 69),Z3882,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4995,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2181,Z6338,Z2181,Z2181⟩,⟨(R u121 Z2980 121),Z7118,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4292,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1496,(R Z5404 u56 56),Z1496,Z1496⟩,⟨(R Z2381 u78 78),(R Z6596 u99 99),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3209,(R Z7374 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u14 Z793 14),(R Z4576 u56 56),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1627,(R Z5728 u56 56),Z1627,Z1627⟩,⟨(R Z2592 u82 82),(R Z6839 u99 99),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3321,(R (R Z7510 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R Z7738 u99 99),(R u65 Z116 65)⟩,⟨(R u85 Z1175 85),(R Z4861 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1898 101),(R Z6072 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2857,(R Z7007 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R Z402 u104 104),(R Z4024 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u27 Z1377 27),(R Z5218 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2259 108),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3094 108),(R Z7150 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u14 (R u10 Z684 10) 14),Z4368,(R u14 (R u10 Z684 10) 14),(R u14 (R u10 Z684 10) 14)⟩,⟨(R u14 Z1516 14),(R Z5460 u56 56),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2427,Z6688,Z2427,Z2427⟩,⟨Z3257,(R (R Z7405 u18 18) u82 82),Z3257,Z3257⟩⟩,⟨⟨(R Z829 u78 78),Z4652,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1647,(R Z5775 u56 56),Z1647,Z1647⟩,⟨(R u52 Z2656 52),Z6869,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3380,(R (R Z7530 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z185,Z3795,(R (R Z7774 u99 99) u104 104),Z185⟩,⟨Z1202,(R (R Z4885 u8 8) u56 56),Z1202,Z1202⟩,⟨(R u37 Z1970 37),(R Z6134 u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2930 121),Z7056,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4084,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,(R Z5308 u56 56),Z1394,Z1394⟩,⟨(R u108 Z2275 108),Z6488,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3155,(R (R Z7309 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z744,Z4444,Z744,Z744⟩,⟨(R Z1549 u78 78),(R Z5505 u56 56),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2450,(R (R Z6765 u18 18) u82 82),Z2450,Z2450⟩,⟨Z3283,(R Z7444 u99 99),Z3283,Z3283⟩⟩,⟨⟨(R u91 Z980 91),(R Z4716 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,(R Z5848 u56 56),Z1712,Z1712⟩,⟨(R u101 Z2732 101),Z6922,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3460,(R (R Z7558 u18 18) u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z7664 u104 104),(R u65 Z23 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4796 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1791,Z5986,Z1791,Z1791⟩,⟨Z2795,(R (R (R Z6950 u18 18) u82 82) u99 99),Z2795,Z2795⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3861,(R Z7816 u104 104),(R (R Z298 u69 69) u78 78)⟩,⟨Z1243,Z4934,Z1243,Z1243⟩,⟨(R u10 Z2135 10),(R (R Z6293 u18 18) u82 82),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2950 57),(R (R (R Z7086 u18 18) u82 82) u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z608,(R Z4239 u56 56),Z608,Z608⟩,⟨(R u91 Z1430 91),Z5377,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨Z3197,Z7357,Z3197,Z3197⟩⟩,⟨⟨Z774,Z4528,Z774,Z774⟩,⟨(R u91 Z1591 91),(R Z5634 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2529 121),(R (R Z6801 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3307,Z7478,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7700 u99 99),(R u65 Z65 65)⟩,⟨(R u85 Z1131 85),(R (R Z4834 u8 8) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1879 37),Z6044,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2837,Z6990,Z2837,Z2837⟩⟩,⟨⟨(R Z352 u69 69),Z3888,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5003,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2197 108),(R (R Z6353 u18 18) u82 82),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7128 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u14 (R u10 Z672 10) 14),Z4308,(R u14 (R u10 Z672 10) 14),(R u14 (R u10 Z672 10) 14)⟩,⟨(R u14 Z1503 14),(R Z5412 u56 56),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2392,(R Z6608 u104 104),Z2392,Z2392⟩,⟨Z3231,Z7385,Z3231,Z3231⟩⟩,⟨⟨Z811,Z4596,Z811,Z811⟩,⟨Z1631,(R Z5739 u56 56),Z1631,Z1631⟩,⟨(R u52 Z2597 52),Z6847,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3331,(R (R (R Z7514 u18 18) u82 82) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3719,(R Z7743 u104 104),(R Z139 u99 99)⟩,⟨Z1180,(R Z4865 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1936 101),Z6084,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2894,(R Z7013 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z406,(R (R Z4035 u8 8) u56 56),Z406,Z406⟩,⟨(R u91 Z1381 91),Z5240,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),(R (R Z6390 u18 18) u82 82),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3106 57),Z7165,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u14 (R u10 Z688 10) 14),Z4388,(R u14 (R u10 Z688 10) 14),(R u14 (R u10 Z688 10) 14)⟩,⟨Z1527,Z5467,Z1527,Z1527⟩,⟨Z2431,Z6725,Z2431,Z2431⟩,⟨Z3262,(R (R Z7410 u18 18) u82 82),Z3262,Z3262⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4668,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1652,Z5780,Z1652,Z1652⟩,⟨(R u52 Z2663 52),Z6882,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3386,(R (R (R Z7536 u18 18) u82 82) u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z189,Z3813,(R Z7785 u99 99),Z189⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4891 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1974 37),Z6158,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2934 121),Z7065,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4100,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),(R Z5323 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2287 37),(R Z6500 u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3173,(R (R Z7314 u18 18) u82 82),Z3173,Z3173⟩⟩,⟨⟨Z752,Z4460,Z752,Z752⟩,⟨Z1553,(R Z5538 u56 56),Z1553,Z1553⟩,⟨(R Z2460 u44 44),Z6773,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R Z3290 u56 56),Z7451,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u52 Z999 52),Z4732,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1735 u38 38),(R Z5853 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2740 101),Z6927,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3483,(R (R Z7565 u18 18) u82 82),Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,Z7680,(R u65 Z31 65)⟩,⟨Z1095,(R Z4803 u8 8),Z1095,Z1095⟩,⟨Z1822,(R Z5998 u104 104),Z1822,Z1822⟩,⟨Z2801,(R (R Z6956 u18 18) u82 82),Z2801,Z2801⟩⟩,⟨⟨(R Z323 u8 8),Z3868,Z7846,(R Z323 u8 8)⟩,⟨Z1247,(R Z4948 u56 56),Z1247,Z1247⟩,⟨(R u108 Z2145 108),Z6308,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2954 57),(R (R Z7092 u18 18) u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4252,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1470,Z5381,Z1470,Z1470⟩,⟨(R Z2350 u38 38),(R (R Z6570 u99 99) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3201,(R (R Z7362 u99 99) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u14 Z778 14),Z4544,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u91 Z1598 91),(R Z5649 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2552 52),Z6819,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3311,Z7488,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R Z7706 u104 104),(R u1 Z89 1)⟩,⟨Z1141,(R Z4843 u8 8),Z1141,Z1141⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6048 u18 18) u82 82),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2842,Z6996,Z2842,Z2842⟩⟩,⟨⟨Z384,(R Z3988 u8 8),Z384,Z384⟩,⟨(R (R Z1354 u74 74) u82 82),Z5034,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u108 Z2251 108),(R (R Z6358 u18 18) u82 82),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7137 u99 99) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u14 (R u10 Z676 10) 14),Z4328,(R u14 (R u10 Z676 10) 14),(R u14 (R u10 Z676 10) 14)⟩,⟨Z1507,Z5416,Z1507,Z1507⟩,⟨Z2401,(R Z6622 u104 104),Z2401,Z2401⟩,⟨Z3236,Z7395,Z3236,Z3236⟩⟩,⟨⟨Z821,Z4612,Z821,Z821⟩,⟨Z1636,(R Z5749 u56 56),Z1636,Z1636⟩,⟨(R Z2642 u116 116),(R Z6853 u99 99),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3351,(R (R Z7520 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3750,Z7754,(R Z166 u8 8)⟩,⟨(R u85 Z1187 85),(R Z4870 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1940 101),Z6098,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7024,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4048 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1385 91),Z5245,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2267 108),(R (R Z6395 u18 18) u82 82),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3132 121),Z7172,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u14 Z695 14),Z4412,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨Z1533,Z5488,Z1533,Z1533⟩,⟨Z2435,Z6730,Z2435,Z2435⟩,⟨Z3267,Z7428,Z3267,Z3267⟩⟩,⟨⟨(R u27 Z954 27),Z4684,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1656,Z5796,Z1656,Z1656⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6892 u99 99),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3434,(R (R (R Z7541 u18 18) u82 82) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z193,Z3818,(R Z7790 u99 99),Z193⟩,⟨Z1229,(R Z4896 u8 8),Z1229,Z1229⟩,⟨(R (R Z2009 u99 99) u104 104),Z6250,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u121 Z2938 121),Z7071,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4116,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),Z5342,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z6512,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3180,Z7333,Z3180,Z3180⟩⟩,⟨⟨Z757,Z4476,Z757,Z757⟩,⟨(R u27 Z1560 27),(R Z5583 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,Z6783,Z2465,Z2465⟩,⟨Z3294,(R Z7456 u99 99),Z3294,Z3294⟩⟩,⟨⟨Z1021,(R Z4769 u8 8),Z1021,Z1021⟩,⟨Z1754,(R Z5859 u56 56),Z1754,Z1754⟩,⟨Z2753,Z6934,Z2753,Z2753⟩,⟨Z3540,(R Z7643 u99 99),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,(R Z7689 u104 104),Z35⟩,⟨Z1115,(R Z4807 u8 8),Z1115,Z1115⟩,⟨(R u52 Z1830 52),Z6022,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2805,(R Z6973 u99 99),Z2805,Z2805⟩⟩,⟨⟨Z332,Z3876,Z332,Z332⟩,⟨Z1251,Z4983,Z1251,Z1251⟩,⟨(R u108 Z2157 108),(R Z6316 u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2976 121),(R Z7109 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z644,Z4276,Z644,Z644⟩,⟨(R u85 Z1482 85),Z5400,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2377 u78 78),(R Z6582 u99 99),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3205,(R Z7368 u99 99),Z3205,Z3205⟩⟩,⟨⟨Z784,Z4560,Z784,Z784⟩,⟨Z1621,Z5691,Z1621,Z1621⟩,⟨(R Z2588 u116 116),Z6827,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3315,(R (R (R Z7504 u18 18) u82 82) u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,Z7725,(R u1 Z101 1)⟩,⟨Z1157,(R Z4854 u8 8),Z1157,Z1157⟩,⟨(R u101 Z1892 101),Z6064,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,(R (R Z7001 u99 99) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z391,(R Z4008 u8 8),Z391,Z391⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z5053 u56 56),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2255 108),(R (R (R Z6365 u18 18) u82 82) u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3052,(R Z7143 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z680 14),Z4352,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u14 Z1512 14),Z5449,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2416,Z6656,Z2416,Z2416⟩,⟨Z3245,(R (R Z7400 u18 18) u82 82),Z3245,Z3245⟩⟩,⟨⟨(R Z825 u78 78),Z4632,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1643,Z5769,Z1643,Z1643⟩,⟨(R u52 Z2649 52),(R Z6858 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3372,(R (R Z7525 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z179,Z3758,Z7766,Z179⟩,⟨Z1193,(R Z4876 u8 8),Z1193,Z1193⟩,⟨(R u37 Z1960 37),Z6110,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2915 57),Z7030,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z475 10),Z4068,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1390 91),(R Z5299 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2271 108),(R Z6458 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3142 121),(R Z7298 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z733,Z4428,Z733,Z733⟩,⟨Z1541,(R Z5499 u56 56),Z1541,Z1541⟩,⟨Z2443,Z6738,Z2443,Z2443⟩,⟨Z3274,(R Z7435 u99 99),Z3274,Z3274⟩⟩,⟨⟨(R u91 Z971 91),Z4700,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5834 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2706 37),Z6899,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3441,(R (R Z7552 u18 18) u82 82),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z247,Z3830,(R Z7803 u104 104),Z247⟩,⟨Z1234,(R Z4901 u8 8),Z1234,Z1234⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6260 u99 99),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),Z7076,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,Z4208,Z565,Z565⟩,⟨(R u91 Z1422 91),Z5363,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),(R Z6534 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3186,Z7340,Z3186,Z3186⟩⟩,⟨⟨Z761,Z4496,Z761,Z761⟩,⟨(R u27 Z1570 27),(R Z5594 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2473 108),Z6790,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3298,(R Z7462 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R Z4781 u8 8),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1760,(R Z5870 u56 56),Z1760,Z1760⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6938 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3551,Z7649,Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38551 ok38551)
