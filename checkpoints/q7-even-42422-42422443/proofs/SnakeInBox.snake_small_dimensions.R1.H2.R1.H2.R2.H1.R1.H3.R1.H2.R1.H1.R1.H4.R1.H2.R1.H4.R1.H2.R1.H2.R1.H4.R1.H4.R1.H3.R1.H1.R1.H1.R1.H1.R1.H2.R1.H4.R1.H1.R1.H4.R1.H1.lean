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
private def s35917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186634616894) (lf 129755526299716) (lf 57349)) (node (lf 1351717) (lf 963864887586111532) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 7822257251347178405932) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 8191291192222633558024) (lf 15772442787) (lf 15772442787))) (node (node (lf 9740061028098481635332) (lf 3408153) (lf 8781695135152958406748) (lf 9740061028098481635332)) (node (lf 1044936279962452104) (lf 1135023667417153620) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 9298276029010826690656) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032805) (lf 990906273405468684) (lf 8121032805) (lf 8121032805))) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 7896071238244798824472) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698586323) (lf 738675004706947098) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983758) (lf 8781496937186935144468) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 33537051025421) (lf 954870333587488792) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 8412724189696705167388) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890978005) (lf 14899634270) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443547861) (lf 8707854079378573721626) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1138823) (lf 8658083905) (lf 114362497499206) (lf 1138823)) (node (lf 125905692598437) (lf 954870335063883822) (lf 125905692598437) (lf 125905692598437)) (node (lf 1056833) (lf 8412679162496524402732) (lf 1056833) (lf 1056833)) (node (lf 128108474425541) (lf 9529573388) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1206988891270258692) (lf 3457321) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315234829) (lf 1135033563021803622) (lf 7315234829) (lf 7315234829)) (node (lf 936859236700815496) (lf 936847137911209992) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835899593) (lf 1071986461069115404) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838725143) (lf 3318163) (lf 5838725143) (lf 5838725143)) (node (lf 466995) (lf 6346391615862070296604) (lf 466995) (lf 466995)) (node (lf 121510330671253) (lf 891802890870874148) (lf 121510330671253) (lf 121510330671253)) (node (lf 8657903697) (lf 8560226080294565445652) (lf 8657903697) (lf 8657903697))) (node (node (lf 121508719730837) (lf 878307490923020316) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860077) (lf 7379535385880762466334) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 1044956071842349148) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238713) (lf 108862657576996) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 1044943973791891526) (lf 1409392645)) (node (lf 6912598055) (lf 1135014320561684532) (lf 6912598055) (lf 6912598055)) (node (lf 11953868501719538221060) (lf 9298276001523035996206) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9003074085041039229092) (lf 846761396367736844) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13959807112) (lf 3408183) (lf 13959807112) (lf 13959807112)) (node (lf 3154436111) (lf 9297861658262689251352) (lf 3154436111) (lf 3154436111)) (node (lf 1925259) (lf 974860) (lf 1925259) (lf 1925259)) (node (lf 876643) (lf 8781532962685419290638) (lf 876643) (lf 876643))) (node (node (lf 84122774184073) (lf 3473779) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564823) (lf 6641602571436743295004) (lf 1564823) (lf 1564823)) (node (lf 122609976533143) (lf 990895284127760444) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 1062930884510711828) (lf 2007267) (lf 2007267))) (node (node (lf 122606218076303) (lf 774706006654812190) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187765) (lf 9371720700947792756776) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612319) (lf 9126903816) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816747) (lf 107764756545596) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1543626759) (lf 3178765) (lf 122060555403356) (lf 1543626759)) (node (lf 7046766629) (lf 1035935129564659776) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 9150611986836148224064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 12616957964) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532527) (lf 7084324427007554584600) (lf 532527) (lf 532527)) (node (lf 14966972615) (lf 1112516660839645198) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639725) (lf 7231817312605183361044) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 7379535384781250838556) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 936857586157355078) (lf 16846135515) (lf 16846135515)) (node (lf 8121131109) (lf 8781532969282489057306) (lf 8121131109) (lf 8121131109))) (node (node (lf 4362313753) (lf 900827139132686376) (lf 4362313753) (lf 4362313753)) (node (lf 103915996946589) (lf 8486529186987256873000) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838173) (lf 103363220307976) (lf 8657838173) (lf 8657838173)) (node (lf 139105067180221) (lf 8781695117560772362300) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 155655) (lf 1148555360443678942) (lf 8560280149878373056580) (lf 155655)) (node (lf 55528894341157) (lf 1026927928967725100) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 7379562415175108132908) (lf 12819325087) (lf 12819325087)) (node (lf 55531981545509) (lf 127552476479496) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9740205152083657170948) (lf 3244315) (lf 1071977666184069212) (lf 9740205152083657170948)) (node (lf 1342130966965370924) (lf 1117015862219309152) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 57729796874249) (lf 9372081032898448162936) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738601) (lf 14898937868) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516339626117) (lf 3408215) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 9298023787849274884120) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 936847139119169562) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712428351662) (lf 8117450179329202356244) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 4093878293) (lf 711654512359882780) (lf 4093878293) (lf 4093878293)) (node (lf 1126004373065261234) (lf 9150611967044938924060) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733455517) (lf 15570231400) (lf 121510733455517) (lf 121510733455517)) (node (lf 1040503) (lf 1044919784536080410) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1204363) (lf 70926889590849) (lf 120959567364166) (lf 1204363)) (node (lf 99517413499013) (lf 1035935128356700206) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953567420) (lf 9150611975841031946284) (lf 12953567420) (lf 12953567420)) (node (lf 125909316706469) (lf 693635708220506124) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1216014783430647814) (lf 3309867) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4094009357) (lf 1144050654123114616) (lf 4094009357) (lf 4094009357)) (node (lf 745551) (lf 990890333439754248) (lf 745551) (lf 745551)) (node (lf 1117020816129425608) (lf 81373390077966) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14429659287) (lf 3391845) (lf 14429659287) (lf 14429659287)) (node (lf 417815) (lf 9371657643955939688476) (lf 417815) (lf 417815)) (node (lf 990909030104334484) (lf 11006271524) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13577380159482921549904) (lf 122055723565076) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 120958896808084) (lf 954870333855924252) (lf 120958896808084) (lf 120958896808084)) (node (lf 68723839311925) (lf 9371846796239801221150) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 135804451029084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1121531563521933496) (lf 8191291207615796346916) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 120960238452816) (lf 4630683653)) (node (lf 15503532199) (lf 1026922978950807610) (lf 15503532199) (lf 15503532199)) (node (lf 125908377215173) (lf 9298023803242437673012) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 990876586591076364) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (node (lf 7449468943) (lf 6346436649659320827928) (lf 7449468943) (lf 7449468943)) (node (lf 6376005711) (lf 135805256138764) (lf 6376005711) (lf 6376005711)) (node (lf 16846266603) (lf 8191291195521168441358) (lf 16846266603) (lf 16846266603))) (node (node (lf 101165338640532) (lf 3375481) (lf 101165338640532) (lf 101165338640532)) (node (lf 2023575) (lf 7822194192156302082076) (lf 2023575) (lf 2023575)) (node (lf 1108007568553853078) (lf 936856486645727300) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 8707601877799440515098) (lf 2023651) (lf 2023651))) (node (node (lf 855771350710796430) (lf 878307491057238046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665325) (lf 8265006128515753967656) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161129118) (lf 78074452492296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16846119099) (lf 882808889648119868) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 79187223900077411688054791) (lf 3293453) (lf 14764998748) (lf 79187223900077411688054791)) (node (lf 89464347826474012186542088) (lf 1135014321366990912) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127008023044231) (lf 9372081002112122585152) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870067985174806694) (lf 936856480001851404) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004497941) (lf 3408201) (lf 29139004497941) (lf 29139004497941)) (node (lf 532521) (lf 8264916047727113371672) (lf 532521) (lf 532521)) (node (lf 14966972559) (lf 1112496870032703508) (lf 14966972559) (lf 14966972559)) (node (lf 138554371817644) (lf 8117261028144852451348) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 8043492070650799079562) (lf 3441023) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526441) (lf 7822284264148849655836) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 999907975236206643) (lf 14967070875) (lf 14967070875)) (node (lf 8389566549) (lf 8707755000186771390490) (lf 8389566549) (lf 8389566549))) (node (node (lf 1297071879068287000) (lf 1116999921246863400) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 7084401006900703232156) (lf 9372062974519473537064) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101313244) (lf 7674728314962298044424) (lf 15101313244) (lf 15101313244)) (node (lf 139104664395965) (lf 8560181070686570725444) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 548883) (lf 70927023841401) (lf 8560289157077627813956) (lf 548883)) (node (lf 95119098552483) (lf 1135001673426501676) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 9298023798844391161900) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918533) (lf 8560280116893024223240) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 13490135177) (lf 3440927) (lf 1062977063999078504) (lf 13490135177)) (node (lf 368677) (lf 1144037463741677664) (lf 368677) (lf 368677)) (node (lf 128107132035271) (lf 806225706286743560) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 1048588) (lf 7047028777) (lf 7047028777))) (node (node (lf 7822122132367603810436) (lf 3178845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 9298167903037351002136) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 990876586591281178) (lf 46734814781461) (lf 46734814781461)) (node (lf 909417) (lf 882786899415564308) (lf 909417) (lf 909417))) (node (node (lf 6241624093) (lf 774704907143184412) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 7084306415907579953182) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 16577822828) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089207) (lf 103365099356196) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597587) (lf 8658034785) (lf 130855172161606) (lf 1597587)) (node (lf 8412526040113757855906) (lf 1144021519413788718) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 9372062976718496792620) (lf 581699) (lf 581699)) (node (lf 134705812644037) (lf 936830091722391564) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11745222791) (lf 3309873) (lf 11745222791) (lf 11745222791)) (node (lf 59927477723149) (lf 6198808653873847435288) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695939) (lf 98416222961676) (lf 1695939) (lf 1695939)) (node (lf 1117020816129196200) (lf 8559982882616152113166) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14429708439) (lf 3408231) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 7084306414808068325404) (lf 1564857) (lf 1564857)) (node (lf 1098999269653250196) (lf 999889283538378788) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 974931) (lf 9933160468) (lf 974931) (lf 974931))) (node (node (lf 4228112411) (lf 1026906486276390940) (lf 4228112411) (lf 4228112411)) (node (lf 33538661785629) (lf 7084324435803647606824) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862875) (lf 127555362357352) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615723) (lf 129753378816036) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221568645) (lf 3424519) (lf 130855843250256) (lf 13221568645)) (node (lf 15503581351) (lf 1144021520219095098) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 9150485886046581620800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777123) (lf 84670985486348) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1812127763) (lf 3309885) (lf 1812127763) (lf 1812127763)) (node (lf 130854635823270) (lf 8264898033328603856920) (lf 130854635823270) (lf 130854635823270)) (node (lf 5302181903) (lf 936847138313863182) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613))) (node (node (lf 32437673631771) (lf 3473785) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 9297933718055750565916) (lf 3825639465) (lf 3825639465)) (node (lf 8255152219) (lf 999906881429028932) (lf 8255152219) (lf 8255152219)) (node (lf 2056403) (lf 8117414153830718210074) (lf 2056403) (lf 2056403))) (node (node (lf 999903581552427150) (lf 1116999920575774750) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021037) (lf 7822320299542938452008) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051153) (lf 7674512142180183867400) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889492541) (lf 122058407919676) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355786375) (lf 3244303) (lf 14899216478) (lf 13355786375)) (node (lf 101716168319113) (lf 1035937878545055816) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 8486529204579442917448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 1062957271447273484) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483379) (lf 9297933715856727310360) (lf 483379) (lf 483379)) (node (lf 1513262256791076936) (lf 9933086740) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8523735143) (lf 7674584206371291693076) (lf 8523735143) (lf 8523735143))) (node (node (lf 1286173) (lf 711652313336627224) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 9298023790048298139676) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 13959618640) (lf 1810525) (lf 1810525)) (node (lf 7852433461) (lf 936833393478991898) (lf 7852433461) (lf 7852433461))) (node (node (lf 1335331) (lf 878297596391964716) (lf 1335331) (lf 1335331)) (node (lf 9298010295745849426076) (lf 8264925065921484406828) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040483) (lf 882780302345797640) (lf 6913040483) (lf 6913040483)) (node (lf 1139548161054572732) (lf 114362363281476) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 8658083961) (lf 1044942874280263748) (lf 1138821)) (node (lf 125905692565667) (lf 878300895061114926) (lf 125905692565667) (lf 125905692565667)) (node (lf 532541) (lf 8412616112101741101100) (lf 532541) (lf 532541)) (node (lf 107598678076773038304280612) (lf 1044909888931430408) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1269899) (lf 3326241) (lf 1269899) (lf 1269899)) (node (lf 4094009381) (lf 1135032463510175844) (lf 4094009381) (lf 4094009381)) (node (lf 114912455598217) (lf 846751500763291656) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608659625) (lf 122054381387788) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230220957885309060) (lf 3342685) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 9150620972045170425880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785989) (lf 135800021843994) (lf 121510330785989) (lf 121510330785989)) (node (lf 7315726417) (lf 8707754996888236507156) (lf 7315726417) (lf 7315726417))) (node (node (lf 51131384569869) (lf 878300893853155356) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 7822194193255813709854) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 1466496) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643749955258445950943288) (lf 8117450188125295378468) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 872488965) (lf 3162371) (lf 8781641079862801956934) (lf 872488965)) (node (lf 8412526040113757855876) (lf 1008913530995081268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 9371846805035894243374) (lf 1728707) (lf 1728707)) (node (lf 134706081079461) (lf 1044916484389896204) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7600842271574514024582) (lf 3473717) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 15839232173) (lf 7822122132363240767512) (lf 15839232173) (lf 15839232173)) (node (lf 1794243) (lf 107764152565772) (lf 1794243) (lf 1794243)) (node (lf 893035) (lf 103363622961166) (lf 893035) (lf 893035))) (node (node (lf 1677910025) (lf 3457393) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 8412471988117571960860) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248573974) (lf 135800692932644) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 679987) (lf 999880489727410196) (lf 679987) (lf 679987))) (node (node (lf 52228882915343) (lf 1134992877333479452) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919687724) (lf 8412490009113151242280) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202833862863) (lf 738665108095467528) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114833147) (lf 990882086565675044) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 882795696851320965) (lf 3227913) (lf 990906275821486160) (lf 882795696851320965)) (node (lf 2751782949) (lf 1008911878976176192) (lf 2751782949) (lf 2751782949)) (node (lf 56630687899719) (lf 9371900858127027437632) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 1044925280483049484) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 3195205) (lf 10403094675) (lf 10403094675)) (node (lf 4362461229) (lf 9297915701458217795608) (lf 4362461229) (lf 4362461229)) (node (lf 14027448519) (lf 990890333842407438) (lf 14027448519) (lf 14027448519)) (node (lf 8389500973) (lf 8560289127390813863950) (lf 8389500973) (lf 8389500973))) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120705081) (lf 7084360458003596869660) (lf 8120705081) (lf 8120705081)) (node (lf 6107586587) (lf 1071964475467087940) (lf 6107586587) (lf 6107586587)) (node (lf 1728691) (lf 7674728324857902694426) (lf 1728691) (lf 1728691))) (node (node (lf 6509813789) (lf 783718703467708456) (lf 6509813789) (lf 6509813789)) (node (lf 139101174472885) (lf 9371846801737359360040) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338129) (lf 666607520231620616) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672658419772) (lf 12617515068) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 130857722298476) (lf 13355901063)) (node (lf 828755251310133384) (lf 1144024265844047944) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 9371981927318366765128) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274537) (lf 1044943972181000204) (lf 7047274537) (lf 7047274537))) (node (node (lf 83418980840616371656237060) (lf 3293521) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1532083) (lf 7084360455804573614104) (lf 1532083) (lf 1532083)) (node (lf 123159329751240) (lf 1062930883168067604) (lf 123159329751240) (lf 123159329751240)) (node (lf 131407411994799) (lf 7305757411287486660628) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6241361947) (lf 878300893584719896) (lf 6241361947) (lf 6241361947)) (node (lf 4094124059) (lf 9150485866255372320796) (lf 4094124059) (lf 4094124059)) (node (lf 12839366271999406669852) (lf 1044949474772582480) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114357) (lf 129752707727386) (lf 16712114357) (lf 16712114357))) (node (node (lf 11208532131) (lf 864785695783780396) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 9150395803058917769260) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 8781541966586139164680) (lf 15772459235) (lf 15772459235)) (node (lf 2089087) (lf 936856483223175236) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 140204578824415) (lf 130855037943876) (lf 155653)) (node (lf 29140078370853) (lf 1008900883859898412) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 8412553061706957799468) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 8560226073697495678984) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9740205143286557491204) (lf 3490073) (lf 1044956068419797084) (lf 9740205143286557491204)) (node (lf 3959808045) (lf 1144030866671910996) (lf 3959808045) (lf 3959808045)) (node (lf 57729796874309) (lf 9372063005305799114848) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 999913472794427404) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 8265006119719660945432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 846761396367941658) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 7305793440084505690132) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129237069837) (lf 1008889888743620632) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528627387) (lf 9150593952646429409308) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218715) (lf 16577708126) (lf 139103322218715) (lf 139103322218715)) (node (lf 16443547829) (lf 990876589007536154) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204359) (lf 70927023611969) (lf 8117504250012521594950) (lf 1204359)) (node (lf 99517145063557) (lf 1008901983371526190) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624304824) (lf 9150593961442522431532) (lf 106115624304824) (lf 106115624304824)) (node (lf 128108474425509) (lf 1044913185854963724) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1171471) (lf 3162411) (lf 1171471) (lf 1171471)) (node (lf 4094009381) (lf 1144040762276560998) (lf 4094009381) (lf 4094009381)) (node (lf 8560226109437932765320) (lf 12013600776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 129750962896908) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893331) (lf 3342687) (lf 10268893331) (lf 10268893331)) (node (lf 466983) (lf 7084261378811794538524) (lf 466983) (lf 466983)) (node (lf 134705007206549) (lf 936838887815667748) (lf 134705007206549) (lf 134705007206549)) (node (lf 1056873) (lf 8707800032884510294036) (lf 1056873) (lf 1056873))) (node (node (lf 103364630364308) (lf 900805696709787676) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570860061) (lf 7379562407478526738462) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 1112516666074136668) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905708437736) (lf 891802894763343908) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 8781713137456840015942) (lf 2483134469)) (node (lf 11342766243) (lf 1144021519816441908) (lf 11342766243) (lf 11342766243)) (node (lf 11953940559313576148996) (lf 7084387492795500675124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8707908163813707907236) (lf 882790193923571724) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1704078) (lf 3424567) (lf 1704078) (lf 1704078)) (node (lf 7449468943) (lf 6346391613663047041048) (lf 7449468943) (lf 7449468943)) (node (lf 1053962173398139018) (lf 2023436) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1007723) (lf 882783600880680974) (lf 1007723) (lf 1007723))) (node (node (lf 101715094446217) (lf 3506547) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023615) (lf 6862963500321660567580) (lf 2023615) (lf 2023615)) (node (lf 1108007568553951430) (lf 999902477677985843) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007251) (lf 1071938083765469204) (lf 2007251) (lf 2007251))) (node (node (lf 122608365592731) (lf 783713205909569566) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187757) (lf 7379481348182792060968) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194702) (lf 990866690986311688) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816731) (lf 8117450201319434911804) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 2617368583) (lf 3195149) (lf 127558113624156) (lf 2617368583)) (node (lf 57727112224777) (lf 1116998270033264704) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 9371972915721065496640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 990895278289027084) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (node (lf 4362444841) (lf 7379472332187444281368) (lf 4362444841) (lf 4362444841)) (node (lf 16040714439) (lf 738671706172063764) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590573) (lf 7305604288900155785236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120407194837147) (lf 3359103) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622761) (lf 8264979100320919928860) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 1112503470458011718) (lf 14832853147) (lf 14832853147)) (node (lf 8121131093) (lf 882790197950447642) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509797401) (lf 1026913083346157608) (lf 6509797401) (lf 6509797401)) (node (lf 139100905971885) (lf 9150611973642008690728) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838161) (lf 8117414143935113560072) (lf 8657838161) (lf 8657838161)) (node (lf 139105067049149) (lf 7674737355146901635140) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 286727) (lf 1148555360443678910) (lf 8707854102468317904964) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1035922481624170540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 7896071249239915102252) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971973) (lf 129751499767816) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10268778631) (lf 3277083) (lf 8707908159957497610334) (lf 10268778631)) (node (lf 1342130966965354530) (lf 1117015865977405536) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12101532530700077023240) (lf 135802302988339) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 57731139051561) (lf 15570108428) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117110136348821) (lf 3424599) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 9371810764144247308312) (lf 103916265447573) (lf 103916265447573)) (node (lf 8043744303020015894674) (lf 12013748250) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 909421) (lf 8560172037099036901396) (lf 909421) (lf 909421))) (node (node (lf 6241361941) (lf 878288799225069596) (lf 6241361941) (lf 6241361941)) (node (lf 9224227824150620029082) (lf 9298275991627431346204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 16577790056) (lf 139103053766813) (lf 139103053766813)) (node (lf 974951) (lf 8781713113267584204826) (lf 974951) (lf 974951)))) (node (node (node (lf 1335435) (lf 8658067553) (lf 122059079008326) (lf 1335435)) (node (lf 125906229502117) (lf 1116988374428614702) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953567416) (lf 9298185928430976794668) (lf 12953567416) (lf 12953567416)) (node (lf 134706081112293) (lf 846758097832804364) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1216014783430770703) (lf 3326251) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7315234829) (lf 1144050657881211000) (lf 7315234829) (lf 7315234829)) (node (lf 876623) (lf 999873890375589896) (lf 876623) (lf 876623)) (node (lf 1117020816129425576) (lf 8559955861018387841038) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10671546515) (lf 3457381) (lf 10671546515) (lf 10671546515)) (node (lf 319511) (lf 6346436651858344083484) (lf 319511) (lf 319511)) (node (lf 1098999269653364884) (lf 12013830180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974965) (lf 127553281785876) (lf 974965) (lf 974965))) (node (node (lf 1302559) (lf 963877533110681628) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 6420241649148895789096) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664121374) (lf 1044957166320730163) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 136905708339384) (lf 120957285662756) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 122059750096976) (lf 4630814725)) (node (lf 11745419427) (lf 1116994971498381370) (lf 11745419427) (lf 11745419427)) (node (lf 117111478853765) (lf 9371846808334429126708) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 999883785980035084) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3178813) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 6420223625954293252120) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465167) (lf 12013535244) (lf 5436465167) (lf 5436465167)) (node (lf 16040943843) (lf 120955809267726) (lf 16040943843) (lf 16040943843))) (node (node (lf 101165338640520) (lf 3408249) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653869361316282518) (lf 8264916049926136627228) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 13154803780) (lf 1794139) (lf 1794139)) (node (lf 2023635) (lf 738675009874329626) (lf 2023635) (lf 2023635))) (node (node (lf 999886538786652302) (lf 900827138461597726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399665309) (lf 9150449844055423057960) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918370892693662) (lf 5682263782215928414216) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9372081034554964132026) (lf 108864268189756) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 9597689991) (lf 3326221) (lf 127558247841886) (lf 9597689991)) (node (lf 92919941079177) (lf 1144019867797536832) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489772093634) (lf 9150539933640156676168) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 13153894412) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3457353) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369129474180087848) (lf 8412490000317058220056) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16040714383) (lf 936830091722645524) (lf 16040714383) (lf 16040714383)) (node (lf 1135037413930598572) (lf 8191048004439824875540) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 8043618172539944263818) (lf 94567328669740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 1044943972181000243) (lf 14698569883) (lf 14698569883)) (node (lf 8389566517) (lf 114359544709146) (lf 8389566517) (lf 8389566517))) (node (node (lf 1297089471254331416) (lf 1135014319756378152) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 9298023808194401697964) (lf 9372080988917983051816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709958095056) (lf 107761266884616) (lf 123709958095056) (lf 123709958095056)) (node (lf 139104127525053) (lf 8707755023276515573828) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 548899) (lf 8658083965) (lf 8707863109667572662340) (lf 548899)) (node (lf 99517145063587) (lf 1135014320024813612) (lf 99517145063587) (lf 99517145063587)) (node (lf 9371810785588751483038) (lf 9371810775139363586092) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930162274341) (lf 8781641045777941495816) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 13490266249) (lf 3178785) (lf 1071984263253835880) (lf 13490266249)) (node (lf 499757) (lf 1117018061242564708) (lf 499757) (lf 499757)) (node (lf 114912455614601) (lf 693629112828510216) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 1044956066809085964) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957885309074) (lf 3195229) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 9371954879332323426328) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672045637) (lf 1044919782925033498) (lf 64327672045637) (lf 64327672045637)) (node (lf 8657952849) (lf 108861583835156) (lf 8657952849) (lf 8657952849))) (node (node (lf 33537050976269) (lf 774704902311346204) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 6641602572536254922782) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 15973376110) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023655) (lf 7305793448880598712356) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597603) (lf 8658034753) (lf 13288603718) (lf 1597603)) (node (lf 8412490009117514285188) (lf 878307492533633076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 9372080991117006307372) (lf 680003) (lf 680003)) (node (lf 134705812644005) (lf 9932275724) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11745353871) (lf 3375413) (lf 11745353871) (lf 11745353871)) (node (lf 130304812884133) (lf 6346382606463792283672) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794255) (lf 135800021008396) (lf 1794255) (lf 1794255)) (node (lf 1117020815994978472) (lf 693632416530776078) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14429642887) (lf 3457383) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 7379454319987958022172) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 1044925280483172388) (lf 1761367) (lf 1761367)) (node (lf 1007699) (lf 8560280123490093989908) (lf 1007699) (lf 1007699))) (node (node (lf 6375596059) (lf 1026927927893983260) (lf 6375596059) (lf 6375596059)) (node (lf 68723570810925) (lf 7379472340983537303592) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195679) (lf 135805256335464) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615675) (lf 130852890460196) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074183301) (lf 3522823) (lf 13959692368) (lf 11074183301)) (node (lf 15503515783) (lf 900827140743299136) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 9298059838636526469184) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608643271) (lf 882795691481792524) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 130853629116558) (lf 8412471985918548705304) (lf 130853629116558) (lf 130853629116558)) (node (lf 7449862223) (lf 9529876494) (lf 7449862223) (lf 7449862223)) (node (lf 68726792478821) (lf 130851414065166) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 50031738724379) (lf 3506553) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639449) (lf 9371720694350722990108) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 1044942877702815812) (lf 6241869851) (lf 6241869851)) (node (lf 2056371) (lf 8560136011600552755226) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140077751713934) (lf 1135014319085289502) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021021) (lf 8412616109902717845544) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329693) (lf 81372987424776) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889361469) (lf 127555966140476) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 10134610055) (lf 3260687) (lf 129757942218856) (lf 10134610055)) (node (lf 128105521160357) (lf 1117002668079775816) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466157489704943750) (lf 9150611991234194735176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 107760730013708) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980732527781374738436) (lf 3178833) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 417827) (lf 9371720692151699734552) (lf 417827) (lf 417827)) (node (lf 14027448521) (lf 16577101844) (lf 14027448521) (lf 14027448521)) (node (lf 7449927727) (lf 90169885884436) (lf 7449927727) (lf 7449927727))) (node (node (lf 1946378261) (lf 774702708119928856) (lf 1946378261) (lf 1946378261)) (node (lf 16711622809) (lf 9371810766343270563868) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 16577593424) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980582645) (lf 120956614574106) (lf 16980582645) (lf 16980582645))) (node (node (lf 303139) (lf 878300894926897196) (lf 303139) (lf 303139)) (node (lf 9298023808193998979228) (lf 6862999537914772619308) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7181475939) (lf 7674737322161552801800) (lf 7181475939) (lf 7181475939)) (node (lf 1139548160517701820) (lf 8117504248913009967172) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204357) (lf 70927023808609) (lf 8781713136357328388164) (lf 1204357)) (node (lf 125906229436579) (lf 878307492130979886) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575997) (lf 9298059827641410191404) (lf 8657575997) (lf 8657575997)) (node (lf 107598382910851810972958756) (lf 1062924287440945160) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 147336437276676) (lf 3195173) (lf 147336437276676) (lf 147336437276676)) (node (lf 3020201997) (lf 1144039659006836836) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 846775145363636232) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1062977062656868364) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080579607) (lf 3162463) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759956) (lf 9298275989428408090648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785941) (lf 846766893926080548) (lf 121510330785941) (lf 121510330785941)) (node (lf 893033) (lf 891794098670321684) (lf 893033) (lf 893033))) (node (node (lf 103914386186389) (lf 837755301926486044) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504365) (lf 8264916051025648255006) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135028616763703452) (lf 1048695) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 13872528070710259515448) (lf 8191237164420267802660) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 990900778263347270) (lf 1409359877)) (node (lf 3154452519) (lf 1026919680415924276) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 9150593962542034059310) (lf 1859779) (lf 1859779)) (node (lf 130307497435301) (lf 1062930883167813644) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14026924169) (lf 3506485) (lf 14026924169) (lf 14026924169)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 114361222430732) (lf 1925315) (lf 1925315)) (node (lf 7449960547) (lf 846754803861651470) (lf 7449960547) (lf 7449960547))) (node (node (lf 1677893641) (lf 3482023) (lf 1677893641) (lf 1677893641)) (node (lf 1466535) (lf 8486258964412544385052) (lf 1466535) (lf 1466535)) (node (lf 103367511432038389123694614) (lf 891816085010481203) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 8707908119275567382548) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86441664369572064459407374) (lf 1135014318951071772) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 95509714830349899919622172) (lf 8486276985408123666472) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862815) (lf 882780298318807048) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599019) (lf 999889285820432420) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1105927) (lf 3260681) (lf 8560289163674697580624) (lf 1105927)) (node (lf 2751782921) (lf 1008913531800387648) (lf 2751782921) (lf 2751782921)) (node (lf 47833655336967) (lf 9150593972437638709312) (lf 47833655336967) (lf 47833655336967)) (node (lf 131407143526599) (lf 1062939679260966924) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161191059) (lf 3227973) (lf 14161191059) (lf 14161191059)) (node (lf 385069) (lf 6420241640352802766872) (lf 385069) (lf 385069)) (node (lf 14966989007) (lf 999897533097164814) (lf 14966989007) (lf 14966989007)) (node (lf 13429788191944845590572) (lf 8781695092272004923406) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10404369013426501156891) (lf 3391869) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825541145) (lf 8264952078723155656732) (lf 3825541145) (lf 3825541145)) (node (lf 8255135771) (lf 1112519962998456388) (lf 8255135771) (lf 8255135771)) (node (lf 9224480056518695862450) (lf 107762474844186) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4362330137) (lf 878297596123529256) (lf 4362330137) (lf 4362330137)) (node (lf 106115557073053) (lf 9150593959243499175976) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838175) (lf 84671522357256) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658288700) (lf 8191345264005464424508) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 15838740588) (lf 13356032135)) (node (lf 1044936279962468516) (lf 1144024269602144328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 9298276015816687157320) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 1062958370958917644) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 99516071190675) (lf 3342673) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 7084387477402337886232) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 1062930883906732052) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 103364025614356) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944730714125) (lf 864774700667502616) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341787) (lf 9371846795140289593372) (lf 4228341787) (lf 4228341787)) (node (lf 12839492374438441861148) (lf 1112516665268830288) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549861) (lf 130852219371546) (lf 16980549861) (lf 16980549861))) (node (node (lf 15235063971) (lf 878307491996762156) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 9297969755648862617644) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 891787501600555016) (lf 15369789603) (lf 15369789603)) (node (lf 70927023726687) (lf 120959433146436) (lf 70927023726687) (lf 70927023726687)))))) (node (node (node (node (node (lf 286725) (lf 140204578824383) (lf 13154385988) (lf 286725)) (node (lf 55528357437477) (lf 1008913530458210348) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 9150422824656682041388) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 120955406614536) (lf 1876069) (lf 1876069))) (node (node (lf 9740205152082650513412) (lf 3162395) (lf 8781713149551467921500) (lf 9740205152082650513412)) (node (lf 1342104577880981538) (lf 1135024766928781398) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 44535120437257) (lf 9372081019704308629600) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258153) (lf 1044949469739221004) (lf 7047258153) (lf 7047258153))) (node (node (lf 99516071190661) (lf 3490133) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 8412580072309605793816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 846775146571595802) (lf 14698602707) (lf 14698602707)) (node (lf 1076488969238724782) (lf 7674728321559367811092) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 51131384569883) (lf 1116999920173121560) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393243) (lf 9298167905236374257692) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 15570108467) (lf 123709890977949) (lf 123709890977949)) (node (lf 16443416757) (lf 8560289133987883630618) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335431) (lf 8658067577) (lf 8560226107782356140102) (lf 1335431)) (node (lf 125906229469349) (lf 1026916381881040942) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115624304824) (lf 9371954890327439704108) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307497681093) (lf 1062927584632881164) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1215997190170861574) (lf 3195179) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3020201997) (lf 1135043454868357240) (lf 3020201997) (lf 3020201997)) (node (lf 1044945627757707400) (lf 16577003528) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 130850474541068) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671562903) (lf 3514795) (lf 10671562903) (lf 10671562903)) (node (lf 516147) (lf 7895918118056491204636) (lf 516147) (lf 516147)) (node (lf 134704470204565) (lf 936847139790258212) (lf 134704470204565) (lf 134704470204565)) (node (lf 860241) (lf 8781587009179482718228) (lf 860241) (lf 860241))) (node (node (lf 120956816408724) (lf 900827138327379996) (lf 120956816408724) (lf 120956816408724)) (node (lf 35738221977645) (lf 8265006123018195828766) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 1071977664975962163) (lf 69825498701855) (lf 69825498701855)) (node (lf 1121531563521933496) (lf 114360215797796) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1062958372301406278) (lf 4630618117)) (node (lf 11745435815) (lf 864793392365174842) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115941660810297348) (lf 9297996781644673400884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 936833390257324044) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13959807112) (lf 3522871) (lf 13959807112) (lf 13959807112)) (node (lf 3154436111) (lf 7084261376612771282968) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 135804584968204) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 108861181181966) (lf 16040960235) (lf 16040960235))) (node (node (lf 828746454143238280) (lf 3539315) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1368215) (lf 7084324429206577840156) (lf 1368215) (lf 1368215)) (node (lf 1108007568553951382) (lf 1044938474622779443) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 7674584209669826576410) (lf 2007219) (lf 2007219))) (node (node (lf 122606218043535) (lf 837756401438113822) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 8264925063722461151272) (lf 106115557187741) (lf 106115557187741)) (node (lf 8265145767599913156766) (lf 1044909887320064008) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816699) (lf 8560172059089269456956) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 129757136912476) (lf 4764852231)) (node (lf 3825541129) (lf 1116999922857476160) (lf 3825541129) (lf 3825541129)) (node (lf 127008023060679) (lf 9298276011418640646208) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 1044938474622779404) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 29138736029715) (lf 3211591) (lf 29138736029715) (lf 29138736029715)) (node (lf 368681) (lf 7822194189957278826520) (lf 368681) (lf 368681)) (node (lf 13893165199) (lf 846775146168942612) (lf 13893165199) (lf 13893165199)) (node (lf 138554371817700) (lf 7674539170375017906196) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 9297996768450533867548) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 13289021510) (lf 14967070931) (lf 14967070931)) (node (lf 8121131061) (lf 108861986488346) (lf 8121131061) (lf 8121131061))) (node (node (lf 6510092317) (lf 1026927928699289640) (lf 6510092317) (lf 6510092317)) (node (lf 139100905971869) (lf 9150620980841263448104) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212113) (lf 8560136001704948105224) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664527069) (lf 108864805060676) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 548871) (lf 1148555360443547838) (lf 8781641078763290329156) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1116987274916986924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971941) (lf 130851011411976) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 92919001325703) (lf 3293467) (lf 1044957167931424862) (lf 92919001325703)) (node (lf 1342130966965370914) (lf 1135030264486920288) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 114912455614661) (lf 98415417589768) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032777) (lf 15838576652) (lf 8121032777) (lf 8121032777))) (node (node (lf 117110136283269) (lf 3473751) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 9371846792941266337816) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 10335739930) (lf 1744981) (lf 1744981)) (node (lf 8657952873) (lf 8707745989688981749780) (lf 8657952873) (lf 8657952873))) (node (node (lf 4093878285) (lf 756690508633669660) (lf 4093878285) (lf 4093878285)) (node (lf 1126003273486450842) (lf 9372062967922403770396) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218709) (lf 15839158380) (lf 139103322218709) (lf 139103322218709)) (node (lf 974935) (lf 1062934183045595162) (lf 974935) (lf 974935)))) (node (node (node (lf 1597579) (lf 8658067521) (lf 127556637229126) (lf 1597579)) (node (lf 125906229436549) (lf 1116999921649516590) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953551032) (lf 9371972904725949218860) (lf 12953551032) (lf 12953551032)) (node (lf 130307766132933) (lf 882786895388639244) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9961593105864873598982) (lf 3178801) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 33538124849165) (lf 1144052856904466556) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 98415418540040) (lf 876635) (lf 876635)) (node (lf 1049465172316979368) (lf 6936669404126758780942) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14429642899) (lf 3539301) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 6420223628153316507676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098995421161226388) (lf 11006828580) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 958563) (lf 129752305074196) (lf 958563) (lf 958563))) (node (node (lf 2080595991) (lf 1008892087766876188) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311917) (lf 6641602578033813061672) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658223678075989245982) (lf 1071984262045827123) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 2056315) (lf 122056797306916) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3358983) (lf 127557308317776) (lf 10000343173)) (node (lf 15503515811) (lf 1116999922454822970) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276696404162) (lf 9298023806540972556346) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029942616135) (lf 1044919782924828684) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 3195197) (lf 1812111379) (lf 1812111379)) (node (lf 131404458745999) (lf 7084306412609045069848) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989319) (lf 16576937996) (lf 6375989319) (lf 6375989319)) (node (lf 16846282987) (lf 122055320911886) (lf 16846282987) (lf 16846282987))) (node (node (lf 101165338624136) (lf 3424633) (lf 101165338624136) (lf 101165338624136)) (node (lf 1515577) (lf 8412490002516081475612) (lf 1515577) (lf 1515577)) (node (lf 6376104027) (lf 16577495108) (lf 6376104027) (lf 6376104027)) (node (lf 2023603) (lf 7305757414586021543962) (lf 2023603) (lf 2023603))) (node (node (lf 999903581552459926) (lf 1008893187278503966) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021045) (lf 9298023796645367906344) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 7231790284410349322248) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2072701) (lf 114361826410556) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 129757271130206) (lf 10134560903)) (node (lf 128104447402149) (lf 1144021520621748288) (lf 128104447402149) (lf 128104447402149)) (node (lf 7896134315035445444742) (lf 9371900862525073948744) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274597) (lf 990899676335603724) (lf 7047274597) (lf 7047274597))) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 8486276976612030644248) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 936847138716516372) (lf 1712209) (lf 1712209)) (node (lf 138554371768492) (lf 693635715065659412) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 8043618171440365453450) (lf 702645114081869848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 8412580074508629049372) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 13959299123) (lf 16846119067) (lf 16846119067)) (node (lf 7852564565) (lf 8117504225823265783834) (lf 7852564565) (lf 7852564565))) (node (node (lf 1297089473536049180) (lf 1144021519011135528) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 9298023808194401697948) (lf 7084333445201925619756) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101313232) (lf 8560172030501967134728) (lf 15101313232) (lf 15101313232)) (node (lf 1139548161054703836) (lf 8781541999571487998020) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023841377) (lf 8707908145663846449220) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 1144008872681259052) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 7896107278036934131756) (lf 1581121) (lf 1581121)) (node (lf 64328208785445) (lf 990866693402886152) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7379454317793297612932) (lf 3211553) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 368653) (lf 1117018065000661092) (lf 368653) (lf 368653)) (node (lf 128106595147913) (lf 806229004821676040) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835916005) (lf 1062970465587003404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230218758660702340) (lf 3244381) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 8486529178191163850776) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 1062934181702950938) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056879) (lf 8117459186528457113620) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 878296495806578716) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026797) (lf 6862963501421172195358) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520916) (lf 16577839214) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023639) (lf 7674728330355460833316) (lf 2023639) (lf 2023639)))) (node (node (node (lf 7158066364012550996100) (lf 70926620958785) (lf 8560280150977884684358) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 900827139937992756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 7379562416274619760686) (lf 1614019) (lf 1614019)) (node (lf 128108474179749) (lf 990873288056143884) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13892837519) (lf 3391797) (lf 13892837519) (lf 13892837519)) (node (lf 12617883812) (lf 7084252369413516525592) (lf 12617883812) (lf 12617883812)) (node (lf 1925327) (lf 103366105989132) (lf 1925327) (lf 1925327)) (node (lf 1925227) (lf 90169483231246) (lf 1925227) (lf 1925227))) (node (node (lf 7895918115861830975622) (lf 3309933) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 7822176177757792567324) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248672278) (lf 1071946878650048548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007667) (lf 8707854076080038838292) (lf 1007667) (lf 1007667))) (node (node (lf 2080563215) (lf 1116978478823964700) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810909) (lf 7822194198753371848744) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 135805658988654) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833403) (lf 11006902308) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 8560280156475442823248) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 954870336271843392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276495052932) (lf 9371846814931498893376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777095) (lf 11006148620) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130854635823246) (lf 8486258962213521129496) (lf 130854635823246) (lf 130854635823246)) (node (lf 6375989263) (lf 12013649934) (lf 6375989263) (lf 6375989263)) (node (lf 8389501029) (lf 9530507278) (lf 8389501029) (lf 8389501029))) (node (node (lf 32437673615379) (lf 3187075) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120639541) (lf 7084333436405832597532) (lf 8120639541) (lf 8120639541)) (node (lf 8255168603) (lf 1112516664463523908) (lf 8255168603) (lf 8255168603)) (node (lf 1859795) (lf 8707709964190497603610) (lf 1859795) (lf 1859795))) (node (node (lf 2080612377) (lf 774711504212951080) (lf 2080612377) (lf 2080612377)) (node (lf 106115557138605) (lf 8486403086197690269736) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338141) (lf 8191020976244990836744) (lf 6510338141) (lf 6510338141)) (node (lf 68726792364093) (lf 129754989428796) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208351879) (lf 3326223) (lf 130857453863016) (lf 11208351879)) (node (lf 128104447385737) (lf 1117002671837872200) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 9371972920119112007752) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 13288128524) (lf 8121032807) (lf 8121032807))) (node (node (lf 83418980840616371656237074) (lf 3211601) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 417811) (lf 7084333434206809341976) (lf 417811) (lf 417811)) (node (lf 15101206735) (lf 990873288056397844) (lf 15101206735) (lf 15101206735)) (node (lf 8523735087) (lf 738671711339446292) (lf 8523735087) (lf 8523735087))) (node (node (lf 1946378253) (lf 878296495538143256) (lf 1946378253) (lf 1946378253)) (node (lf 9150449853405299277976) (lf 8265042150715703230492) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718556701) (lf 990906273405468723) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114405) (lf 122056126218266) (lf 16712114405) (lf 16712114405))) (node (node (lf 319523) (lf 837764098019508268) (lf 319523) (lf 319523)) (node (lf 4362592315) (lf 7084360466799689891884) (lf 4362592315) (lf 4362592315)) (node (lf 6778806307) (lf 108860778528776) (lf 6778806307) (lf 6778806307)) (node (lf 9335178535360133824700) (lf 8191291225207982391364) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 70927023808577) (lf 1062957272789778500) (lf 1335429)) (node (lf 99517413531813) (lf 900815592314437678) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575997) (lf 9371846803936382615596) (lf 8657575997) (lf 8657575997)) (node (lf 107598678076773038304034852) (lf 1071931486695702536) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 147337511018500) (lf 3227941) (lf 147337511018500) (lf 147337511018500)) (node (lf 7315234853) (lf 1144039662764933220) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035209) (lf 882803942382665736) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 1071984262045827084) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1677910023) (lf 3211615) (lf 1677910023) (lf 1677910023)) (node (lf 9002839869819446395028) (lf 9372062965723380514840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 882803944261713956) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056877) (lf 114359142055956) (lf 1056877) (lf 1056877))) (node (node (lf 121506572230805) (lf 878304192388087836) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504349) (lf 8412490003615593103390) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232471708) (lf 2023552) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 13872496543863466164280) (lf 8707745998485074772004) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 8707863110767084290118) (lf 2483101701)) (node (lf 2751782919) (lf 1026927929504596020) (lf 2751782919) (lf 2751782919)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 1071938082556772364) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1163400) (lf 3522869) (lf 1163400) (lf 1163400)) (node (lf 385039) (lf 8412417942723020161048) (lf 385039) (lf 385039)) (node (lf 1925339) (lf 417804) (lf 1925339) (lf 1925339)) (node (lf 8255299691) (lf 107761669537806) (lf 8255299691) (lf 8255299691))) (node (node (lf 3825410057) (lf 3359091) (lf 3825410057) (lf 3825410057)) (node (lf 1466519) (lf 9150341751067296202780) (lf 1466519) (lf 1466519)) (node (lf 122609976631495) (lf 12616958003) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 1044916486001197076) (lf 2023669) (lf 2023669))) (node (node (lf 87421577519247) (lf 1144000076588236828) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714816837451367415836) (lf 9150359772062875484200) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699612375) (lf 891787497707765768) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980599003) (lf 8781713118765142343716) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 999913475076243536) (lf 1006706695)) (node (lf 3825541157) (lf 1026926277485690944) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768226848834) (lf 9298167925027583557696) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 127008828350631) (lf 90168543707148) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161207443) (lf 3260741) (lf 14161207443) (lf 14161207443)) (node (lf 4362461225) (lf 6641602569237720039448) (lf 4362461225) (lf 4362461225)) (node (lf 16040730831) (lf 1112511163281424398) (lf 16040730831) (lf 16040730831)) (node (lf 139104127639781) (lf 1044913187466313742) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10404369013426366930962) (lf 3416479) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639529) (lf 9297969746852769595420) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 107764153057348) (lf 14967087323) (lf 14967087323)) (node (lf 2007157) (lf 8117450182627737239578) (lf 2007157) (lf 2007157))) (node (node (lf 6509813785) (lf 878300894658461736) (lf 6509813785) (lf 6509813785)) (node (lf 139101174472877) (lf 9298167911833444024360) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313297) (lf 693629117995892744) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852565098911132447113276) (lf 8560280145480326545468) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1122313) (lf 3277077) (lf 15972958318) (lf 1122313)) (node (lf 1044928033423917192) (lf 1008922877850550356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874311) (lf 9372062992111659581512) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 108860241657868) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516339626131) (lf 3227987) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 7379562404179991855128) (lf 1466515) (lf 1466515)) (node (lf 102157552558725185994768402) (lf 1071938082557026324) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773452463) (lf 8117414150532183326740) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537051025429) (lf 878307490654584856) (lf 33537051025429) (lf 33537051025429)) (node (lf 8254873627) (lf 8265105201110486532124) (lf 8254873627) (lf 8254873627)) (node (lf 12839492372788973043740) (lf 1062963873282097232) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549845) (lf 10335813658) (lf 16980549845) (lf 16980549845))) (node (node (lf 15235080355) (lf 954857688331354156) (lf 15235080355) (lf 15235080355)) (node (lf 8523341871) (lf 9371756731943835041836) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 114358336749576) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634747998) (lf 122058944790596) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))))) (node (node (node (node (node (lf 548869) (lf 140203773386943) (lf 8191345268403510935620) (lf 548869)) (node (lf 55528894308389) (lf 1026915282369413164) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 9297996777246626889772) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 122054918258696) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9740205152083657170950) (lf 3195163) (lf 1062970466929311836) (lf 9740205152083657170950)) (node (lf 1342130966160048162) (lf 1026943873429831776) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 57729259970569) (lf 9150621013826612281444) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 14764703756) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 9150449835259330035736) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 936833390257528858) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696787118) (lf 107762072190996) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1946329101) (lf 1135014318682636312) (lf 1946329101) (lf 1946329101)) (node (lf 855787295844221082) (lf 9371954881531346681884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053766869) (lf 15570722920) (lf 139103053766869) (lf 139103053766869)) (node (lf 991351) (lf 8707908122574102265882) (lf 991351) (lf 991351)))) (node (node (node (lf 1597575) (lf 70926889590881) (lf 936857582734803014) (lf 1597575)) (node (lf 125905424130181) (lf 1026927929101942830) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115624304824) (lf 8486529189186280128556) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307497681061) (lf 78073915621388) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1216014782356905990) (lf 3244331) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7315234853) (lf 1135043458626453624) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249731208) (lf 990866690986631176) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835670185) (lf 5682263785514463297550) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893319) (lf 3375461) (lf 10268893319) (lf 10268893319)) (node (lf 417831) (lf 8264852999531353325596) (lf 417831) (lf 417831)) (node (lf 1098999269653364932) (lf 1112503468176310308) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056849) (lf 120956211920916) (lf 1056849) (lf 1056849))) (node (node (lf 120958896808090) (lf 954848892238331932) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738221977629) (lf 9150449838557864919070) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 120958292590684) (lf 69825364418591) (lf 69825364418591)) (node (lf 136905708437688) (lf 8117504231320823922724) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1071965571556163654) (lf 2483200005)) (node (lf 11342766215) (lf 878307492936286266) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910645915652) (lf 7822284277342989189172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074083391570215076) (lf 10334978060) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1704072) (lf 3359035) (lf 1704072) (lf 1704072)) (node (lf 4228243471) (lf 8264852997332330070040) (lf 4228243471) (lf 4228243471)) (node (lf 5436465223) (lf 127555362160652) (lf 5436465223) (lf 5436465223)) (node (lf 15906726115) (lf 114358739402766) (lf 15906726115) (lf 15906726115))) (node (node (lf 84122707067016) (lf 3252619) (lf 84122707067016) (lf 84122707067016)) (node (lf 2023591) (lf 7379472334386467536924) (lf 2023591) (lf 2023591)) (node (lf 1108003719927611542) (lf 1071960072789655603) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 90170288537626) (lf 2056439) (lf 2056439))) (node (node (lf 122608365592719) (lf 864777999202385950) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 7379562412976084877352) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161194654) (lf 74775380721672) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16846250171) (lf 8781532987974186729532) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764917767) (lf 3260685) (lf 130856648556636) (lf 4764917767)) (node (lf 7046766601) (lf 1135012668542779456) (lf 7046766601) (lf 7046766601)) (node (lf 127008023109831) (lf 9372062987713613070400) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 891820483057057804) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46730922074131) (lf 3227975) (lf 46730922074131) (lf 46730922074131)) (node (lf 532525) (lf 7895981166252251250712) (lf 532525) (lf 532525)) (node (lf 16040845519) (lf 882803943187972116) (lf 16040845519) (lf 16040845519)) (node (lf 130307833233580) (lf 84672327663636) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6862900449933387776138) (lf 3408255) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 7379562406379015110684) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 16577511494) (lf 16846151899) (lf 16846151899)) (node (lf 8389566565) (lf 8117459189826991996954) (lf 8389566565) (lf 8389566565))) (node (node (lf 6510092313) (lf 1035935127954047016) (lf 6510092313) (lf 6510092313)) (node (lf 139100905906333) (lf 9298275998224501112872) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709958095056) (lf 7305793433487435923464) (lf 123709958095056) (lf 123709958095056)) (node (lf 139104664527037) (lf 8117459212916736180292) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 286739) (lf 1148553160883421374) (lf 990899678751719492) (lf 286739)) (node (lf 88255274414894044026257412) (lf 1116999921515298860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 9150449846254446313516) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 9127854088) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11342651529) (lf 3326235) (lf 8781713150650979549278) (lf 11342651529)) (node (lf 1417261) (lf 1144037459983581280) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 666607515064238088) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032745) (lf 15972810764) (lf 8121032745) (lf 8121032745))) (node (node (lf 6641530511650192507012) (lf 3539287) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 9371900836136794882072) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995625029) (lf 16577151002) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449944145) (lf 8781532965983954173972) (lf 7449944145) (lf 7449944145))) (node (node (lf 6241361933) (lf 878294296783290396) (lf 6241361933) (lf 6241361933)) (node (lf 1126004372998078618) (lf 9372080982320913285148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890928797) (lf 15838666860) (lf 123709890928797) (lf 123709890928797)) (node (lf 2040055) (lf 7231970443788607258660) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335443) (lf 70926889394241) (lf 129755660517446) (lf 1335443)) (node (lf 6641602578041397330052) (lf 1135014320159031342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 9298276000423524368428) (lf 565315) (lf 565315)) (node (lf 130307766132901) (lf 891794094777597964) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10671480967) (lf 3211569) (lf 10671480967) (lf 10671480967)) (node (lf 59926403915789) (lf 5829873772398985314328) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486246157188972610) (lf 135798813884424) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9150634525732254580904) (lf 84671925010446) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546503) (lf 3359079) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 6641584557038233780252) (lf 1515699) (lf 1515699)) (node (lf 9003002017000365523092) (lf 990882084149420068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958515) (lf 130851816718356) (lf 958515) (lf 958515))) (node (node (lf 2080595983) (lf 1008913529384468508) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311901) (lf 6862963506918730334248) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025195735) (lf 1112519965414375528) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523849851) (lf 127554355527716) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 129756331606096) (lf 11074084997)) (node (lf 11745419399) (lf 1135009370007896122) (lf 11745419399) (lf 11745419399)) (node (lf 954873085387358340) (lf 9371846811632964010042) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798886) (lf 1062934181702746124) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570207763) (lf 3277117) (lf 5570207763) (lf 5570207763)) (node (lf 104465350049934) (lf 7379454317788934766616) (lf 104465350049934) (lf 104465350049934)) (node (lf 7449731143) (lf 882803942785318926) (lf 7449731143) (lf 7449731143)) (node (lf 1126030764565946594) (lf 127552879132686) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 9150359765465805717532) (lf 4362543157) (lf 4362543157)) (node (lf 6241869907) (lf 990899682174271556) (lf 6241869907) (lf 6241869907)) (node (lf 2056419) (lf 103364428267546) (lf 2056419) (lf 2056419))) (node (node (lf 999903581552459918) (lf 1026907585788018718) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399599773) (lf 9371810772940340330536) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297)) (node (lf 70926889492573) (lf 120958896275516) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11208302727) (lf 3211535) (lf 130856782774366) (lf 11208302727)) (node (lf 128104447402121) (lf 1026930679290298440) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 9371954905720602493000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 1044942872669356044) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (node (lf 434227) (lf 9150359763266782461976) (lf 434227) (lf 434227)) (node (lf 6510223433) (lf 12013699092) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 7231862348601457147924) (lf 1957999) (lf 1957999))) (node (node (lf 8043618172539877081226) (lf 878287699444989976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416524441) (lf 9150449837458353291292) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 13960110160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564533) (lf 8560226083593100328986) (lf 7852564533) (lf 7852564533))) (node (node (lf 1297089473536032792) (lf 783720902490964012) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9298023808194401632412) (lf 7379481350381815316524) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101296848) (lf 8781532959386884407304) (lf 15101296848) (lf 15101296848)) (node (lf 1139548161054703804) (lf 891820486949388356) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1106053) (lf 70927023841345) (lf 8781695121958818873412) (lf 1106053)) (node (lf 99517413499043) (lf 1144021519279570988) (lf 99517413499043) (lf 99517413499043)) (node (lf 532543) (lf 8265042159511796252716) (lf 532543) (lf 532543)) (node (lf 107598678076773038304280644) (lf 999873892657643528) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1171595) (lf 3277089) (lf 1171595) (lf 1171595)) (node (lf 892973) (lf 1135032459752079460) (lf 892973) (lf 892973)) (node (lf 128107132035269) (lf 738665109102297096) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608659657) (lf 1044957166320730124) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7822230220957683957892) (lf 3277149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 9150611964845915668504) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 1062934182441615386) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 909393) (lf 8560181044298291658772) (lf 909393) (lf 909393))) (node (node (lf 51131384569877) (lf 783712106397941788) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 7379472335485979164702) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 1048627) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2039929) (lf 107763145932836) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 8657838145) (lf 8707854103567829532742) (lf 1089541)) (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 134706081079493) (lf 999880487445102604) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 13892968591) (lf 3424565) (lf 13892968591) (lf 13892968591)) (node (lf 15839109284) (lf 7379400274593406222360) (lf 15839109284) (lf 15839109284)) (node (lf 1695883) (lf 135802302988300) (lf 1695883) (lf 1695883)) (node (lf 7449976939) (lf 738668412804562958) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 8264898035527627112476) (lf 2023609) (lf 2023609)) (node (lf 12618104419007622332438) (lf 98417297588260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811091) (lf 990873290472652820) (lf 811091) (lf 811091))) (node (node (lf 6375596047) (lf 1116999920441557020) (lf 6375596047) (lf 6375596047)) (node (lf 95507501207548606221221916) (lf 8264916056523206393896) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025162911) (lf 666607512983797768) (lf 123710025162911) (lf 123710025162911)) (node (lf 8255266875) (lf 8707854084876131860516) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 8781641085360360095824) (lf 13221798021)) (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 990882084149297164) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (node (lf 3154485289) (lf 9150341748868272947224) (lf 3154485289) (lf 3154485289)) (node (lf 7449731087) (lf 9530433550) (lf 7449731087) (lf 7449731087)) (node (lf 7315693613) (lf 8560280120191559106574) (lf 7315693613) (lf 7315693613))) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543129) (lf 6862999529118679597084) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 1062957276212330564) (lf 6376087579) (lf 6376087579)) (node (lf 1859763) (lf 846761400931418138) (lf 1859763) (lf 1859763))) (node (node (lf 4362330141) (lf 878296496611885096) (lf 4362330141) (lf 4362330141)) (node (lf 106115557138589) (lf 9150485872852442087464) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 8559955857719852957704) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658419804) (lf 130854501072956) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355835527) (lf 3391763) (lf 15570305128) (lf 13355835527)) (node (lf 128105521160329) (lf 1135017070347386952) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 9150620998433449492552) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 990900775847247884) (lf 7047274569) (lf 7047274569))) (node (node (lf 83418980840616371454885892) (lf 3244369) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482931) (lf 7379481339386699038744) (lf 1482931) (lf 1482931)) (node (lf 15101206729) (lf 1044916484390150164) (lf 15101206729) (lf 15101206729)) (node (lf 140203773485287) (lf 7231970434992514236436) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 4093878299) (lf 878297595049787416) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 8412616103305648078876) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 999913478498795600) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114389) (lf 127553684439066) (lf 16712114389) (lf 16712114389))) (node (node (lf 811043) (lf 878304193461829676) (lf 811043) (lf 811043)) (node (lf 8523358271) (lf 7379508371979579588652) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 8560181037701221892104) (lf 15504023779) (lf 15504023779)) (node (lf 1139544861982818492) (lf 8560226106682844512324) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1597573) (lf 8658083937) (lf 1071964472044535876) (lf 1597573)) (node (lf 95119098552453) (lf 900827139535339566) (lf 95119098552453) (lf 95119098552453)) (node (lf 532537) (lf 8412670155297269645356) (lf 532537) (lf 532537)) (node (lf 130307766132963) (lf 693632409685573644) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 147337511141389) (lf 3309861) (lf 147337511141389) (lf 147337511141389)) (node (lf 4094009357) (lf 1117019164512288870) (lf 4094009357) (lf 4094009357)) (node (lf 1044949476249747652) (lf 1112496869227397128) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108608430249) (lf 127551939608588) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5838675991) (lf 3277151) (lf 5838675991) (lf 5838675991)) (node (lf 9002857884217955877012) (lf 9372080980121890029592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 1112496871106445348) (lf 134705007206597) (lf 134705007206597)) (node (lf 893009) (lf 8117504222524730900500) (lf 893009) (lf 893009))) (node (node (lf 121508719730843) (lf 864776899690758172) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 9371720695450234617886) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 1044956066809086003) (lf 1826911) (lf 1826911)) (node (lf 13872528070710259417144) (lf 882795695508586532) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8781695123058330501190) (lf 4630585349)) (node (lf 6912548903) (lf 1116999922052169780) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 9371954891426951331886) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 81372450553868) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13959807112) (lf 3359031) (lf 13959807112) (lf 13959807112)) (node (lf 909359) (lf 9150287705672744402968) (lf 909359) (lf 909359)) (node (lf 1794187) (lf 1466380) (lf 1794187) (lf 1794187)) (node (lf 909419) (lf 8560172033800502018062) (lf 909419) (lf 909419))) (node (node (lf 10330428896601853558792) (lf 3391859) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564839) (lf 9371702679952213475356) (lf 1564839) (lf 1564839)) (node (lf 118211661586583) (lf 990895278289027123) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 8781713109969049321492) (lf 2056437) (lf 2056437))) (node (node (lf 105014032031887) (lf 1144021518205829148) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899516968988) (lf 9297933724652820332584) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 122610245099679) (lf 936823494652559368) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980598971) (lf 1071946879858491428) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 1044949471350030416) (lf 4764803079)) (node (lf 2751766537) (lf 1026927930309902400) (lf 2751766537) (lf 2751766537)) (node (lf 98530627489893313900199942) (lf 9371954901322555981888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 882808885621522444) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3293509) (lf 14161240211) (lf 14161240211)) (node (lf 385065) (lf 6862963498122637312024) (lf 385065) (lf 385065)) (node (lf 14027448463) (lf 1044933529370951694) (lf 14027448463) (lf 14027448463)) (node (lf 130307900350637) (lf 6936669407425293664276) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10404369013426501148690) (lf 3441021) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639513) (lf 7084387479601361141788) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 135802840416324) (lf 14832853203) (lf 14832853203)) (node (lf 8389599349) (lf 8707745992987516633114) (lf 8389599349) (lf 8389599349))) (node (node (lf 6510092319) (lf 878307491728326696) (lf 6510092319) (lf 6510092319)) (node (lf 139101174472861) (lf 9371954888128416448552) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510321745) (lf 90169080578056) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180253) (lf 8781641074365243818044) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 8707908158857985982556) (lf 40134926082057)) (node (lf 1044936279962468488) (lf 1117009268907638868) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453641) (lf 9372081006510169096264) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273269289) (lf 13959299084) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117108525670547) (lf 3342675) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 7822284261949826400280) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 81372451364884) (lf 14430150867) (lf 14430150867)) (node (lf 140203773255855) (lf 8560136008302017871892) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129237069845) (lf 900827138058944536) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 9371909845535072895004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 14765416540) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549813) (lf 8560280126788628873242) (lf 16980549813) (lf 16980549813))) (node (node (lf 1017911383462019235) (lf 954870334929666092) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575611) (lf 7084387488397454164012) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 8117504215927661133832) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711704186634747966) (lf 127556503011396) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))))
set_option maxRecDepth 524288 in
private def p35917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41dc326846111c620ec42a8e910072099c04240e790da13cc073884520fa401474890e71f6a012c0f880330056130c35a829b21ae027476a88692192211e42388a8908b00cc01584dd10871b1426140e781ce3a42156c71120f9039e8738fb5054a0ab425e90e7005e00746cc88430c0a1b943f287eb0b16161c073831f06320d940884843a00a439c7da886d08ea07c407382ff21810ab6748900520d212f48738fb5009610bc4368475005e007487a87cd055a245448b8843108a236c43384430882181428685151e621b9c14780a102e2066408b83e31fb143d680284bd21ce3ed4436847503e20a9487a82ff218243fe30286e4a1eb439c87a8fb4855b439c7da82ad21eb0a94073d00521ce3ed4025842f10da11d407390770c1e43b622190e9a1da236a073d00521ce3ed4025842f10da11d40f8802f003a124424e90331c1e017c04e886110c6219441d883f108620e442b88db002a020c220813701ce143408a8f30a183012c2178443041e227e46f889d9242227a156c4bd21fe41a417f900521d2152c25e90e71f6a012c0f8802f003a43042be850d0a2a3cc487a8111220a0c2c7ec82ad01422194421889d041e181437287bd0fe144168738d99220a0c6287ac2ff1b3236741b287a721ea17548388567220f15943ad510587c20f9437450ff8f061dfc37250f5a00a439c7da804b03e217ec2ff829b01422194421889d041e082c30782570d5641da874c54b031e15ea873d0051d2201140fd842f10da11d40f88033005636646ce829521ce08641598217013a218443288671076210c42288a311b6245c87d844120fa137436284c30dca1ef43e690e90abe1f943ad50e98a9614347ec8e91005e0074834851503323cc42bd8117034e17542b49070a1cf3a4414a8045013a3a4414a8045085e21b423a81f110c2219441d88431146236c87d844320fa1814872c6c50dcd437605490c7a1720a1a452c957114942ee16180a8a17342ec452486d806600946cc90b9040221b480290dd0bf6431c26c90f508dd431e819886d200a437430290b9218e383c748804321cd437e2b484c2a16f010c85b809ca18f40cc863883f10ae017c85c803d04be0214240907710da401486e85fb003a00cc2278781217208046cc8d9d03fe437c19987a6a18f42e401e886d200a437430290c703e2226c12f820c90db3a4486390b9009602744328843113a218c41f885710c220ec43690e920f607c4019802b21ee41dc87f907d09ba1b1427c90e5098640cc8818e0f01763b5403284d1219e029c15d81b70e0e16c483851038096097c23d910180be021287fc1f1218e42e4025809d21fb218441d88a321f71afc15f8286a1f31dcc3d350f780960984307820ca1eb09340ff50e9a172184c38d870b20ee41f426e90e5206643a474850f386e209e2878c36b085543be4ae893ea1db210c432809ca1d7255447150e9a172012c86381f121ce383c12f847b00be0834042889b12ae215a873d0b9218e07c405d809d1daa2184432806509a220ec421886d113a02a416f820ca1bf42e41008d9903fe093412186b0a17342e474850cd8e1641f285ccfb5219a086c863802f003a42e404e809f008201140b88f31200a045c29090c1831e41a285ccfb5218241ec35c90c703e2218441d88a3050e42e426e84df20fa0b2476a50b99f6a430483d86b9219a431c0f888611076228c1438219042a437c76a80bb21ae383c83e82df007242e45d950df83e23ed486390c120f61ae486f50e192ca22fa85cd0cd217218d4872900521b711ec81950b9a19a431c432884311b6086410a8d9d20ee42e4348868d200a2ef431e87a2a183433410c8605218e07c4019802b0c5e18ec83b9005085e011404e886110ca20ec42188a311b6110c24384791c1e40cc05d84d91daa432426186e92182160c27c50cda1ba401486d84dd219a41ec35c90c703e2438476a80bb1d22383c022809d10c2218c432883b107e210c451885711b60a1c85c907721ca40cc23d805f008a0b7c04250e58066009432a846ea1c704ec0f550e1a1ba4014866907b0d72431c0f88e91008a027486fc8611076228c15e8286a17310bc85c848708854376019801d08a1436e866907b0d72431c0f8907d21ae3b5426b82c9050e228c452883b107e218443780a90002436604e8e90a1af02ec7488e0f057e00e4143809d21ab228c4aa8860a19f019405450cd9d2200740198451200a431c0f8802b004a011404e886110ce20ec42288a3122e433476a84df219e0a1c15d82bf017241f436287070dca434e27c90d188221ee485850cf806600ac25686b509861b9c37284f905661f342e785831fb241a40c6857aa19b228c0f880330056432415e8287219a1afc032907d2066137437284f90986160c86050cd914621b4865c0a909560a1a864c6b50d8a0a1c164907ca18f0a5474850c590c2430e4aa886ca18300cc015802509b213e4261846d0b5e17a285fc955110942f644390bb92ae21ba85cc033003a18143058451200942de1068865216b251c44e50b389f614d2858c7910b762032857c79304920d2a856c40b071d42ae20587c5071542a627580b8a14f0dac0a450a586d6052a851c7910dfa42861288668a13f19b43428be4a13b0924331509b8cda17c430c50998252151284bc5f10c9d4256108821f0069) (ReplayFast.packedGroup 6 0x474e25591d2a3c3050c1a5518d895246328efc435093246b28eec3790775233e49b88ce90d7234c43551db83da225e49b8896a3b3255c48951d789da031a8eac7950a8d474e1bc8288a3a302e48e7c06b018d47363be87eea397026406c87f6a3930ae411751c781b215a40b451c5807202728e1c7950f2217328e0c7950f22170a3abc33b0eae198a8dfc7a10eb546f601c8084a37704441eb8114a37305d48d580cd2311222e49b888aa36f01c4247846ea36b18347cb51b384a20b428d8c2fd05f600d28d7c25f041522c649088b0a30701148c151ad80aa148422751ab8082061c04d51a9847e425a49ac9211269172e1b7814a8b8f172c25985c6a34f12d425e85c4a34b04b42a251378f22102c89b480d8f222032552c2f702060d9418d4a6781320e1e17c838694c7299c531882d1549468e0f990b691e323c425751a1808a02748cfc4f1233b21ac46988fa870f10241c347a78f1e1e9a887c78f221d45fe432808510b3251c42c47ab8f1e1eaa8b0c2cf04a21c028abc9c313820a0c4e2497b897e12dc2e4897b0b85258e8b0896294b3208452c50f98f1e43e2554c099012e45fa52cc833155127361b990f8930706944c4497b8132025c2018131039125c64b88a59139a260a4b8d15712e225ea8abc1e722ad4436016802b0032008425b81292219457e04b840122bd0dfe178815106fd466e178837ea333026404b9197866a0cc40e4518b8132025c8c5519592ca258a8c9c09701851ea63c787a8a323155c0dc8158a31f0d04215518d819a056246cc95711b1462e201842b066a07228c4c159230f42fc4305183a306026a887c6a7221d461627f8546a30711048c0c86b11a623828bfc40d059e0d140e4487191ce251c4384eb3857a3aca45bc94f116d45f60768304918f2594463497183be25c24e6c1db03ce27328bdc245059e0cc413d5177a2ee28528bcc099079a448a8bbc9f9103a28328bac2490cc945ce30f875aa2e3073c18251358f1e0dc489a51698f1e44d28adc403085544b63c3835522592a26207870494d72a24419883114b114c65358530920f1e1c3b190b30f3a458448351558efe0c72535d15514d53bae0cb8e48910745a444148bd8816456a425c84b11790c1617783049d4f1e443dc88089c6f02647538e3702ea3baa753c099012e06dc0d98ea6a2df025c05e490392ba240a8b6c833133d45a604c9168a2d7163c0d2495392a604fa8b4c18722cf05cc0c58e48a2cb0bdc1ec83610efe0c6a8b1c09900520064088811507ca069a8b0c9651291299e412883314cd228649d88a0a2bf10ac19982cea2bb026404b85bb0395456e04c82f90f8a0e3a547c825137129ae5358835151d25364a7894ca2b31dec3f8515783ba271a4a9c84912a50c7e17b831ea2ab206c40e8a58a27f026417c913ea2a70ad43718234a2a30f641f189f9106a280a8a7c35d0f0e0bbc3b28203225b1e7418181cf916a252a0e5c1cb0682073a441c099110644b28a6c1eb2297218c8a4c9571129451e3a787ec9dbf3b7c0c18efca28b1dfc3f8512d81324512441c883225945164418ee8a287101421551419efe05d4749513f87fe0e1a499c90d127624ca89ec78f0eea44e419987a4927b1e3c3bc83670f49213e427893d0e7544a6894887ea27722d444051398bee199245ac95d116944de3e2880c917f213c45f832c925f259449750e1865a438443f51358ee61e9249cc93b127144ce3dc875aa2631e0c18e4a8994c620dc544512f845e191a896c18f1c51220e0ba81791c6921264248882a15b0be4856512b85f21e443e2875a86330bdc18c431d85ee0c72856c7c5215944a64b2890685ab1ee440542d385a60cfc16a512783f2095243ec93710f9449627f852c8fef158c0b4431785ee0c5a3f9c7f70e7e1fca891c2f90f7e0e32890c795025213fc2a2511f8f1e1dd43d4511d8e9e1902884c2f9070d19263c791088c871e4c12685ff0cc510b639f87510a55053632187410c91051e0a68335028d10a6216833108512f2e5e78bc910362f2a88dc7810c7d4466202880ca22f0dbc13f48db928e236a88ac33f084914e63c68538a2270db43d5446f886e11ba888c78f221f0dc43d5453195522a244118a628a5314a43a1853085031cfc3a8852684fb09f419982808f530dc43d4510d824a048c2e284bf0069442e1b987aaa2130dcc3d450d984a217dc33148af8eea1e8a451c86312ae22ba436c481220120fe4aa88a281cf10bc305803f08850036073907b10da0034707849d220920ee05d8ed4801b003401c8e90801b039c83d829710da11d441d800d00be40cc2468491200a41dc30590ed1d2120ee41f886d08ea20ec042483f81ce41ec14b8857107e218c86c483b81ce41ec35c829703e23a4404e88611076228c16f8286a20b1c6c83b50f582763cc2873c361084d435e04f857b2193219c59dc937122d22a621786130885211621786130096110a073c86d006600746cc8d9d01ce123424c84971c1e41dc454907d09ba1b14422891521921d043a785fb03f617fc22a86e70dca3ed438087050b0e098c207880d20d21fc42b483e71efa3a4413e8183167619b459c50c98d8a2454019801d03fe199431d870108aa1b943e1877d0a021d6a48ac24d04961c12471c77b0eb522a643680e7091a40cc26784991c1e017c23a8431092e)) (q (ReplayFast.packedGroup 6 0x65428a9182a5a7219442c8082a5a306e405352cf90c2430c95752cd88f24b0a965c863014125064348861108e430c4a052c9801602a2963c48f0c76497a962c04303e643f405052c38c1e110a960c51508814afe957886f10c6027a95ec839256d4aee28285bd0a894ae63e686e4a56f218405052b580ae18ec22a51738c5645ca959c5f70cc54ac630c891b11814abe15e90cea55b12d437352aba1aa0a1a954c4ff0a894a9e2a9815ca54b15342bc52a38a8204d2950c8e1253f21ac04d529da1d6235a94dc60f090e110a94cc77d0fe14a5e8758854a52b1bac2c98454a52703340bf8158a5230d2c947c12b025e00d2946d0c3014d4a2e4458873014d431e43780a6815b431c056528983e60a1a943c65508d5437e27390dea50b1e04320528380e200d2940c8a50d720af42578013050d497692e8442a4ff11ec220527d922215e2896c1fb225949ee1648286a4f3218404f52778a9a23c293ac1f9006949ce28e875aa4e3065402080a0a4df015422a526d8c5218f43ad526b8a2a111a934c7750d2a499e2fb8640a4cb14342bc52638aa647da326c64d08c1494e06c8168a41b00e404d51e980aa148422a51e78aae24ea8d4c2ab23894626271846ca25b188c3288602a1db017405450b389ca01dc05c509781b204424b2c09108d9257604e80010151256e35c82bd0511255e2e489558f8a102c1c4494f8586433a4a3c1b92322251600480a69287195423749418152002c143493f808a43b249dc041231124ae217920c92531d948964925885e494a490c4e723d11e2e3c591a891ab1e2c84b464f8f16193a220c42f088111162178444888f10bc2234443885e110a29dc78d0a7514d63c685348f371e3485947878f0e1e6a3cfc7870f3d1e663c387988f3b1e1c3ce45378f1a14da400c78910011ff63c487fc8fff1e243ff445d88621172231c43108c51186218846086070bbc181430785de0c1a22fc43108bd234e17c91e6907b235441e432d929e0cb2428c94f10a122ae46988aa911f234c447487591a621d2257c957095d00564ab80149137255c44d4905924a241248dc93b125523ae49d88ea91ff257449f40d592ba035247ec95d12b523be4ae892880d3259403448d19242234243bc94710ed21064a3884091cf251c473485392aa214a41cc955107123b64aa891a8e77251439d48c392861cea460c9410e7513f647f84fc90ef23f427e44af91de12ba429c8ed095d0cb6461832c909b230419640d590ee0352034c84d00d121464288068907b214c0344015907a0052420c841002920e641c8014a4c3026404b81caa19f1344867525f80a211424e6c78f139945d63c99174a34b141c8d242d58f220b5289ec695227944e63c99138a2331e4488c47f781321fda885c78f221522be3c788aea2271e3c88950d98f2643620b5c09902d5059e04c816682db02640b6416f813205ba073c48701cd11ce21b847288d710dc23550a9812e42a205cc097017120263c88808871f0be41c7438d85f20e32405c791101505a604c81688a1710e428547a58f1e1e923d1c78f0f45203e3c8880e81c30bf4070431b85ee0c6a332c7930cc942863c990a08cd31e4c33446618f26198284ec7932139198e3c986628ccf1e4c3334471886e11c2236c43708d9180e21d8602889b10d42264455886a1152229c43508a5114621a845083ff0bec0ff50998f2a42622a1c7950a8515163ca85448a931e542a4525b886a496a3abc74d0ead46b621a91aca23f1a8c88f49378a1a165a48fc937123d46260bd80cd2312028292ec8d910ad496e02b851f0c7a115292cc4e3098549262b09248a4af12cc2cb525580a608ca929c045055e184c876525180da01bc1a5485f91a6217a927c7d50af5493602f91bca1df0cb439d90ef118108e6139834a846308e400e82308feb1dec3fa524b837a0d2a924c55f0eb509de13b834a9c8b06347225247908e2232462c32d11aa2312443c957110d45260178114922715ec0f791491225491635986b10bee19a2921c04f04ea08e2227c435089d490691f8e4102f2398a91fc175031e3d4291ec267010d48ee42b886392ae218a91cc22104f948de21c84c2a46b10d402b8450a46700e490c523188423f627e4cfc30f9e3f228e3c099238d42ae17c90aaa45f296c536881b14c9245e48b893711b948b62ae8596a4571f0c4064bdd97ce2f7440d8beaa4530cc4168438b85f210241c54e49831a05dc0c88e48a44f17842bd52258eb647c421d84c2a4470ccc168522182763cba90fc07d0179483e00b920ea43b0574007828aa43713fc3ad521984ce21b249fc93f0e75485e06c8116a42b05dc0c88f6ca4270de47b85211804a08ca907c025045d39160bb8e44a3bb05dc8ee520d808a182c876520ba3b223d2904c2b9181921e607988570113255c43c4087811200040435207892e13e2902c341084547ee21a91fb0b29480e28f851923e148061bb83b6a3ff219c8fec89703dd47ee28f851923e5151e2e187950262151a8fcc0f710f7251c43d51f7819a0572485c94f121547d612282d087130be41c44885910a2554449489991a622628f9d1f1098546163ca9184a3e31b34365875aa3a3025c8e851ef883207b28f6c13b0076033407851eb8062130a8f4c8070b91479e3df8388a3cb10ec3ad48cd92ae23328f1c36b0845) (q (ReplayFast.packedGroup 6 0x4f1aa3dc68d0d221a0c5f15479a8f21a143478c72a8f32f5c3408bd2a8ef218404e547589ba13e24a2c94502b151ce0ca944928e343242bc546fa8a611dc47a88d9258151b62a684c9095d51ae432886311b623d422084f10a1a173c2ce546980ca1182863c173218d519e0ba82ab013d51963df838aa8c70114a005461967615faa2fc06508bd517693180f7073e15f2949c5532525516e48b857ca8b3223c48c545786f223c44558288a8ab017487682d72379514e23b93e8a8a3050c185810ea89f0a54142544d8d720a2aa25c3cd0225512602081950135511e02f845ea88b060ca21c045013544ee183913b027d510611f867304d150fe407880906621cfc3d3543d8d4e1ea2a1dc47708f637f2a1cc3450cc950de351827aa86b15a40b5424b806a46c4125834aa8671eec3de84c287fb0ff43ff5431802e009411b542f857e0a22a16c49500e2250aa15c47709e150a63dc87eca84f1d943ce54258f6a466a3b4c7690aea1f6aa11c3d7084d50863d787fea83f1cfc3a185b50a8a0d04406541d87ca2a921c5c161071519f633e8bd717aa19bc5e9467da83a1a2433e8c70a83b31dc3398c72a8371b1437454198f722032a0bc55d282b139c26142af855e0272a09c0010135504628593baa81f1ad43e686e8a81b142c98351a7896a469c2e1841110154d5e09c9356a8171b14372533f8d8a4cfc2615409914222e29ccd39924a5501e25e86e6a64f00ec99352738a4a49caa02d403233a4fa2a01c0392803063c04d53ff8ac605b2946d28d10a94ff60c185530af1054e45288630d720a84257809f013a054c002828aa7f71e3c35553f98c5a47a295ec29b03e64af29fbc84110c94fd631690e4a7e712f437253f18eaa1b3a9f7c6c90d8e147c28c875aa7db21d447d53eb835e029a9f4c5df09e14f9e42f88faa7bb131c9ee51a38536468a9f2c263053642da9aec05f00724d729f1c1f304194f862b5850a91cf239c47b520ba41615fa9efc4e90b894f7602f809b10c22194875885908c219e492653db8aa612ba9ecc04101394f5e21b85fb0bee00d4238846f09c246929eac4d5036e02aa9e9c4e122414eb621b93aca7a3138423753cf86ca05229e6d0c327654f2e2b481d0a7931b1438351c78382471a9d8c78327614f1e06b834aa78b110c46f88e1113a217c9e1c20d010b002c042525d88f600fc92e536b85764daa9e0c1370229227e44f820ca77f217c042529da53a110a92ed1030c2649729dec00901014eee98386e6a773159c2b29390a76f012c3098446a76b1ae442953b380ca13440535369888e14349b453b184560c6298cc49b26314ebe2d4853308d94eb627191f2a7570b0c05553a9857a4e9e35c8286a74b05b49998168a74709d411a50bb89ae42ea9d0c3550f314e7e1a282d0a7372374470887d10be4e6c079539d8b32165c3be87bb0eb54e6e00480828f8b03349af440b8f8a102c4055399881205b2960c04925814e5e47e87d8a72b13fc29553938ada15ac9c8c6250c6e1d6a9c7c05f007612043269297264d4636952934310ea2462863c03b00ba4c9c42b8855110e430c8c64015886201940d78015218d4e3612685ff03fd09de098854884df09bc13b538b8ef619029c4c4d310a54e1e1b2831aa70b4c340505383880e0e229c0c43f14bd4dfe16582cd06954df628d9306a6f721848758869108e19349bcc00b21f54dde0e281c706954dd628391d4a54b1754952537385ba2eda9b8c19d01b205b29b7c4c302da1f1c1c4536d8aba16529b5c1ab01714da6064800f022e0bfc1075367843600d29b2c1b326c7155c8dc5361866207329afc1b30aae05629aec18725b64c9a29ac46108c6133429a535b80e601d41a5524b80ae15b42b5926d08a91936267864c920b06fc92548c3920a230a9acd30709854d5e27d85350a2e240c484535592aa1732945c553035e4a2c0ac5353804a08d29a8d1f121bd4d3e35c82a10516435404f534d918a243a9a5d0b901554c8e21b9322a12f067484b534982820d2a9a3c07b06954d0e26a9342a31b06bc8c680a6a68b03340795343836e029a9a0c40907114cfe21d92e0a67b019426881af02ea4cee05390c501354ce63f285230b354cde36290df8132437a99ac1af01494cce20488d2a66318ec8f4532f84c621b2495c2a112554cb61b2814aa65701143059329a61a026a993c13b0105250e2718942a64b0dec1be90ee81cb07cc148820b01ca2102991c6c524b14c868c0926aa63f026c98ec87d10cd4c6e152809ca5e31de497853198c5a497a98bc4d5037202aa98ac21300694c4e087878502214c4602282a50c1e4c3e04e930da302110a985c86f2613218c04e53078d921b1c3ad53058f060c7a981c4610576192c3825301853649ee35f81f324f54bfe14a86bf238a4bf643588f0a5f749243ad86c909854be604b84eb25d71b1431792eaa5ef1a1c59e52f5886a130a979c25701094b4626a92d0a5e30d9c3d352ef81b6142a976c02f04654b5e31d9234a4ab0a9412f92d7249921c692a831a8233118443890ce8227046400d8112a5d744b497052e9854a097c8e2923b23794b9e3128637089249242cd92e58dba130a971c56b0eb524c649888ef0c314b8637292378fca1f7c92492370eb54b7e20388d2a5bb4b5c91952dba476026a96cc2a522064b5e91d91c4a5ab) (ReplayFast.packedGroup 6 0x26404b89ad024a26e47578e4703960724aa7840d1ee6063c8ab49b9935a026404b81250392100c8868103081a104408381cb2a9e555c0ba899f137a265c15e95551372205c76a5557812e3884743817922ad553e25f85e50b2d26b68868103020e12fc04b954f135a38840d7898902ee05e47308e87061e166c72a87eb07c63a3414e89c0935b553c4d6910d02060d9404b81752aa22624aa985e51d963b54aaa89b90fa63ae4189830f0f4e3ad44da829b1052555aaaad10d0206025c8bc899b06f23ae418783e32aaa3ad2aabc99107aa267a4d6d10d0206041c4d65555853626424d6c4bf0b2e025c4d68e211d0e06bc0bc8988935b12fc2cb809702ea55444d68ecb0bc23b52aa7d10d0206041c25f80991c8e553c2cb8f73031e26b42f08f7caa9f0264723910d0206553c7a7818d1efa10a420e899eaa9f0264723910d0206041c17f8019061e3d1c0f980430536553c7b9818f134e026c27b88691346113c44e8f5b087e083aaa7c0991c8e44341878f470536025c7578103020e12fc2f2859b1eea0f8c0db89c0aa9b2164040531f852a0282886d10d2a9a0d9409b82ff02920d041a281252a9e025caa8931f1d5155460ba81af1311553e04c80971d5e3b9c0c382cf22af0af44cb510da3260d9404c80972aa20f2c1f091571d5e05240d28341068a04948868f75036e553aaa8c0990345455e1b280972aa20f841e5919306ca026404b8149034a04948ab910d8bca44328abd1572aa706bc0d98eccaaa305241a08345059d55361b28099012e38cc7108e472a9a05241a08345024a05cc0d7898907960f84aa7c2cf22ad553604c8e471c660d9418d8e610e7e0de40be838d0346266aaa5c7eb0dd1454604c84bf0b321dfc3f583e31ef23df43d382a122a22832aa4c0a90156002c0a88284a63f0104066817b263e03c2aa3c2a10141551614a92beaa8710dc21c94be90eb21d42d4554187b610a2a9fc18f013d54f6027830904e208baa9dc1f321f554e6021931aaa6f1fa43ad552b8aba136ca955535860a1dc43b5857caa67034408d8158aa6301dc01a552f8b32165c26187e90fc6146c8f2552d861209cc117552b8bca1722a94c1bf01b24dba871c18b21c5545620d9514a85f1afca17552786de09e2a92c34504f1548e1b28316aa4307fc01a551f826e07ba946d28d0105547698985270221484600b9210aa370094321846ea65f00f4997551989b2124ca8bc07108dd4b6e2fb866092474b6c0404875924621d4053529785364c0486a927090db017c240886d252e1932a8ac7d30775544e1bc818502b954461b18316aa1f06448f7550d861e08baa85c077128554260cd91c6aa0f09ac0fc822eaa0b035c0a08114aa07060c0ac5501a192027a054c2bd015153fe31c86270eb551361aa8306a607129c26c84a4918b0bc41fc88c4a50f0f743f951eb813215b41c291eaa183124427c85b5250d24d614a809c91bf019486190eb260602a2454c233046207ec188875a8db7012c45488df108e24d430981f3053a1ae4860944d0db60bfc1bb87cd07e153f62a9817902b153ee0c680a0a9f3011422054f78936497aa7ac48d08994ebe2a688ed218617549a181b700b64ebaa79c05f08c153c6155809c926f05c449b54ef888215de48b8576a9db13fca75c1310a8953a631786eca9cf123422754e5831e4a7e2bd929f1231538e06f850aa9c351c405054df8efa14aaa6ed1870135536ea38809ea9b30b840f654d782421e6a3fec7af0ff953561aa8786a68f01e49a354d3811e0dbc0a254d185263f52630c1c102dd2ffe1bc8bfe98af315c21f8c60a99f02440a354cd80be11ec04154cb899e117aa64c02f003a04528a4c053229208daa63c475265152be27d8516988f108457fd4af15fe03ac623519fa33e026a623c0e9188d2bfe57f8ab4a4b310dc92c4aff95f203bc57f54c582ea510aa61c07709ca11b2943c4e3250d530618388b51296509a5b6cb6716d210fc5b654bf82524752a5ec3410662052aa5dc46d09ea13842f654b9840a081c1df51eba3d605b2a5bc01726a552d60298115296700bc11a54b180a21152a2fc4d128bd52be55a8b5901da2da2a56c4cb09e152ae7ea86131f8152a60d08112a94f1d8c3c354a58b1a528e3be87eca94316ec208880ea7a347549e88544a93f49b4a4ec05708a9522ea4e948b16820e4c5a2548ba93a0e5c1ce8bf497af522c5eb867517a92e860dc83791741222e066804111160572a4ecb4317e60e9c5ff4c07a05e400423b904e97f752746088bfb0726301aa4ed49d17fe0e7c5fa549d87320ea45f9549ba93640842428fe4a93711ec23f8ff0a9334004817847b1c1552460839490824f11648164123824e048c01a4fe3808a027223ec47d1fc637a2a4bc6130c1a39ba4a3d0bf218613544a352cb8c3e49228c8d317232221bc00192caa65301149945495825a00d2a49c65b08e5222e4458867014152463c2831c9cb339643098e9a8e77212c39d547b865e1e927f1c48709023f8a23ec48308fa12246f35479a8f651e25a8cb4d0daa2d429d0c7652741523e4258960a91b231c4ac548b8d1e19e463b54898cee1a343488be4a90f01148748440a90b12f425994838f261e44380548180f211baa3fc053021d24fe217893ea3234c5c85ed0bd232151f634b9138a78f014c089811105ee)))) (q (q (ReplayFast.packedGroup 6 0xb16031835700c61cc425f828f058a0f8c2cd811d008a010480285211e610b161478063047a553c1df82c5008a04721dfc019004226b48b78095012e126406142c59f8255441bc8a671335018e1df806307c20ad2031c099077e0f840d381a300c60114398822b23d24012031c3bf051e0b1404c8731047a237c050800f10c2430c85f87890132018c7be43bf8e6226b417f85390a760f94399897314063f6439987cd013e21a446881e7077d1cce14f8fd88a7714e429d83d7052a26b44b98a0303ce27e229dc4bf0132068c0d3810b0b2914e6260853b0dd21ccc1eb83cb0a720a84398907a8a731cc411e89ad0132025c4b98a1113f227d41fa87b3110227040e585b722ba167c5008a15023e20044b4890b257e14e2440c9f9135a076c4b94789835e3df239bc1b71ee91cce260853b0dd21cc404c8fd91efa41ec14f811d06f200149a7453b813214ea398c09925e21cc41968a6322da14ee1f2853a8e634bc421483d707b22a3c4da47198e321cae1ea84288e334bc404c832d14c60f8c8b6853b8b22069a1adc3630f06089418e4357852a2642196d2f114d50b1e3029328858b002c000806082ab12444a1411d847a01840508861014b430c85f800b001e06bc031d55502b10186050886510c242fc8618869108e08f44d68099012e1c6446f897312d62644163955b07ae45e450889f905e20fd43d9835700c2251c08e80a50012019403181af1382072c1ab81ab02b215640aa81e7140505568ae85b7142a28043c4934d0a7502968bc896b047a21040aa82bd014901861788391047a0264686919b1e8e23241878ee700c22104065832d058a432a030c06100c60cb2163c8df132226b44b980a1047a02640d181a7021627f41ad82c71e9e1cac20e8f7c8e570264433889710d2234411e82ff097e025c1df87cd0b2a173c0f681b71eea179406142c78142218408e82c686b7025c1ad835f13aa28343bc87a914160ef613a80bc823b42fc861811c858f02844348847058e02644c881a70ae2068c071896b012e0ef409f81af00fa270405f81cb2332179450181e713f20dee2018426858f0b1c1bd8284877b2204481887f0142218485f90c310ca0ef4395872f117e0b140319334877b145c39b87310e661ce406983bd00c6210246fc98d0e32028443090c310d2211c11e809919ae0acc46f8f4699af553c4d6823d0142335c43090c310d2211c00c8021057a4afc142828706f212ac7e590ed1bc2025424a84931f9a1c947e94cd790c2430c43488470132006401082bd257e0a1c7b284ab21da376c04a849509263ddc3928f6a931b263415c4971a4c225c252cc3670635047608e9532931b028411e83d507c20adc10e898d133e21a4423886114b20b744348847274d296686180991ef2237e15e8287095606bc0554719814221a444e82ff0402083c30287192ab6237c15b84c10dc9237e17f80a110d22274105871913220f5c17489f88e330284434889d05fe083c302820b040208f44d684c10132006446f897313220d6c505871914b2335c39f87850efe0e3422a86eb13ea0de4a554cd78c0a080404c801906320c7c198810b221211544fa8379295643947eb4a59847a0284434884726011c66434884710c249ec38c4a0b86ce1de418c471981323dec3028257141a1d84344879d1eee2524497878b0e32282a46fc20105691c662608099096e1acc32a84751eca144626888de877b0ef402e806121c204fa1dec8412a66034c877437d8b1a044211ec2ff0132025c7578295077a3ad40f98043047a3ae40c08379014221a444e884711a2082c14282dd076d08f604b83bd1d6a010c0f9829501323abc4d682ff00320084014823d02e205ec0c18ea91d960444290850d1d7a521c04e847510d222741058257012a097c6e4423d812e0ef475a804303e60a5404c8eaf135a0bfc050955b10d221844328867113a42fc59d820b041e181411e8ea906fa1434085896d13220f544cf8511290e3af48f48ecb0aa6079c2bc451184ae0064010809708ea01fc04a8dc886fb18144d684c1003200a404b811108aa0f8475e86eb0c263b4211ec60510f6025c0f98cd701323abc66982ff0032033407b80f10a1a1db41ad926308aa0dec1be8ebd085e1444304884111fe047411e884c877b0a5404b80991d5e13041de8eb9061e3aa40bd955b0e323b44a6382b30dd51c6604b80991d5e0ef475c830f1d5205ec17f80cd2aae0a54050886510f603dc28680f106220c248b7801914b23b2c28a8ebd08aa113c31a84991d9e1c647634a59aab6025c25f859b0b2a0f841eb89f903b627048ae8ed50f4e2962aadc3e507c62642931c09701323abc25f92631d9645e44c883e30b3545e61f083cb13e90ef614a809701323abc17f818106f245e4768934f000a0ef43e88ed4a2f3025c04c8eaf06f2060414a82ff0032531caad87cd22f20ef44cd804500823af4754810b08a9556e04b80991d5e0604a6384c12ab61baaa63d16f135a006401080970c0a089431d8095298e3af2aadc4c12ab308ac37243bd83020de405083bd119f233c43355578082010c754830f1d6945b68b689b4aa67046ca9995558952029aaa7c21d0569455e0ba818f1ee544fe0c681751e9d44361e0913e937b05d40c38ee6935b26b48c949b985360a7c7a3830f1e9d26b68868103020e) (ReplayFast.packedGroup 6 0x24dea7c8937288545e6217918281ef0bd4177851501ed03c617a82ef027603c28bbc19d239545be247925ea2db126492f516b85e60bbc8d7516185e60bbc021820a876f0bc4177818d076d457e263847f29e545462b1819f0b3544362ea854d28e543be3178232a1db1d043ba90e18cd21ab2865c3730f4d3f5e15a90e49f9f136423648c9929a23227bac4e109853d5e85a88a69d77235c47090c310be5152759d23b010d39262c184c2899313242e884f0942313245084de1a5e21aca686c54d0af5335e0f9860f27c92a6e21c91e48f8b05cc3e24a9782762a4e0b99344951f1ddc3d14a678a22215252ec08100160832527c4350a3216048f94a4b892e18d631a9234949300e4919923b29e128ee218854d099a214a512c4970c5a1142511c4d5275d2856028848f089d227e44f8442942317642784875836e13542ea854d10e9283626593e8940f4efc4704a038a9a4e22326c4810c99280615280a093c70f4496f470989c2139c33047038e1212d438149b99372073c9d049cf81b2059a4e0c43700f649d24d8c12902911bfe37d86ff09851f6e3d987da92e71dbc18248df813222f67249240916f02648b548838b46535a395c785020e4e1a38cc2410de62352260c7610d120d743cc43fd86ba1a3c3cf43bd898212dc04b916105a50ee646388b285070ef452e828322be2892141c3bd14ba0ee450382d713c60da414183ff08550a0e1dc8a07050629221dec3b905ce281a1dcc0970e5629741de8a9307722a5c41483fd140229241fa82e1144a0b4c377871912d2508454d840f059e0ba412289e28e3325cc3958a5d077a2a4c1dc8a9710520ff415c82b7140222dc4e043fd877a2a4c3958a5d07722a5c414875f06b225cc3688719153622f452487b307f91c663af87af07fb1f644af894d0f0d0ee63958a5d077a2a4c1ac8097077229245068719056a0f8c51d88330eca0b84512824522f60b3c335840f0f322a6c4a4919507f91c663958a5d077a2a4c4b98099012e1c6415988331d763d5c17081af11051c663958a5d141a087438c83e713620b840eb8883944a2aa44e743bd8e56297404b83bd21f20ccc1988371059e280c4f143bda5e213040158019012e1b9415b8235077a237a395c4c10e562844549899106da1e9c3bb88830dca0ae2441c4bf003200a41ed89b1022e166c4414a118132025c21483dd07860f6c54b8a491362462c8af89cf144a05444128eb292e70e444b9842914b925ce1c889731476553c506c2e913c525ce1c9897294070b745124a01917a2a6c1dc8a970f5e0ae415b839107860f241008a5d14760fdc1a7876b060622cc425919512c2508438587d893fb101c16749f58eee50f24e0c201152e27041f08a3b069e1dac18149c1882a0fb4174821d13c51ed63b5830487fb1ed41fa809707fa1ffc51286ef05a526e63b28302935b0d844cdc77f063126461b690f8931b16442f74973875229241dc8a9692db1d94a6a496b8ee61e8a1fec6f510421ed41fe4801902e1ebc400490b880e0e3a481c4070e0d237e015801911034bc488882348e630a8483d47198056006415c82368a7702647478f7b02ea025c769853b0b9e1cc4706871900ca40c406184b70f13124c27c47198e323a3c93c90c301323dec04b8ed3057a4cd2398c097243d14ee8c980971da63a3c04c8f7b0e320b4c29d82bd20ce288c8c885e520dd14ee74780991ef6154ca9f94db10ce143444b853a8e330a54747453b81323dec04b8ed31d1e018400c8029035e46e40f593c11e5d0ee604c83d122450d5e14e8e54865b1c6c74642af8372270a030c099012e0bfc0308e211c8e0abc196817106ae0de415e837d11960ede20c83b686fb20fc85f8289050a12b4007815c86af26b4157832d00c239841f0897307ae27e404c8e47012e38840d781e71382280c8ae87311d210cb61578061065a264438c8e90865b0abc04c80611c8e025c71082ff06ae1f34196841507b239841bc83b91196430c41f82bd23a65522196c37d065a0184748437d86ae0abc03089ad0a760df473083e312e607844fc437d86ae02640308e47135a0064014817d030a38cc1be8e868e634bc48bb453b86ae02640308e47135a006401483d922ca398408881850b1a3a1a1abc06106ae3a421dfc8fd12950d5e157809900c2391c9788a63221a0d5c1ea8e6106f2292c4128a4e86af28444128a0c858b135c9a5927a855f018415782971d190abe97880611d220b141578e33051e026472384c10dd245941f287eb22da05fc74342c580c20a4c73042af80c20a441498e55061e3982030c09900c226f4157817513710abe014806102e200644d68099137a044489f830f22ae148417f82c50b1a0abc0ba84c101323d6c7a3804503e60274434889d21fe083a157c02900c205c400c89ad013226f4088850d227e0c3c8ab852102ea3de47ad8f47008a0abc8c093b6858b018404c89bd227e0c2c8ab817102ea454211ec30f023b0a6c1508fb080c7103ca0c406181321cc47be8063058a047414a823d0356299c4cd806106ae0de47e743578aa6540c8c3809e80c3003c0018060847b018caa8823c823b018c11e955100c606ac1ab82c5051e04740018041077e3c9c29cd4fd230e54fa1dfc28f135a018c4b683d5133e047402182c5003200a418781111f5614340f3855329b5)) (q (ReplayFast.packedGroup 6 0xa3c04e88611072016c433889711da21a4423889d064e137c17882b30a2e461c86a90fb050a12ac25686b5057602ec05c81ab0e720704190916b19251ce615d873922d634d4698872f8baa1cbc3834739831e325c65591610baa0b740f6451780d20a3c022809d10d222741938d2f22d6145a193c7390ffe0c9c7e647ff9a7e508c022842f05e60bd4034828f013a218441c805b10ce225c43488d1108e0edc17882f3050a54142ef81ab29b11ce6034828f05661ffc03482b3051e011404e8869108e227417882f3107a1ce4691483d808a0274434889d107a45ac694483d808a027443188f505e621a4423889d05e20bbc87d828505be20f41058c96907b0bcc177872505be082c6998d35270e50b469047ff808a02744348847113a0bc41798d2f0e730a1416f91608e6b01f4063472f8ff216aa193c045112101a68c1806919a50c8669791871a0101a603484df012e01141908735298e18148c8873901364ca443488d10e5e18e431383b70c0a46441768c8b064e53ec9248479098610dc69d47398c0a4644022818d0e7206ea39ac32128461cd239cc327090e02ec64c4735808a026c43488d1076e34f2397c3b71a350c8619090d50d6a552a190d4c70c0a01a48c8872f1a220c8499484870a2e461c05d8c928e5f531c302919100d2137c04b82f1008a540c432886711b62cec22184470a1a1cd439c917b0ffe18bc397819b19fa0a5486a816302c21ad44fb84c28e5f1cbc67b84870176323a3ffd17b298e18148c88ce30336471c698854d0baa15ec3e690d50d6a1ba239ccd2f0c5e367c24385168e6b531c30280452322540c43288db0e6a111a2d6c0d9033616b239ac50d02e2063c67a8d2f0e5f03642d6c053061e045a28bc0bb194d0ca62b692e2864316a48c393f680d3531c02280692a0e181402291910642120c44883279a3618bc6a24321808a06ee190844280d306eca638d6d0ae218148c1873906520bd4193872f05e20bcc022842f23220c94a81886110ca42fc41c88db088e110c242848308ee01a42d489010a2e05ec0ae84ad21a916a6680862f1a250c9630287eb008a454428684470643238443589348377531c1908d3f119e34fc3029183008a5354a31886910ca234446d84470aea0edc0dd4321a98e0e441928d11037635d48c38d0683771814022809b10ca236c2239329085e472c8c8918306520c9c3688485090611dc428806912be21fc48081bb22f64fda0ddc0450136219c44b873906520c8439a872f0a2e04fc2ef81bb03de10843ec4325a98e181417783251aea46448bd818f1a4633ac187819b052a2d02192c60523061ce419482f50e6a0c9c19282f105e60114217950310d22184432889d108e23b441c88db00b6110c23a8485090611dc428883d12d2243c29b829521aa43ec14284ab095a462c15d84eb017206ac0e089430b5216b42eb87feaa0b0bc417990fb050a54146a3550791223f32467cfcd28c6233c1db4cfd85ea0bc41798045085e0a5449a90d510d2218435f8847107233f4142805b2a0b0aec8545503808a24d2a7dc6b521ab0bc4179804521a953560dd8d3ea98f0bc417980450dce1ad486ac29521a952ae04b9177033a54a269fc0451a7e224615483b7119e02720ddd463031e177c0dd8867090a501459d84a90af506ee8bd918706520c841938325085e518c0c785df10ce218c8e58897167623d42bd93870a9a2144034889110fe06ec09f81eaa92743e43555491803e00cc117546989d202e2a29c3090461514606c816ea89f12d4375544d8f060c62a1ec73f0e9e19126d2c473094933d60c7818719e933f66d2917b19f9509e3ca8131069550961f5816107e54fee3c993faa84706340c78d3e9a23063c0ba8d10a84305ec0ab541d8ef619129fbcd2f0c5e367a9f2c12502914f7630287cd0dd94f5e18782309b5704b46d5489f8096227a860c4d9218144ee1a9913aa77f1d249eb52bd80864af2945c179251500562688014a5030a5c940495d89962572162c2c905894e1e2639452911705ec445534d80724f72962c295258903de02480f681e300ec078516b807a45aa4dcc35513714d2e2a99512a68b00e4a7d4bd7a9122f5a96ac04d28a14b361b09422a547012c966529b807a4a6a03cc079254513f621792d481ab0bd406a4433886613f243bc43310ed256e14b895aa4d70124935492985de24a238cc66d0e314cd602695049003013ca8343f787ee2002990c4d128d14c6e3b2944ca603138ca4952bf86aa509a1fdc3fb28491e2e339878aa54f13a40e3840f017126b61ec89aca4f70d94a4852798efe5072896c6cb225946963ca91a4a4eb0bc417992638d7e0a2a8c8c045232121c64388230a4c310dc2614d6b9a2635ac04c856324b1435604e90d50515490616481b7058947e609281d0a30701148c190d5126947ce1b0842aa3cb013c13a862f09f2025435985e521320dcc3a187a6a3a71fac8a85191a6360a94434889d232136ae094853f2a390ede15483b69ad31e0c31f49439ad2250c6d55187830651148c382f505e24a9a8e5c2f505e601149fb944295132a2438051af8bee1a6484e517b808a0bd417794490a2a45ea8ccc0532a19465602293212891464617982ef0086083a8c5c60505e60bbc0228483041e36b43178d34a3070bc417982bd289d45ee0ca91f910c9) (q (ReplayFast.packedGroup 6 0x1e3c3585569808a55a2accc2f705f608ba8ced19d28c5565e86786f32641378e0c6818f1bc556563d386b2ab27098c9f15591887617f4261558fa1f21e9c3bb859aa66745dc67e93331a85536617b94d8ab1b27044824c93992602e2ac2d14b01351fde0cf87f69a7b01d469e4df7890611dc2428df69c33561470c84791bf5561624395849eaf3d5c9f1558b8ada0e240b355899c0a11ec8145587a09611dc815549ba87610f4a4d8df4ab0b11ec8205583a1b6383a938d271230249aaac0d06308f240a2abfd57f2b0211e46fa55819c1255fe243847b205945568aa83e8aafb1354429557ba0ee383ca16903288e301c423855798ea21fb2abbd3470a8211caabacfcd03263c82ab9cfd903263cf2946c05d251955c6309860b1f5d55be017801d022d515642b886f28a94c3e302930e9a37346cab6d04d08f24082ab5c2a11fc555a626b9567859225064a0809caacb0ca40b753a79d8e11dc76252c9813a21a4430884721864b249d35563926e1dec35949378d661ac42fb864686fb0de40c0837d256d18ce43188d9126d188e31986230eb5558603b846caabf05d40d98d6aa44f1f3c91351cba6be06cc8e5555d808a16542cc850d02e221faaadc563033e1662699c30f1a65350e0ce8d42a6db17949b655578c1e4ca2979c60525e5555612f8eb32a715526952904f0e3a5522aa7c18f1a1b17546865549a54a414aa99c37906f927de2b489f6aa5306842ce51c7833a471aa8ec47b249916a626685a8aa27099c43654dd82ea53749af550d884207baa83c43b03f600d2a82c2f7022909be6928d2704dd53f62b1816ea6bf05d49af54fb86120dd2a6cc3610695535626985a8a98f036c29351bf8eb618cc8df54af86f250baa55c6fd0d555166a309459252551862a9851502fe15e2a28c30d022520f63078291107946fe1a58239237e1aaaa11c40108494d9e35b8a029b5b13fc84c810e908b05dc9b388851b59021601f88450c260a9c12f88e1113e217c042539b807e04ec960851503164e6a407c405101d4fde09b825729694f06a3088dca73f1f1c1c653898366155c2d5537182ee4d9e1bc8320a67f07ec30152a58e3e4a92979c50d29694bb61bc817716bd4a96393907a918713ec46194aea4fb1c7c705527590061f2a923c6fd08e548fe08b802f046d24c62f889310c9d472e0f580c92781449e309888c8287050c893519186824e7a8c5c3a91371461e17b82fb0469460e00194fc862f08741b183e1062d45ee026814101ae04428b5c33f03994586138826b06950a361bb828c978b066c0b642d985c60b645e25127861a51fa86ac14101ae04d26d6c1b31b5940960d085969fb71ae414e9288839f073c4b64f6d8e4a41ca701c40705a1380638b8e8e9a77013c1388d3a9be70c3ca544dad82ee47ba6cfc1c71aeb0b34859490189ca2402446c2a70d7222326b6d1a500692236423889d27c60b7c944488982761f14446888914bb227442c8a5c9a8b241432b8d449ad710842ed81ec9a8f15342ea818b0a2a49f26a2c9050166449a11cc26d0471350e2b1859a9a7f06240f74d3d8cae449a69dc30d045d34d6149817706f250bc92383209a63062c6984d3381b2066ca3f4d318a2a4a92697c56928a134a618781489a474e742614d218e3e3a3268dc4772059344e6898479090e37ca689d02508f6380a688c4831c11341e3f492489a0706340f64d018ac652aa67ec56326e133de2f08cf5883a07b2675c09700d6013c8d84ce39eda1f1478f4cd380d601dc2524cab830e05d40c78ee8994f08b49b34c9980364bb264bc2f705f608da649c05b25e64842647c2ed02da037c9834c8b835251440d34b418aa6060c2bd49f7838242a44b4c02302dd250e25e86e892031e4c3ca807708e5233e0b8818d030e48fc7ed91c71df9224627f852690ff02848c0844090a335fc28a8cee907b07cc44f47ff8f2611ca39cc18f25491cbe37284bd0b2919ce26794468b53155c4294517a09a121c6fe43b79c02121c82d43278a9a1afc9c4432590ca216443090eb099a493433994f28643155c0d9815a85df0bdc17c83f085db0bf417c816c825704ac092947e80d3460c0348cd282bb1ad495c406982ba137c1908069051e0bd417882f3008a10bc04e886910c2219442388d1217e20e446d805b21aa0a1493a84ad0d6a0aec05d80b90356057c17782b50a2e017c17686050c5e110c2438d6b1b590bb626f8097076e0bb46458d031a8e158c99f42ef85e243542568069051e011404e8861217e0bd421782f31072016c0ae84df10d2211c14282bb017206ac0af80bb113a0acc1778c9322d63402177c3210fd6435435a83250dc905760ae8d6d00d20a3c022809d10d22344423832124ea0ad439283b705da322c6a392f91a89057619087eb00d20acc14782f505e2011404e8861217e435425686b505de05741938d0121fe4642177c2f100d20a3c022809d10d2211c17983210fd60a1486a86b5095622741778171064e1cbca35848305be1b9410581750b511cbe0ba8d06864f01a41478045013a219446d87eb22a2143487f84468643011421782f305ea01a4147809d10c220e402d88ed10d22344423832709be0bc41908d3f230e435487d8285095612b435a82bb017206ac1db8d030382351c3978d428a2f0edc64c4321808a10bc17982f500d2) (ReplayFast.packedGroup 6 0x59ee02a94e6acf3125c8d653ab89ae4eaa91ec4872479559e1509566acef11dca7c47d58f9e1f52b3ac341059d59ceb3890150e464072b38c71d0e364062b37c40f101559b63bd91470c8d59ae1038fb7902a3eea614c2a505563eda613d5ab2c724582610c75923a9049e6108c29184e049c60c4c8990663222b34c8191042204c6324c89905a3222b33d069200a14547985665867a1d642a25663903220846074e599cb63962950c0452542111a72dc60b0c1e396a614cc27183219ec61456618ac606742cb565f8df20944af8565d8e72063c8c689190002596e4359400978b15b45e25659a2de123c03893bf2c954ac62f992b0ab2f565c8a852c985560af496456358d9212d40388a152c6a13fc2365657991650d27bac569013210dc7ba5655a18642eab29c3332be159469f792f4813701142178553013540962f290248137214c430809aac9f005c03d92b308a158ce0e085c8a407480cb19564d8a1a1ce2b25d16f250a2852b24c5e50aba1fac0d08598a48f16f492356478b821c1a369c5f30da61ec4958564583064832b21c039014151a60359468ac8309342ff8664ac7f06bc9d9559783420364acb8cfcac7b1ddc9ca563b86da1dd43d3518b9052462aa04c303281209a2ad5c73d2b5558e63ac87450a4d2d6e31d916c87630ec45ad4c83ac7258ec62d8821190558ee40f883718cd58e641988311032317ab1bc053061e08da720ce631c5605fc7204b6396c641a42e8905296c7174c2eb90488bbb41c482585dd20c10ec61cd83b116c5180e3638602ac6b4e448b75633886a505ab18d6311d26061c79956318316063c71c5353809e4d4c04a45b98b7216c4261409b8306026ab17c5e12a1958b6283812d01c158ae3bb87a6a43b0a54a9f488f911e22ac90e5629ac2a35220a9c40507fe1f2a003c86329e2001c0a9562780ee13942374159910e0562b12c7450eb20bdc17e8527022d588e00290fa85f70bec17b8053046920f6130883c965f03b45975621852a55a2b0fc339059d54c604b82fb05fa10dca98561d8d8a505a9d1c2fb05ee18bc9d1561b8eb20cf46b285452985581e04b960692bb23d4479886321862572b0cc2b307d5585e05180c2a39f473c854546b808a4ca404e817128d558563938d989a83097c9f14d058c5a1b92672c2f9031e061c0ba8d4119ca33f46824cb5852a0a4c65a561383421fac2ae859aa4870acc3179242a8df131ca37561184ea18fab07c6e30c8d522e20c89faa1730a4ca454fdba1723f6aa07d40f0af55836b0681dd03aa2daab06cb0303b22ad2a82c0550a425412177c1a105dd4f2e19c833d05f20bf40b393cb05d94f369e68860ac1704ec67742ef8fd60bba8cfc041233d4a0e17d82fd086e4a0ab04c43705f60bf40269282ac0f01acae6560596e20e7c5af55fb833e57eab01c32f067a052ab00c76b0fb557fe0a781a4abfb052c08755fb8ac60bb2afcc11106ca045aafbc3e5046155869dd87e50dd9548603b84e5086e025cab0846f234a1964a9055f58c564bea7b3c1751ecd57b624295ec9a2334446f54d6d80ee139421b80972ac2546c6b654dd82ea376a97ec86128c52f1606c8385178900460ba855729ba134c04d801125f94fc63a893f0abe74aa42cd55f18bfa198aaf7c7830eb557b62448ffea88f062c736529da53a511aaf5c1a10b354b2e31592ca9ebb05d47ae52e7886a06843f591ad0a4247a497395e98966166aaf3c1c101714f7e2b481c127bd57963e6857eabc71814397464d80be193295ec0cd257924760d987c50aae2472af0c37702dd577e316844ca3cf06cc8f3496992d202e2aeec47b26b9498e14c9262abb714cc33955d98ad207040b454b98f9a52e2aebc1c11a5d574e01e95d2abab03645e2526386f2498aae9c26310d91f563ea8fd8aba30c9c4888d0c863f1dfc18f55cfa60e1baaae6c43500a246c2ab6c9f3040e2822a6ac1290a91498e0f992629f1f0a7c14d8f8e853b0a749f1541d9cea11e47454f818d7e53527a8c43b09761ba4a0e86e6923b221c48e85aa9a3755b42418d1a9ccb05dc732417b82f63d42774c18f1f013b7e76f818103323ba2addc04511b256ea8ced19d270d233e0c788cea8430334a1055cb840e3ebaaadc7eb2ab554de2db85448fc71f8ca9b55c9840e24a2ae3c7410d9d48fe28d80db02210a2e1878053247d056e3aa864482af055c0ad800f095a0a2a7aac175031a3d52ae2d3cb02d9570e1f08114ab830aec1bb8284ab7f1454832523f88861104302850d247d56f61e2816e9f9f01c42498fceab77110c30286ec97ef0d14199814897672ecc1038bf6a857131ca1540df81be14b2125c24b049e0d2a981c6c325610b1e3768943058e1662930d30324c21292adcc5e3206556de3b987f0ab6b12a4255921cab6701348bd811705fa0d2aad8c5e3234156be25e859a9107011404e886511b6110c43188f510c243ac8619487110652b2ab4c6bf2ad10b1e0b882c6a45b17949164f8182ea3e02ad6c2510d555046a039410ab2f0f3408b4883ab2e220a278c5cf09e11bae3f586eaab571d2c29355a997be20845e455a78fd61bb2ad2c3730291220e990945f2766433c12088d51266220aad1d2f10f4e1dd411a55a1880a1c1a984c0452611567e0c68fccaa0b0bf4a82559d833e05b41e89150a4a7066c929559b8f26))))) (q (q (q (ReplayFast.packedGroup 6 0x273c36d8e11080607f27e4cbe51dbe51e211ec3f9085208f49e74c73808231ca76fc77906ca1e9a63bc2971f39138627084a2985330a474a82a71cad1b6eaea8bc525c517fe25f84b900690d5e35990af0d5102361b29315265a4f3c21483130f4e0d5c2ae808d011e17b424e86b286af10a41ec810707ae166a093c11d06ae3a32046c3651f924c5421483d707b2023409385e521321414af9412786ca10a41ec83d7262a041c046932d2bd217b42db842b08024c72046c365085202343c783470f260524187827b17a63b7a046c08d080a0d94215408d88520d9404683130291023621483d907ae4c5408394fd265a52c4af495af0b9e0fe41ea83c106ca04dc17b8c770876023418e810519fa1e9cab384c30aba022c21d80350bfe11cc5e98faf0db6049c23a8fff124a4532093cfff1f5e049c8a6cf87229a422a093c2a10c26049a36dce9b1cde507436d41fd88760bdca6c925103fa00d2ab3c24704f502363a7843b0eaa013c454808d29fb12fc2cd4c77a49231daa06d6ab085539061358e40a62b10a41eb83d9020e1672046c04f011a4c5298ec0c3011602e2083c365020e05228a0d14102f23dda7b9c5151ee54bde28a8ee6a2cf0a4472b509fa2ce38ca639c19528924c7407c43f988520f641ea86ec86ff0fe41bf43a387461f6a5bbc9a3134a00d21aec62f0d5509a6047814a84770d7411d82688cfb19f45bb868b25ed2dde5c48693167119f633e8b7697032e0c5c08689166d31c66398c709dcb3f340cb81851dc905460a88f7286fb0a7c1be4b63880607322eecb630bb940564128b8e970b20945c24edfa7f6362a720c1f904652f8625c859682f72f847208edf032a05ea720cbe11c813f2607d81488faf135c35b9566877f0efc3eb4e459c8a3f327c4c43f20293d4e6888ff70a2f344428b464388e211b427186429ccb3d4c7328e4c9ea705d40c68f529dd718bc3594e299c523f247ea4e298fa61f448054b8f971620645c74b85971620c45c24b6196c22de45bd88191f112dfe6898b7f1fd211fc7fb4c878dd2250ca0641c98806072263bc50b0f961d6a5eac791080a53620e4cbd5039131ce33686830d0231da5f2c09121492f8e0d494fd03452f865f08be31c52061471a4be382fa3baa5f0c1931dbd19fe4088bde8cfb2ccc3448b788cf719f433d86710d161a1c5f2467b97c219ec33f8be297c32f843498c8698e331c433b868d190d31c6639867518e12f56ae2816697a75adc84f96b9190d2dfe6898dec96fb2df45bf86790d2231c25bfcb7d17a619dc5f04b7d8cda1a143418bd496530ffc1c44b25964a2ca45be85a7170d2ca62d285a316fd2c965938b250b422ca2b67c46523a91bce3798930848f091cb67552586de534c047952489130654244543786e250dab6cc4bd0b9a1becb37565b8d9a130a8c6d65b1231227e0c5918c84c7183c131889eadaf11fc8cf50c5a18a4d0a985c04526164d0a192c32526515b565449418a61b00fc98691c4823301942688118ada71e8c45787730dc947fea01818f23fd4eae0db93aaada3087462256cf848600d2b66c58d0a515b2e3b086810f315b261ce80e912e5554e3e08808864f10bc1934843812e13ac421520b8bbe482c9f44737aaa61cdc75756c786da563a9cbc76527424e5c4a5460d8c2618348044be797ce20645f551b5a36a3ffa88ec73f223917ee2fd81fead8b16dc13b56c38eaa1d3c2b75593807a564ab60c5e10bb64182b5fc73f0e9e191ab5ec7550e82149ab5dc5bb03995ae633c8be2ad6b10dcb5a4f85836e06bc7c256b78d1e19d43408be0ad6b136426156b38d3a45d2b58d57f1ffd11a68d2803508d204cc2a456af80fa052a7c4cfd906f23e22b56c68b2b955aae19f833104f14d6621a93b926b15aa69dc86df25e934be9d993ed2855255e2b48d2f24a6255ab53c6c509ce4bd2b52c055086a136c24c916d089e1e049dc851d26b15a8e383870104a21992b50c55d23d2148421a84db204a4db497a877b28661b743f7569f8a6621d626a818f10e95a7602a939108a15a6e0ba894710c253128a6c1b302ea4534a6256998bca5a5e26d84f8a21b1454886548d8baa51ca8cdc2cd215145c63d987d9291a466a642c689040e462a622c3631335310e2328667068a46124f7c2f706c60d2a1d9c82119090e861d983a11885276626f84f893ab1d948b893a085b7275417282db13b127564ea82df13dd0e561ca83ad074a3112b4ac333068a052ab46ca1127da4d0ab2cc4350c4a4beab00c0512cb1440601e825f220157b6028848f00e202529a6c25f04ce3eba77ec18f030e3bf27a8c39f2c013446af68d109bef10d47a84d3d84da34f22d4c4310b51344e6fb8d12891312249a6553b852254ea9d1c6272d194e6606c939899cb063467250d5809e4e8a036c06d21a954be3bb8890a6eb04b49ba4d7dac2a35f29b7c1a12a5d479624e91e4a64b02649b742f185e24c92454d18711514e7625e939cad271f04261554d8a2624c2a09c25f00724ebea9c90b710ca002caa64875a75e21d44309412ad231434b2e41198e0e1c0415d864b02315a3e23b8882abeb187cafa49178886245c2bd568d83f6196c301568b8eaa1902b44ca89059d5a1e3808a892455299e881847b14cd5a161409298ad071d543a0852aad0322bc547926eacff125ca3a567d8a42) (ReplayFast.packedGroup 6 0x49e47ed43ab875a0eac63f927916f50d6e4f1917118fe0ebc5bd410d98de31540f38b0c82033154637883506b229ec53c94a718da1e1c3cf87610cd631d41fe8bd906b60d8c1128101021a559a1d2cc7d18de315441a896d18aa0e946374fdb83ca2dea1d2cc7d06b21d941d2894b116a0c1407181e7161a20d47ed95ff85d22f621d2c3a507520e4c60e8c7f189e278c1708c38aa230f8cb685171879e0582642c21d2a210fd61cc83f50da257fc8b849b99896081c63e8689190a20cc4dc4c85990a31fc1c983a5189e30744f1970785ba30e2a60c13b29815c1616e8c4f13c630e29adc55d0b3125e69ad80b88f6b0d4c3da40eb81de03ac4bc53a7a74e3af2b81c98f1332081c4d95701937a39aab7fc36d0f4d231608d88c4adfb0d841ea8424a32f1e4c128834a86f7465c1bd56fb8e02094438352c98c761b9a715c18b032238aa912c6c50e01437628d852324491836805860d1f311cb615582bd2592187635c80050002437230dc61b0e5a18727abcf572a7530ce028844e985f30bc61956f98d8a13aca418a9b2492210ab7bd5f510855bd615986ec8ecf1fac3b355cf8566573a936d1e929a649b25a4c5612866166a3b3d54b0ece2d22b79c30f05660fcab78c5250fd912fe50a85190a3e45bc038848f00a212cc25f85612dd64a0c9df875aaddf22bc5478454addb1464691d2491a455bae3ca879308d55ba626c849109f1504e1529412adcf492428c91f125e95b9619a833103a15b8e2249124adc303bc1824c2f985e30444088c0e985f207440b8c2e986730cc60988291861570eae18110ab2f01542909596abeb157c25f84b32be94ee69dc96a6adbf0d841b48234adbb517437456dba74a448ab5cc2b32c6d548e3be8526a8bb1f843f38a9aa78b00fc9e248dd8efe0c6a43ec0cd0aa6145496088d711ba42fc43e8b3b28b953ae263847f27d14736a1991cca3ef0cfc198827e96870a547104b218dd21b9c3e68605122d15662ac91f6870f2c841c38b42858b0a6c162530f808a1facaa586e5051e4c3aa07c60f27c54fb62df94ea941b040ca9144cb8d8a5b4a053c4cb014e4fb450644afa3b2503c257557d8a9a55f2b5bc56902d155a61479568acb323d4431921cacab16ac15d87f90e0d220e23b82951105125603884950129588e09d8efaab8b161c372525588fe4952aa1c7271fb105660ac886eaa4b067c9ff54d381b6534aa7ec53d08e5534e02981a1061e146c08b549789b6159426154958c564a44374547b8a0a53faa3bc53d0bd14ce65c68b6f16e6206c5b54b8da6722e344118b82a673207441a8b868ecf12f499c937c8da71d9c3695447891a4b5a9e7c045279d507628c965880f701ec32f846ea7a313ac8fd53cf8a2251da9acc77d0a0214aa996c123029118d624d8634a3f7163c2c4859323f5293e28f8a4ea63b45b42fb964aa62b125c22852e3852a588c49a52918fc21d6a928c40f0f72506416a87f12c3a1fba8b3c36d2c554536202922aa253103494850e98ed60ea4181509f8eee432a7edc36f2a4a023ca698201068a26e4335827e94b332247ec47798ef229620b0c161070d3f263bc8367063904ce09994949f13246c45c413f823e04fa29bc11f09f603b429b9129027d3d9e3bb91249ebb13fc9e84edf8222045418781a69cef13643c44e6d8f9a4a7a72bc7450eb239062c6852691e31afc26788f085f7095c17d46b78d6e135c4784de18592010c14d894098c30be417e856918c117462a685d1253d370eb348c8918d1368e3a2947a9adf0a8465c4bcb88422f2a694c0392a25321e2469626980700e4601809c9857204440a8c3a980748eca8e4b9d80ca59525c5d6151add2e16b0a8d7896ff015c8c348c9857a3f6c9574783857a3342348c63726b1022e04590a488a716f4915444782ea3e0a16dc8c90f3904160828b3d0d222de2082c68f0d1a2cca045c42906ca34a404540fb808a43a4223408d811a2e145c1408d906220ac5c5408b86ca023489880fb020a49ec047878308520f541ec82f70856100416d808b067e0d0c22985fb00692d462b495d4969b10d43748646969356bcaa5474b90262e3236dc4010855114eaa184528cfb0a548b3461382f2391a2ffcf671ced11f67ae8e6c88a710d421d8c870c8d08f611e94471c590fe6655909e854f1f0c883408d820e0232134c74b0a5507f60278e4082a32dfc689847c811b02345f293cf08520c3c0fe83f907aa0f641b2826902a24bc46f082a728f23a6a153c26928f23a7c7d787cf054e30aa0a8c365279e0414214830f04d22f9422981fd07f205447298e711bc2525a0a8c3f908524f3c18781fd1cb22f941b282691bc1023604683f920ca10a41e083d707aa02342ff93cf0c2603ec1fc867b0392273c14b8c03169a05445ce467b81765522309c5ff08524f3c18781fd011a0fe41ea836504d2395c6e18c2904be2ee22ffcbe5279e04142298429061e02341fc8ffb20ca184c7d541fd86ca07f40a4423d831e061c78441fd847a3b7c5f2808d07f210a41ea83d707820d9408280fb061e09a40fe86b308a619f477489cf2baa072405785ff271a19ec0c7907e8cfb2d1c5a68b490cfa3e220fecbe5020a114c214823d1dbe02341ea83d707b22d440c78fc90d6610a4189830f01f604141eb83c106ca04dc17b8da31f5e450430694130132)) (q (ReplayFast.packedGroup 6 0x130c27c87010abe199c38994fe8f5b3ffc029804f1d164ca4ab9879f0f5a12cc31984c528aa2d0a450d3291d151fd6379804f002e18ec31787f508de201e26c8f528feb013c31d862f2d611e7e3cf8c251032308a3edcdd708f63c5a3d6cdc5055237922b9c2bd1d81119e3c9804f0036189c31d862f0c0a119c285857329fd119e23394390a9113c64578bd6817f13c40a8804f017d1e1e2c18591274913c62c8801f00321b7472486f30fd608b40278227003618ec31784d909ba4b6c4578bd72d6213c48918e6516c113c62c885830fd64e920a8c6f3003e006436e815113b2137c72441518c5e22bc37987df0fd608b4029804f044e18ec302878709d613a4272815125b6199c5eb84f10b1a0d6c3d68e8b030e3caa3d6cb7916ea2dec40d90768f0f18bc45786f30fbe013c113801f0032189c31d86dd0ef61814261855f0f5a199cb7c92490f261e1a3d6c63b0c5e054468885172dd63524a7f478797ae1c4a333d6150ccd13c6317863b009e054425984c500a600dc00d86050e2653fc28585330f5a13c47ec90190f0e3cf23d6ce791b8a4a7473744f182a2131427890111fd23fdc7e28ded1e16175c0c996d689e3110c46d88f7098a4ca40b8957509e2495a389cd7b1b661c4c6d746f38c0a1dec37186dd0c5e18ec00c804f0de6005c31392610966130492487931b491e7e40f883118611e1e0c993288e3318bc36e96d28de711d43f582f9065e0ce438c86f3196a109464d8cad192a106c5ff47198ac64982116c63b0c5e181438c822d067211d43dc804f003e006440682d52c3a1d8c3798c9c8ec7014c02786f3191a3244270d195195108b638c87b90f2208b4027801f0032189c31d862f0dba1b8c3bd94ff09c23a9c3b1854b229a492489b87f107d205c423a80370dba1b8c302876926523a1c7448e910ba62c823b4c63b0c5e40143918ffe8ec7130c92c84dd094513863c882a7292e13842614573ac2a32ec6a48d791942121c2b947198e321ee43c886270c5e1b743bd880d06721d8ca7f47198f72013c00f8019002e189c31d862f0dba1dec30285b90ed2139c40384f909861c642de9615197635242368ca11a2615ca3b4c6dd003e00643dc8791009e005c16a8339254e53fca4b80c08ec73a9c027872b0ec61ee400b87190822466c0604763803e006426e84c324561d8619f866515111cae00c801709c611b428293228e33506400f80190f22202c15394148de71bcc663872319951bce2b98d530e463572333cca1197635242b9c295261913063ca87bd28f50ff69dc845087eb023c35843af8cca199c2fe880709ce1c1a1d5c3e706b50e9614186830d0229ca1d1d0c523550e5e04785ca87171ee43b987ee86b7164c94c431b945e20a451643199a7600bc0a143179dfa38ac731430586be254c10e42dd8ad213a4b19423b8a02149a10ec7630f39073e3c096e2828b1dbc12086f2821b0c0c7c4909a820f04c4a9b4101820231f462a8359021a041c0a28c4b039e087463f83e70b2220cc4ea80e3035108760e781451896041c0868c7d18aa462c100821d189e0f3c15a421d9052462c10087b3272e1b4415b41cf98fa05146258107021a087462a83e718fe20a40e783cf189e0f9c63f823b18aa20a43b2835906060c1410080e307ea0ada11dcc55105215c47a8895f129a25b210ec10d18aa31f410e8a58828b041c1f0810d18aa0b7452c4107821a31f462a814518fe08ec62588290ebe0d643c388290ebe2dec4a588fd03ae2ea40f08b0d024a041c63685750ed20e8c3d68c4f07924d0211dcc7d028a31fc5bd810d18aa08ec0eb8ba8847720a43af896d06b2252c45a830501c603a411d8b0c828b2dec0868c7d18aa0c5c0a28c6c862f087441983590ec61e644a588b52dc2312c16ed5112bfd0876340821d0ef631d20a2cc5518fa20cc08683590efa0514625821d13aa038c0748b0d03ae2ea411dd3e506de57fa10ec66b0d1e1a0433a8bd918ea31e411086e324cd05161f1872b03c22c32086cc5518fa05145bd810d18fe0e5c62789e318720e9c625951105ba2f620a2cc7d18aa04040868c7f07220d642c88833028a49e46258393189e278c3df8c39043a31d44dc8bd92d9625244978719035231e4071824906de0d64b65894b116a4c6c047820104f1087637187f4828b31f462a8391021a31fc586821d189e0e4c625823b028a043463f8b0d043a313c1c98c4b2a222f64b8383310666093e05982ce847754445ec877f05ee2c3463e8a7b14f24ec44cd831b18ea08a410b80fd0d1200d416e8c39049e076c5d4840d251e44a48cb86af1b1508761c8810d18fe51940a2410d87220d6441483af07520e645bd8c4b189e0434586823b17b20d8c10e83190e7e0e2c0a2423bae0e0d6c0a2c1db1751043617b8a7b14f20d940818a0d276232141008229042e31d45ec812309821a240a2895100fa2284a20823b18f230e42039196820331541d28c4b021a0eac60e810107220ff463f83af07322dec6278103154a0c5c39f8bd905ba4e0c61c43fda4f254445bd8bd9072e5c12080c3a51896043462a8c6f07fa0eac60e8c7d074a312c080894b11fa3154637883518fe1d7c7ec83c907c2313c5bd85730fb50eae0868c7d074a312c080894b11fa3154637883507560ff463f875f1fb207945bd83cb189e1ecc14b87d887fb) (q (ReplayFast.packedGroup 6 0x3f640c6809f0e4a40646af84290832031c4d08867112e585401384b10e2e1c7c80f901d0e321cae05c8a1b03560b7c8f789df09de024c5294719897612e401684b101660ad431792eb0dca278c64543b5897200c44d083b52db629a2389c36928191c3e9c08a548e1b07740ed8a5a8e130b944fd464d897612c432646f392ea265407489f28ccf10dc819464da90636d22e8c437086a127a0bec17d009221f2270c435200913164098a68845313a404b85672cb5085e10b82290069122619a918e890b58141c983a916c9119e04c856326450ede46d88f728550ec60188169079e05ba18bc4e90a7a5b6485942278d8a137438341bb8226531c08741058c5e3a2a060c5451eea475205fc3b1169500de0608475017e014c01b863b0c5e1f340dd8227198e3a4c6648e391cde3a7c28a83b71d2e0c5c0824227837602fc029862f2c62089a0ddc72303750ede2a685d329dd06ee0dd8e90862f007c00c86dd0e3106ee0608475006e18ec30281bb2009089e060860508ea4ca43b441058182013c31d862f094d0306113801f0032005c313862f0dba03042428105062e0cbc19d916917ae1c2489c84c30b5e11b218bc227090a041431786dd0ba21caa116c317031a06440c48e34820b1214029804f076e0414387822d090e11e464884671b9d08b62428053009e18ec6e68ce70902119c7814105876e1214027863b020a08b42448dbb197212042338e6689131214027848708f232342338dbc845b04141db8485017e08b4027862f0dba1814244848708f2138423387211bf61c346fc4489820a0edc242822d009e18ec31786dd098a1c8424484811be21c346f744c58182173c05f8037003218ec36e87cd08ce5ad46a7854b0ccd12263908fef0e1a3fb2082c3b70912121406085cf017e014c02780370c7618bc3e68605020a193426284870de637fa326cdbf090e39a21dbc4890182173c05f80370c7618bc3e68605076e19343b187131cd23a0474185150a9a53ba3b1c76319711936242822d00a6013c01b863b0c5e1b743028e311c5a36dc658844308ce235c717872121d6193471e470f818202fc2f343b7891203042e780bf00a600dc31d87cd076e13143898d5119ce1c3c6a74713844e121411686270c5e1b7423387210cc21caa262cff31e0a1c3c7fa43b78912121405f822d009e089c01b863b0c5e1b7430284430ec6235c87587130e56192c3d683b70aee1c842628dff29e6408a3d6c489090a02fc313862f0cc2119c82c870d20ad1caeb698bd68e4313742bb47138c0a063c9944577adf644e43804489809e475a242c485018202fc029801f006e006431d862f0dba1f3430284890aee1c4c6638cc91d0a1c66a4b84db286653fa389c5cf0e263c847fb81950a2a4f0493547138b9e136c26196310a964a7a2bbc0bf0c5e418a244c0c1017e014c01b863b0c5e1f34302848920c5119e00c80170dba5ad426c84668913173c244857720223c2c387c54d0ccf065494f4577a32a3caa244ce931c7239bc74b854d0a2a15dc93540c1817e014c02780370c7618bc30280c10cce1222379c1950a2a15340a8448989121bcc7498e391cde3a1493589d909f2235c71184d909ba430c73c894f1d391bce37989d909f2131426c84dd0e26402476b903508f61c3a389c7131e16405c75f8fe928922e744304713a32a1f6c755870f88863aec98646f3a0aa3c848ca8ff68ccf0304242c0bf00a6013c31d862f0c0a3a2c2448fff090a58c499444899c2237146f691951bad0ede00c86dd24b252141db4445899a53ca1dbc0190dba1cac92c87bd29fd0546a2d926a820b0edc7fa40c18c5e1b74b6980530c7602fc294804f044e18bc5eb8445020a344406081511e0e12247fd45d18f26007c00c86270c5e1b7438484c3286613062b294fe89135854027801f006e006400b86270c7618bc36e87cd1bd639ac0ca84890ba23f947fe87090986119e260846c82a3013c31d862f1a2202fc029801f006e1b74302844311c2236c43588f702a2119c79345178ace53fa233ce331ba6591438792f709923cbc86f8f2882a31454027863b0c5e344430280370886238443580bf1d0e38140c3920c820b14a40a88ff120923c7428a80c197a21a3c63540bf809e089c31d862f0de602fc38c80c117ae11140828d1102a3145c7f841058c4e089c379871901822f5c31780190dba007c3c9877b0c0a18ec02780bf088a199c92484c30e121f7c3f5805308ce0d6c08281512b3e1c847ec81931e6105463ef87eb044e1bcc38c80c117ae1e4c313877b0c0a18ec027862f017e1114333924900321b7400f84c30e12119c1ad81511cd21c84739444589f2136426e92da82a3089c379871901822f5c3c980bf02a21f7c3f5804f003e00dc00c801b0c4e18ec31786dd0ef6181433392490986165c384850d088a235c875871324b24acc1a2833f07124e940e98e471d1238845d08e608e27192c73f8dc122be39d2060c0bf0de6013c313863b0c5e1b743bd87130f261eb40608807003e006426184f9170a4922060c7130f2602fc379804f003e0064313863b0dba1dec30280c1098613e4333924881831eb40a8804f09b203023d6c71302a208b402786270c5e1b7433292db2df6137406047138e3202fc0a886f30fbe1fac116804f003e006431d862f0dba1b8c30287f50f5a) (ReplayFast.packedGroup 6 0x297c0a28a6096c310ec25884370cd21a7c86993c8954b18bc25d86e487eb0fd42144667897612c438286990dc90fd65b08a73154a0fd433383c306d212ec25c843908560ce420287cb0f592d8655283690de70d0c215466789761ba21facaa506d229cc0f58b61084a0f7c1ec83dd16ca1fac25d8435003e1b9c31786a50d32199ca2e833b1a3a5894673827905220fd43794667886a1e4468f82910ccd2d9625d86a30dcd2d861a1833916192a965b089ed154a07ac40c899113d12d865b08aa5086a007c3c88405084a51741ee95991a3a0a444eb4b61954a2d0e19b832f161b51742144aa583d627ac412881313d227b4549c36d2285296652c89ea94f320a44178a8a94e726e421a8ffe94b320944f44a1786664452506c43b086e29848ba89de93c710ac53249d5884207aa4e5c5b50a851d8625d843b096210dc3b049b98e4607aa4d2c83303d525fe3c8896d8f722a6a4afc34f21d1254e0768eee92a310d421b80930945253e7c78e5f0546394a2b9c2bf0ae50c6e18d8a1a929b1dd43224949945a2094517492583d6451450588fd8f7213820a9c4bb09720db40a98426907720ec5458825151921f64dd8825136d20ee4158831154d199e50b8819141d1386270882110662aaa2d1c821105a2ab2270ca6d103229921e4c3c914d2209453243c9906620b455343b790662a2a0f5c435076e39cc2d1901d1abe35740f584bb10f90ede2d1907b0792011441d8667076e07ac25d843b08721b9c30288fd10ca236c221847b195e32b4a4a84e091fb0f2441d84bb03d61b9c31786e9008a54e404e8d371a72517439943c99076168c0f584bb1996333475186e70dd218bca2e8e5d1fb20a641e4483b876e20ec6e3803f1d3e168c7518ccd1996199c0f584bb087212c421b95131d4a43942bb86e91bee1ee4a7f483b8b4607ac25d883b1b6236cc848887dadba138241dc3b7008a10dc70c866703d612ec41d86e70dd2181422188e110d6217c7f192190e6632bc656945c90770edc2d186671c36099c403c295180519360db933a8b473a4421a9005076e10dcac182ab03d6199c1db893f124a521c06386050b461c2c36a864d14263ed40f5843b086a00cc00f84392c6e325c3f19666876f10dc8198e91076e10d4802883b0feb0a543fa47db89a21cb2277c4bb2db9055e1bc8156876f3a4421a83b72009138639983c8876f0edc7ec818d20a607ac25d84770fb50ede74890532c2a12ec25c802d096213bc270804508ee46744038d9d129a4dbc28685cf076e1102403d05309c2467483444ef886a401482981eb097611dc8ce84ef030e1f6e99486050dce5522277c4bb1e6e4c3c38f8f40879307ac7ec842929150ec61b486da83d73a4427784b900621f6c0f5850d2b3a13bc3ed81eb0a1a0ec421a9666876312e400f80312baa066c1e4811683d707ac27788070fb621f4333828f09c23f8c4338b3b10ca236cb3b83b111fa1ce405d905c91fb02ec82c43b183d61f6c40384ef097200c40cf816d07a202ec47e41eb89c210dcac184ef100e1f6c43e89491c2e32b465783b103560a3c2708fe310ce225c43288db003e00c4a43850d12a238540c792c10baa37644a781ea92a310ec21c87e322a125262778667051e13847f1886510b2011400f803108f65774a669487026e1434ae18f308fb7199c40384e1051e1f6c4a98949290e02ec28689511bb9254e3ed8667051e13847f1886311ea13bc25d8f71270e11dc7c1930f2a9125463ed8667051e13847f1886510b20114277801f00625774a668eed129f04dcae1494988f602ec6ee47db8cce201c14784e11fc6219446d84370fb614344a748fd89c20a3c07d860509761b94aa447db82ea25244a8895311fa031c27084b9086e1f6c2cb84f72b0626923edc80709c213bc25c843707ce0f6c2ca84f72b06051c52987db1396076c4bf48fd8cce201c14784e11fc6218c47a84ef0972257c1f385950b9e50ac47e495f8972166c3f5867a92a7199c403828f09c23f8c43288db008a13bc25d8da71b523cdcaee8e150cf602eca2e905908ee43fc2214951886a15c40d296671351253eb3b94f911fa560a4a4c01f006213bcae1894909de253625c843b087241a46ce8d990fc657aa4a4c4e1008a0a3c7f1886510b2199c09b94cd100e467470788fd8176414a47bd46115260774949487d83820ec2403c43720663b5414784e10feb4b3c7f143b189720ec23edc4ef0066007c013803116ee02cc1ed8a1f05c2294a3d6d1730dc91da6ac190048ec70194985472b8cea19e44f444ef9d2213bc333828f0b4602ec76a8fd9031a55122d1c4291fb210640c68435096210dc05e85a314a613e42e7876310ce1cac44b81ef00fe560c6f84763a68a3f8c6f8472b8832009c258886910ce22c444b82eb26d647ba2d1c4750b46095c707870da68a48ec92645a3883213dc23a818d086a277c16f8a1b0166272438685a31be200e402f92d32689168e4be84f708ea268499486051392277c52d84b90066007c21c84b1086e051ca5f810314ae171451982350b46081c7dd4719849219a2277c0c320a63a44b0a8fd9051e10dc0c6809f10ce218c44b88f5085210644d080c70ec6552439287170c9a1cac05989c909de50ac8208719208d13be27781dd14a602444be472b8832009c258872a8ec710d48298e91051e)))) (q (q (ReplayFast.packedGroup 6 0x282222cc69d0d4e2984529882b1026116452d8a6d137e295a505c1eb0f9a08f41e44a0993f60f845194a0583d61f3411e83c903d605144e587cd047a20ac4098a5b14da26fc52b92f1047a051421a96730c2f07ac019801f140a185c52986a704692816019801f13b6116411a869d14c127c67ce87cf1f31272e21a84371fd61f3c7f349bf887210dc4e549b9886a31da4d7c3e1141526563bb852692a710ec21a87750c8d253e21d84350c7e191c3519490925f1dcca144829925e26dc41492f1133120a649789b7105208f44d0814503d6007c01882ff129e25bc087895313761dcca148977904226fa4a9c2ff125e26dc414823d134205140f5843b086a10e43e688171c5226fc1f6900122561f3c3bb8f0901da26a24a7c92f136e08f44d081eb139a20b44dd492f847a26944d04829847a26840f58829106626da414c23d134207ac4148837135d20a611e89a1105227344b7858d135200c400f8111086a4bc44cc80ed1e0d20a60f584b9086a007c21c80311376166c41489b7213e4bc43bb8306925b339c3f14927940a20c4507492587b2439a477c4bb09621f2e20095a08f3b1b54504423d828a07ac25c8435003e00c4214823d2a820f541e183dd02da1e74215836d06d621f4087871d1ebe05cc786479d897610d401384b1080210142018707017215cc5188813145d08f60a281eb097610ec21a8027096210dc11e842b067e100420284030e0e02e42b98669146228a4378871d203508f62148a73028a00cc00f8337065e0dac1b0952d0f3a049c11e479d8852007c53980332a5a0db40a281eb024e1e2e5098825141d08f621d8435003e10e401883df0fc62654087823c8ec316ec89b44ef93d629dc54c96ad14810c4621d84350066007c0a6863f062208ba1fac4352e010c6e14b9000860f043c296414583d610d44dc8307028a1c9c7fb414586361d8420090f113720c1c0a281eb085210d46a98d5504ae007c013945d09de0fd441d82b309ee4d3404a8dec8ec30c1c18d878b097610ec25884370ec210ac19986650e091e2e18381eb137210d438a90168c370ccc215432b8802488c36d4307863612ec18386e50c565bfc25d83070dca18ac18d81eb08720cac3ce861b0f1645ca30dc61b08511e7618d833908551e2e25d843509620d0c1a394831ab60b4415f89488c3712ec37483c30972450c3e5432b89761ba418d81eb086a007c2588031066e0cbc1b58361153610a41ed91eb021e5c0443e430786360c1c5a1831b028a0b9416f86db13e10c1e18d899106360f7450b814504ae1b8c9fd89b90da207ac25d843b005a12c421b86ab065619a49e4840128465bf4197834d06d648dc4928307153a206454a4307886a10e4103876f0c3624b4477884b12960c1c071878b0f3a14be3be852e924b28fc40c8a428f3b29fc40c8a828f1703b43ce89848657051412b86e327f60c6c1ee84bb087600b42588437080a1ee485196fd084a0c8c197836b246e4a6416f801f0062045421a8a27143225dc510820712a50c6e4ea814504ae07ac21a878b124a249c18d84e10f220f2416f871528ba1b8c50d94ab1ab10c6e3c7878b124a0acc4ea8145086a0b7c50d892f28ba0cac19c833b063658a2497c9d5124e1e2c49282b3028a095c0f584bb086a007c01384370dca18ac30b86a113b6432c7c9809504be379a493c78b137207ac21a8d551aa651741fa83c8924b275438481448f1727540a28257086a1e2c4fd8925129e00cc00f90ee924b27543c589fb137210d41498fc48f170ad43c58b61097655623c5cb6113aa05144dc86d103d610ec21b86e314be0b7c38a89251436080430d8927125e1e2c53090a315492d860a282570066007c8a9814504ae07ac25d82b506465b4c1e4492583d612ec21d802d09620bdc50583c909c21b8c492879125c12a9697884e094f355b410182051479276e53481eb087210dc1e4913d1056204c5308a5b14da11644e58a568c2f294c35083c887eb12ec21d84350dd21b94159894c865710d4195945d193e097c68f432b993a097c68e43238066007c3178234863702ec167414593aa0c6c1fa8a7303d612ec21a843913be05145b289fb09c21e443dc86e70c5e45cc1488d1c828b0fd44ef831b03d605145ba84e0828b0fd418d89df2a2228cc3718a5f0ede05144dc86d103d610ec21b90a3081e298416a94190be21bbc30b8927125e193c191832b13b62dd453249db8b3e10d421c883114b616d452b890714aa199e3be8e4086370fd453981eb16ee0fd40f589df105a27aa0a2c3f5028a277c17089da828b0fd453981eb028a199c50d8a79154a0c6a53cc1eb104228c43c884bb0962517419c82d50e0a20cc34e8a2c8ccf05141fa8a7303d612ec21a84b10cce29e4270878f28ba1c1c15f8d5894f310d401384b10f2229e4a2e80b9057a333a53cc4bb086a12c43c8881128ba1c1419d8b612c51204620882d48ccf0fd453981eb086a009c2588667154a15cc05c881114f22a9c41a881d151a52845564a7983d629e4414881729422aaa408c1eb14d22994408882714da528452d4b7787922a9625d86a30dc905160a281eb14e60fd45524b7586e243e2552c435056a253c5b289fb1066283a0a2ca7307ea26e40f58aa504ea031c05e84bb0c5e1b9cb68826d04021b4401384b101722d842108a331436) (ReplayFast.packedGroup 6 0x109a22cc5cf08b1212e3ba894e814b05d40524829807e533240dc293295d1f763b896e08f9f10e4a4b435386a645f23dac43111e10a9e3c882a68c8701c432143ad86a65b221d0c3ad07411ece4108c888f171574812435f808a110a10ec35f04391dde1658d3c8cdf1264619461b8a0a4fb203dc4e300f5185e20282d481d31f3407445a382ea472a29bc0af1a89131601d888881cb42d40724427866a55da137c27504dd0dfeacd9244841312f46474203832233da086c43b086e5aca074c1eb021a03a441d41c982da0fe20a9c091094103a610481eb021a03a4213894881d31314074807d09ee031a074c10d0a6e07ac24f8153080a10ac1b08a3f0ed610dc21d90a3153e0da452c823f06d62614395834d08520e4424480312812080c3c59541078626dc52680e90f661ed445988c706fe274405981c8898b043429b849f01de07ac21d801f004e10dc0a98405041229d4215836906d602542138a2d21461ac4abf4427821a14dc0f5849f02a61014215836905be2962104c82503d5054e4128aaa821b1314183853706da1e3c24f80ef087610dc1048153084e0ce419f840507fe23bc54d92f114862944334875d0eea0e7c1e4910f02190826262853706da127c25d84b10722168c0a2910f0d361a8497887a70eba1cfc086840510161b6c382420794f227944ee820913ad04364f68aa3153a290c36a8351040e04322d1c4c5060e14dc24f80ef0b4658ec1e445a3952614da262c53706da127c0f59143098908161028a7c8a6f27540f585371056296a29bc81b13aa168c519876b03d614dc5298145221e1a84335869b13be297c5308207047e1b5438a89308a6f275424f8a6d137e295c1838a5501de10fc52f911f0eea276c4ef90cb06a225f403f85368b474bc440d44c590562a4224fc1eb093e13122bac36107fe0f042134527867e186a262c81910262a9a24fc0ef03d600cc00f849f098a0c1c2ba92f10b46444cb1d8a99087e149c53b45a3902607aa293d10f0d3608d4293457590262a02293c7f9096212ec38081eb10262a6452089eb1542081c3788fb2898b204c40f8a8c893f275426281ea87eb2a0421f8a98860f10d400f84390062427c3bb962b073a0d9c18343c994f62a7421f8a82873b10d421c858f132908f620890b0840b10fc5434145886a10dc27b849e81d703ac51b80e9130103be0f5857507ea168c1028171073a0fd43378527079208f40a281eb086a29a451990010f9e3c2407480ef12fa427c52a43f58aea08f40f583f51052116630b87dc87eb0fd41ce878f087610e422c83f50b1a0e744e687730cde0f241028171047a05140f584b9086a00c43f787bf02da212c77b81771dc1212e0b88c46905315d411e81eb0d13185c52d43f5873a1dcc337820502e2051425d84b10fe61fb48f583f48cdf0f241ce820502e2007c018866e8aeb0f241ce820502e2007c01885750cdf045c84f810e8aeb08f433789d5146629a41ce820502e205140f5843b086a10e42938e2907da44ac3bb8a550aea20a2337c39d040a05c40a284b90ee61ee44bf87ed065e563a293c4b9086a10e42cd87770a590f26978839d9096269411e81eb079208f453288810a4e05140f5892d12fe1dec3bf8a5f073a1a243378a0c910307ac11e84e08c1b18349174527847a149c40dc3c903d51d8625c803102da1d840b445278cd6212c1ce823d03d60bdc3bf897f09c10e761028171047a07ac00f8031073a045c3be85270b1a20cc21a8a5b1036352c6a6896d14d9149e1028171003e00c408b83b58efa10d421c8526873b081411e8145086a10e44d28a3306aa1d941ce87f307224afc4a588b52dc214bc52a439d83d6051411e8205125a05c421a88fd14da206c52d858d14aa03bc4408ef7073a0ed4523492d886a1c746ab48fd8f721e440b884b9087610d421c80310fc62a6c3be8a550b2e03bc8688ef702d20e748558a46910310ec21a843919d224b2425c1eb047a108453248358efe1efc1e687ee905303bc78447d1887610d46b44617906e208454843b7906e0eda306c60d15222074545460d906a208c55544598fc60f8619790f8840b07ac210823d028a07ac21d843507c2081432389530ef60f22102c23d14be0f843068829047a05140f58435086e185c53483c90daa3fac7ce845913be081c1028a33135e27ea22cc23d03d611648884617887610d421c859114b6207c4188a6d14ca1e441c587e307ce355c6b789fa87c320a4019801f07c21f4430b83e507ce08da3e8c7d10c2f08f41f08a5f14d205140f58435086e0f2441588130daa296c5368feb137e295c42592f10c2d212e019801f11011f463068829047a05140f5859114b6207c4188a6d071629921f0c60d105208f40a281eb07c21f442c8877b0fde296c3dc87dd903e29b23e8c23d028a07ac534843520021f447e043e1840218342b88829047a0e4447e83e707c20f3c1108a691466291c4ef876b0f660d44181884b12c21f7438e81ea91fb08f40a28435063627ea306c829047a05140f58033003e27543068a690fe60f941f389b9045e08dc3bd911f11fa1fb24dcc23d0c1a29a40a287f307ce27ec1f28a33086a59b452f82091371183611e814503d610d450289cb029a297c30687cf2001272e21a81eb028a28144f889cb1c5208f4505895314be11644ef8207040a)) (q (ReplayFast.packedGroup 6 0x26dc5864153812609fa016c2f90f7e0e4a013c027005a05160f584ef027f264422c4027827e4bc4013802d027e2634018810d003e199c0889165074d04fe4c68027021a10d400f8031086e0d6c176810f028a1efcb6689a9133226844b7877106020d3c1a980ed117621240a9807d03b604fc4c596c51355051621a80270062007c08796cd06b600b410381eb01d612c4270871d0e2a05147918f250d364892176c027086a007c01883f5084a043cb6684a101d60bb2250c031003e043c4d4899912de58540768cec884b0244b0143f586b600b41c983a789c207aa1c9c78f0ee62a6a1add54908521fac2f7432387ba10a2016c02d2a910c061d3839313390bb6b0a8cec805b009c21a8437005a024c250402d805a2e2c4a74153886e10d4250410d886a10dc0a9402d804e10d421b81530f221ee41aa801f00620454086802d0de21b8cb0a8ced052227fc4f980ed12e900b601682078e4e07aa016c7910f720d540868031003e045425d843b005a12c410392e10fd60cbc19c8ced03d63f342128301083628ca103c7910f720d541038031003e0454191970301d633b478f8a9b28ba3b943b981eb0ec20bb2191c3e7035104363c8810d0f720d54191839d06b62a6a1ced6151a490d6e3b987e50fce07ac2f782ed88520eda086c5d1004f022c384863f05da0d6c25d8027021a1b9c323410d804e07ac176808b07920e7422c402787ea022c086801f004e10dc88f89d486b707ac04583e708520d6c38786e30fe60e2c2c8845886b70f9c0f5839d06b61ee422c470f87ce10a40f5810d08421c3a1fac0e901160dcc84f87a7011604343b9877507e9191e0f5808b0f3a1dcc323897e920f1dac4af948f0fb1191e38e8d7c8c7f264404542ed85da55221e4c10d0e1e20841e442ed8c7e07ac25c89b72c2a0bb46848421134205d465d463f83d6022c48387730c8e1e3c08684bb097210ec00f8439005a12c401884370eb625fca2e92370f7e05b4492845921960c1c08789610c7e03ac23b8ee31e2a061477c496192ee2682492c78f1619241e0458709893e2a4c3ce4647a5e2022a31fd2151f991836174870885ff263c17489a0847b0a5c71d4121808a5392045c23d024210ec21a8027096207ac24f877b09c226dc04583b106d210ac21483430806517405c80bd2c22191a045c12103d613844db823d093e1dec086843b086a007c013843705fe191431f86e3292224941a0808b012a55fa17fc1eb09c2127cacd84290ef610ec21a8033003e0f741ec945d225d08f6090823d0c1a0bfc11e81210962241a4a6c3370de5241e27c858d093d18361da849e85ff043421b82ff293513be4b0894d15550bfe09084ef05fe18340f542ff93a20bfc04786b285ff08f417f877d087210d429682ff13a2007c013809504ea26b4018810f0db30f7c21444ef847a199c17fc121093d08f64d78121132a0f22102c70b20e90486090823d0f3a1014215879d01d200cc00f836906c25b7c35984ee824310d410281211cae253a090c1eb024208f441989ae840b048420a83b703d504863c887b906aa08f40868205024228f421f8a370db20bfc0f546d9929e10d472b4355887610e44be42ff906228e2102c23d135e29944db894e82430bfc3dc823d021a12e400f80310242253c387911903d620c410290d106aa5a6421483c707be05bc08b83f913650d563c8843b087217bc3f1842882430d5419c832f021a07ac2158120847b26044d289cb021a260411e86f10f221ee436c8a3306aa07ac090c68d06721ee421a83b7101a43442da859f1392295c09089071cae29524e5c9cb047926de19c89b6930308f43788339065e278c3bd843b086a0ba417389e91302283a4ebc08f2a4d08f608689d713ba1e740748aa7085203a420282ff09760e444f086e913ce446411e89e513a5279e21d84350e7e5afc31f949104e610aa4f2c3550d1a12ec21d859f0b6a2a140908929120e080454087811699278607484052a8243c424489bb0ec2261c0ea96bb13a5277641d81ea93af03a44eb49db86660d8c1bf49d794821e7420291f2936726a421f89b293ab0254a4d49d1821a10dc68d46f18ef625fa086c10d14ea1bc453d8995903207aa378c9d1021a29d40f5883314a61a8e1b49142821b043453d80e9132a29da086c9d106e2043487c8a76821b12c425d89d1021a1fe43808a710de21f343518a6f0dca1b5483c49d193a203a453b49d193a229d44f081eb132a29ec4108a5306da1b6c16f8a1e93a32784019801f0f2e1a3c4e886b314de03a453b81eb106620645298a7b080a249451a82352b9527460f580e91066206453b8a5314f6272e3bd89b9880a25fc4dbc32f085526be53f8a75087e2a524cac773130b0f844bf49818442583a4bec2f70efe1d6a344c7b92b6d0ede1db8a5b1062299222cc4590d1125b619b83430845258640f88191515199e21a84390ccd253e3be897e929b20644188a90929301149c2492d822e0fe2188c3db06212226444898e862312ec37483108e571cac4f3868f153d1b6621d843905ee57ba351c6a30db123f619a834504fd23c68ea81310b9123be03e84a48f3b27540748a68893f03a424f8aac8db312ec21d843511de1dd411086e90c7d1b5e36b879d14251b5e36c86d7153123be21d84351299222634789b6910312f48d34427867a) (q (ReplayFast.packedGroup 6 0x1c7c04596151caa0ea47458e8d098e38843578e6b1d1206d49fc81b708fe00f49468907827638ca357ce210dae39ac0da8e4727f211fc8638e3287533a2c746824189d61b1437894830481022e745808b0bc63a42045d6151caa012c23b86ef09da50ac04588f511b2110c3028e2109d6552436294830dca1fac1d4464f812e199caa4424187524b2c35741b5920e3702045c47700ca5a340258d2f2856022c0da88f511e6236486190eb0882110c867945f0c1209043cd89330c9d254675e93191d9d253e2ae84e90971029e38f80a71d19031605180c4924f03649cc84e0924b139ca4291c085ff04ec79340a7814e3a1c48382fe922b1bc42a5809726324ee436b94b122824992483ce6b26323a2a47cc72720ed239e8b992b891ab1c9c80242ff9caa0bfc6e048bb9ff64c6483140a79c0222248eb938711f6226447c88b111ea236446685df28de1b1437784772c2a13b472a8cc1197a330c719804b009a110c22086150c12143428780a71c42025c03584eb11aa0e4447388bb1c8d239e8ec85df0da2131c21881790aa64f6c2bd87b1109e256439387d891ab181472a8e6103221064a8782a30356473c15d82b505d652e437648bb81b2066c01a917b25aa24549bf8905239d2286328860291131c9c834487d8e2e3eca425c4192461212616f8bec9087139ca419107097120ee3938f1085ff53ac9f382fe8fa3110c220876d0a1e4ac23dfc41923b90b063e693f2814f4e1c47990eb218611dc032968d014e433c99082c128bd1ed624192c28d5f1fac37242178f261e3c357401f803e085a114c01f04511e7600f92e48f33007c5a44785803e348a3b0c01f23991cae00f8e488e1f007c947424b803e092a099c01f02651c2600f92508dff007c9964247803e091a091c01f02451bc600f884288d3007c23446d7803e4cda2dcc01f0b71199e00f961c8c9b007c6534647803e33aa31fc01f25f5183600f86fe8ba3007c8d845c1803e50ca277c01f282d138600f93248987007c9a844bb803e437a25cc01f098512c600f9094806b007c01a44a38b820c02250c5692b7a5ada24fc7eb08b3131c22c828f290e4684a35850d0b9e578a22cd5bb11ea50ac2e782c688770acca744439861e490a1d4c01f108657d41d44435803e340405a9176837342f4968415f857a0de42ab81b9262e21bc44388a5086a057a160d4d7058224cc46a44378a2a15e221ac00f050910963e4838c87ef1424a7f43f5803e496c275809708a2113c31493d1149e5bb21f9c6e507c35b5491243c98c0a4ae21e0c6bf0aa60de444787b4876f1014a0c43b5a6ee25e21d4c2b5280d0e9e0cc924e8727007c36284eb012e5bdc97042f5846608c40fd87850eb50bce17982f510710c763c2836306390e2e12486992271077e54b8f5a83af58340ef81db03ae2aea1adc78124350d667e7951922da19bc8d791212bd90d562a991b881f3163c2c683f281eb03e400180f486a70194268928b00064cf2188c48f2c6a3dd2183d3330fd6350a182d1d10185094e00f824d04a600d2180c01f24565a4c40642ff88fe4402176d47922722f5a12ac1cd12f101be037825483d71704915416d89b21234236964f08d505161288e02823f0ea4483410d812e0b4a077c03922fe590a018c75f006103ae0c7864c804f400c3859000803f03bc013801f0f3903a683681b71da1022e263942b11ce1182018c3590f32258c1fb401f81d2007c013803122ce2a9a018c0270f2e277400f9167011613dc0758027093e459c0f580e90bde17b44c3858f0b7621f40ea89d2803f009c0a28405003e19ac01882ff13c210ac21481eb01d2284c1b0836914b20e44553914f148103ae27b810c80632a4c0a2401f885203a40138a81028a007c520811f05d9007e01880eb003e009c25c810307aa0f043e8830f0b3626ecaea8a990dae45047748e5a806305142028027097200c417f80e91502047c5208575259a05b42cd83f91375047e0749113004e10d421b808b154e26fc27b810d150a128c4a88987023e01f44f580ed0d1e0c1217fc14505db009c0f58a931075007e0a28405004e2a4c045801f0976024c1b4827d0dd20acc211401f828a2a4c0458475080a009c25d84b9003e00c437286e92dfa27842ca82ed05fe045408b831123c50bfe302963111410bb6b7e84b90876007c01884370e561994199842306220f0c08b81c911110516013849e827f0cd490240eb803e00c48dd40339c1600b609d8f2c804f009c016808b09ee07ac1db84ef137200cc013802d011613dc0f583b70fd210a2019c027005a022c27b81eb09de1e443dc8355076e0514019801f250e1fb4493877b046e049a016c9910ee6261401892f1139a007c21d80eb0f1e10e43b987a7065e1f8c1da811503d600b40a280270972116427b83c910960f9c0b683f912c103ae0168773028a009c25c84b100621fcc3d189cd25e21e9c1b8813f0d42254c27c8591060e0bfc0b6947f01d63b9c0bb8efa827f1dcc97889cd028a1fcc0f5838b004e0bb42c8813e85db10d400f84390062043c2968be109ee0f22103c5d51d0d0516013814509ee022c3b981eb060e081c4bf830106da0dc41e486e305d90c06013814509ee43e404542ed8c1a27b441089de840f009c0a284f707c2022a0a2c1450f72081c1f08392840f07ac0a28791076e) (ReplayFast.packedGroup 6 0x220e23f941890770014763473381324e4c25c471f96721a0459e463588560fb22efce871cd614547194537800a39fa264c32f067609fcacc44c18de208a426044c7807e281c221447f867e44e454444778c76439221cc04129e10e4e15990e4800b00148eb424b849625e20c9c2530cd102a69bf8537239d001638f87170009022e0c781871e690016002808b0c6a00147b69319072611dc98c80a908fe022c998843911ea550c0c987250e4e3cf223fc0a9263223d43929063087206647e9439381160e4c31d92b508fe4c6423b447f8d8a13b4ae2895287274c641c984778e4a41d21c9c08b0872131c05486c5256a143496b8475263218ec1c986e50f9a13243928ed687271b1495a863b0de214041c9940b256a149427580970b821fc21c9c52b025f1df437240a98d8a022c15992c8814f2e345b54005814e400405385df025e58541c980650146022c31782750872131c23b8573052a5514054886f10c6229404e93d9000a3c3c142845d06ee3f1c67e81811ec111de045862f04ea1b1489693fb0dca1f7c3f292490eb611dc23a8eeb25e227349a94477811618bc872828f12c610e447a817108ee52b439385cf1fb2165c0c9851b107511de21c82bd12b90e4e045900304ea18bc89693fb07261c9c76144598c5e258a053c4ed2a92177c097866b2c2a10e4053847f08b21c9c83e445988ee10e422c87e50fbe022c89696f911f5177e27684570bbe301c44145df825e1ccc2ef888308ea022c3358889117610e44bb8fc091071ccc44148f5aa8a10e22efc08b0872115c44184750cd6222445d847504ea013c276818f0bbe4e9c7e0806b0832487404a8867026e47f2444c2751dd64bc492148838872131c7fd965927d11cce21c919d111104be09785d98e4a3ffa097c883025d11feb4787270e6504be4b784ed2a921c940978727212504be23b8439014e022c27685d908fe04bc73294430e4e218c76e88f50c9e2844846412f8d8a12ec09745d988ee10e426384ed030e467c39385d91dba193c846447f88ee10e4263847f1e7a0aa4ad84977833255124bac1952a89220e21c8725110525be3928fff0872467483149638fd65bd24b0c52326f910e638b8e8f087234824afc5210f3249b221cc4ed2c2e1b1421c808b0e4a0414372895f0e4e389a4afc1050d8a1bac214884b2c2a025c27586f10cce1cac2b1858b12be25842ec8b6a92c3258436281050dd605dc7328cb725f1258637885631c9a32cc97c495f998a4be474b412f8d8a02642b1819d22ee036425c86f1273207440978125025634cc00f864d274a513a375c2b30dd5254e37880c2927f1574b284933803652ca344c6c90d111c3e2828542895f0a3c257408b8e4a022a264c18f2415127e302835e893710448cd415982b24eca23fcf3b014e3bfa062c70f03a1029e23b849e8117022c062847f014e467433e40a7818a11fc05384c708ee46842ef8faa814f131c23b82a5014e468223fc717018a11dc23f8faf254a11643f587271f7e1ccc4a9968f1d6d11fe38b80c508ee0a9449f8727254a0314302847708b21fac7eb907c818b11fc26480c52a7221a4423953a818b126c062900291ab036408a449b88fe1324a9c8869108e54ec23f84c9018a41d492a8e0d263241e402192552a7221a4706849b24be1814446487dabca1b92396c863114a4b8a264c0c510f911fe70080c5818a022c46a847f099224ccb03953910d2010c3968d8b12be1b1437885610abe4e44ae294b092bf1c7c839472dac0e014498c849b29ee1cb4302888d1b2124ce92a8e0912a649f248ac6b90b511cb62758097089e114428f86212dcd132623f92551266581ca9c886311ea219c59d872d20c6362c38f9073099241ac2ef89148993014426484752c9a113a396c06b00a254e4433889710d2227415280432632126c38f90650bbe063c39693e30c0a53da499c7271c1d11fe7d7847f12a624ca23fc47f263224ce38f8fb088ff131c6ef8fab08fe5012062c08b018a257c4a8893292bf3ad492a8dc892a75854120472d84ae0ba4a8f8094818b03144a98e8b018b031439680c51cd64c64690495392a63eba396c72d12a63e5a396d3190e5a3ec44a9d2cf2a711cb6263872c818b13b406249338e3e3b4247dc7271da923ce2c68d0481bf165c2cc877d01be4e92466c55d09ce47049014899872210642148bc6837301940dc47d1a8a24f1a21cc72508711abe3e6941a8753139c1d446898ace12e21e0c185078119ee27495e685af0b5c61b44398116475c21c86351d1510e68eb8e870116380421c8e8a88c35424aeb856903824d5222ec2b327ad10e621c84ed2c2d10e621c93871cd510e638f845d020a10e423b8e6a88bb19ec71244398872388447990eb11ea0804263846100021a24325845d0f1a39ac46c84311d1232f4a3686c30fa11a2627586c507e5118627586c5098e118432583f28873388421c8e6b28de38ca2f1c84b16d510e621c88fb113223cc87588f5114a221c03e85df0402178c00580010012019c3448e5f0526543c9a581ab1c8651a4ae095d68d13038c47d889911ea236446688870bbe11047308513052610640c8934b03de391c89d92012bad178e13a84e70d8a131c230864b0d56489434486e48753159c36684b8851b154408f41b583e20a32053c5e30bbe41a2045c0a71c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b92101c7d3040610740d595e107750e760db818d03710e1e14793c484f709ec063405d80ba03aa13dc4831f4a0e742c4827b070e030c04b9323097e50b42418ff70e463fe213dc4831f4a09ec1ce858989060e1ca9c8869113a50b482682a5008a20e21cec4831cfd09ee1c384830186025c2c485d90d860e747d38f451f2a154c3948a1504f63ea4286948d1de11b0e1c384830186025c3618ff104f7582413d46c38b120a9402185d9070e120c06183f90142218443390bf16761b0c3928ff1012e581c39446c38d86338a392c0c3070e120c04b8d7704f63fd2361c7390a1a28547ac87c51e0917661c3848301861b1427586c31fe1162606183870906025c65d827b1cd10e1e1c3848389061764a1685888bb300147d084839076120c2ec942d008654e443288db0f6a23e22ecc0c3107650b4b0a80970bb209ee394827a89071c9441d942d09063a2a392c83b2c2a030c04b87250e5239aa392c83b285a1c9413d8e6e8e530144394483b800a1c9c8194483890620f241cc261281d1b0e04c80712b9a1b0c97a473b912a224c44390c312891ca6271848f2dd60ff2361d16f091e5bac9c946c1809a23d213dd42d00e22854247918900f613fc13d464f97360b9c5d245e38bc206bca2c420b8a2a082c8ca45398a7240822c4c7251f5d14e60028725205914de21485ed0bc5054628a815089cf0ad4376445b80f609ee89095ed04f60cd42a24387800a40820c2c37905260614a8a953311950d764b78dc4850b50f423f880d0aed09be159945284b317048a242418aa6060ca70420f8ac61bc2105d3dd0afd06e62ed8cf4800706e44a38003256d06564188b6e82b70bf417b833d065e57f2069c78102b614b2002c0050a6d019e259914d0e0d001606180d3018e019c00286c5012e1bc427785630ac20654027820b1f9a39141c6884b0852083c98c92b52dde17b42c3858916d62dc45af8b6f104e484a107cff51eb23fe42ed8844832b0014063806701a606547d282a5041e1bc42b085630abe152c04b86c51fe22e2c6b98f6b048201449c8817503663f3415a8379252a0e1a120cff1171635cc7b592e7036624ec78e420f8d8a025c277800520b61c8c82e4195a63258a412040d38186034c0ca80c700ce0014378864f0ac63e941058fcd1c8a510c4308867217e225c12c904a81a706540638067000a034c10780c304bb4be4120425984b23dbc3918f7084b30c84aaf921284171b143f582b30dd106560638067000a115c10082a5032a082c68d8b8b0ec60904763420b818e019ca9c886511b60114221860504021b14872930f05690656a9c886511b64a8c10080c700ce00140ca905b1aee09043fa8ec8832b01140638067000a1b1432784bb1ed64cf476340d182661522054c19524dd019e4c0898b0152019c068820a841f1e4c1a483430f1e349c137835c8417001441d93192a8a1fd40cc88891f2a3f3413a845c81a743541ce40d180ce54e443090c3000a4abc763406793024c640028ff1130202a44c58067052a01ac2758005008a3f8c4348867108e225c59d8fa50c5e09d422e8fcd01a202e40d5820320a5034622e8fcd031e013404b806b0d8a0aec1be8f6b01b200d40f8828506ee575c82592b91a19019e026806b263200147f88201052a13ac04b86c5000a019c38280b9271a06ac01a80c901b214e47b54067831e0014a9c8d7100d2219c59d8869108e07cc1008295012e038c33586d10dde0aec165828506ee019c7b580d92bae00d482585fb1a1a1f3437693f32baa0ad2033c2952a7221a442392890d861b0425681f3050a063c44e88b110ca2184021800506fa083c30a806704160bac1a7842112e61ca449c88b880cf07cc021843104b20974033883901a60344178406791b6002403382f10a1e21dc22d94f8841f54e44338b3b10d2227402180fb216e083c289850f04ba1ceca9a41958b8249ca072c6c1260502a60029049015214dc4c080e512ea001478293f526320a3c6e892cf2389039629b87f50153261400280a909ce039476385372892219c59d886510b206544c086c5000a025c275898d133206542188de91eb2017c95e498d89d6025c362898d1fe1039627380a9130a001476380990a6e51244338b3b10ca21640ca89810d8a0014275899501ca26663168d0525ea1f342a5857d0a1a11346fe847522010396a24886510b2010400284311bd2017c072499589d602644c086c5000a26544c6cd0525ea26347d24995800a3fc2444c62f0c5a3e52273c0a90a6e2614a1d84fc8153260400293191fe214dc4c2944910ca21ec02081951302001427e91950c0a02a47d284e7000a0104a248861217e219443d88671676145447b8f6a89cf13f428a944910ce2cec22b84e70e72561a273c2a5289221a4423800508ae139c2b48ec700d607040f980b905764a2414284ad06ee51cc0b785cf26ea4f7a054c4750a2a435413a804f11124fec77586ad0ef2195c9a98235026e0dcc01780f3035203347b580c3015224141a0958b02d1210e1d4884281cb097c0728080931f10842f081ec931b4d6495a498b800a41224c3c47909f926160028f1c9303001482680050e46414a4bfc2b3061e45224bed43d2d8615bc3a1864492ef028c05e496fa69a09846dc495d84f60bb247dc8030bd123d604c80d9006922ee33296890e09) (ReplayFast.packedGroup 6 0xd2c03c854112c900ae13d801f005e00ac12780c709c61b6c08180dd08060c12081c2b3046211748b286ec8057007c01780c70056029e03880932312029c2828952814f09ec02782b3192e138c9d183188057138c13d801f0566029c0178c9908ba031c03880fd009e4b1c01585290dda1f8445494070a1500ae13d82b3009e08cc01583410d8a15142829258814f007c01780c7014e037613d804f0566325c271807101fa45849d1809302064622053c27b018e4b1c017801f08ba013c1598c970a5207f4271807101fa09bc1a58c99046203742ee85eb02161bb43f083e5283222a49f080a6821700bc13d801f0566031c0278c9709c64e8c081c53f0631037613d801f056600bc11540a98d8a1f841c1810a814f0fe40538b8120ed00be063802f04f608bc18680c2805f09ec06380a901ba09c42158403005d037605484e30d8a1f2c13d801f0566031c02795990c7202a42f593a30206138c03880fd258e122421581cd066654f4184802b26460c0406e87e107be04aca7f850507f22c94229907081bb0acc1ba94ff071e140406e437585021f2406ec7b5034a0fc2054c27b003e0acc06380dd044a08541ba840d232602a2206c7e107060faa1bac27b042a138c36283750fc2506434280a886eb09ec1598215044a0fac8c984a0845f191c06140dd84f6007c15985eb018e138c36288af0bba03742068839009e4e8c31c81030e6e193a06ec27b274618e40278103045e0accacc84e300e203f436283750fc25064a7f96fb0e0e0d2c06e838f00da0ef4378864d0a020fa499a81a486eb05f413d422f80e2013c15984e3066254f4184802b06ea08bc99187e10ade14144b244a1a6461f24054422f856608bc1f5802b071e1f249914483a00a4ca474844538e461c9c82643f78382128218cc6c529061bb43f39290861b2404260426b8aca145a127c36904dd08ae49e9111046106ee415883a832b2f7440a882717d105f6159941a82f705ec41b819482f72e0c4198b6a827f24f43d482308257138c03880fd2646170405494ff043605ec2828091231102a6271807101fa013c941803507ee4c8a00fc0c3025606a411680c7003e09ec32384e300e203f4054412b825609ec09f84e3061a1b143e58422827f04ac27180c704f6013c00f86390c764e8c36287cb23c604fc02781ba81531304054412b803e09ec09584e302fa45648c985c082fb08aca0d417b80e2013c31c863b01b6045428088910f3a11b40158093045d04ae13d80c70256013c00f8639274604fe08181a68257007c063827b0c7604fc400831902560be4b0a90b91f9904ae13d812b09c601c407e86c5069620e4061413f89c601c407e827b009e18e431d82190376024406195172986025c32384c108d1040e271807101fa02649418102825b0ba45a241038132120a05fc487261901be09f90a6803f01bc063808f003e09ec05f81a9009e093c0bd8071012246244e683a10bde1b1421480c3012e20e492c88f908a6320c82f40bf803e01bc06380910bde023c88594790e4a41da037c01f035205f4a05801f226a031c061807101264624271951704f609c446e826b0d8a025c3238839215e509c214822d11a6150409681030bba506425880bf00dd05f6a05896b003e09eca0580c7009e093c0bd92c700e2025423a83a11eee3cac8318fd302fa3ffa127c4e30132096404c84e30d8a24cc9d289c10b8217640b3840d0946093c3834877ac5a00d241dc831106e319241cc4e3081a35d23ffc7ff05c20b7c59847ff965a0ba45aa472992aa240c884471f8e3e32044198c5c8e3f20b4415882518b519fe41b881f18d1179e409882b18bd12162428b5716ba0e645ac439b987a30ac61f421397ba19fc5ed416388220c020a1c2931fb104be022887e8217159c93a410380f2179a07ec7950ffd02a62ee853680df0e6c7e6401f818e138c362801f00e2103438f401f84f6007c27186c529064e8c03782f7062a0c3407e810b02061b944698053034e458c061958d2ac901be13d8053018e01c400f84e30d8a520c0d3809901b21b04b0489c10f6a02a40d380992c12036496384e30d8a520c9d182810bb201ba054c01f034e02640b1932280df04bcab2406dadf60b3c383401f89c61b1400f840d005f35d4061401f818609ec0a182f7018e0c3427186c52906007c01780d706964dfc8b0865f00dd007e04b827b02860c3417b84e30d8a520c054934700a64e8c01a801f138201b4109872926ee22f42f785dd16960b9459b40a989c61b14a4193a3256a02a4372851d026a1a161de87068287050c36284e30d09050e13d84e30d8a520c06392c7028609ac13895b3184e04ae03880530255050e0299187046a00bc0fc810f02864d22342c40d06620cfc1a0827b0d0a01c438fd19b01851036208840d0e0d1a16029827f046a00bcafe41358efa44ca095c0d71b56050409581348baf01843264169865205a21d0c3a10e3d129e5c18819170d0e86347868517110e6e7e88fd90bae029a036c05313820d2c9a38dab08da01b42534395872a2fec1d08c49073631323d9d6691b861ecc4128c668f6b532499a91e0872b10541ca8bfa8e53036404c8315061a0ca49cc93a5268e19343764725845a06a4046415f8526057a361c7c9071117664aa890307111626208941889070ca499140a98152)) (q (ReplayFast.packedGroup 6 0x539c1938450935f15ac2b694ff280d052e1a4833702951f2652589bf135d060626b87c882af06040ab44a1897a12824d9c9b324490036006896e93ab15aca714227844e00124e9d4750009274671b8099030e05cc7258097036e387a101c1910405039635c80e49397147cb7342f5a30e0bd2206c40d0dcd0ed627483b487eb015c1fa43e18a2a0f824e4c5c10fd9270654788af29391f0e75388090f8616524dfca4b00ae12340b694e7246a14f431e852a937745cc37349b98c6e149493749b389ba00124d8c41905460baa43cc267019a21e2056c0ad1d0d1ca698c80bc815b251439480ad017926be26c848d246a015c0b694e70c5213fc2a289ad868a198ca4049998246052a16bc7b3072a3f62056ce21133226a405684d91f9e01c48f240ad933212744d4862f04ea3bac4b182c32d32135c0278e751d12398403286bf036e0a4c69a80ad1c8e07c406282d693572f0c1748c3493531c2c746499d836e26724d2c6ef021a0b0c50e47298e5202f24d0c4972bbd26760d78e4a8e5325147108999093a5a644ce87290e2a3a624cec7151cb926663888e8a932b17949ad498da45a4d6c3be9125128d0d6624b969906b1251e4a385c489db13b47e6498b89da35ca4c2c4ed209d122e276848a930313b47f8497589da3c724b9c4ed20a125be276905292cb13b4826495f89da358a4a9c4ed1d8d11c6a8c91df142a45bc8d785f708e257b2193d683064d251e40885c2928b13b473f48b9862a08d20fec1fd11711ca614892408c8706844af45e7a85a179a25bc711205911c624780510c8611c44d881290666198c394447180e211c423692b3096e25124a0c09709ca25046b64643aa364f4c32145e7a2de58042f3964a928b0ccc37f48778b92171c2b2856710ed21e601d8879010d2506b13868521b219ea45cc8b917e1223e1bc888e92731e1404349278ad212e245cd37318191c9e923860c89db13b4952471785261afc45c44ed8e2e1c9c276800520f9240e71985151d0d23e6122897891ef419c27e8f2e8517460414548d38ac6067449348cb8972157c29687410f024b82461cf870c1e3d2245cc55728ad0a6e14d81f325563f8a454c05311e9228e09d8ef291430d148b54889a55a5bacab048858b3657a407e924890ff1484a944877a30a527a41dc741228d20764318887230650023e4c6bf1bc11f1e0d783548f2f5bac3cb47798f8e1de23dad0b90dc212123cbc6370f2d007e1c487c7003d1e5e98387328f0b04ec78947838d6a16a21d3c2b1074d1de63e484b88ecf012c9b447658ad2595a396d3b510c2551a394c48f00e211c47ae8a148e4b154c0c1947128891c661548fc08d87588479744af852e5342256c4af10dd12a625484ad12811a16236951b10ed125602784948cff182c4a445d980a24c642478a1522de01c431b852b09fe176425b846c8c9f010c50040018586135c35f82950e5a250443780008c9b228c175409fa79a027a323c88521c517ae3fc93888bcf12dc2fb91b683a710640e940c5a2ee158c04c8053033a4e64062449584ea1252000c0012175017626a805c8bbb0f7c0b3405d80720172134c73d04d10d769a6835c8bb301c428184ff0c8600d22b7c2950a6d15868d28dad022d0e9e0cc9501074d14e63a1968a8a6f15340c785d529b5145e35487190d6513061a285fa897700e4a7244618276504a216d6e527c90c7693d831d01290ece291851b0f090c9e216835a859f18dc372429f88c20ecc62e4157853e055a105c18f28c6432410542afaabe452ca62427b864e4bf212cd55310121f0c25c41d3827634fa081cb0b00fe2f3a063c773059e04fa061c6c70cd101b625e806c80f30ca40b5401f8d86442404c84b8800b031c15780c3003e001408186c509d6520c12e827b012e44b40e98429109617bc03c84bb034e22f412c8b6b2b72409a12cc6c5034e22f40bd87731085074e157839304f5031e03c82af0186007c00281030d8a13aca41825d04f61ddc04b862f018e013c13a85dd03a64f24166839304b2170411a92990f6a06a4116853680f309ec15786c500f1128e9cf8728894312ccb434067897a019a176c66b05d90dd61b389da827b1d9409e42ef85de0dd2115c8af0455119e415867e88c320b42f341358f2204d21c9c62f0725114e274846086b71e541ad4031903a00c2213c61f1141103630f949487c3012447b43af8f1a230a1c1c0531dbd04f609e94c086eb06843b34319867e0eba18bc751062d0c3698e951884c7121c13143098f2e4052182c4b52db10b66ab891b485af1de411a42cfa5e243e41398230855f001400f853882a70da40a9426f8e821d3c3f8422f866e0d1c13f41fd85b20b5c5e441d3a832104420791ce82570fe40bd410ba832320a081d6151ac10376499947e814f0c241f5401f84f6007c0538b8b09c6195491287b90d8a2a24a41862f2746037421382390d564bc43b994b729fa1d6a06ec4e30d8a19541f040a7803e1b1413d80798c5e1b9200fc01f00f2464c333407984f6031c027801f08ce01e419e83390676585432392831aee3424668878303a60b3c1574079a326138c063807101fa09ec00f93a30d8a48dc92c806d8ac2157ca7f86e4805f1f2c036402b8abe14b200fc01f018e00bc01580a704f6013c1598c9703fa09bc64c84e300e203f40618d9f26ee) (q (ReplayFast.packedGroup 6 0x11402480e9000a137436289df02b23b9c99e890282b33754b4d8dca81a738cc024c0e9000a1b140ac86d701a6061c0da8529034a01221f0c72522f2173c23a89d280931b5c8d5886110ca219c85f887b1676012470283e11bb5012602491ab10ce2cec432887b10c242fc36b8187000a1374362849d0a2a13f41f089a708ea3d9425c89d30b5e3f3a24ed02920d250b43919062809346ac43090c30dae061c024800509ba1b14288933d219e11d47b982bb13a6269c2dc8226836b5a6423a930f22f2068c0da40d381d2056406986d71d0e391c2f18e9081a703a400286c50bca5a642778dc1093a3a44b6980d310fb10a4535415981d2056444f88df000a13744c386c52356061c43088671676260c830902b0a2a465473b86050b9e21f24c1c8ed2186001426e86c51306284473b902891bf1b147038e05036e17540c5854d11be286a4c3ce891d0e39d424989f0913f0564074800509ba1b144ef889f1206381cb4d8dda9207028c074800509ba1b144ef83a3119740acb4d8f64913f370405180e9000a137436289df1cea0e8e4ae88ca82b303a40328a1f113e0564032800509ba0e8c830898720d617a4310489f80ca3a24481889f1d0d287e03284d10092001426e86c50146277c39b8a1f030e4cea50fc0a3000a137436289df0e6e4ecc43788871d121f147234983a186173c00284dd0d8a06dc9ea88df0576152c11384b9013245744c14a1d90962db250dc51511ae244493583c9879215fa50cc71d2009285e3fa902e94271c747be495b86ee256a074c0e9141b01f44bb41598746381a066c0cd02e606bc0ac40e9941a40040748a0d1cd61f6c7f24a1189aa06dc2ea854d2caa4f52506c0e9141a40bc38e9032941f1c6c8164a0d8fea282e7468a098e3a3a42503c1f1275128163079194940350b4b3849f9836e35aa074c97701d250b4b3940e993f2585ca168a0120e63cb48d5818710ce225c07495bf22f21a0c95040e9892641ecb4c80a320da03a46b54a0188ae27fe38d871d2af527e64fc8e0b13f71c7470749f99d1a27cea16871b1d1527c65118d468aef1fac2c392b5056911fe00284dd0d8a18b42bb847f060108ee3be823a87e7001426e86c50d361a841f941018202208440c8c5093db001426e86c52daa1c02212d39f084a12e24f5c7432af127a654788af29e9279e89691be93cb43cc35449e3a4e659ea4f0c261234511ae26e8655092211ac3809481257525ee04c89af0f3914c64bd853093bf02642b184b88753237c43041d183a20ea24eecc0905c22fba4cfc4932a36267a4edc883034d274645d84bf13b6274245dc6250d8a001426e94830aee200cb4e833b117527464e980051f9e01ec2da89d1077a089a4edc6c5000a1374a41833901524e424e8c6c50b72210cb0f8226897f00147e78e770b5e10a442584bf2645271e00284dd0d8a16cc2dd84b91552089a441c6c521ca0f9c372417d800a1374362888302fa0a124cec0a303960134a168fcf0926158449e84291096271c73289d1036e26740c68fd093a32e8c3468ba6938f2dbc5b38b230d1a3e124c6c4db0aba17944c642cf8a020b3a322c77b0bee191218ec00509ba1b142ec865f00a245b424c8b5b0cde1d442bb847f0a024464a0c84b928360ad41c78021063a0fb20f3c1d7155e079c591499f9f9e11a4a8c48f3800a137436289a111e6481a441c8830aed116e337849908b63f3a069c0050d8a1facaa5936d0dca0acc069497192e215da465c1a30146072c362800509ba520ca168fcf2a3239dcb32865b099610a4425899f09721cac46592e10abe01b492493052132507c57f87b31e2238fc776969b1e71267e4cf89d1138d18d617b82f9065e0ce431a4971901a128419f913892bb1b14aa582b3000a1fac372942d1f9e124ca8c807b1cee196c3228743283e1514b3a8226860f158c04c84b912c20c1a167d4df059e14aa448d3191121237e26a90c311da02ac2d582bb0ff2089a448c6c5000a026426e84b90ac62d6c24c84e1065e0cec6d1928312ba368232fd16d0cde18dc29544e18d8a001426e94830e6645b20f3c13703ce123a25fc09911be069c4cf43a989ba234a0e1c2bd036e13542a680ab250221ba0a0c49300f61374b758fcf01b2066c9e592d502820ea41a581c32d6d0ea602695191f9e1e4c32f8dab0a8a0d2c2b5939883a313742b195fb03a213841d44141809a05048bd9313112112be1e18b28891f2b1c5d281e1164d0896b48866e81f31264337851922da1e0402884dd0bce5bac7e78071097e59942a29121012a123c2448225044225c407c84af109627e22a3c5e50aba151ca9548358bca1f5a270c5e523810e160d094d30fc626520e8c4dd0132158c0ce80d922ee33f49cc84e103a20e148fc834921ba044c41a8d428753179426e8099075126fea6987e2924f1b34365927308a90ea61d4856301324374b30478989b617943c447d7893a51d2134c01b04d1123e247807109c611b450a84ff2759104e0d584128f93565c469463184ea125477581292b49188624e84f888e30c3423887c886b301447e78359064d187602a8a248a07136c49341b58a1a48b2062c0c5036a33f223ec18f08f909a624b9315089e188431882690a56140cab242c989ae0b243eb82a10c39006624684d92dd6113422893ef0b020064b5a4327891a) (ReplayFast.packedGroup 6 0x569477543bd81461bbc169804f00e20b247ba868500c20b0c4cb81a503460acc375880125650b2636395f1213a2fdc04a40278dde0d54b0b80e305923634b10802706b211c2086c10d0586270a1d1c3a3162e1a2c56b43a38d0e1a4c569439da0e64e3c817437ba0ce1f1c7bd435586aa061c03d839d2c2e000c1bd818701c6028c36287290746069418e8977093245b432f9697115e1f3c4e389a3136a55443468f76863b0694001831d12ed0e8e05196170006137436280e3013212e42b5865f01790deeb0b835509ba0e8c36289df00820dec7b281af057a0a54254893a87470d5403d8187073b55148174355873a0d54051837b1fca1c2c8178729096d0e76818837b830e55121aac2bd2356218486190cf087a001cb10903086a71fec5b9406592e601ec03240278006009a177d2971f5d0ac62a58e6d12850986154934484975a544eb406f957201bc5b44203812e092a0e8c25f007a216485a93c280270a5401c84d30a9a4bfc49a801321f905664b981418e2a25ba08cc42108321f6203dc97700f601f43ed89fe81d7147422740a98e3a3ed203dc07b1caa1b4400180a3119239d42f380bc80f725140018a4b00bb1c748824049827610848ff402f8d8a520c399400380f6001c001804900ba1b5c7ad81af02b205d4802802f1ff6207444a898e805f260401784cb200a1794b24887d0ccd017600389810006138c7fe8e6b01523fec02e8deb09265a7c7e740a9800e39ac7fe81b709aa260402480a302be3d6c0ba85570e76557c802407b800e028c80080bd000e28040014007800e25da017c65501d5001e0e8811902b2001c032800309c6028c2498fcf2a3201ec29e865b02821b144e985af0b6a4c8c383802f077a27f419c80610d8a000ca1696d309c601c407e84bf01521d6c3f386e514c65864302907713c23ed20a0c00703a205640229065031e5004433889702823de40d7898f20f505060ac8007008a0744832940110ce225c43488d10092000c0328119014603642b481411faa0a54101907a83a3046400380a3017a01943c48002823325dc00380650006124c0e889d30bd2028c024800700ca057c39b8003092607444ae89d30b9e056408c899d1096219c0b891da83a3000c00380651f9e14cc249815909c60124051906d2d3621d47bc815f20c905660ac81c39d161c8c74841598006028ca1680bc81d743044d94065800a2612003c977000e0114a788869108e218403280eb14250196001807100920134003804529e221a442382ab140e23d200ad34d1c1209846ef400792ee27cc001c4ad00920054001800702b201947f2902f1eca06bc0ba94c5206621a44308867108e42fc44b81c3131e40a20e1d64902ae3f2a032c06509a201243fa90011eb606bc1a993eb1ff621bcb248887114a055c7e04159800e00543ed8fe51eca53144348861108e03ae05282a12751027e23a9698800f000c00a86d7000e285c800400781460124256815f000615a406c8015000e3f94814946310d2219c42388d1112e027c7e582b1040640ca04fc95b16a1001e00a80a3009212b40af80030ad21fd40038fc105623f0400a80a3009212b40af8ffb000615a406c953f10d2219c468889704064012003d25303560a8404f4003800e005405180eb0e6e070c9d9886f10c6000c8ab944303a1000e0518737276621cc44b886f10c6012408c90011a9a3ff47ad817500060a3c1778fc1073a401208cd4c528863f8c7bc8d0f031a0a3c1778f4e81d7001c00a84ad09ba0124051815f0232026425684dd03a2011407586c502b2520c25c847508f2152c2b6856b13a6173c1bd835502423604473906a86f741846bf95810ec60a3c4dd41d1a0023ff41d18ffa81d70194268906d01d641920afc09909ba07442b186c50971001e051815f0e6e005400381c391963f92003c4d1276621bc431956b000e3d6a0afc049095a1b4405181d1002a1f6c25684dd02333f9481583552051027e04f93b3031e21bc9848ffa802b04645048015095a39d47468e47035e58fc7488873112e057c7438179131d057e0518e911c8e06bc26e80492c92199c73084a306f210744e2837b1489046650480150dae3a3200ac1c3095a13747448e751d1a13540db86c5276621cc48f80151d0e15342ea85ab0ff2046423a804b8bd2274a00ac4dd1986012465f83071c8e06dc9d9886f11b2226c3628e6b02be39840d087eb05de1b9414782b30c0a39540258a6703e6370400a804d0ecd070e74485e303863a1a2f1ce891cea01949a1886f09aa1b442568049014607447238557250112b6002954886ab10bc1aa43a984d643921d1c5d50745056600284dd0d8a05621d1c18f00ca134421881b70a9a4d0c256809e86ab4bf447690c32afa1ad450840e98ca20ca2066c42f24ed012650680e9019a1b5c0248f5b1e0e37ac00281af074601041aa933d1ff61e247f243a3809239aa066c0491bd601247358ffd1e0e03a40db80cd07523fea066c0491ffa3c1c074800509ba1b1405189df1eb6155c06683a31fc90ea62a683a92891144615989ae81a71b4c6864049941a012407480d30dae38cc77380050d8a26f40d794c51e6206d44338f27093b225c4c74159a79e144414788d7093e4392069c04901d2034c0ac8f29093a3c9a1d4c5d5075112762ea81b70a9a0ea4a31415981a6)))) (q (q (ReplayFast.packedGroup 6 0x5f48724573a7e61bc22b3c6e50d2a1eca2abc13b23fd153e2a784df0a8217540e5454f82b213ac138454189d2136c138453b891a01dc02b8941246914c603e81468a57103c180450789d21a22204c90b071e102405c44e38e2a3f82270d1f52b59135e0518e1289ab1c5418844d1979e20545e64047808e097c09d93bd01e5131e21089128987017c26344bf8b8252920bfc77d139105460bf8150896f1b14a0d82210dc912b6547896b26d900a601495c28953066c08944a3a31a1ce224ec781283906be0d795a729a618e431f44959202257a249c097129d122e0f88984821b54ec15f883f115a0432238c5d50f8a06cc323445b8b6e52ea219c4ad02b100060008cda885b0004757441d80023ab21fec0011d610ef60008ce0873f0004762439d800238821ccc0011d510df60008ed286f7000475c437580023af21acc0011db10d560008ece863b000476d431180023b72186c00119b90bbe0008cd885a7000466f42c980023352162cc6318aa10fc62c42c386fa4dac0ab42bd89a61c5a143c2e105d22b2a141c7fb09a6176c48e427587320e7c57c42718002254a087c023002e043a112c50f0a26213a105c1c112ad03ce01d80f283e300140ac41cb80023b320dbc00112a105060008ed08267000476a40ad80021c5476a40a39c0a01ec05d814080f700047654071826612e2028c3e72bed0006000807b00e1000e38a90688003000474680510002028c0568e871d1e000c47981c2835f1d543a086272b9d06064e485c12b8d03ce09d80f28267220407c85c2821b097c4d840fd8ea2159c07c88f10b8503e62b387c1097103de3aa86cf0f9d03ae7969079073a382a062cf2b02763822060c711206102aeb178ea280a3000402880ab13523a3a055c00100f63a32028c00100e202ac36b8e470146585c0bc80bd00021b5c72381af0b3e330c65f80030dde1264028866f01ee274c1fe88b7138e2622055c0a30ae2585c03880030e5200046618cbf0d8a25dc270849916b645b433789d3063a001c28e88fb08b61c82038c0710002029638a8e9080e30004747406588f6110a000c00112ed009ea01800fa296263a003c05501d65a72000c001087a001c007962112e5003e00780270002011421e8007052a24d43fa82bd10d221848188847218601c47e793d500ca41bc14385410a7a12ac35a80c1015606bc7bd4027800210f400380270d8502561ba899b289a139a032c1f1014a1b047bd400fac4200060008065004e003c00080c5093245b43378781012a189407b8f2f19de3ca436289d309c2210c4e396991dce0694aa840f78146477c07b80f90932012a07cc66f0a3a477c8b6862526321e0424c89d081ef36546c9853b2d4a41ba04ac0c5004e025407b40c58006400a04ac66f0a3a031403d8094818b45b43378781004e0a5483c80c51b1a364483684c3031e54fc7bc886720f606bc24e40f79e5e01ec796400fac2e167c01380a3001e03e403d800309ba03dc24c866f00a21b144e9850d2906597444881cb01fa33bc7938ee7149e163caa840fda3be17a207cc02720063cbc33791df0a1a597483340f7804e400411280c4801f585c0078295275621bc43180272a7e1c2c062cf2d2002477c832400fa75621bc452888710c60b0c0db96170b3e009c05182952a7e0b1407b8b5b1e0e3fec35f8287018a003c9af8f5a81ef3bcc7cb91df1f55033e30e89a129be3412027d23b2801009e4bb83552c2e038c7e78493004e013c001942d061a28542ec89d309fe179422d404f8002013c8d58867112e061c83789f920f9013eb0b804f0f120d52027c02706aa585c071804f01f2033c07b80fd252e3e5a07ec3590cde1d643a2852a81ef3fec6bf8358819f009c06781811f55033e8d5886511b621ec4358861085e19ac0c3802706aa585c7e7853300fa115c07b84fd232a122c47488eb01fa033c7d88d2d0d6e181c308810c819f145421784d7276e182430a8d8f021a214c35e88ff019e10ca086c54f0aa2230207ec3552c2e5ba42e79569041503e6027802701f203f417791950d0613f207ec71120c503e6071961706aa03f407c8ffa81fb176423840f9ac2e0d54a8c8757009e3f3c29984d900e203f424980e30f8e21d43888fff20d63ddc1888470809f009c1aa96171f9e14cc24984d901c63ecc1bd906710ea41bc29e804f20ea2814801865f08e1013eb0b8355092613647e7853310ea41bc2a0853d1b26009c7d980e306b2400c06086b5057a0a6a013c0e32c2e0d54027942d077a009c83c80958e3a41f2027c04f06aa585c26c807101fa54647e780e30266025403d80030cb636348b6866f064e03e431e835b139617943d188030a6241ea04ac095004e14ea04ad61706aa546424984d92a36013c03880e3021a17f4af8909d06661bfc04a410d86aa585c7e7849309b2546c0278071006a141c0718027021904ce013804f2c2e0d54a8c84931f9e01c426c80e325ae000c29d82c9133e1f3c086d51b0a7604cc0608684804f013c1aa96172a32124c03884d901c6028c3778187004e4b5c16982752c4215cc1de810d012a46bc84e8271133e3ffc3a087a5134a28ac3438282821b0d54b0b849301c6009c1de818704ea588496b86ef009e13640518ffd133e10b40db810c877b124c3188fce84eb54642498fcf09b215041de849504ea) (ReplayFast.packedGroup 6 0x10a44b587df012613cc0998a6b19060964b3782d50aba0c6430441b586aa06d4010800106aa11e41388351073a137436284cb13a6277c9878007265218141d2872b0dc9001e20e839c800300041ba814104e2477c05e400183ea0dd405e8351028226e413884dd0d8a520c0108457073a45b424c866f0e4218944e9850d0a3a22ec47d8007000215bc177402183ce00841aa418386a20e740c183e080430e7c1a880ad0d8a09c4235815500424c8a0f3c723026507961ac8311055e0ff20ebc3150fdd06c60f381d7091e078c0f28ac4828306c40a0807a836f030c372414182660e640fb8141036e1c541be400180020c343ad446f84fa0e821e4c4dd0d8a4bd44e9847f0b021132150d6eb08da11bcb32865b139506c61cc81b1015a0a841a8c1f702810a860e5827109ba1b141ce89df0e6e4d8c21641b1836209c4150849901790a86b4c827083630dd41ce921f02ba09c42f284db0c4206c20fbc71d026506c60d881f586aa06d6388837c83630e640c3921f02ba09c40d88271106a027c0c3932906aa182c0a041b18d8a1b5c0da41ad8542061c09d803b269e50844458559001607dc0fa81b1035a156c04088ff06a221320dbc18b0bc21b141ce91ab10ce2cec0db8515079246520dbc39d031646ac43388972c5e04ec0ae8723036d1b0e58a8675162d1a1e3d98a630601195e2cb8d070b3910760ba818d0839153e2e7854f09f10c9624380392802063c1924503866e0d1c13c959a814f0a3c053812689fb1cfcae344f582de008c953415d93f6057226cc33306d20dfa26bc779071d05760ae8e0a899f1b24067449f8fa60aa4128442783820b744aa876482bb057421943f389b2123427c43498852069c5b542518bc2063c86b42398b82238a0aece0f01361c8c704409b81361244367950b0179033e04b84df0971026e651815d09ee0d241f980bd012e141c04d91730aca1bc4367409b8472057427b809b2d5609443e680cf068a0ccc87c8356819f05741f98dc10e26179405e809709ee13d42e7827906e21aa406184b90f9e16e406786e70a9637ac090958902023852128c23901365aac0ae84f706920fcc2f28dc1017a025c28384f50bce1bb4362828f09ae54fc433889704a2030c4f24251831e0d1419986870356263c707409b82ba13dc1a483f30bca370405e80970a0e1acc3568427066601d432b825121f258ac26b867b0bce26846ed86b51bd6026c6fa84cf1c19109e6e0815d017a025c1f985070bca08e427b86b3093e1ab41a4850329ba030c2f386e707ce109a061c6c50185109e3b990f913220cc43ff842721ca0b42213c6e10f9e4e3416884270eb5127eadb84e6847305741f985e51b8202f404b84f709ea173c96b862f1bd6127c97882390d5a08c4a5b828f05663f8c6f1884b0852219c44b81ef03da04dc0d580b904a2140c0d38b6d01ba14a211cc49f02ba13dc96b8deb0c5e0d241f985e51b8202f404b850709ea09cc13687a721f258ac9bb82390e86179c21d834123aa12f42148de3109617345b689551915127e317815d09ee0d241f985e51b8202f404b86b30d52092427e849f034e140e28186d7018513f6317843b07260acc3f386690eaa4eea24fc24925ae37ac6f1884b08522db4b5e9685096e19a211cc27325ae37ac31780bd047210ac1da91910dae0e4c25b94dd13b65a1450e434986920cdc1a183470e9a1e3cacd83570c5e09e21f9c0bd07e6328c6528e0f04ba1b0a1f9c5e902bb37040ae8df5017a127c24b8deb08ea137c1f984fd0d8a1b5ca6e93290c0a439437289db06461b4c2108e0e8da72dac70785e11c0913f626f84d709fa38346e986bf099e082c04d8dda87e7025c333855d052a01c43198fe30a66239443488470d8638749bc94ca82bb127c24b8deb08ea02f46e0815d058e1fac21486cf0fd61bc4a42825d07e6162c672817b19591b3e70786c38e2a38320aecdf5092e37ac23a8e05031e518c9948e0710c218142a685d51476057409046c19de618c478346bd8e223a3a35bc723055913c633584f709e22df2349c0970a06597c33d445b89ee116a056c0ad06f91a2e91d92188a8f00fca2d927e81ef136c2ae807101fa03dc2a344ff8aba136c8e0922d09fe4e722a3d1d50a8e0d04405468791f20d2a270c4e105a108fe01f847b0ce6118c92692190882110c11f954c8d0b1c748004683957620ac56046658ee61fb232fc39108320ffe2148acc878b0ffc1e2801e8cab195427b8ad08cab19544188ad68cab20ac56c8991106e2b32323c487200918e60c4818d1c7d18c62439556841b097c09d803b054a061c327886910ca227442c887b0102011c005850d041a1814a7a4615a88648ec91e44d18cca1c0a182c4d1105e208c5f5416189be025c25e830501f2173200cd67d091a530c4809447190e01dc26f809713b2599412c80190c6e189431690d90c2a4acc457849d135a42cc36e86df06660cfc44281cd22a210ac898816105ad189e27f85452d0626b230ac9010c4a18b486c89ad0cc61d5c859833f0e6607322bbc6f10d8a025c23f90e50aee1b92308d4ff056918263ce8bd28bcf1f3c3d6449f93b202f2163c2c7051e3f8caae8865097a236c24f86e48bc7067c00f45d98aba17942ec969681d31b5c3f380e913d9176623a955c8b87137c04b82588b6f54fc8648d0c8b57)) (q (ReplayFast.packedGroup 6 0x25d471980bb023e0572099c00112ea38cc05d815d03ee04cc08fc0310132047c7978f131a521c2c795862d1e5904ce000800712ea07dc0018e3301760574793940310ce2cec0c7814719de33cc2748ee7034a2ac411e81ff0a1a113c02b8ef3054a2cacb54813283ff000479381ff12e908f600089751c6602ec0ae940310ce2cec226850d03ff4ff42e789d883ef000400189751c6602ec0ae8f272806219442c818f1e0e14a4a8e8f13013206940e58b35087e2cca001c00112ea38cc05d815d1e4e500c4338b3b031e099c12f8f2b1de6292c0018ee7014a154c0facf2d244e3cc2028c9752d3200044ba85e50aba38cc05d815d08ea125c2488f071e264b643198ef310ae2394926825700a200c49ef81e7abb63cba028c9bd265245e4302850d26da48b402881a283cb00040308f2b1e4e38cc0c784752806219442c81e51e0e4cac79686b70dae02920f2cf2b091a48cc789416f941e40ba052c0a50283000427b80bb028e05741fc81a501ea3c9c7198ee71e6200e42a984210bc24a7c1a487cd0e4610ec79540f5800213dc23a80bb02ba04ec55d80f5273617847489005091a4d7481940f5957611d4743906901ea1a0c4188ab513222afa052c0010176051c0ae83f9034a4b5c29481e5028204ec2ef8ab7014a3fec30a843f20c618bc55e40a58a5205740b790050bc202920f2c00125ae02ec0ae83f9034a3c9c7198f070396000430280452802219c44b886510b210f429484e91dce3cc42a984210bc2263c24f8b6d0e4a06ac77d824f087e0acc36d8c9283970004022940110ca236c1fc9329232a11d4014815d00ca121c7898f2b2a163cbc38a8f30836b0adc0938b2a83072c4c5888817160505be28a814182ba051c09d8ab8823f02640008031015611442269185002e464433d40998062026408f80010ad231840e0816f04d2000a08fc0010382589c04c90b30cb2380a07ac2e705d23accb2140ab800215a406781c109d217340b0840b12d1026600080770d26589a001c001012600c405d815d13b2173c052809911ee000c01880f4813305742e780a5006202640559588813300040ae85cf014a13a403b846d0b6a026207ac15d014a02ae0ae940310ce2cec44b886510f621640c780ab028258bc8ff92a10afe15e479886d50aa2011c08f80f4814b3c1c7fd804920090266294815d0062026405580a5028347fc28a84211e6102ae055815c8133051c0ae8031013202ae910871521e902660188b0f01320296834871520cd02660c7940323fe2194433882110b221ec59d907d1e6203d402384370afe1c2c1464093806200ee0528e8e8063001c00086d7086602ec04b803b013207042b482cd09d2033c0b0937502de007c92995d90266051c1e583cf07220f14049860d05ba1b2c11482cb0dde31842cf80b109ee05043358031024e06d452580ab030500c65788add15c22bcc3b5882d0ffa0d3c018896715de0ba445a963d15920c0c100800703fe00d402c9437089904ce099815c8283001c00085690076183416e843309ee02ec0e082cd09d20264067816126ea05bc00f9253028e57641e583cf078a024c37c86cb0452057436b8c61028255fc0da81cb04fa13c406281dba69a2b220e5c20104561ecc87a8af115da2b745708aef0cee462a0dac1270636015c91a835b089d05060a0812704561ecc87a818385ce2bf20a0cb971812076c5714099800e00042b480992c4e13dc30682dc8133000403b81550d2500ee00081c109d202e401195d9086601cc00b89f72166025c05d86d7078a00ec0d4801f084e255415c87f308a652f427b9185022a113c97887b302861da44ee403b800213a44fb81c10172008caec83c502e210cc02d8025002e025c05d815d0dae15a48e18c6124a60e041e7814712f20504093952d045653ec12b8183047a241c01d808110b6225c14b80988307057401c892302bf0aac0194141800210cc0e084e9017627dc05c80232bb20f1436b814702ba02b4099c033017b1c7487a40ad95b60b8457040abab061c74a4c409981563a5204bc007000215a463081c109d21794a9584ef27be248430686cb13ee178c27f409387a64b7a048c001000e13a42ae85e523821f8c29e807080f70004030c0bb02b900a605d80008043300c9fb8828800f025c000c00704e20d4405e8001015a1f5c2e786c50282013430e839d05920dd40e58133008a20d436b807b22ae10b4a31855303064a7c433849f0a1a1f3444b837b28361b94b17861f0c5604dc0148842800f02f4000827106a202b43eb85cf09ba1b14a4181410c3a0e741648375000e10b404c815f097201ec2a5856b0ada04848b982c0800f0d441ce82710282000430e8375055e04ca000c02100020d5423c800706a20e74030807b0396540c2a684cd031e17544358121019a4ca43e686b521fd0186010800106aa11e40038351073a01eca81818f2652181414a937b06fa1b1436b86e5085a04cc3e6855304a1001e0008351073a09c40a081b508ea13cc27b82c70fd625ac2148007077a0b4c18884d5060e29ac18e866703c9001e138800106a20e740da847509ee0b1c4b587eb0042115c21e84a501260244279814103ce1b140af800722f24ca4286860521ca0e842c584b9056a0184a5a41e784e200041a8839d036a11d40108457087a129427b82c70fd6) (q (ReplayFast.packedGroup 6 0x1784210871d06922dac4418f78848300e42a98241105615f207fc03122ae03fa0adc267179103feb21886510b200549199028814f0004003916d006259fc158848d089603d4292851d151e11d4114815d09be095c13e91f7045e056c0b881a701fe276c12389c909ae09fc19783690eb6029ca83805b037603bc184c2f11d3d056e000916d2cfe23f42e5822f23ee09f4158848d0452137c0ad89270eb6033c99f824913de043c18480b30dfa21da184c0012c8e02e2178d03325ba3a4207ac14707f2069407a800285b311bc00a42b193b20002009ce3f1e86004c79b423d875a0ee41fd4205ad5647d20d7d1910479031603f80c482cb30645d98c1d1836305460b85a11f6d03165748aeb15e62b745788ae70b4259aa05dcb2b168e01fc55940a5800e1de40b295910eb5025e030841900fa19ac133809704fa07dc96b9447256a051c4fa80a5120e2c143408b06814b0984154870d10ca216449c409780fa10645e3848d028e2b34483813b05521c3478940618002120423a841904ce137c0308261055221a443388b1112e1c8c17582bb09f2173c68181ab216640ca030c48708ea099c335807d08320e4473592d71caa09f415182b51761010e38d871120f100567458001002a01847d782a5008609ec052906b238e3ddc0ba80a110d202ec04b90728177000400380611f5e0a94021801504f6029483591c71eee05d40508869108e362c6c382f10cce3f4c9319074814b000400a80611f5e0a94021896504f6137c6c58d87014a41cc1838f7702ea028443388970561029600a80611f5e0a94021827b013a21a404bc88d0c0a47a416c4015800201847d782a512ca3cac04b82b7017609f400a8147018a2b2204bc00700c23ebc152827b030e025c7bb91e720d6199c0524097800201847d7827b041e0292030c001000e259413d84df1b16361c030809720e64cc41838fff1eee53144348861108e42fc0d68fd326e2206c835866720e906b600382b3035d025e03081ad012e08120d6c001055609ec4b284df28ce3f8c7bb87c91ffd025e0008007012e01844b2827b09be362c6c3886110ce42fc44b81ad1fa60ac47bb85ad0ac62f1486e42b1aabe41da0d6c00112ca09ec26f839126e2234c7bb40978002001c155806112ca09ec26f8d8b1b0e41ac2ae8493238e3ddca33886911a21c2c83a86cd0d9643741c2936d1fa61f343df4061856241ac030907305563cac9ec886510f6216443090bf030e0104100827b1b1236144b2870b20ea00a404b815d028e03147bb8a9723da14343b881ad245a4db41bc81a307ce24a41158aee80c3000413d855d12ca1bc408f806085633cac15893651eed0ac6000827b056241cc10790750e2a41da158c71d20ed09ee000800712ca137c6c58d8720c63a2c158906b04f641cc15585372a7e14344308309061a3cac8f3910d1eee3ffc92580570972539c35a8a3b20590c361848e8b20c609ec83982ab2a7e219c44b8861217e0ac483585370a1a17542a683a71fa616b4029830f0b463dda184ce8b1f5e010c831827b20e60aaca9f886110d20ac483585370a1a259435c888d1476181416c94f5205909ee00082b120d6418c745818f12ca0c24a9f85b710d21f3444e827b1f5e010c96290750ae618149f180bb002909ee1868fd31d160ac48359063031e0c242db87cd0a6e143415992b528363ffc13d9074861b00047459063061254fc43090bf056241ac0c785b70f9a25946c58d8707224dc47bb81e50176057400990750de2506c2b9856b0c210c2614a8e8a856341dc158871520e90ac6000896520c63a2c38e90730bc202ec0ae940310ce2cec01c818f0dae1bc43628f770a960ac45a0849f0f9a3f4c37282b30c0a3ebc00a91a285e3000424989612c2501c6000800709be17942ae807085df40e423d900c85a70c243a58b8e859b036c31142cb8d961342164cf9b0bb63e7a12ac25500010b0619a9360851b00042b481c1081613d416a427184e231fc40c8c7a84e3204c4128c7c837706ec38f42698072128a11ec001066a0d040de897883ff3f740c68e9283eb0c2c25441e783ce2b5433a8ad683cf19e43478b1883cb00042b684ce839719b43408b1882bf0f1c2ee411f8002001c0ac84e90aba17948e0811f131a48b44ca893f128e0cf41f98c20823f001c00084e902b21794344811f03820b74aad895517c6008cb37867a823f05c408f81a28267391c4838878823f000400381592d321fac9b684e90aba179403e84ad00e2310c0e7896304fa2f4c7d78e8b014b4b1483a40038006014479580a50e363cb2052c0070006014479586670e223cba001c00112ea38cc05d815d1e4e063c0018475014a3bcc974805f1e26123424886c11e5502960008975000611d471980bb02ba3c9ca01886121d607942488f13014a25d401881e70155029600089750176057400181e514963c1c7198f272806219442c84911e2620a409c8475249a096c13288db007211042878513031e4ca42178861217e21a44238cf11dce02942a98f2d02be181c39682f12b69000e0008975023e3c1c7938e3301760574a01886510b2000ca8e8f130132072c30281a50a5204cc0c78f310e3a10847968b6d014a1c4a08fc1331e4e047c7738553047a00044ba8e3301760574a0188671676063c0fa81f78c7618b413e411f8002) (ReplayFast.packedGroup 6 0x22347d540a78e16029cb3c9066814f00a40ae801b0c0a1c2c525922128263eca027c2671d3d006e00d8015014e1af400080ad00360054053916d02ba137c06280ff009e0304228844d00aa3c4c001862702d903068b6815d014e006c00a80ad018a1234060404f81fe45b40ae80a70036005405680c50072038c09d812708ea1234043804f2051049e8b68147003600540539235089a09f4b418ad3159e0e8c338963d15aa05b433040ff803600548f48711000245b40ae80a70036005405680c520623cbc29d820d1f65031601c805f09024934436885710c6500483391e91e5e0a540c380ee815b0c7400dc001092e11340ed801b0b1a276200dc0070002125c2269315002e137c0a980b902b645b4525801b00aa029c12c81db018a147c28c8165028e057407f80a5015a1bb409340a585f202920b2c34703f503fe0008497089a076c28f8519149645b426f82b7056a13e4682858f0a0618d498340a5800e000426f8779014a1022056c0ad0852456ca9282c0815b30bc87a80ac818b001c0a3815d0f1e4bc4b15837106da0cd419782c12552277c9f78127056e03fca9293ff0ec2163c0b28395018a3f6418281fc81ff147c28c80a5814a03fa0c1c183040a2c7c4178b0a840b20544118b0883b7000424b815b0bd227620adc001262a005c26f81530172015424b844d014e07140e3815b2d060ac422d80ff0cd20cec199962b06ad05fe003817e82b7125cb4c41538002001c05384df0166054c0ad952b01f259ba0adc001000e137c24b8153089a056c10281db0b02564407f4205892e113405390a101fd07ee19b8279042d056e053919102b5076e000849713b1054e98a8055092e113452580a722da0004b4180ff2142530cb1e82050d6503fe35686a906e258aa07acbb90d022ef2076c0f50029029e076967f22da0574053968113d2442c4e0911109960b6409382b703b5029e076967f22da057407f80a702a607ec12090e483f7000400384df01fe17040fd91e92de249ba0fdc0ff014e0d440a9834922da05740a390f5069d029e000800709be170407680a700ee1234a7a82a113a6528a0a9c00102a603fc076967f014e45b426f800700021704641879102c644dc295830101720ce419891f7297a005c012845503f608d411983e3057215dc94c41fb800e000400b84550b8207ec15b83ab056a0f8c37886c50aee043c16741fb800e1df48728761139247a48fd915482a703fc076967f014e10a424483d906320f741db852702b60d440a9879f0462049a0adc001091a53d495494c281ff000407680ff091a276207fc00700020c54a0580ed2cfe029c8b684df06a206ec0ad852702a60b2c18080ff024e0adc3cf40ff800e149c165842b065e03fc24494d900ae5274b6f823103f65904aa089cb24e62f4cb1882d28597100420282cb0f950d46076967f22da057491a845104fa01540a382d9002a099c1a84315a81603b4b3f916d02ba0c548f4814721ea0d241a7923504fa41dc1a8c3a3159d0d3e053907101da59fc8b6815d08ea1234043885710aa218c875801501ea192c2228e7d208a10e478d434981da59fc18ed16d02ba0c6e1338014862b502c076967f22da0c6c286949d24de09f483b82b706290c6e053907122da057483482691d210b660168907002a29243c240ed85b203b2120c28f048103b600080ed22da0c742c78585293a113437882b7092e09f418d431d814e17a218dc015062b049c0a3815d03b6057438d802c839751e400a40f583961b0a076c0f501d90c264b5831081ff1d3c36696a281eb001c00080a709be03d43a387530e9e272c2f440f58002001c07a80a722da137c2f4851f01fe125c5258503149e0cbc19d82792b2903fe0038309151e056c52782f705f20cbc19c842b06020cec13f8b7f01fd056e19b822f0de6056a188cbd300290c2600384be81eb000405386f10b0217a2053c00122da05740188229014e179407680f514964c5402a814707f20694001830928160adc093813b15650c2600094a529be159437840f5814e00c407a82d980aa13dc228415b8f261e445e987b31b6503fea5282b707da0b5a07ac0ed151e17948b683f9034a00541d0827d01ea48d2076c4f70899029e018916d02ba59fc053949d24de09f40a380ed034a0fe400a800304ce0b645588b351f922cba076c007006248b49b6866703460f9c1f28127002a000c1338ac9175a03b45da40a7800e0004158848d09be112c05388cd0aba0cf461085d1015e1712053c007000245b4018967f0562123422580f50a4a1474547822902ba137c05380ff08521224852831913920c440ad8309062a0c349eb835c82b70a3c0ad431181fe10a418c82b1091a59fc8b6815d06221cc41204319a1ca1b141ee86e4862345b407f8489214a10a40538031056203d41888315aa820f5406e82b68623000400384df22da00c4b3f82b1089603d429289c901fe10a4053851d151e08a40ae815b061a4f5c9a6430d976e2efc4138bbc82b7249417a812681ff001c000916d006259fc15880f50a4a2a3c26f80ff051e43944e4815b03761cc20adce912cfe029c0ad40ff814e45b4b3f82b1091a14340ae80ff0482056e8b6815d002a3a1c2f0842102b503fe0ae80ff0481091e0509401088d0906178801481ff00e401880ff031e50044338b3b0482))))) (q (q (q (ReplayFast.packedGroup 6 0x6c72a8cbf198639d4ae983e11d1d029e00c832d0151025e0ae8e8b090239d2021c0a9003618ec1968019806600a40ae831b0085001e00d86370c4a03fc924846d07e60e949b685950032001a02bc01b0c7603fc060816e808700cc00a80ad006600a400d80ff00861c6c02b84490f02146404b802902ba00cc00d86051b1a364479684611f620fd423780ea812f051c0ae81f70c4a025c09d960b19e60b3a04bc6250c7618145678481012e029c1cc87971ace0b3a04bc55d0756047a02bc029008602b40ae801b0c0a015c31d80970fd6474c9b681e7014f26f40538ef31f5a4d947a340a780720a9405341e7914626f4152864f10d22274ac940978052006c0fb814702ba10a40f380972c45079e42583fe800f00a400d81f7006613dc2f28acf000e22bc96d948880af010c38d802902ba00b40a380ad0066006c30281e700ae18f4314844f08ea021c42b886303f608bc10a92390992492427b8596842b00a40ae803902e24c7a0fdc65520f5079e0ae8fb108c23cb20a5c0330052006c0a5827d0a722b5c2a1848d0d1a2b3a0a5c0330036015ca7380d1042a59040f34043815a0e840fd80ad235a11d4014815d0072006c07f8219008604dc043885710c60984a78814b2c0605bc7ea8fb12b2e193c39181751f1905be29086250c6e08a2021c1fb015a14848d6801b01fe541402186250c6e05bc10d8229a4924bbc167421b8f1e1e444b684f7190636720b7d1ad0fd613dc43f4043815a01542909097006600a410c91ad08ea59f40ae801b01fe44740b794a9062619042fc80cf12e2010a0b7d13f02dd086605691ad08ea1484b3e8055006600a40ae801b0c76086410d90971be605bc0ba818d1eaa29247a6416f852a03bc02f816e8437006c31d8055006600a407f9695222e113419b832f06ca111c8e44219803618f405685212cfa00cc10a821b2c820864a648649052a2ef433a8bba83f702b4290967d00aa006c06081fb01a2535410d94c883f70e8405640c1803603fcb3e81fb038217e40608521006614e49c5936d0a8507ee2ae870e818314848d6801b01fe0fcc27b8594815b006c07f80ad0c7607ec18e848d06fa0d2406080552cf60dec28e83a70a8a13041d140c1815a08a400d863b0052057430280c0845308a4014815d0152063c0fd801b015a07dc31d80ff1a560bc445181471562069401787111f650bc600d863b1a560c74312802902ba59ec4f1850d08d209a47d64229803618148d141fb8066005400d80ad0c7600a40ae80390452486442b886328023eac014815d007208a490c88571136006c30281fa8453006c056863b005205747d082a50e460bc20fdc2a52b2504768d18fae815b07ec056802902ba006c302802d282602a408e848d069236347d88057064d07ee019801500aa02b4014815d0036047403b831d091a07ecb3d837b0a1a49cc832826920da08a4021411d80724194817868b280102b638d80a980660052053c0ad0c9d00ce014815d014e00e4019940110d2227400d862d1496181408e8d41003618b452580a91f610f260018f28800f001c1e44163800e058a000c5c30001125e0038778892b001c26b4493892a000200cc0190001123e003852a82c3058400040cf819e0002204c4090001109e213800088ff001c2f344798926000211cc007047111be29d800088db001c24e4469800e141c00040f7800e03da105c20b000103f600380fc81f3001c07c4181800e0602161c2c300011156aec800088a7001c4e44203840600020c9c00703251146003847e884b001c212444d800e2662225c67b0001111e0038642888b001c393443d9ada000212cc00704b1034600380d08767001c1d943f787ee000221ccd75000110de24d8000886b20e4000425d84ba0002107c20f000110b600388428603001c1804253800e094a1dac3b50001107621a800087eb0fd400042dd85ba000218bc31700010ff60039236845308a400043f3800e1e721f0c00727710f3e0038798879725e400043c5800e1caa1dec0070f9d0ee60038708875b318400043ab800e5a9a1d3c0070d21048e0038122874b1bc400043a3800e11a21d0c0072d410e7e8cd8000873b4f7c0004399ac3600021c0c0070b710df6b13800086f754c40004379800e199a1bad5d700010d76a90800086b3471c0004355aa1200021a8c77700010d3e9bb80008693530c000431d9202000218ac90500010bfe669800085f3233c00042d993ee0002167c0070c7d0a86859800084834a9c0004233800e183210bd50b0001083600385d0840b001c2e041fb800e4efa0edc00725c106fe0df8000838f42a400040b981720002058c0b1000101d603a800080e701cc00041c589d600020e0c007097106f600384b080d701ac0004035800e00d20b6c1c1000105960e3800082b706f40004153838a0002057c0af000102ce0598000816b02d4000412789ca000205bc0b7000103fe26f800080ef01dc00040a7803618b45054033814e00cc50440a78066006c3168e8c8067006c31680a7006659e48324033814e006c3168a4b1f6200a400d862d0066057401c860504be0a949d740ad90d2297443240a7949600a40ae801b0c0a46a44338897014e59fc2e780ad017a504c7798fb5018b061ca8640c185fe504c7d540ad949600a40ae91a910d200e400d86052cf2) (ReplayFast.packedGroup 6 0x1a94a1841a98252065e1b996ae832300bc00a41898dfa1aa20c2c2210d3205720a8c69d02a105ce4d582df05c22f1a0a8c24906e209f2086cb0900fe2f32072c4f71905024e16880b8810b0fcc370823080fb0dacb57406f82da1d9201bc037141500ee1999228806f3a44049806f128a00ec74380071cd632fc66183a50d8a152c03e8e5505660e4c4d7941b21ca391c74887cd0f7a00dc10b860529fe09ac0a883130a123a24719807700f6175c08b85d3007e025c0b88b2080fb25141d280071cd600ec7438201052207cc03e8263002a08a473a847b010901f603d894480df00ec03782b500fa3a3c1d2941b21ca1ef48ac40cd84be01ea03ec06f1caa07cc73082a3128a001c735953b114e42d487b8015021a00a2037ce6100763a1c4a2800700fa38cc29485df032e06a420c806f027601ea03ec1c300fa3a3c15f86bf1cc2106401d8e8703220a4c4a280071cd610bc31780e51d12134c15e8207140657440668e4711261f3445580d923de1b94a1781ab097a5782072c94500523a3c15f8e6100763a1c07f80e51cea01dc24896e908b602e41be8e910cb2061470183751c8d039674782bf1cc20a4c4a280071cd600ec74380ff08f60f04723820b06ea13dc214801f080e30d203ec03b1d0e39840c88201128a001c73583a50a96070c3358029005e18bc01f8e75281611ec3e685470a26143c03e85e11d2101f61498945000e39ac01d8e87198232f448b857b01ca244448c8a3b111e3a240188e46807700ec5048e8d041e0de403e8e471d12398442285db1d21022623a947480fb251403d80891caa097c01d8133000e39ac65f8cc304ba083c4e987eb06f2005472388ef28363a24307807d051e167426281a11c65022601d8cbf1986022474687eb00da0e92044c03b04020e444a280071cd601ec01f8133197e330c38d82970d720054a3a802f225a11d473a805f02e6062471989070a624c9c42b88550112236422186050cae067c72385a9045e3a24494936d07ce031c5774189834226fc2ce4173928a001c735807b007e04cc07f8cbf1986143422088e110be20a448381a1076504ce4a28e910842179474480071cd603fc65f8cc300f613dc0998301091e058c1a08331080a0a84b578e7508f62e8c57e871d0366241c74683071c8d04ce4a284f700f600ec74880071cd632fc66181330e3a3a32033c6db00cd04ce1d2825d0996160c00a848704e1024e38a8e8e80fb251407f8cbf198604cc10783071c6601f40d780932ab64aa427b83488267251407f8cbf1986391c09985810bca07041d28e911d12258474782831c6504ce4a296e900f600542868cbf198604cc4b080cf0b0e251406796e900f6005413380071cd6121c65f8cc300da1b943748e550c0a0e1a099c945000e39ac2438e471c6605cc099407d928a083c7478e610832062403e85e50b1e3a2474789451d2210a4000835280fb5ba4388801480b301f402c427d80fa09fa13cc07d04f1057603e827c809b01340ae406b80d6057211fd2d9047d015e0c7805686370d444f34313896625c2142c1c505090b5e1f582d681ef179407b42f18dc625ea167d0ed06fd03a607483a48597179427f4181896a06020bec45102f90a761c28432851b0cfc165427b86da1362129d5711185092e0e2844484770734150422f82e647b20d7c33d035d023e047824a82a3154c0a840fd8a8203f2114c4bd08d5086e1468ea68433592421942178b0e08ea10ac1c50f9507ee0e296fa83ef1e2c21941e7838a1c120b7c1c50e01026e2a085c8805300a404d40f98a8203e20aac5412381052e0e29482828f01dc980412782da50d208fc077024e11ca075cb8b000e352a069c98b000e3532060cd67092603fc3c9879500ee11ca056c973000e400a042c0071cd600a40ae8e5504be021474680ad1cea440c26188570c0a183c8ec88a5002a32fc6618e552a763a3c1d2940b21ca152c74887cd056a17842bd80e90c2502b60038077015a055401d40ad9cd6395441e8014815313f49f8852c814f17a46414097890e09ea02bd40310ce2cec430832501a628ea02ac4bd25de4c1a021c32904a900f685f876d099a16a4190845f0be61edc1d740338eda017c26694f308be214c2f88555075d00be2488216803706a40d3805311a900661a785c6800f00cc014815d00864d3400c801b0c0a001c04b8055010e215c44d802f1caa3a3401e829c805f001c05480430052057400c802f1caa39d4ae98e8e805f006c312802900660064003809702ba010c9a68055010e215447680ad01fe1b14b5187f9074a521431b8625197e39d4744802f2492133472382072711015600380ad0152010c014815d003200cc00d80ff120e395465f8cc31cea3a2499795d3099a215474788ed014e189402b802f0d8a5a8c10385eb1c8d001e0568043003200a40ae8055120e03fc00d803300860c74246834906fa17dc056966500aa03ac06080a9005205749a6800724d2052a003c019015200a40ae8043015a01547198e55007a3a24060848d0692599418e8033269a006c30280ff000e3a1c1488f5708e23a3c0178e4681d71e04942846d272901562468349234a0df400d80550746094c2fd40c1891a0d240148147224259ea056c019003603fc05380ad063a12341a4853d197e0e9a056c0a7015200a40ae80430032)) (q (ReplayFast.packedGroup 6 0x2140fe8037016e106c154881f182502de0038fcb1f224b647e0401d81da0ac402687e5003a12f405b86e301ea1e3cb69869b0526492207ac0b70dc600742ae90710b16161c2b1855f097a3f64076807b08520ac402680070fca016c17f88ef063a4924149865d08ca196c3e180f502ba09f40de833506620dbc3e880e081eb0a5c0c68036816f00742c585630abe157425e8fd901da01ec21482b1009a001c07f87df0dce03d402d80b705fe23bc05c8409063a0b0485c94ff289903d635096d2803b10a4076804d01fe1f9406783f30dc203d42c98109003a1e3c87c896b05220a32084c0f502e203b40a180cf074a0ac423a807b009a1f940388155006e14cc98396430a7a2184875907d0ce640ca07ac0cf0dc21b1c07f83f3074a10a402680f5003a0b2c03840f5819e1b8407f83f3085203b415880c7221e076a076c0f501da160c1d285910fca07c407f80cf07e610a436386e1003a43e44b5833306620dc400f8109054213dc87040f581da160c1d2859103e203fc06783f308521b8401d958f003903b62f281f0816f025400e86dd01da02dc1e240ed8fca0ee400e86051906016c3688143091600dc00a8007017e401200ec7e500b64394956825901ea00742c88c83012a03b401d8223037d03b607a92ad21ca096400e85911906164ca4e809500b6082437387e50172098c39a82b111de0c741468465026207e411d96610a6243d407641f9867e0cc413e81bf801a21c200ec05b01ea082495690e50fca1f7c04a801d037e4d0405c401d80764644b578223046221c464c88dd003a07e41688111247e0d0c17a4223848a09f2104c07500d650c4908836304f906fe02d90e50dce4ab412c80f50fca02e408481bf09da3f6403d80e51906163410488dd0a62088a104ccfd00a6228421e827d05da39943ff41bfa17210cc03d88dd19fa2284af8827d0621042619b8209058103d695690e504b2016c08481bf190602549a6814301ea00520edcfd9255a501c373859703b642e417b899b063e0cdc4b041db9fb2448c96f88d30c721ffa0dfc05b21ca4ab408494070fbe17b42c8804d00f613dca3c8faf03b60a6412690b922460e2496f93a5037e008c05c424d93360c7c19b8365060e399405d41db89c63f62084c15d012b01ec219405b80b607c407f8007009a00a41589699057a10a40ed84bd0d8e02542c683f30dc21644359851711120d2429f91a5072e1e1c9cf810906ba31140898058821310a41398109229242e47ec822390961c5457f8f00821323741118110812b07c402d82b12d3210a40ed804d057a00042b8809500ee0d248d281090dbe0ad40de86b28213016c2b881f1000e00a402682bd2d320ac4000842903b602541a4831d0d8e1b2407f94e90dda0d741ad80592b5e0c1c084939f05ad025621487b302863f64363866b0da2145c31786df083202546078c1117ea304c3af93a10f5e0efa0edc04d057a000407f83c5019e1ecc3728d9d259505de13c837e80b707c427b8429000e11d402d81bb006e0b1c80240ef9abe0b1c666405b82ee013415182bd049a1f943ef8177009a0a8c15e84910052001c07f847506820d0c1fe92490dba1b84355825703b659bc2089553017200dc038805b059646f40b8885701de18cc38c41db885211d40728fd90286076c83885490832304c60685a118150af61d2948504b90a8e3a487550d8e187c1499560849b10a43ef880b01ca013407f82a30dba1b840a1824c854736741fe424d9fb210a4270841917da304c37a907c83b7095c026803700e20b2c0b880ef00be40ca0bbc7930d3e1a5c0bb81f101fe001c02680290922076c12e90a10cd21b241a28333067e0934b5784231016039414387e50dc221c401b90051f6a4b6481942879fb213dc25e804d0b2a258487a82870cbe0b7c57a41778ca21b1c23c86970e9e202434f87550ca61b940f8847901fe033c4ef83c50852150c2c58c8320e23f6414b818d02ee394214bcb2501661ffa149d33f05690a4619a96e90a910a36983805513aa068a092c125032d0a0e8f880ce841b3e1c1578e9a829311ec81740eb87520e92028c257026e4bca026c283075a013403d82b1000e03ac01b8d0b02ea014417f8015041a18c430a8d2b00a6582a028c149009a0ac423a803701d60a0c1d68d0b02ea4ca4302855d0c66215c03d84911aca577496c924d00a20bec6954283809a098e19787530e8a0ce440687a70856320c6cc404d80f60cbc19c814908561d143d385e5067a0bdc17e80ff2d5e366421086870b2216340268aff19dd052603d82630292173c0758d7f006e09a43928d81075a342a0a4c2b104c605240b88475006e45e40754263865e01ec19e96af029205c4003963905ee0bf4131811500a60a0c146849101d634ac01b863100290a36158800700f60a0c197833b04c60cf4b5782fd2c720bdc08a801706721d6407f84f706920df4b3281070b5e02e406786f905a10a0e131832f067a5abc17e963905ee045402980eb1a56359413fd2d9006d098e42880ea82930bf417b833d065e001cb1c804d00f633bc197833d05fa0bdcb1c804d029203ac4288037030e582c55c404d8226045cb57804c845f0a34201843884530814332422189023f92107d3f1019d082e14a8036840f0faca1881c3892e10220d9c3d7080250c405c41afa41e) (q (ReplayFast.packedGroup 6 0xbc026809113290346219849106fa196401780ff00ee070c0208007012a004402d83e907de0c2c97882792ac502de21980ff00ee070c18e804f00820044105804d000e01b405f80b7005e12441a4837d00b6194c1f787e30a0a083a05fc43301fe01dc0e1831d0082013418794d300a60fa41f887e30ac2051c02d40b7812a00440a6934d02ba2ee412981751cb101b618e804d01fe025400884790bca07dc1d9850d0bf218042fe963706fa11d42489487269a39640ae8bb8809f10cc0038f5b02ea00da020c041227e00da020c20b0852212c5a2402b8112521a00fc01f15860764574401f83aa078c5cd401d80f60562008c037002201040f8800701fe00743f5802b2d32013c03682590f66007c1a480b700c244443d5803b02e502de05b801f069200743f5804f03e25a6407f806d04b21ecc3c792f1008201340038459017e5abcb1587a701424544a548743067e22840708059040502fe1a4878f03e20ac402680ff003a1fac19887a1007602fc05c80230fee12541f6858f0b0a142c98380ce817f0cc40f8969901fe00743f581cd284a277c36f80f4814302843d340b7803e0d2400e87eb009e07c4b4c80ff00da09643d98041066a0d143d587a708b2028613c82ce803f07c4b4c804f00da03fc00f854904ee01cc8c880b8803f07c4020801d0fd6013cb4c80ff00da09643d981a90f2a4bc4003837d01421164329856706ba007c02c40a1ada6594c3d5406d83e2013400e87eb057a132c076404f83e25a64026801d0912013c03683a5057a05f42af8545069101b60f8804f2c76149c2449699008203fc00e87eb04b209c403680770692016c95491d280db07c4003801d00c2116413d817680c300542438220809f07c429384892d3200743f586e50dda502c25e86c72a825b1caf983490cd2145c6388014805700440f88007003a1fac27b802b06f24db410c80711ece073c05b81ba805711d400e87eb03e213dc163955b0022010400380ff009e0964030845900da12245f2805b014202dc315802b052a1e7a015c0b703e2001c00e87eb0dbe0f54aa080cf0b3a043c01540b7803a1fac37286ed097a55042cc40a1803a1fac350836d2c561cba036c7b3053e1a9c182825f059101860f880ff09ee013c12c801d2ab6001c3f582ff00b61ecc4578a8f0e5d016e244832b16c602e2027c1f1009a001c00e87eb0d8a0e94a0d940b057a132c0a584a100da0a140dd865b2a8249243c08656803f07c4026801d12c252a2008c1f100f6004414a81f1000e007c802801d0fd602fc66b860512c6502c7df401f802241f40f8804d003a1fac36283a528160af40a5806d0c0a4d3408e4011852a007c02086bf057e07c4003801d0fd6016c027801120e208642ec8f1080b707c4026800701fe00748e9850d00b60c1c798405b863a357c86d9486809f07c4026800701fe007468c8eed1ec606b414d8f4a8023010401c86bf0021010603d81f0803f0a540f88041030e0284434886510ce211c42c889721f6002c03d81f10276020499384750562173c17481ee803b07c400e8007009a007c2f284790aba0de4234969926da26540aa810912c2016c0d182ff089659bc16e401f803a007c0688061009e2a3c3d287750e5d013e030807b056211d4214801f000e00740dd80b704ce013c1639018816f0184158801f000e01ec47782ff08ea007421481bb01de41c47ec80d11096013407f80d70172058c0998227023e02dc03d804d019e16543638961213a533c87a865e81af123c06b4133a9da186c2ca40d78166088c06b406181a210a400f801d0f5603b427b8fd9085201ec00a806104ce22640ae84b70559034600f804d000e03fc00e833706660cc418080d109ee01ec099806d074a033caf8837d02860dc44578b7d0029050e19984290f66050c0a28257032505161768014826701ec21484e7115e1ecc7ec815d269a2264030801481a30cdc00f804d003a0ac403d80d1016f02dc4a140d186660cd400383a5019e1654af892a901a1035e5e48bcf0b4a2e42068c11f11dd007e02d878f009a0af401480ff003a10a4a1f92f103060344273862b0d2a4b2c3d3837d019e0cd419882b50a92007c1ca8fd9037a258402a40d180b6013415e943f03064bc442584290f1e00a400e862f29d201b4372828f0d92051412b827304da087c10881512c56563c1be817101a2048c06b81bd034641c487a831516162c042d38ac481af0ac42e7884b0852013407f8307071a045406b834b037e590c09941bf90d2219c458889705d607b415d8412832700dc8028c032065048e0918396828b007431786e50d8e016c978878f057a24cc356814500a625840c9811503520d220a2c84b085214c40de8fd921ea2b3458482df04ea2bd40a28afa837b14c44258429031a2c244098b0a831b1c54910418380b610a43c7804d057a00a400e84f70d421a9c39786e512c2427cb15803b050e0a7c0c185db026304ec1e44109809a001c3c785e526da26544b08f67073a068a07ac33306e2030c35640ed81fe1a1c3d98411081e000440282a10d8a0e94189940a816f01b415a401d83e203b43f280ff000e0ac4214801d016e016c07282ff077202e440883790b1102de00e80ed00f610a4158804d01fe1f943c792f121f225ac887869b04ba0cc4b7482a305aa0ff4924803b0dc2) (ReplayFast.packedGroup 6 0x2865db882b177d02660088099017a13dc0528331067e0d0403d85e9032e1eac0b280a100ee0a8412086db084202da04cc011014a0cc405e962b09ee0cfc1a0807b01fe035c2f492f1032e1e9c3d58775059e52dca5a80990482070c0d280b707da212a06bc33101fe0cac20180b9002e0094ad140d39e7e423c80d910d1d4102f6052833f017a0cac2028403054203fc05c8017004601ec1988341009a1e3cb15807d25e21e9c08a874323aa006401980d701a62c4206bc18d00f5034e4098b1281a301ec00387230e2a3ebc80b8e9d25b240fa05ec0a5066201ec07f80c504b2104420782412c560a84011801700220cc41a092f1032e1e9c08a874323aa00dc1ce8cab034a1ffa052c0ff014a02a405e80c588ce0a7a05ec0ff015202f205bc4f700f602dc05fcc531026315205ec4f7014a02fc3d387ab0eea1ab48d980a500f6013407f878f0796049405e40bf80760dcc05ec4f700f605cc21080b78206204c08640a9860203e440540a586da10aa044c2e505ce2cc2007c18f001e510a038c6c5085a05bc2fb90e480930654109403d8022548a019c0112d8100b6008873d0e8e1fb2015c01102e20722010c5e10091004604a8011086601340158171006600fc05280210342067c01b944310ca216443d802d20f636747988f7d01220aac54b91e7005e1244286907100e2023c9b6853d0fc500b638e8033012a00ac0b88021006e510c433889710ca21640d080a50866004401680891052176c817906d09225a62010c0a5012a00cc01f802b02e210cc0088571006e510c14a886110ca43ac42c88db015241ec6cb80b7027643d40ce8f7d017a40cc86d805f24ba49fc994803d1f6a1434302907100424db42f280fd03ad02f6054802b012a10cc0b88033014a004401b944310d2219442c907b016e43d40ce8f7d1fb2218485f8847007e03fc03b82c2816f20a4819802f219902a60198095005605c401b944310ce225c4328859109602942198011015220a40f781e90bb606ac38e906d205e54ac01782a101f259ba054c71d016e07740158095015204c40ce803302e200dca218861217e21a442380111faa055c7bc40b7815200dc00882950852212c219871d20da179490440a9802200dc019802b012a0abc38e802d033a3de2052c015012a00cc0088487006e24ac391907a813f001c8004033806610ca048d0f5105240ca047c65306f901b60ba95852abd013e011801700e657e4b5781108083001c342402b886600ac019c0070022038a015c43301fe00cc4ef85630022082c0038037009e01042cb850d005602a2020c095009e082c01b8fe310ce225c2e7804108f6121c00a8011086601b4044870b0e3a40cc017907c81133cb4062907a8083013c044806d0081022601985630866082c01b94870a1a166c27b8095009e14c404480b302d60f440368ae2811310cc105803709ee025402785311fc6219442c806d010e0b7c57b406d812a004405e802c809f004410580371fc6219442c80330866001c04a841d19fa45dc02784f700da16b48a88089011e1fa409b8125247a24dc00a406d841614340369486811333f4a25915080db0254243801508f6030421984f7015e082c28685230a3603ec30280a4809f00cc8bb83590866004410580371fc6219446d8095007e598428694ed290e49fc23a8089069240c4385902e8083025429880330ac600441058433000e0ae457184f701bd00ce01b84330082001c0199701012a082c01c964310ca21ec02784330082001c105806d0122479c78340918866001c7ad406d8866001c7fe404f8866001c04a922d0a1a077c0014033841610cc01b8033245a143404f9486806700440208433012a00cc1e4906d2bba1c6c385902b002a00bc83740338022082c7f1886511b621848758095007e10bc219857100da039c00a804f0122017caee847b24fe0bcc1af86b90065024678991e71ec9013e017804e80db3cb48f38f78809f1c2c7bd91e71e5d010601b84330022010415b805305720c3c105804f1fc6218443288db00da02dc00a8491012215841a440b79fc6219442c8095247a121c09b94870a1a37ca036c42f0022010415b82b9012a02dc03680150e46039c83d40b78866004407b80b720f23de47c0906c816f1c2c7bd9031122a41ba036c433225a01b405b814b1a1e03043c18d82816f44b402994d3061e10cc02680ff137e02dc05f83cf1be655bc3118123046902fe02685230b020a0a05bc04d01fe0ecc2ce406d809a15742f281550539013e04a8039002210cc02082b9056e0134003900101a63d6c35c94f10e162184056804f1fca29242d480e10029013e219800700224004017805c8083082c2198007012a010402780b701a2005413387231656057405f806d200902de01b804f012a0044105964310d200e40208433000e02dc7f2902f224e3e8406b871d21b502de04a80110866001c05b92d901c7286480040b7812a00e402780110416590c43288592432005443080410866013400380b72002034c7ad8f970d721c2c2d480ad01c33ff4896829c816f0254b2188610072264c02f82f310ca236c87580e3086615c423d927f1292035c2868f47245a00f47d6404f8082082c04a804f007e02dc01b81751eca11ec96c8f4701af0a2c7f140d1808210cc04880bf01a10246248837d0ca6)))) (q (q (ReplayFast.packedGroup 6 0x8436e90f901ca0d5a010c0ff081a07043aa85650085007e15b86e10dc61f843f381c10c060ca43ad856504a9003e1b4852704f20252000c0010a4e10a4007836922b6025413c842b01420ec415086a304ae1c7438a843b04161cd407f8007003e1c0c34e869f071609c403e82d307b606ca00fd0431d42300c80d4001886600dc03d803f0002003c12b871d2806219442c809f2a3a008400f87152085007e010807b01fe007c00780610f6602a419f83310149008604f807b007e1084000800f04ae02ac010940b28361b1423a82b1030a01240b740ab80f6500c43288592a3a1c74817406f80de071a04fc09f0e3a001c8008061801e447c1b8878f000201eca0188691162009c0d582570842013407f801f0dda0a3c15982eb04f20aec03040a5814210ec13c409f80f6003c38e80ff003e1ecc05280a9067e0cc405082790876027a052c07b0f66003c38e800703764004024c3a52816506c2d8818509410006000803f80f603fc0078077007e1ecc03f8437060201240dd407f84b20904054403f82a2443c1be400180f610840008021000e1c7438a8723041600fa010c07b01fe007c007802106e2447c376940b0566057413c833f0d4e02a405f4021837613dc629882518a1000603d8007001e1c74010807f000209240c281b680ff0044003807b0e3a0084a0d807e81430cfc198827c8003001c03d800f0e3a008423a801f0566057415880a10f661aa436f80cf0702128400040a18022001c03d800f0e3a008488f940b00ff1c54177407d81be063c010406f8576082c17540218022029200fc4330042004400f88bd034e212c5b5882b16e10086425801109ee007c45e81a7000e003c5b8882510262dbc5b98371223e58ac97890ab16da12147e0401f802200842f4801e80c30cfc1e54041867e0cc413c40218022007c0078433000e01ec27b806f0062102c05587b306e20544a9781a925e21e9c1be874326ea475422a8345003609e200fc011084e10cc062800f00f606ec00f86a70561007e1b887a904fa1cfc19f880c801f025400780410f6606ec00880b50bde17a407f800709ee16d4024838102c205cc05c806100ea0dfc37b86b0801f0084007801f086601f427b809b0aca12f42e384892d9e47540b780dc80fb007c04a8489008209c403e8041014201fc071882510262fa2071c04117cd02860508b1f10322c6a050c82510262c7200fc0210866003c020801f080a03fc29380a90562020c1c082ed0dee02363588014803f0084214843301fe1014054800f003e071c01183f7002e13dc23a90f10912149c5ea8007012a0104046810f022a05c41ed850d241e082c050825f006e04bc7cb408d80220fe40d2808c803f003c010843301fe1014054808301f213dc23a90f1000e025424489b7129a010437e86fb077a038ca55831b08fe181415b820b0142007c12f803712923e5a071c43301a7001c4778094810701dc12582a0809313dc2da834880430124007843301060cac15080d1001e10cc07f80830852008419580b9004a008c40780410566250c90791990aea0f5c01582d28093003c2198083101e149c020832b05420dfc27b804900660b7c1cd40838866008404a89b7129a01041d2941b229a1284aa082d3006e063c0418011281617dc1d28007005e18ac34b832904e217fc23d847c810700442198021074a4534020941b2a820b4c21482b30786502c003800f12fa273c033c7232c61008601b80110042034c105809508661bbc003871d00ce40dc017872320fd019e008900b08ae4b7423d803e8043034c04a8433004200dc37780070e3a404c033903d005e1c8c845406788f6020a010c037001e034c2198415012a174c8ff813704d21434010803900da1c7400380e301ce019c67d8cf91e1a015c78c40e79ed2345c68a8f5f00af500c43288db04d200e428792d900ae0192033c42924a607d403340e3800e10a421c802f085659cc391820d03ea3cea06ec32b0541034e008880f0866001c21480410e3a1c54847901b1d424214157818f01a63e2c0cd82d2801f0254008804101ba02d4293843309ee09c400785e881c3004474e80272101037e738847b1cf5009e0c78026801f004427b8007015e06ac2d9845b019e018438e86b1018600dc832800f200102d605a85bb02c5037602080dd01be20ac059883105be310206fc0b301be0b7c61e40df8166209416f8c3a81bb00442018041009207ac8ad836b06c202d44db894d0e6a001c06780a90d961b14105830d2a820adc046830101f212bc09383f9022651fc06e82cd2235035e00880371ff630a460190288083010421940bd86da456a04cc43703d602e2020c011013201ec026878f0e460104a0d940b074a1b141478605016e44f40b784a101f21b5c13585b108fe45047d789d308ea07444329643006d02de362802f2da50106391809903221c7404c80070082400438e902f000e01ec377871d0e46082c01f86ef006e020e03d85e10842017c10587230e3a3f8c96c8c03031e4c34007812f23fe21a4430886504ca096c16f876d0236143c42390eb10b2236c498853529e608fc48784ab0f1a2314144403f802240dc8058e9500be577401f94871fc64b64601930d10c2219412d876d21d6216449894f30106118c2669356814b40dc23d900a808301ec38e81490081) (q (ReplayFast.packedGroup 6 0x2d3a033c001002e006404a806707be0f741db85310b3e082c0988ab280f3006404a800102ba4d3403383df0369005e0088001002e27ac219804d007a04d43dc87ed0efe01e44978019001e02540e2806704ae0574017807d0336001c04a809b01ad01f6000817b022643444eb8075017101e600083df080a43c408940678ffe0f9c105807c802f1e4400c8433009a001c0078095038a00041d286c503ce152c04c80770046005c039807500ce1b641f383e5110619141c5947d081a274c28085cf022a04dc03e801100021f34263867c80cf008410b95f880431e441a58279080a1ffa00cc433000e003c0008021074a085c008800f00420e94a42801900021b8c3f386c507a20f8c2198323009a00c403c822703f602cc04f83f901d2019a04fc01102e200044e7811313ae273407286b328f2450203cc011074a05c40e280010132018c37e86d7054e0fe4ab78602806300440b88023002e02bc0b3892c80430adc00cc011003219f40c78036803310cc0078019006201e4046802121ca1b1405b913d02dd00860088021001d01e60088031003210cc0268007001e00043c887b90fda0e948728079003a27b44be80630d3201f603e82e9109101f65d582e1176101e600890e5074a00043dc87910dae159403c4031803205c400780010e7e1df43bf877307d201f40468031226d0236b318c13106630c203ec01102e207141fc808d0811006600881710866003c00083d900320fe403e804f0efa044c1b58049011b008c00b811680fb0044219801907f2253400083d902e2013400783a521ca1b143f0821521e2044c2808079a2e61c8c8a0404f802200860e2845300010066219894d00020f1c0b8804d000e003c093801d007a00643b980bd00f100660088001001e10cc003804d129a0f1c0b88127003a071400c8452803b4394074864513d900660088433000e0004b3683c702e2049c1db814f0a4e25341ec804d012a0e443ae877d00320c541a6836906d600746188c2d17fa2f0413395c8803b00740108ae5180208f460f40218fba22cc45a88c712960fec56f8baf180a099c10e401d975a2fcc5fc826705b60fea00cc001078e05c409383b7029e0f64219800f0722057c011839f009243c41a68019003a2b740ea8b92803b007457281d5173100763ee88b3118e0fec5ca81d515bd00665cf81d515e5003e00e81590022006400785e90561003e0078021003200cc027825f0e2a3eca027c4f7000256a45ef899110322f6a024c0ff013d00660088021001e00042a08735000e01f400c80492cda013c046849104521aca04dc5e100021f3401b871d0976154c7bc408d802200f41998541000219a411486aa809f0044024803d0e6a001c000966d001e008403e80190666198c184800080931cd4007802100fa0064026854100021f843f3804907e615943ad85f7009e01dc04d811e809f000402486e3001e008439a807d0fc2013436e854107e615944dd80d0809300043f3804f0f461cd4007802100fa0064027836d06ce00043f387e1007600fc04684f70d360b7402481fd0127004400385e120523fec13f8faa809300443f0804d000e0f9c02487ff0c065af4ab783f8811b004439a837306da0d9c19980070b3e000435680f50cd21b9cb5e842107ce044c57f83c8807f0134248803f2dd1013e39a800f004201f400c8333009e023435586e70d661244061408d8e6a013c00087e7001e008403e801906660134049808c813716fc01d80b881271b9c9dd95f10a7a047a046c0d10e6901f63c9878f063a253407286b101a1006600090f900320adc027c00106461b8c04d403d802220ec00040198a8200640398341068a054c04940198022013400385410042003c000807d13d602341ef83c70a4e456c36d8127054202e410596af007a4754027801907f213dc05d408d800243e40088007000201f4b368021001e0394ab180e5039501f60268021001e00043f3807d0dba4c1c04690f90137008400780e50d66072a046c001097a149c8ad809b062e13dc87c80c305da023203ec04d0a820ef4067840d01a201dc03e809fa2b61b6c05c407d800245a4010800f01ca0d242d7934d17950086008800f00021e4475387b905aa086c30b82412cde0ce403b8023002e1cd401087550e821fb436380cf00c2103406840618022001c1f183e70ffe0fe410b811680431e440008ea705aa0ce439a87b900420adc024c7e70dc20ef43ad402180020b5419f8ea7048201dc334833906621cd42a08617001e007c3f382a707e60344a498000803f004400380012cda24bc105842117621aac9a6400f8002003c75382d504820cfc198827900d5003e04a8735003e0dc412b809502ba003c0108337065e039400087e10fce0ac401f8715008740c401b8095100e02b201fc011011e0d24a3b875a8043095c01082bb007e1c54008871d210900fe38a871d012a3a847de842128060a943264021802200044f5800f003e0dc407280ff0666095c0108c8308a61d043348349020e0a82010c00701ca02541be80d7006e03fc00087cd041600fc0e0854b04a1007e04a815d001e000413c8345068e0cec19f82430492091439a80ff003e0084008803f0416001c0008257012a09e407f82490f9a08140e086650a9603941be803704a2035a01fc01103020002010c0010fce) (ReplayFast.packedGroup 6 0x5e000944310ce2cec6988f308027004400081712886219c59d801305663ee46988ef48027004400081712886219c59d81a503ca004c79b8fb90276185484194e90fce36a4aee803f2075004e00080111a62553c3578012801f00040039004800b19fc00a4001800a212c0088037000200143f9800f01fe01ec2148205228a008400b801f10d2234400c8fd103320aa4a8a8377004e127c0d5854b019e322c3da4019801e005c00f8867167600dc00087cd2a9d005e00880210002001400780ff0fe608148ac807b000e00dc00c8fc3200e098443388970e2a005c7eb900c803300440109061002200840008005001e03fc10287f10ee64564214826f0056009400c8ea701ca145a00cc011001e000400287f301fe08148ac803700f600e4872828f056a02744338897002f0044002800f000203fc10291452532006410087f10ee610a403d87230bb607bc09b801b002e2d62015c011000a000400780ff0fe6081494c914522b200dc03d80390e461f347ee81ff0bb601b415482611efe21a443388d1112e0eec38a81b903a607bc1bb908103563ccc09b89cf21ca006c15a4025802200dc0108001000a003c07f82050fe21dcc94c9159085200bc2488ea7058a1c547ef82a92cc6206462b81008043004401b80050b3e0be40108001001e03fc3f982050fe21dcc2148715004a0e9436b81a716de05ec40c85b116e500960089066804300442cf8001000a003c07f87f3040a1fc43b9842900f600dc3e685e105f212ec2a583a5019e0a54370807d011a086c0d3401f806e500c03d401d872e021200cc01102e222f41168053242d005e09e8b6e801f0044000800503e21fca002c011002e001400782010722000400c83e307ce0074332801f08422d645b787231251007e0088001000a00743f6877d001e007c38e8e9502f2062c72785ad1c75007e0088001000a00743f6877d001e1c74008808b0b5a3ba200ec43301fe08140004019802200140078001003a1dfc3f6820b0f720064063801701190076007801928620004010801d003e3a9a00ec011000a082c21980ff002e0074000402180220014105843301fe005c00080210039008e0948396804300440128005086601ec02680ff001e0064a188017007a000401689eb0f7224bc09a8241101650c41208231004200ac1b7802321a216c411980b880570ed40c4827c804b0044219807b009a03fc00780190462095ca18801700020014016847509ee08140bf866501ca01fc21b94190042008c09b836f010e0d3c42e88b1084201ba011d14900460fa40d8816d2159008e008809b034a15a41194021846250c412182452c6e112c04d81c307d1007e21b9418803310cc008800500021dec3f687bb0f7a033a00bc011000a00f4000802d13d6003c1ec83dd002e03fc0268019047250c411883b1017100660088017009a03fc00083dd07b2001401e802d13d6003c8ad8369047208c200bd549000b004400b89b7129a00041e383d907be003c15987e1003218ec31794ff003e071400283a501d608bc17885090a0a16ac878947f02820d2200fc01100021b744c889b7129a185c0ac80ff019e0ef417885010bd200cc02d8031094d0066000801707b2003c15990e5049e50c40248158802f004400782b300021f9c3f08017072618bc00c80ff0dce1b1c00f80c70a2e13dc072821b00fe00940d796b907ca04aa00fc31d007d006600780170726056200bc01702b2005c00782b3000203fc026801f004200643c7911f127a45a4178826b241e00ec16080b8803300640468723052a0412010c00f0566501c00fc00f0566005c00c807b01fe00043f383f3019e082409f86c701ca007c01091f5213a02e463881ab0e2a0382010c00f05660234000823108ba32641e683e50056022200fc001019e003c159801700321f9c07f83f3027e0394046833f2be20df438a82e50085006603d804d01fe00043c88ea705aa01fc050921104d60fca00bc011001e0acc000800508ee0e9436290e5009a521413585ab045617a421a810a801f000400780950866001c0268019002e007c1d286c50fc21f9c113816f0162008401183e307ce00d4328815d269a2cfc4108b30806b00440b7938d290a0254000875b085a1404284803500b2044c2f489cd2671008e0088021002e003c00f86c502de10cc00087e7009a001c87280710c8a1a5405340218022003c00b801f0d8a05bc21980010fce013400383dd063201c432286970095007e00b800f0032000415b820b003e0f7c0278b530ee620645a7401f8022082c00081c5003b08a404640178022003c2198019000e025400080170dfa0074b36892f056e082c210802102ba4d340da86d9003d008637e8095005e1aa4a5584f701260ec4606401d801e10cc00c80170df6000403180b30f2201341d285650b620074206832307ce05ec87c837303610076219800f002e000403183a50b620ac4059808301a5005e00880170f220064219804d000e003c04a81c5000201041d28099004601cc03a806128320cc401083e7003a0692030c0110d8a079c3f383a5000e01643c8804d0dae159415385bd0a5e17dc32894110632057403040418022005c00c8433000e003c04a80012cda24bc03c80670d460104a0c809b02f613dc1c086f70d51026e00883d305b2069203ecb451066))) (q (ReplayFast.packedGroup 5 0x5ba42a7834920fa17a42ab853d08d2000c22d875b22e60a8415d8295258a0bac7da825700a622e200cc0110002017c21880390026500c430886521d60bcc42c88db2466001c96c95dd105208fc032927f026e04e43c684fb0eda143402b83c90f362434484891b0c3217d442080c901aa053c1c18fb4800f00040039004802f000483d400f809a10ca003c0070865002607f8432800b10cc00080070012001474890051f6a540c4348865108e236c03d92d9253640cc00a802f2a7641f2004c0011b390016007884b000a002418780ff082a005cb0c84970031005e0088001002e0014004884b061e014c026800701fe081400d84bd003a1814a7f826b01b617a408b82b102e211d4241401d85661b9a00dc7e705660024187804d01fe033c1f98055010a008c8a4401780220004007884b000a0acc004830f00a6001c07f84150502006410b801680335864159820703860e3c317806b0142483a00bc3f3001a08da007c011000a0024425830f009a001c07f841501b2066c69985ad2de656acb5e87e7042e05a4067815b0039001600080110012212c1878053000e00141aa819b0b5a41c42b0820b0a1a003c23a80370a6e521c807400f8692003a002c00910960c3c002800f806e002e0078001002241a4000804528022194819885911b6002c03d400580f6001400090cd20f500160008007005e082c00a82670c8e005c42b80871d22401483d81e10009005e00088631d2200440008039048d002e01c880700ca20a4028927e801300dc03d800f0016004ca31886510f621640c78045082e106420f83c90a2a04ec00480f305c64ef2004c00128c6219443d8859031e0114078851524e204ec02380f318e60024065876f01020c0c12d88b31b3622fa009c011000241a2005c0110002003c0058013210e005c3859088802f00440008f370e36420c017807b2bba40ea009c001085e4434a318f4110c24d9c7a180130e3628ec79e802f1e35004e00086b91e81002e000800f008a212c368806900164434a3185d50a9a128c67f886110ce04842898b3b0f9a004c00c8f430f621aec11289590231004e000941b28160acc3028ef5019a468a005c0010022004c007884b009a3cdc6d48187235621a4430889d217e1f147c1800b052a144400b8fb9005207cc87b908280170004008800f1e6e46ac432885910d2211c0c38045109610541d29089052a028c87d80170276002c159812d0101004e009807a803300042178d3114063d0a009c00f0026212a00bc0010022510c432887b10b23cdc00c8fb88027000400881712886219443d88590026005c79b80198276011c230843f2aa9) (q (ReplayFast.packedGroup 3 0x46a4434803900020014893800c800b00dc00092d9001100060078003006e46a44328007000a2164000400580160054001803705561b4400987d500220ae400240158852002e01b830f0016003e00b80030e160054007401780ba000e00180368017002c21940018002024200ac02f086500160028c10802300443f9400f800241f2006c0011f4500260008fb48007004c00880010012001400c8039002e001ca81886910ca22c442c88db018240cc00680770006025c00a939b088653e4988923d1e6218142868fb5026e25fc4548fd90852069c7be842525d9000e0088433001e00140008077031e0034248802f011e) (ReplayFast.packedGroup 0 0x12a001c0078003006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35917 : (runProg 6 (evenMask 217) (s35917,get4 s35917 0) p35917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h56 h70 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3234,(R (R Z7751 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z883,Z4338,Z883,Z883⟩,⟨(R u91 Z1584 91),Z5445,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z6858,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z162 u8 8),Z3433,Z7838,(R Z162 u8 8)⟩,⟨(R Z1041 u88 88),Z4616,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1828,Z5850,Z1828,Z1828⟩,⟨(R u56 Z2658 56),(R Z7010 u70 70),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z495,Z3707,Z495,Z495⟩,⟨Z1324,Z5004,Z1324,Z1324⟩,⟨(R u121 Z2096 121),Z6237,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2853 u120 120),Z7246,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z679,Z4088,Z679,Z679⟩,⟨Z1476,Z5172,Z1476,Z1476⟩,⟨Z2356,(R (R Z6634 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u121 Z2980 121),Z7385,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u56 Z3273 56),(R (R Z7769 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z922,Z4388,Z922,Z922⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5482,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2570,(R (R (R Z6894 u44 44) u70 70) u108 108),Z2570,Z2570⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3512,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1105 21),Z4704,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1866 u108 108),Z5998,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2687,(R Z7034 u70 70),Z2687,Z2687⟩⟩,⟨⟨(R u27 Z531 27),Z3756,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1362 27),Z5058,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2161,Z6365,Z2161,Z2161⟩,⟨(R u56 Z2876 56),Z7268,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z716,Z4148,Z716,Z716⟩,⟨Z1509,Z5248,Z1509,Z1509⟩,⟨Z2388,Z6658,Z2388,Z2388⟩,⟨Z3093,(R (R Z7532 u44 44) u108 108),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R Z7793 u128 128),(R u1 Z40 1)⟩,⟨(R u27 Z954 27),Z4464,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1734 u38 38),Z5584,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2589,(R Z6921 u70 70),Z2589,Z2589⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z3574,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R u24 Z1154 24),Z4919,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z1903 101),(R (R (R Z6075 u44 44) u70 70) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7135,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z593,Z3839,Z593,Z593⟩,⟨(R u91 Z1388 91),Z5089,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2214,Z6510,Z2214,Z2214⟩,⟨(R u121 Z2932 121),(R Z7291 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z765,Z4194,Z765,Z765⟩,⟨Z1527,Z5326,Z1527,Z1527⟩,⟨Z2424,(R (R (R Z6724 u44 44) u70 70) u108 108),Z2424,Z2424⟩,⟨(R u121 Z3142 121),(R (R Z7690 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3372,(R (R Z7818 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u24 Z1002 24),Z4536,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1788,Z5740,Z1788,Z1788⟩,⟨Z2641,(R (R (R Z6985 u44 44) u70 70) u108 108),Z2641,Z2641⟩⟩,⟨⟨Z455,Z3641,Z455,Z455⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4955,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u101 Z1995 101),Z6156,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2788,Z7178,Z2788,Z2788⟩⟩,⟨⟨Z647,Z3879,Z647,Z647⟩,⟨(R u91 Z1421 91),Z5128,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z6570,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2948 57),Z7360,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z789 16),Z4276,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1543,Z5403,Z1543,Z1543⟩,⟨(R u16 Z2451 16),(R (R Z6832 u44 44) u108 108),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3193,Z7728,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3258 u128 128),Z7755,(R u1 Z9 1)⟩,⟨Z901,Z4348,Z901,Z901⟩,⟨(R u91 Z1591 91),Z5454,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2551,(R (R Z6865 u44 44) u108 108),Z2551,Z2551⟩⟩,⟨⟨(R Z167 u8 8),Z3445,(R Z7842 u128 128),(R Z167 u8 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4662,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1837,Z5872,Z1837,Z1837⟩,⟨Z2662,(R (R (R Z7017 u44 44) u70 70) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z502,Z3718,Z502,Z502⟩,⟨Z1344,Z5010,Z1344,Z1344⟩,⟨(R u121 Z2109 121),Z6262,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2857 u120 120),Z7251,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u16 Z683 16),Z4122,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1495 u85 85),Z5180,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2362,(R (R Z6639 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7394 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3277,(R (R Z7776 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z926,Z4404,Z926,Z926⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5496,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2577,(R Z6901 u70 70),Z2577,Z2577⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3524,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1109 24),Z4726,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u37 Z1879 37),Z6006,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2694 u120 120),(R (R Z7046 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3776,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1369 27),Z5072,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2165 u108 108),(R (R Z6373 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u56 Z2880 56),(R (R Z7273 u44 44) u108 108),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4156,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1513,Z5276,Z1513,Z1513⟩,⟨Z2404,(R Z6672 u128 128),Z2404,Z2404⟩,⟨(R Z3102 u108 108),Z7541,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,(R (R Z7797 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u91 Z971 91),Z4490,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1752,Z5606,Z1752,Z1752⟩,⟨Z2593,(R Z6926 u70 70),Z2593,Z2593⟩⟩,⟨⟨Z406,Z3593,Z406,Z406⟩,⟨(R u21 Z1164 21),Z4937,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1960 37),(R Z6088 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2734 101),Z7147,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3858,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1392 91),Z5093,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2221 u108 108),Z6538,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2936 121),Z7317,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4212,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1531,Z5366,Z1531,Z1531⟩,⟨Z2432,(R (R Z6741 u44 44) u108 108),Z2432,Z2432⟩,⟨(R u121 Z3150 121),(R Z7696 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z113,Z3378,(R (R (R Z7822 u44 44) u108 108) u128 128),Z113⟩,⟨Z1013,Z4548,Z1013,Z1013⟩,⟨Z1811,Z5752,Z1811,Z1811⟩,⟨Z2646,(R Z6993 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z471,Z3653,Z471,Z471⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4959,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u101 Z1999 101),Z6196,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7182,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z666,Z3883,Z666,Z666⟩,⟨(R u91 Z1425 91),Z5139,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),Z6581,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2952 57),Z7367,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4304,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1547,Z5416,Z1547,Z1547⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6840,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3203,Z7737,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3265,Z7759,(R u1 Z16 1)⟩,⟨Z910,Z4362,Z910,Z910⟩,⟨(R u91 Z1598 91),Z5462,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2558,Z6870,Z2558,Z2558⟩⟩,⟨⟨(R u72 Z185 72),Z3463,(R Z7850 u128 128),(R u72 Z185 72)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4672,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨Z1850,Z5962,Z1850,Z1850⟩,⟨(R u56 Z2666 56),(R (R (R (R Z7021 u44 44) u70 70) u108 108) u128 128),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z507,Z3742,Z507,Z507⟩,⟨Z1351,Z5040,Z1351,Z1351⟩,⟨Z2126,Z6269,Z2126,Z2126⟩,⟨(R u56 (R u24 Z2866 24) 56),(R Z7256 u128 128),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u16 Z687 16),Z4130,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1500,Z5197,Z1500,Z1500⟩,⟨Z2371,(R (R Z6644 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7515 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z3281 56),(R (R Z7780 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z931,Z4420,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5507,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2581,(R Z6909 u70 70),Z2581,Z2581⟩⟩,⟨⟨(R u72 Z332 72),Z3550,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1115,Z4905,Z1115,Z1115⟩,⟨(R u101 Z1894 101),(R Z6034 u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2698 u120 120),Z7064,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3786,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z5077,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2169 u108 108),Z6381,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2921 57),(R (R (R Z7277 u44 44) u108 108) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u16 Z727 16),Z4166,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1517,Z5316,Z1517,Z1517⟩,⟨Z2411,(R Z6698 u128 128),Z2411,Z2411⟩,⟨(R u57 Z3110 57),(R (R Z7549 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3343,(R (R Z7801 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),Z4512,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1761 u102 102),Z5714,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2621,(R (R Z6931 u70 70) u128 128),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z417 1),Z3603,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4945,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z1971 37),Z6138,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2753,(R (R Z7155 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z621,Z3862,Z621,Z621⟩,⟨(R u27 Z1396 27),Z5100,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2284 37),Z6550,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2940 121),Z7347,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4244,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1535,Z5373,Z1535,Z1535⟩,⟨Z2437,Z6756,Z2437,Z2437⟩,⟨Z3173,(R (R Z7713 u44 44) u108 108),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3385,(R (R (R Z7826 u44 44) u108 108) u128 128),(R u65 Z118 65)⟩,⟨Z1029,Z4572,Z1029,Z1029⟩,⟨Z1815,Z5774,Z1815,Z1815⟩,⟨Z2650,(R Z6998 u70 70),Z2650,Z2650⟩⟩,⟨⟨Z480,Z3670,Z480,Z480⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4964,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6207 u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 Z2811 56),Z7207,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z671,Z4054,Z671,Z671⟩,⟨(R u91 Z1429 91),Z5146,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,(R (R Z6603 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u57 Z2956 57),(R Z7376 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z830,Z4316,Z830,Z830⟩,⟨Z1551,Z5424,Z1551,Z1551⟩,⟨(R u57 Z2490 57),(R Z6847 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3207 u128 128),(R (R Z7741 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u56 Z3269 56),(R Z7765 u128 128),(R u65 Z20 65)⟩,⟨Z916,Z4372,Z916,Z916⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5467,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2563,(R Z6880 u128 128),Z2563,Z2563⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3475,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1100 21),Z4688,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1857,Z5985,Z1857,Z1857⟩,⟨Z2677,(R (R Z7030 u70 70) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z511,Z3749,Z511,Z511⟩,⟨Z1355,Z5048,Z1355,Z1355⟩,⟨Z2148,(R Z6292 u128 128),Z2148,Z2148⟩,⟨(R u56 Z2871 56),Z7262,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z691,Z4140,Z691,Z691⟩,⟨Z1504,Z5213,Z1504,Z1504⟩,⟨(R Z2379 u102 102),(R (R (R Z6650 u44 44) u108 108) u128 128),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3074,Z7525,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z7785,(R u1 Z36 1)⟩,⟨Z935,Z4444,Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5550,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2585,(R Z6913 u70 70),Z2585,Z2585⟩⟩,⟨⟨Z352,Z3568,Z352,Z352⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4912,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1898 101),(R Z6062 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7121 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u16 Z570 16),Z3829,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1383 91),Z5082,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2195 u44 44),(R Z6400 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2928 57),(R Z7286 u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z739,Z4182,Z739,Z739⟩,⟨Z1522,Z5321,Z1522,Z1522⟩,⟨Z2416,(R Z6717 u70 70),Z2416,Z2416⟩,⟨(R u121 Z3132 121),(R Z7556 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3353,(R Z7807 u128 128),(R Z87 u70 70)⟩,⟨(R u24 Z990 24),Z4526,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1773,Z5724,Z1773,Z1773⟩,⟨Z2630,(R Z6955 u70 70),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z437 65),Z3633,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1203 24),Z4950,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z1985 101),Z6146,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u56 Z2768 56),Z7163,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z640 u5 5),Z3873,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1401 27),Z5116,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2294 37),Z6562,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2944 121),Z7354,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4258,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1539,Z5381,Z1539,Z1539⟩,⟨(R u16 Z2444 16),(R Z6763 u128 128),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3180,(R (R (R Z7717 u44 44) u108 108) u128 128),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,(R (R Z7830 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z1036 u88 88),Z4586,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,Z5782,Z1821,Z1821⟩,⟨(R u56 Z2654 56),(R Z7005 u70 70),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z485,Z3694,Z485,Z485⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4980,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2058 u102 102) u120 120),Z6221,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨Z2845,Z7239,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z675 16),Z4072,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u21 Z1455 21),Z5154,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2351 u38 38),Z6614,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2976 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4326,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z5440,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),Z6854,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3211,(R Z7747 u128 128),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3251,(R (R Z7752 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z894,Z4342,Z894,Z894⟩,⟨(R u91 Z1585 91),Z5448,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z6859,Z2537,Z2537⟩⟩,⟨⟨(R Z163 u8 8),Z3437,(R Z7839 u128 128),(R Z163 u8 8)⟩,⟨(R u21 Z1044 21),Z4620,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1830,Z5851,Z1830,Z1830⟩,⟨(R u56 Z2659 56),(R Z7011 u70 70),(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z497,Z3708,Z497,Z497⟩,⟨Z1329,Z5005,Z1329,Z1329⟩,⟨(R u121 Z2100 121),Z6249,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2854 u120 120),Z7248,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z680,Z4094,Z680,Z680⟩,⟨Z1477,Z5175,Z1477,Z1477⟩,⟨Z2358,(R (R Z6636 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u121 Z2981 121),(R Z7387 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3274,Z7770,(R u65 Z25 65)⟩,⟨Z923,Z4394,Z923,Z923⟩,⟨(R (R Z1653 u80 80) u88 88),Z5491,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2571,(R Z6897 u70 70),Z2571,Z2571⟩⟩,⟨⟨Z300,Z3517,Z300,Z300⟩,⟨(R u24 Z1106 24),Z4708,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1867,(R (R Z6002 u44 44) u108 108),Z1867,Z1867⟩,⟨Z2688,(R (R Z7035 u70 70) u128 128),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z541 91),Z3757,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1364 27),Z5062,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2162,Z6369,Z2162,Z2162⟩,⟨(R u56 (R u24 Z2877 24) 56),Z7269,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4150,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1510,Z5258,Z1510,Z1510⟩,⟨Z2389,Z6660,Z2389,Z2389⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7538 u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3322,Z7794,(R u1 Z41 1)⟩,⟨(R u91 Z964 91),Z4468,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1735 u38 38),Z5587,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2590,(R Z6922 u70 70),Z2590,Z2590⟩⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),Z3575,(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88)⟩,⟨(R u24 Z1158 24),Z4922,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R (R Z6076 u44 44) u70 70) u108 108),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7136 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z605,Z3840,Z605,Z605⟩,⟨(R u91 Z1389 91),Z5090,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2217 u108 108),Z6513,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2933 121),(R Z7292 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z766,Z4198,Z766,Z766⟩,⟨Z1528,Z5330,Z1528,Z1528⟩,⟨Z2429,(R Z6725 u70 70),Z2429,Z2429⟩,⟨(R u121 Z3143 121),Z7691,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,(R (R Z7819 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1005,Z4542,Z1005,Z1005⟩,⟨Z1789,Z5742,Z1789,Z1789⟩,⟨Z2642,(R Z6986 u70 70),Z2642,Z2642⟩⟩,⟨⟨Z459,Z3642,Z459,Z459⟩,⟨(R u24 Z1212 24),Z4956,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z1996 101),Z6177,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2797,Z7179,Z2797,Z2797⟩⟩,⟨⟨Z648,Z3880,Z648,Z648⟩,⟨(R u91 Z1422 91),Z5131,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),Z6572,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2949 57),(R Z7361 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z790 16),Z4290,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1544,Z5405,Z1544,Z1544⟩,⟨(R u16 Z2455 16),Z6833,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3194,Z7733,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3259 u128 128),Z7756,(R u1 Z10 1)⟩,⟨Z904,Z4350,Z904,Z904⟩,⟨(R u91 Z1592 91),Z5456,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2553,(R (R Z6866 u44 44) u108 108),Z2553,Z2553⟩⟩,⟨⟨(R u72 Z172 72),Z3446,Z7843,(R u72 Z172 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4664,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1843 u44 44),Z5910,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2663,(R (R (R Z7018 u44 44) u70 70) u108 108),Z2663,Z2663⟩⟩,⟨⟨Z504,Z3719,Z504,Z504⟩,⟨Z1345,Z5011,Z1345,Z1345⟩,⟨Z2112,(R (R Z6266 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u56 (R u24 Z2863 24) 56),Z7253,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u16 Z684 16),Z4124,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1496,Z5190,Z1496,Z1496⟩,⟨Z2365,(R (R Z6640 u44 44) u108 108),Z2365,Z2365⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7395,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u56 Z3278 56),(R (R Z7777 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z927,Z4410,Z927,Z927⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5497,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2578,(R Z6906 u70 70),Z2578,Z2578⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3525,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1111 24),Z4728,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u37 Z1880 37),Z6009,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2695 u120 120),Z7049,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3780,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1374 27),Z5073,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2166 u108 108),(R (R Z6374 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2914 57),(R (R Z7274 u44 44) u108 108),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,⟨Z1514,Z5313,Z1514,Z1514⟩,⟨Z2406,Z6673,Z2406,Z2406⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7546 u44 44) u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R (R Z7798 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u91 Z973 91),Z4502,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1753,Z5616,Z1753,Z1753⟩,⟨Z2594,(R Z6927 u70 70),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z408 1),Z3598,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,Z4938,Z1193,Z1193⟩,⟨(R u37 Z1962 37),(R (R Z6098 u70 70) u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2738 101),(R (R Z7152 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3859,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1393 91),Z5095,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,(R (R Z6542 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 Z2937 121),(R Z7319 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4216,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1532,Z5370,Z1532,Z1532⟩,⟨Z2433,Z6748,Z2433,Z2433⟩,⟨Z3155,(R (R Z7698 u44 44) u108 108),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3380,(R (R Z7823 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1018,Z4550,Z1018,Z1018⟩,⟨Z1812,Z5758,Z1812,Z1812⟩,⟨Z2647,(R (R (R Z6994 u44 44) u70 70) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z472,Z3656,Z472,Z472⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4960,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u101 Z2000 101),Z6201,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2804 u102 102),Z7183,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z668,Z3915,Z668,Z668⟩,⟨(R u91 Z1426 91),Z5141,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),Z6585,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2953 57),(R (R Z7370 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4308,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1548,Z5417,Z1548,Z1548⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6841 u44 44) u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3204,Z7738,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 Z3266 56),Z7760,(R u1 Z17 1)⟩,⟨Z911,Z4364,Z911,Z911⟩,⟨Z1603,Z5463,Z1603,Z1603⟩,⟨Z2560,Z6872,Z2560,Z2560⟩⟩,⟨⟨(R u72 Z186 72),Z3469,(R Z7851 u128 128),(R u72 Z186 72)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4682,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨Z1851,Z5965,Z1851,Z1851⟩,⟨Z2667,(R Z7023 u70 70),Z2667,Z2667⟩⟩,⟨⟨Z508,Z3743,Z508,Z508⟩,⟨Z1352,Z5041,Z1352,Z1352⟩,⟨Z2134,Z6277,Z2134,Z2134⟩,⟨(R u56 Z2867 56),(R (R Z7258 u44 44) u108 108),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z688,Z4131,Z688,Z688⟩,⟨Z1501,Z5209,Z1501,Z1501⟩,⟨Z2374,(R (R Z6646 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7522,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u56 Z3282 56),(R (R (R Z7781 u44 44) u108 108) u128 128),(R u65 Z33 65)⟩,⟨Z932,Z4428,Z932,Z932⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5508,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2582,(R (R (R Z6910 u44 44) u70 70) u108 108),Z2582,Z2582⟩⟩,⟨⟨(R u72 Z334 72),Z3563,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1139,Z4906,Z1139,Z1139⟩,⟨(R u101 Z1895 101),(R Z6040 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2699 u120 120),(R Z7067 u128 128),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3789,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z5078,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,Z6385,Z2170,Z2170⟩,⟨(R u57 Z2924 57),Z7279,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4168,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1518,Z5317,Z1518,Z1518⟩,⟨Z2412,(R Z6700 u128 128),Z2412,Z2412⟩,⟨(R u57 Z3112 57),(R (R Z7550 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3349,(R (R (R Z7802 u44 44) u108 108) u128 128),(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z4516,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1762,Z5715,Z1762,Z1762⟩,⟨Z2623,(R Z6949 u70 70),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z424 1),Z3613,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4946,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z1972 37),(R (R Z6141 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2758,(R (R Z7156 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨Z628,Z3863,Z628,Z628⟩,⟨(R u27 Z1397 27),Z5101,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),Z6554,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2941 121),Z7349,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z776,Z4248,Z776,Z776⟩,⟨Z1536,Z5376,Z1536,Z1536⟩,⟨Z2438,(R (R Z6757 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3174,(R (R Z7714 u44 44) u108 108),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3386,(R (R Z7827 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1030,Z4578,Z1030,Z1030⟩,⟨Z1817,Z5776,Z1817,Z1817⟩,⟨Z2651,(R (R Z7000 u70 70) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z481,Z3689,Z481,Z481⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4965,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u72 Z2044 72),(R (R Z6208 u44 44) u108 108),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u56 Z2813 56),(R (R Z7208 u44 44) u108 108),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u16 Z672 16),Z4062,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1430 91),Z5147,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,(R (R Z6604 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u121 Z2973 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4320,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1552,Z5431,Z1552,Z1552⟩,⟨(R u57 Z2493 57),Z6848,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3208 u128 128),Z7742,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3270,Z7766,(R u65 Z21 65)⟩,⟨Z918,Z4380,Z918,Z918⟩,⟨(R u24 Z1621 24),Z5471,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2564,(R Z6882 u128 128),Z2564,Z2564⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3489,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1101 21),Z4690,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1860,Z5986,Z1860,Z1860⟩,⟨Z2681,(R Z7031 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u27 Z518 27),Z3750,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1356,Z5054,Z1356,Z1356⟩,⟨Z2150,Z6357,Z2150,Z2150⟩,⟨(R u56 (R u24 Z2872 24) 56),(R Z7264 u128 128),(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨Z703,Z4142,Z703,Z703⟩,⟨Z1505,Z5215,Z1505,Z1505⟩,⟨(R Z2380 u102 102),(R (R (R Z6651 u44 44) u108 108) u128 128),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3075 u44 44),Z7526,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R Z7786 u128 128),(R u1 Z37 1)⟩,⟨(R u27 Z941 27),Z4446,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5569,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2586,(R Z6914 u70 70),Z2586,Z2586⟩⟩,⟨⟨(R u72 Z386 72),Z3569,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1148,Z4914,Z1148,Z1148⟩,⟨(R u101 Z1899 101),(R Z6070 u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2712 37),(R Z7127 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u16 Z576 16),Z3830,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1384 91),Z5083,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2196,Z6497,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z7287,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z750,Z4184,Z750,Z750⟩,⟨Z1524,Z5322,Z1524,Z1524⟩,⟨Z2418,(R Z6721 u70 70),Z2418,Z2418⟩,⟨(R u121 Z3136 121),(R Z7560 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z88,Z3355,Z7808,Z88⟩,⟨(R u24 Z995 24),Z4528,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1774,Z5735,Z1774,Z1774⟩,⟨Z2632,(R Z6956 u70 70),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z441 65),Z3635,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4952,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u101 Z1986 101),Z6150,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2778 u38 38),Z7168,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z642 u5 5),Z3874,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1402 27),Z5120,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2296 37),Z6564,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2945 121),(R (R Z7355 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4260,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1540,Z5400,Z1540,Z1540⟩,⟨(R u16 Z2445 16),(R (R Z6772 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3181,Z7718,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,(R (R (R Z7831 u44 44) u108 108) u128 128),(R u65 Z130 65)⟩,⟨(R Z1037 u88 88),Z4588,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,Z5786,Z1822,Z1822⟩,⟨Z2655,(R Z7006 u70 70),Z2655,Z2655⟩⟩,⟨⟨Z488,Z3696,Z488,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4991,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),Z6223,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,(R (R Z7241 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z676,Z4078,Z676,Z676⟩,⟨(R u21 Z1461 21),Z5156,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2353 u38 38),Z6616,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4328,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5441,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),(R Z6855 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3219,(R (R Z7748 u44 44) u108 108),Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3252,(R (R (R Z7753 u44 44) u108 108) u128 128),(R u1 Z6 1)⟩,⟨Z896,Z4344,Z896,Z896⟩,⟨(R u91 Z1586 91),Z5451,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,(R (R Z6863 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R Z164 u8 8),Z3441,Z7840,(R Z164 u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4644,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1831,Z5852,Z1831,Z1831⟩,⟨(R u56 Z2660 56),(R Z7012 u70 70),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z499,Z3713,Z499,Z499⟩,⟨Z1330,Z5006,Z1330,Z1330⟩,⟨(R u121 Z2102 121),Z6250,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2855 u120 120),Z7249,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z681,Z4112,Z681,Z681⟩,⟨Z1483,Z5176,Z1483,Z1483⟩,⟨Z2359,(R (R Z6637 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u121 Z2982 121),Z7388,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z3275 56),Z7772,(R u65 Z26 65)⟩,⟨Z924,Z4398,Z924,Z924⟩,⟨(R (R Z1654 u88 88) u128 128),Z5493,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2573,(R Z6898 u70 70),Z2573,Z2573⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3519,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1107 24),Z4722,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1868 u108 108),(R (R Z6004 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2689,(R (R Z7036 u70 70) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z544 91),Z3763,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1367 27),Z5065,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2163,Z6370,Z2163,Z2163⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7270,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4152,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1511,Z5261,Z1511,Z1511⟩,⟨Z2392,Z6665,Z2392,Z2392⟩,⟨(R Z3100 u128 128),(R (R Z7539 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,(R Z7795 u128 128),(R u1 Z42 1)⟩,⟨(R u91 Z967 91),Z4470,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1736,Z5596,Z1736,Z1736⟩,⟨Z2591,(R Z6924 u70 70),Z2591,Z2591⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3579,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u21 Z1160 21),Z4926,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1958,(R Z6084 u70 70),Z1958,Z1958⟩,⟨(R u101 Z2729 101),(R (R Z7138 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z612 u80 80),Z3841,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1390 91),Z5091,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2219 u108 108),Z6517,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),Z7312,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z768,Z4206,Z768,Z768⟩,⟨Z1529,Z5333,Z1529,Z1529⟩,⟨Z2430,(R Z6727 u70 70),Z2430,Z2430⟩,⟨(R u121 Z3144 121),Z7693,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,(R (R Z7820 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u24 Z1006 24),Z4544,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1799,Z5750,Z1799,Z1799⟩,⟨Z2644,(R Z6988 u70 70),Z2644,Z2644⟩⟩,⟨⟨Z462,Z3644,Z462,Z462⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4957,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u101 Z1997 101),Z6190,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7180,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z660,Z3881,Z660,Z660⟩,⟨(R u91 Z1423 91),Z5136,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),(R (R Z6574 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2950 57),(R (R Z7363 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z793 16),Z4292,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1545,Z5409,Z1545,Z1545⟩,⟨Z2463,Z6835,Z2463,Z2463⟩,⟨Z3201,(R (R Z7734 u44 44) u108 108),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3260 u128 128),Z7757,(R u1 Z11 1)⟩,⟨Z906,Z4358,Z906,Z906⟩,⟨(R u91 Z1596 91),Z5457,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2554,(R (R Z6867 u44 44) u108 108),Z2554,Z2554⟩⟩,⟨⟨Z175,Z3447,(R Z7845 u128 128),Z175⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4668,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1845,(R Z5954 u70 70),Z1845,Z1845⟩,⟨(R u56 Z2664 56),(R (R (R Z7019 u44 44) u70 70) u108 108),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z505,Z3721,Z505,Z505⟩,⟨Z1347,Z5020,Z1347,Z1347⟩,⟨Z2117,(R (R Z6267 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u56 Z2864 56),Z7254,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z685 16),Z4126,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1498 u85 85),Z5191,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2367,(R (R Z6642 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7396 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u56 Z3279 56),(R (R Z7778 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z929,Z4412,Z929,Z929⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5498,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2579,(R Z6907 u70 70),Z2579,Z2579⟩⟩,⟨⟨(R Z326 u5 5),Z3545,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1112,Z4732,Z1112,Z1112⟩,⟨(R u37 Z1885 37),(R Z6026 u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2696 u120 120),Z7057,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3783,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z5074,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2167 u108 108),(R (R Z6375 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2916 57),(R (R Z7275 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4162,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1515,Z5314,Z1515,Z1515⟩,⟨Z2408,Z6693,Z2408,Z2408⟩,⟨Z3105,(R (R Z7547 u44 44) u108 108),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3340,(R (R Z7799 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u91 Z977 91),Z4504,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1759 u102 102),Z5661,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2600,(R Z6928 u70 70),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z411 1),Z3599,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1194,Z4941,Z1194,Z1194⟩,⟨(R u37 Z1969 37),(R (R Z6100 u70 70) u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2740 101),(R (R Z7153 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3860,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1394,Z5096,Z1394,Z1394⟩,⟨(R u37 Z2278 37),(R (R Z6544 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2938 121),Z7344,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4226,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1533,Z5371,Z1533,Z1533⟩,⟨Z2434,Z6754,Z2434,Z2434⟩,⟨Z3158,(R (R Z7705 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,(R (R Z7824 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1019,Z4552,Z1019,Z1019⟩,⟨Z1813,Z5760,Z1813,Z1813⟩,⟨(R u56 Z2648 56),(R Z6995 u70 70),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z475,Z3661,Z475,Z475⟩,⟨Z1254,Z4961,Z1254,Z1254⟩,⟨Z2011,Z6202,Z2011,Z2011⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7187 u128 128),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z669,Z4050,Z669,Z669⟩,⟨(R u91 Z1427 91),Z5142,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),(R (R Z6601 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2954 57),Z7371,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4312,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1549,Z5420,Z1549,Z1549⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6844,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨(R Z3205 u128 128),Z7739,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3267,Z7763,(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z4366,Z913,Z913⟩,⟨Z1606,Z5465,Z1606,Z1606⟩,⟨Z2561,(R Z6873 u128 128),Z2561,Z2561⟩⟩,⟨⟨Z191,Z3470,Z191,Z191⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4684,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨Z1854,Z5966,Z1854,Z1854⟩,⟨Z2675,(R Z7024 u70 70),Z2675,Z2675⟩⟩,⟨⟨Z509,Z3745,Z509,Z509⟩,⟨Z1353,Z5042,Z1353,Z1353⟩,⟨Z2135,Z6281,Z2135,Z2135⟩,⟨(R u56 (R u24 Z2868 24) 56),Z7259,(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨Z689,Z4132,Z689,Z689⟩,⟨Z1502,Z5210,Z1502,Z1502⟩,⟨(R Z2376 u102 102),(R (R Z6648 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7523,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3283,Z7783,(R u65 Z34 65)⟩,⟨Z933,Z4432,Z933,Z933⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5532,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2583,(R Z6911 u70 70),Z2583,Z2583⟩⟩,⟨⟨(R u72 Z335 72),Z3564,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4910,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1896 101),(R Z6058 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2700,(R (R Z7088 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z560,Z3816,Z560,Z560⟩,⟨(R u91 Z1381 91),Z5079,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2193 u44 44),Z6393,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2925 57),Z7280,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4178,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1519,Z5318,Z1519,Z1519⟩,⟨Z2414,(R Z6712 u128 128),Z2414,Z2414⟩,⟨(R u57 Z3118 57),(R (R (R Z7551 u44 44) u108 108) u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,Z7804,(R u65 Z70 65)⟩,⟨Z985,Z4520,Z985,Z985⟩,⟨(R Z1763 u102 102),Z5716,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2626,(R (R (R Z6952 u44 44) u70 70) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z429,Z3620,Z429,Z429⟩,⟨(R (R Z1198 u85 85) u88 88),Z4947,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u37 Z1973 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2764 56),(R (R (R Z7157 u44 44) u108 108) u128 128),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z630,Z3866,Z630,Z630⟩,⟨(R u27 Z1398 27),Z5104,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2290 37),Z6556,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2942 121),Z7350,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4254,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1537,Z5377,Z1537,Z1537⟩,⟨(R u16 Z2439 16),Z6759,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3178,(R (R Z7715 u44 44) u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,(R (R Z7828 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1031,Z4580,Z1031,Z1031⟩,⟨Z1818,Z5778,Z1818,Z1818⟩,⟨(R u56 Z2652 56),(R (R (R Z7002 u44 44) u70 70) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z482,Z3690,Z482,Z482⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4968,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u72 Z2046 72),Z6209,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u56 Z2815 56),(R Z7214 u128 128),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u16 Z673 16),Z4064,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1446,Z5150,Z1446,Z1446⟩,⟨Z2348,Z6605,Z2348,Z2348⟩,⟨(R u121 Z2974 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4322,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1554 27),Z5432,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2497 57),(R (R Z6849 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3209,Z7743,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3271,(R Z7767 u128 128),(R u65 Z22 65)⟩,⟨Z920,Z4382,Z920,Z920⟩,⟨(R u16 Z1622 16),Z5472,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2567,(R Z6883 u128 128),Z2567,Z2567⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3491,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1102 21),Z4692,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1863,Z5990,Z1863,Z1863⟩,⟨Z2682,(R Z7032 u70 70),Z2682,Z2682⟩⟩,⟨⟨(R u27 Z520 27),Z3752,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1357,Z5055,Z1357,Z1357⟩,⟨Z2152,Z6362,Z2152,Z2152⟩,⟨(R u56 (R u24 Z2874 24) 56),(R (R Z7265 u44 44) u108 108),(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨Z704,Z4144,Z704,Z704⟩,⟨Z1506,Z5216,Z1506,Z1506⟩,⟨(R Z2381 u102 102),(R (R (R Z6652 u44 44) u108 108) u128 128),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3076 u44 44),Z7528,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z7788,(R u1 Z38 1)⟩,⟨(R u27 Z944 27),Z4448,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨Z2587,(R Z6915 u70 70),Z2587,Z2587⟩⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z3570,(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4915,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1901 101),(R (R (R Z6073 u44 44) u70 70) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2714 37),(R (R Z7130 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u16 Z582 16),Z3833,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1385 91),Z5085,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,(R (R Z6505 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u121 Z2930 121),(R Z7289 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z761,Z4186,Z761,Z761⟩,⟨Z1525,Z5324,Z1525,Z1525⟩,⟨Z2420,(R Z6722 u70 70),Z2420,Z2420⟩,⟨(R u121 Z3137 121),Z7564,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,(R Z7811 u128 128),(R u1 Z89 1)⟩,⟨(R u24 Z1000 24),Z4530,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1786,Z5736,Z1786,Z1786⟩,⟨Z2636,(R (R Z6958 u70 70) u128 128),Z2636,Z2636⟩⟩,⟨⟨(R u65 Z447 65),Z3637,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1206 24),Z4953,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z1987 101),Z6152,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2784,(R Z7169 u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z643 u5 5),Z3875,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1403 27),Z5125,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),(R Z6566 u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2946,Z7356,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),Z4264,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1541,Z5401,Z1541,Z1541⟩,⟨Z2449,(R Z6778 u128 128),Z2449,Z2449⟩,⟨Z3183,Z7719,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z141,Z3417,(R (R (R Z7832 u44 44) u108 108) u128 128),Z141⟩,⟨(R Z1038 u88 88),Z4596,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1824,Z5787,Z1824,Z1824⟩,⟨Z2656,(R (R Z7008 u70 70) u128 128),Z2656,Z2656⟩⟩,⟨⟨Z491,Z3701,Z491,Z491⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5002,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2086,Z6225,Z2086,Z2086⟩,⟨Z2850,Z7242,Z2850,Z2850⟩⟩,⟨⟨Z677,Z4080,Z677,Z677⟩,⟨(R u21 Z1467 21),Z5165,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2354 u38 38),Z6618,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2978 121),(R (R (R Z7382 u44 44) u108 108) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4334,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),Z5442,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2525 121),(R (R Z6856 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3232,(R (R Z7749 u44 44) u108 108),Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3257,Z7754,(R u1 Z7 1)⟩,⟨Z898,Z4346,Z898,Z898⟩,⟨(R u91 Z1590 91),Z5452,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,(R (R Z6864 u44 44) u108 108),Z2547,Z2547⟩⟩,⟨⟨(R Z166 u8 8),Z3443,(R Z7841 u128 128),(R Z166 u8 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4652,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1834,Z5854,Z1834,Z1834⟩,⟨Z2661,(R (R (R Z7016 u44 44) u70 70) u108 108),Z2661,Z2661⟩⟩,⟨⟨Z501,Z3716,Z501,Z501⟩,⟨Z1331,Z5009,Z1331,Z1331⟩,⟨(R u121 Z2106 121),Z6261,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2856 u120 120),(R (R Z7250 u44 44) u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u16 Z682 16),Z4116,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1494 u85 85),Z5177,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2361,(R (R Z6638 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7392,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3276,(R Z7775 u128 128),(R u65 Z27 65)⟩,⟨Z925,Z4400,Z925,Z925⟩,⟨(R (R Z1655 u80 80) u128 128),Z5494,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2574,(R (R Z6900 u70 70) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3521,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1108 24),Z4724,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1870 u108 108),Z6005,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2693,Z7037,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z546 91),Z3775,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1368 27),Z5066,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2164 u108 108),Z6372,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u56 (R u24 Z2879 24) 56),(R (R Z7272 u44 44) u108 108),(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4154,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1512,Z5265,Z1512,Z1512⟩,⟨Z2401,(R Z6670 u128 128),Z2401,Z2401⟩,⟨(R (R Z3101 u108 108) u128 128),Z7540,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R Z7796 u128 128),(R u1 Z43 1)⟩,⟨(R u91 Z970 91),Z4472,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1737 u38 38),Z5599,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2592,(R (R (R Z6925 u44 44) u70 70) u108 108),Z2592,Z2592⟩⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),Z3589,(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88)⟩,⟨(R u21 Z1162 21),Z4930,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1959 37),(R Z6086 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2732 101),(R (R Z7145 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3854,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1391 91),Z5092,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2220 u108 108),Z6525,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7313 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z770,Z4210,Z770,Z770⟩,⟨Z1530,Z5363,Z1530,Z1530⟩,⟨Z2431,(R (R Z6730 u70 70) u128 128),Z2431,Z2431⟩,⟨(R u121 Z3149 121),Z7695,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3376,(R (R Z7821 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u24 Z1008 24),Z4546,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1808,Z5751,Z1808,Z1808⟩,⟨Z2645,(R Z6992 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z463,Z3645,Z463,Z463⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4958,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u101 Z1998 101),Z6194,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7181 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z665,Z3882,Z665,Z665⟩,⟨(R u91 Z1424 91),Z5138,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),(R (R Z6576 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2951 57),Z7364,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z796 16),Z4296,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1546,Z5415,Z1546,Z1546⟩,⟨(R (R Z2482 u108 108) u128 128),Z6839,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3202,Z7735,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3262 u128 128),(R Z7758 u128 128),(R u1 Z15 1)⟩,⟨Z908,Z4360,Z908,Z908⟩,⟨(R u91 Z1597 91),Z5461,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2557,(R (R (R Z6868 u44 44) u108 108) u128 128),Z2557,Z2557⟩⟩,⟨⟨(R u72 Z184 72),Z3449,Z7846,(R u72 Z184 72)⟩,⟨Z1095,Z4670,Z1095,Z1095⟩,⟨Z1848,Z5961,Z1848,Z1848⟩,⟨(R u56 Z2665 56),(R (R (R Z7020 u44 44) u70 70) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z506,Z3724,Z506,Z506⟩,⟨Z1350,Z5028,Z1350,Z1350⟩,⟨Z2122,(R (R Z6268 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u56 Z2865 56),Z7255,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u16 Z686 16),Z4128,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R Z1499 u85 85),Z5192,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2368,(R (R Z6643 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7512,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3280,(R (R Z7779 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z930,Z4416,Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5506,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2580,(R Z6908 u70 70),Z2580,Z2580⟩⟩,⟨⟨(R u72 Z331 72),Z3546,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1114,Z4904,Z1114,Z1114⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6028 u128 128),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2697,(R (R Z7061 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z555 91),Z3784,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z5075,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2168,Z6377,Z2168,Z2168⟩,⟨(R u57 Z2918 57),(R (R Z7276 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4164,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1516,Z5315,Z1516,Z1516⟩,⟨Z2409,Z6696,Z2409,Z2409⟩,⟨(R u57 Z3106 57),(R (R Z7548 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,(R (R Z7800 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u91 Z979 91),Z4506,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1760 u102 102),Z5671,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2616,(R Z6929 u70 70),Z2616,Z2616⟩⟩,⟨⟨(R u1 Z415 1),Z3602,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4942,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1970 37),Z6130,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2748 u85 85),(R (R Z7154 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨(R u27 Z1395 27),Z5099,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2281 37),Z6546,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2939 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4230,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1534,Z5372,Z1534,Z1534⟩,⟨Z2435,Z6755,Z2435,Z2435⟩,⟨Z3172,(R (R Z7712 u44 44) u108 108),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3384,(R (R Z7825 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1025,Z4568,Z1025,Z1025⟩,⟨Z1814,Z5773,Z1814,Z1814⟩,⟨Z2649,(R Z6997 u70 70),Z2649,Z2649⟩⟩,⟨⟨Z478,Z3663,Z478,Z478⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4963,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u56 Z2028 56),(R (R Z6206 u44 44) u108 108),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨Z2806,Z7205,Z2806,Z2806⟩⟩,⟨⟨Z670,Z4052,Z670,Z670⟩,⟨(R u91 Z1428 91),Z5145,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,(R (R Z6602 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u57 Z2955 57),Z7373,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4314,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1550,Z5421,Z1550,Z1550⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6846,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨(R Z3206 u128 128),(R Z7740 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3268,Z7764,(R u65 Z19 65)⟩,⟨Z914,Z4368,Z914,Z914⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5466,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2562,(R Z6877 u128 128),Z2562,Z2562⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3472,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4686,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨Z1856,Z5973,Z1856,Z1856⟩,⟨Z2676,(R Z7027 u70 70),Z2676,Z2676⟩⟩,⟨⟨Z510,Z3746,Z510,Z510⟩,⟨Z1354,Z5044,Z1354,Z1354⟩,⟨(R Z2140 u44 44),Z6283,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7261,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨Z690,Z4134,Z690,Z690⟩,⟨Z1503,Z5212,Z1503,Z1503⟩,⟨(R Z2377 u102 102),(R (R (R Z6649 u44 44) u108 108) u128 128),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3052,(R (R Z7524 u44 44) u108 108),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z3284 56),Z7784,Z35⟩,⟨Z934,Z4436,Z934,Z934⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5535,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2584,(R Z6912 u70 70),Z2584,Z2584⟩⟩,⟨⟨(R u72 Z336 72),Z3566,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4911,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1897 101),(R Z6060 u70 70),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2703 37),(R Z7094 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,⟨(R u91 Z1382 91),Z5081,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2194 u44 44),(R Z6398 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2926 57),(R Z7282 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4180,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1521,Z5320,Z1521,Z1521⟩,⟨Z2415,(R Z6714 u70 70),Z2415,Z2415⟩,⟨(R u57 Z3123 57),Z7554,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,Z7806,(R u65 Z71 65)⟩,⟨Z989,Z4524,Z989,Z989⟩,⟨Z1765,Z5722,Z1765,Z1765⟩,⟨Z2627,(R Z6953 u70 70),Z2627,Z2627⟩⟩,⟨⟨(R u65 Z434 65),Z3632,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1202 24),Z4949,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u37 Z1974 37),(R (R Z6143 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2766 56),Z7159,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z639 u5 5),Z3868,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1400 27),Z5115,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),Z6558,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2943 121),(R Z7352 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4256,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1538,Z5379,Z1538,Z1538⟩,⟨Z2443,Z6760,Z2443,Z2443⟩,⟨Z3179,(R (R Z7716 u44 44) u108 108),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3403,(R (R (R Z7829 u44 44) u108 108) u128 128),(R u65 Z127 65)⟩,⟨Z1035,Z4584,Z1035,Z1035⟩,⟨Z1819,Z5780,Z1819,Z1819⟩,⟨(R u56 Z2653 56),(R Z7003 u70 70),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z484,Z3691,Z484,Z484⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4969,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u72 Z2055 72),Z6217,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2843,Z7238,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z674 16),Z4068,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1447,Z5151,Z1447,Z1447⟩,⟨(R Z2350 u38 38),Z6610,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4324,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1560 27),Z5433,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),Z6852,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3210 u128 128),Z7744,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z3272 56),(R Z7768 u128 128),(R u65 Z23 65)⟩,⟨Z921,Z4384,Z921,Z921⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5475,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2568,(R Z6885 u70 70),Z2568,Z2568⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3495,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1103 21),Z4700,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1865 u108 108),Z5992,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2683,(R (R Z7033 u70 70) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u27 Z522 27),Z3754,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1358,Z5056,Z1358,Z1358⟩,⟨Z2160,Z6364,Z2160,Z2160⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7266,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨Z707,Z4146,Z707,Z707⟩,⟨Z1507,Z5221,Z1507,Z1507⟩,⟨Z2382,Z6657,Z2382,Z2382⟩,⟨(R Z3077 u44 44),(R Z7530 u128 128),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z7792,(R u1 Z39 1)⟩,⟨(R u27 Z945 27),Z4460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,Z5571,Z1726,Z1726⟩,⟨Z2588,(R (R Z6916 u70 70) u128 128),Z2588,Z2588⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u80 80),Z3572,(R (R u72 (R Z401 u70 70) 72) u80 80),(R (R u72 (R Z401 u70 70) 72) u80 80)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4918,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z1902 101),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7133,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z589 u44 44),Z3835,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1387 91),Z5087,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2211,Z6509,Z2211,Z2211⟩,⟨(R u121 Z2931 121),Z7290,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z764,Z4188,Z764,Z764⟩,⟨Z1526,Z5325,Z1526,Z1526⟩,⟨Z2421,(R Z6723 u70 70),Z2421,Z2421⟩,⟨(R u121 Z3138 121),(R Z7566 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,(R Z7814 u128 128),(R u1 Z92 1)⟩,⟨(R u24 Z1001 24),Z4532,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1787,Z5737,Z1787,Z1787⟩,⟨Z2639,(R Z6982 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z450 65),Z3639,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4954,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u101 Z1988 101),Z6154,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2786,Z7177,Z2786,Z2786⟩⟩,⟨⟨(R Z644 u5 5),Z3876,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1404 27),Z5127,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),(R Z6568 u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2947 57),Z7359,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z787 16),Z4272,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1542,Z5402,Z1542,Z1542⟩,⟨(R u16 Z2450 16),(R (R Z6799 u44 44) u108 108),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3192,Z7721,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z161,Z3432,Z7837,Z161⟩,⟨(R Z1040 u88 88),Z4612,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1825,Z5788,Z1825,Z1825⟩,⟨Z2657,(R (R (R Z7009 u44 44) u70 70) u108 108),Z2657,Z2657⟩⟩,⟨⟨Z492,Z3706,Z492,Z492⟩,⟨Z1307,Z5003,Z1307,Z1307⟩,⟨(R u121 Z2093 121),(R Z6231 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2852,Z7244,Z2852,Z2852⟩⟩,⟨⟨Z678,Z4084,Z678,Z678⟩,⟨Z1470,Z5171,Z1470,Z1470⟩,⟨(R Z2355 u38 38),(R (R Z6630 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2979 121),Z7384,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4336,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1580 91),Z5443,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z6857,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3233,(R (R Z7750 u44 44) u108 108),Z3233,Z3233⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35917 ok35917)
