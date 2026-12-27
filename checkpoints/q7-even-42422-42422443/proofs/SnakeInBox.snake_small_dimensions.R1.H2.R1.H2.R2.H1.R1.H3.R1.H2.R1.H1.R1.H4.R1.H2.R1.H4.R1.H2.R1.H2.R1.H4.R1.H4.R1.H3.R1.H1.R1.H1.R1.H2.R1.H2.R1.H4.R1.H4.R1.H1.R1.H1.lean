import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s37493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 57349) (lf 57349)) (node (lf 105014166282383) (lf 123157785346106) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120705081) (lf 5682263784414951669772) (lf 8120705081) (lf 8120705081)) (lf 15101239497)) (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 882803942382665736) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592315) (lf 107761669537806) (lf 4362592315) (lf 4362592315)) (lf 13208400238163494748198)) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1342130966965370914) (lf 1112496870838009888) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8412634141899923931268) (lf 7674638256163890004000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175194289)) (node (node (lf 32437673615379) (lf 94568200896536) (lf 32437673615379) (lf 32437673615379)) (node (lf 97318524526761) (lf 5239505895649074839560) (lf 97318524526761) (lf 97318524526761)) (lf 5436465167) (lf 16846250171))) (node (node (node (lf 1138823) (lf 3293467) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 131956697071716) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 6936696424625011425292) (lf 105016045559963) (lf 105016045559963)) (lf 191323345518676)) (node (node (lf 1155211) (lf 3178833) (lf 1155211) (lf 1155211)) (node (lf 11745435815) (lf 792710508217499660) (lf 11745435815) (lf 11745435815)) (node (lf 17114325167) (lf 7231844334202947633172) (lf 17114325167) (lf 17114325167)) (lf 15369576617)) (node (node (lf 7822230220957885309060) (lf 13087473688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 846773498580074636) (lf 936838887815667748) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535120453701) (lf 7231970443788607258660) (lf 44535120453701) (lf 44535120453701)) (lf 2023651)) (node (node (lf 33537319477275) (lf 109961632350236) (lf 33537319477275) (lf 33537319477275)) (node (lf 1482931) (lf 6493920521460625080328) (lf 1482931) (lf 1482931)) (lf 12396716473473078771784) (lf 1148555360443678910))) (node (node (node (lf 2483200005) (lf 3506473) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453079196) (lf 7084360458003596869660) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738221977645) (lf 103363488743436) (lf 35738221977645) (lf 35738221977645)) (lf 6510223393)) (node (node (lf 1216014783430647814) (lf 3162463) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 10920724719606218145828) (lf 9529876494) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953575613) (lf 8781532965983954173972) (lf 12953575613) (lf 12953575613)) (lf 1957999)) (node (node (lf 7895918115861830975622) (lf 13087801408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449600047) (lf 882808889044140092) (lf 7449600047) (lf 7449600047)) (node (lf 14027399365) (lf 114361021104176) (lf 14027399365) (lf 14027399365)) (lf 7852564565)) (node (node (lf 4093878293) (lf 123156577386536) (lf 4093878293) (lf 4093878293)) (node (lf 134702859460757) (lf 7305631303900850290696) (lf 134702859460757) (lf 134702859460757)) (lf 14698586323) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 55528088969251) (lf 7084387492795500675124) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665309) (lf 84671925010446) (lf 103916399665309) (lf 103916399665309)) (lf 1603345245797105732)) (node (node (lf 82814444134824463330082835) (lf 3309935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879653513) (lf 16577101844) (lf 11879653513) (lf 11879653513)) (node (lf 581699) (lf 8781442897289941483546) (lf 581699) (lf 581699)) (lf 140203907735759)) (node (node (lf 10268893321) (lf 878300893853155356) (lf 10268893321) (lf 10268893321)) (node (lf 1071961176664227982) (lf 936857579513495603) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925325) (lf 130855172161606) (lf 1925325) (lf 1925325)) (lf 1693419988264583224)) (node (node (lf 846764701413179532) (lf 102266258800686) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 2023609) (lf 7674728314962298044424) (lf 2023609) (lf 2023609)) (lf 14295802005) (lf 3178765)))) (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (node (lf 720663361889681550) (lf 138551351017536) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12953526453) (lf 6936642381429482881036) (lf 12953526453) (lf 12953526453)) (lf 123159665344712)) (node (node (lf 9740205143286557491204) (lf 3162439) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229502117) (lf 1112497968739041288) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341807) (lf 8781587005880947834894) (lf 4228341807) (lf 4228341807)) (lf 16040911015)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288702989) (lf 10737836064) (lf 3288702989) (lf 3288702989)) (node (lf 56630687899719) (lf 7674728328156437577760) (lf 56630687899719) (lf 56630687899719)) (lf 1974481)) (node (node (lf 87421711769747) (lf 105563317338136) (lf 87421711769747) (lf 87421711769747)) (node (lf 106114751766697) (lf 7231754255613330292744) (lf 106114751766697) (lf 106114751766697)) (lf 909391) (lf 8389566525))) (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919820312) (lf 16912449656) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9224227824150620029082) (lf 87970325725196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 191323345420316)) (node (node (lf 147336437276676) (lf 3293521) (lf 147336437276676) (lf 147336437276676)) (node (lf 15503515811) (lf 882782500765073420) (lf 15503515811) (lf 15503515811)) (node (lf 35738356162593) (lf 7231862348601457147924) (lf 35738356162593) (lf 35738356162593)) (lf 1080990369708572840)) (node (node (lf 2080563219) (lf 13087604776) (lf 2080563219) (lf 2080563219)) (node (lf 103365704188044) (lf 16577232932) (lf 103365704188044) (lf 103365704188044)) (node (lf 1477220814650114056) (lf 8781532974780047196196) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1859795)) (node (node (lf 1946378261) (lf 92369580261406) (lf 1946378261) (lf 1946378261)) (node (lf 1482805) (lf 81372987424776) (lf 1482805) (lf 1482805)) (lf 1513271053890756680) (lf 17114734817))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 7379562406379015110684) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311917) (lf 108861046964236) (lf 68723839311917) (lf 68723839311917)) (lf 1843361)) (node (node (lf 113811198697607) (lf 3342687) (lf 113811198697607) (lf 113811198697607)) (node (lf 11342766245) (lf 720657307662549012) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171377) (lf 8781587009179482718228) (lf 106115557171377) (lf 106115557171377)) (lf 69826572574823)) (node (node (lf 18143619751945) (lf 15033524320) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524477583) (lf 12617932860) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490495625) (lf 8781532987974186729532) (lf 13490495625) (lf 13490495625)) (lf 16980549813)) (node (node (lf 103914654638235) (lf 138549740404776) (lf 103914654638235) (lf 103914654638235)) (node (lf 9002857885867424759956) (lf 6936714436824497684488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8043744303020015894674) (lf 3260675))) (node (node (node (lf 4764917767) (lf 3440955) (lf 4764917767) (lf 4764917767)) (node (lf 55528894308389) (lf 8855464099248444571744) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138605) (lf 7231844330904412749838) (lf 106115557138605) (lf 106115557138605)) (lf 15369789637)) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 3959808045) (lf 882803943590625306) (lf 3959808045) (lf 3959808045)) (node (lf 1859779) (lf 8781532969282489057306) (lf 1859779) (lf 1859779)) (lf 9372026984762366017710)) (node (node (lf 101715094446217) (lf 878300894926897196) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416622121) (lf 13288529990) (lf 35737416622121) (lf 35737416622121)) (lf 1925327) (lf 8389615723)) (node (node (lf 2214846491) (lf 131953073193006) (lf 2214846491) (lf 2214846491)) (node (lf 1564839) (lf 8781541966586139164680) (lf 1564839) (lf 1564839)) (lf 1761367) (lf 3293453)))) (node (node (node (node (lf 548883) (lf 3408153) (lf 548883) (lf 548883)) (node (lf 855771350710796430) (lf 131954818023496) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953526425) (lf 5903651734897633214476) (lf 12953526425) (lf 12953526425)) (lf 123159531028632)) (node (node (lf 92919001325703) (lf 3375433) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412490009117514285188) (lf 12013600776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 6936669407425293664276) (lf 12953575611) (lf 12953575611)) (lf 9076870067985174806694)) (node (node (lf 117108257235077) (lf 3416479) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538393350181) (lf 792723702357032996) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 108862389141536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958563)) (node (node (lf 6862900449933387776138) (lf 10201530392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1080969475564880044) (lf 5460875831733246869512) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 16040730831) (lf 139105000128700))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 123705863954589) (lf 6420178592157042720796) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738222026781) (lf 7674584201973245181964) (lf 35738222026781) (lf 35738222026781)) (lf 8523620383)) (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (node (lf 1384489) (lf 891789700019830796) (lf 1384489) (lf 1384489)) (node (lf 96716463925156082222497824) (lf 7231916391796985692180) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1925227)) (node (node (lf 10671562903) (lf 11677491246) (lf 10671562903) (lf 10671562903)) (node (lf 4228259887) (lf 936845484885434416) (lf 4228259887) (lf 4228259887)) (node (lf 110514274869385) (lf 8781587017975575740452) (lf 110514274869385) (lf 110514274869385)) (lf 2007157)) (node (node (lf 18143888187405) (lf 131951999451166) (lf 18143888187405) (lf 18143888187405)) (node (lf 93089501971846011145191444) (lf 7231817306008113594376) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1080978823360118984) (lf 16980385985))) (node (node (node (lf 11074117765) (lf 3178801) (lf 11074117765) (lf 11074117765)) (node (lf 811043) (lf 783720901215895596) (lf 811043) (lf 811043)) (node (lf 68723570810909) (lf 5682263785514463297550) (lf 68723570810909) (lf 68723570810909)) (lf 7181492323)) (node (node (lf 927837191354310794) (lf 3457381) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 101716705222821) (lf 846775146168942612) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953559217) (lf 7231844337501482516506) (lf 12953559217) (lf 12953559217)) (lf 61030076833839)) (node (node (lf 10330428900450345598996) (lf 15436636262) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 131403519221903) (lf 1112497972765573188) (lf 131403519221903) (lf 131403519221903)) (node (lf 1646729) (lf 7674737355146901635140) (lf 1646729) (lf 1646729)) (lf 991351)) (node (node (lf 88521223348365) (lf 105564659515436) (lf 88521223348365) (lf 88521223348365)) (node (lf 466983) (lf 8781388844198808289288) (lf 466983) (lf 466983)) (lf 7852433477) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 806221308240166920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 6936714440123032567822) (lf 139100905971885) (lf 139100905971885)) (lf 16443547813)) (node (node (lf 29138736029715) (lf 3424627) (lf 29138736029715) (lf 29138736029715)) (node (lf 7181131821) (lf 12013748250) (lf 7181131821) (lf 7181131821)) (node (lf 11953940565910847266882) (lf 8781587012478017601562) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 9372022478413690945710)) (node (node (lf 10805780617) (lf 107213927415852) (lf 10805780617) (lf 10805780617)) (node (lf 62125695672361) (lf 13959618640) (lf 62125695672361) (lf 62125695672361)) (lf 8634058124478226382986) (lf 8255266875)) (node (node (lf 4228128799) (lf 109963242962996) (lf 4228128799) (lf 4228128799)) (node (lf 2023591) (lf 5460875833932270125068) (lf 2023591) (lf 2023591)) (lf 14430134471) (lf 3244303)))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 1138821) (lf 1138821)) (node (lf 35736342749209) (lf 131955757547606) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228358203) (lf 7674539165976971395084) (lf 4228358203) (lf 4228358203)) (lf 8389402709)) (node (node (lf 900812293645844612) (lf 3244363) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154452519) (lf 806225706555179020) (lf 3154452519) (lf 3154452519)) (node (lf 12819325103) (lf 8781343814799604269076) (lf 12819325103) (lf 12819325103)) (lf 16175128745)) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915728511141) (lf 882795694904606756) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486430125394151096454) (lf 130852622024736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056437)) (node (node (lf 8043618172539877081226) (lf 94568469331996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 434227) (lf 8781289765007005958152) (lf 434227) (lf 434227)) (lf 16040714383) (lf 17114816751))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 6862963500321660567580) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 7674638245168773726220) (lf 68723570860085) (lf 68723570860085)) (lf 12913288357932064948254)) (node (node (lf 918828892453707914) (lf 3244381) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339370061861) (lf 16577036300) (lf 31339370061861) (lf 31339370061861)) (node (lf 11806208975238511067168) (lf 7231970434992514236436) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 876643)) (node (node (lf 14429642899) (lf 12483387450) (lf 14429642899) (lf 14429642899)) (node (lf 61027123601455) (lf 16577331248) (lf 61027123601455) (lf 61027123601455)) (node (lf 1646791) (lf 107763951239216) (lf 1646791) (lf 1646791)) (lf 8121131061)) (node (node (lf 2214830093) (lf 98967321215016) (lf 2214830093) (lf 2214830093)) (node (lf 103916265447589) (lf 6051252706886319079432) (lf 103916265447589) (lf 103916265447589)) (lf 5839167571) (lf 139654889996480))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 1017911383462019235) (lf 7084387488397454164012) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557187765) (lf 7674512145478718750734) (lf 106115557187765) (lf 106115557187765)) (lf 8634112179769926238370)) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (node (lf 12416524453) (lf 936830091722645524) (lf 12416524453) (lf 12416524453)) (node (lf 12953526433) (lf 90170288537626) (lf 12953526433) (lf 12953526433)) (lf 110621361578709332567638062)) (node (node (lf 84122774184073) (lf 16913031292) (lf 84122774184073) (lf 84122774184073)) (node (lf 1071961176731410598) (lf 13154803780) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 181426532761666) (lf 8781587035567761784900) (lf 181426532761666) (lf 181426532761666)) (lf 2089207)) (node (node (lf 720662262378037388) (lf 131952938975276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1515699) (lf 8781442887394336833544) (lf 1515699) (lf 1515699)) (lf 14295916741) (lf 3211529))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 95119098552483) (lf 806234502379896840) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808194401697948) (lf 96766553096206) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1892455)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (node (lf 1342104577880981538) (lf 846775146974248992) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 125907840311429) (lf 7231862355198526914592) (lf 125907840311429) (lf 125907840311429)) (lf 202317723713584)) (node (node (lf 1269787) (lf 1008916274136809539) (lf 1269787) (lf 1269787)) (node (lf 11216124826914795126824) (lf 15972810803) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1695823) (lf 16980598971)) (node (node (lf 88521357615255) (lf 131953475846196) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639449) (lf 7305550241306580729868) (lf 3825639449) (lf 3825639449)) (lf 14430150857) (lf 3391763))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 87421577519247) (lf 12483231802) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825541145) (lf 5903624713299868942348) (lf 3825541145) (lf 3825541145)) (lf 15101239449)) (node (node (lf 22541666164743) (lf 3260741) (lf 22541666164743) (lf 22541666164743)) (node (lf 95119098552453) (lf 1112496869227397128) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 7674737325460087685134) (lf 4362592303) (lf 4362592303)) (lf 16040911075)) (node (node (lf 83418980840616371656237074) (lf 3473785) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1417261) (lf 891800691847618592) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 96767761055776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175194321)) (node (node (lf 1270031589472165906) (lf 95667712540696) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 106114751783085) (lf 5903588682303826657288) (lf 106114751783085) (lf 106114751783085)) (lf 647239) (lf 16846119099))) (node (node (node (lf 1204359) (lf 3326235) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 15301804132) (lf 53330676293661) (lf 53330676293661)) (node (lf 138001394393243) (lf 7231844329804901122060) (lf 138001394393243) (lf 138001394393243)) (lf 191321466372124)) (node (node (lf 1171595) (lf 3211601) (lf 1171595) (lf 1171595)) (node (lf 11342766215) (lf 1112485874379390988) (lf 11342766215) (lf 11342766215)) (node (lf 17114325151) (lf 7305631310497920057364) (lf 17114325151) (lf 17114325151)) (lf 16174882985)) (node (node (lf 1677910035) (lf 10469531676) (lf 1677910035) (lf 1677910035)) (node (lf 103365905588388) (lf 11006271524) (lf 103365905588388) (lf 103365905588388)) (node (lf 40136939708425) (lf 103365099356196) (lf 40136939708425) (lf 40136939708425)) (lf 2056419)) (node (node (lf 2214830107) (lf 123155772080156) (lf 2214830107) (lf 2214830107)) (node (lf 1532083) (lf 6936642379230459625480) (lf 1532083) (lf 1532083)) (lf 1513262256791076936) (lf 17114833137))) (node (node (node (lf 4630683653) (lf 3522857) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453079192) (lf 8264952078723155656732) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738221977629) (lf 7674728317161321299980) (lf 35738221977629) (lf 35738221977629)) (lf 6510223393)) (node (node (lf 1216014783430770703) (lf 3211615) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 10920724719606218145800) (lf 12013649934) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115691323553) (lf 7674737328758622568468) (lf 106115691323553) (lf 106115691323553)) (lf 62129856929895)) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (node (lf 7449468943) (lf 891816092325429308) (lf 7449468943) (lf 7449468943)) (node (lf 114912455598217) (lf 8781587024572645507120) (lf 114912455598217) (lf 114912455598217)) (lf 7852564533)) (node (node (lf 4093878285) (lf 125355600674856) (lf 4093878285) (lf 4093878285)) (node (lf 134702322458773) (lf 7674566185375712411656) (lf 134702322458773) (lf 134702322458773)) (lf 14295916691) (lf 3195139))) (node (node (node (lf 4764803079) (lf 3473719) (lf 4764803079) (lf 4764803079)) (node (lf 55528894275619) (lf 8855446060660679245876) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399599773) (lf 6051252710184853962766) (lf 103916399599773) (lf 103916399599773)) (lf 1603345245797105700)) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 12416524425) (lf 806234503587856410) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 103364428267546) (lf 1614019) (lf 1614019)) (lf 140203907735727)) (node (node (lf 88520954912905) (lf 954870333855924252) (lf 88520954912905) (lf 88520954912905)) (node (lf 1450033) (lf 1112503470458011718) (lf 1450033) (lf 1450033)) (node (lf 1679499) (lf 130855843250256) (lf 1679499) (lf 1679499)) (lf 206716307161144)) (node (node (lf 1302559) (lf 105564793733166) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 107761266884616) (lf 1564851) (lf 1564851)) (lf 16443416725) (lf 3195149)))) (node (node (node (node (lf 286727) (lf 3326229) (lf 286727) (lf 286727)) (node (lf 855771900802187414) (lf 123158724870216) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12416622761) (lf 7231790286609372577804) (lf 12416622761) (lf 12416622761)) (lf 123159665344664)) (node (node (lf 9740205152082650513412) (lf 3211591) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 125906229436549) (lf 936823494652878856) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228341791) (lf 130851414065166) (lf 4228341791) (lf 4228341791)) (lf 15503777959)) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009381) (lf 12013797408) (lf 4094009381) (lf 4094009381)) (node (lf 47833655336967) (lf 107762877497376) (lf 47833655336967) (lf 47833655336967)) (lf 1974449)) (node (node (lf 102815008792731) (lf 109961363914776) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 7674476113383164837896) (lf 864788446912544936) (lf 864788446912544936)) (lf 647183) (lf 1711436586065756220))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 10625756967207516225564) (lf 6198808653873847435288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1548349) (lf 6493992581253686394892) (lf 1548349) (lf 1548349)) (lf 1567320846488993820)) (node (node (lf 147337511018500) (lf 3342673) (lf 147337511018500) (lf 147337511018500)) (node (lf 11745419399) (lf 1112496869495832588) (lf 11745419399) (lf 11745419399)) (node (lf 35738222010401) (lf 7305649324896429572116) (lf 35738222010401) (lf 35738222010401)) (lf 126459139653800)) (node (node (lf 5838659603) (lf 11543863340) (lf 5838659603) (lf 5838659603)) (node (lf 846773498580074636) (lf 882802288551682096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1477224663142154248) (lf 7674737337554715590692) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 1859763)) (node (node (lf 33537051025421) (lf 95668115193886) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538930286629) (lf 8781316786604770230280) (lf 33538930286629) (lf 33538930286629)) (lf 132506252353737) (lf 17114734785))) (node (node (node (lf 11074084997) (lf 3260715) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 8265006121918684200988) (lf 303139) (lf 303139)) (node (lf 68723839311901) (lf 114358605185036) (lf 68723839311901) (lf 68723839311901)) (lf 15101206689)) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318121824393) (lf 738671706172063764) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 130851816718356) (lf 106115557171361) (lf 106115557171361)) (lf 62129856897071)) (node (node (lf 31337759285257) (lf 15033172035) (lf 31337759285257) (lf 31337759285257)) (node (lf 131403519221927) (lf 12617441340) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712329) (lf 108864268189756) (lf 1712329) (lf 1712329)) (lf 16443547861)) (node (node (lf 86322065875085) (lf 95669054717996) (lf 86322065875085) (lf 86322065875085)) (node (lf 9002839869819446395028) (lf 7231862342004387381256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1744981) (lf 3318163))) (node (node (node (lf 4765048839) (lf 3195197) (lf 4765048839) (lf 4765048839)) (node (lf 55528894341157) (lf 1080987063925211232) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138589) (lf 7305631307199385174030) (lf 106115557138589) (lf 106115557138589)) (lf 15369789605)) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7181033517) (lf 891797393312735258) (lf 7181033517) (lf 7181033517)) (node (lf 1613893) (lf 7674737332057157451802) (lf 1613893) (lf 1613893)) (lf 8855513644349823500462)) (node (node (lf 10268876937) (lf 878304193461829676) (lf 10268876937) (lf 10268876937)) (node (lf 62125695688745) (lf 16577511494) (lf 62125695688745) (lf 62125695688745)) (lf 1794243) (lf 8389615675)) (node (node (lf 2214846487) (lf 11677925422) (lf 2214846487) (lf 2214846487)) (node (lf 1564823) (lf 114358336749576) (lf 1564823) (lf 1564823)) (lf 5839151175) (lf 3326221)))) (node (node (node (node (lf 548899) (lf 3473689) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 13422755912) (lf 1318945) (lf 1318945)) (node (lf 12416524441) (lf 6493947545257412608012) (lf 12416524441) (lf 12416524441)) (lf 14698569883)) (node (node (lf 92919001325701) (lf 3490121) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412526037914533249156) (lf 9127780360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 7231817312605183361044) (lf 12953575599) (lf 12953575599)) (lf 16175128805)) (node (node (lf 117110136316053) (lf 3441021) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941055082509) (lf 846775147242684452) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 8781541979780278698016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1007715)) (node (node (lf 8043492070650799079562) (lf 138548666662936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1080969475564880040) (lf 7231763262812585050120) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 14027448463) (lf 2089087))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 8855148809891132719132) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311931) (lf 90169349013516) (lf 68723839311931) (lf 68723839311931)) (lf 1576329145255379022)) (node (node (lf 774704907278172292) (lf 3490135) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26940786663461) (lf 9395658764) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779568176) (lf 7305703368091958116372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449960547)) (node (node (lf 10268893319) (lf 13087653934) (lf 10268893319) (lf 10268893319)) (node (lf 3288719375) (lf 11811577904) (lf 3288719375) (lf 3288719375)) (node (lf 14027399367) (lf 130852890460196) (lf 14027399367) (lf 14027399367)) (lf 8389599349)) (node (node (lf 33537319477269) (lf 138549069316126) (lf 33537319477269) (lf 33537319477269)) (node (lf 93091568025198314593337380) (lf 7674539163777948139528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1080987069898670284) (lf 16175079617))) (node (node (node (lf 13221601413) (lf 3211569) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 6862999537914772619308) (lf 11208532131) (lf 11208532131)) (node (lf 95507501207548606221221916) (lf 6051198666989325418510) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 15504023779)) (node (node (lf 7600842271574514024582) (lf 3539301) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318121808009) (lf 882803943187972116) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953559201) (lf 7674566195271317061658) (lf 12953559201) (lf 12953559201)) (lf 69826438324271)) (node (node (lf 10330428896601853558792) (lf 16107044931) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131403384938639) (lf 936856486645727300) (lf 131403384938639) (lf 131403384938639)) (node (lf 647235) (lf 108864805060676) (lf 647235) (lf 647235)) (lf 1040503)) (node (node (lf 103914654638229) (lf 109962706092076) (lf 103914654638229) (lf 103914654638229)) (node (lf 466967) (lf 7231916385199915925512) (lf 466967) (lf 466967)) (lf 5704818709) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 806225706286743560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100905971869) (lf 7231862345302922264590) (lf 139100905971869) (lf 139100905971869)) (lf 15369543845)) (node (node (lf 46730922074131) (lf 3473779) (lf 46730922074131) (lf 46730922074131)) (node (lf 7181033507) (lf 806234503990509600) (lf 7181033507) (lf 7181033507)) (node (lf 11953868501719538221060) (lf 130852219371546) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1974385)) (node (node (lf 12416458905) (lf 1008901980485607470) (lf 12416458905) (lf 12416458905)) (node (lf 62126769446957) (lf 16577593424) (lf 62126769446957) (lf 62126769446957)) (lf 14027432133) (lf 17114833147)) (node (node (lf 2080595983) (lf 116560312827956) (lf 2080595983) (lf 2080595983)) (node (lf 9076653869361316282518) (lf 5903597691702104670220) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 14430036119) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (node (lf 4094124059) (lf 84671790792716) (lf 4094124059) (lf 4094124059)) (lf 6510256157)) (node (node (lf 7379454317793297612932) (lf 3260747) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6912548903) (lf 806234502648332300) (lf 6912548903) (lf 6912548903)) (node (lf 12819325087) (lf 6051252713483388846100) (lf 12819325087) (lf 12819325087)) (lf 15503794345)) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318390243469) (lf 1112496871106445348) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 7231916400593078714404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007251)) (node (node (lf 1286173) (lf 98966515908636) (lf 1286173) (lf 1286173)) (node (lf 483379) (lf 5682263782215928414216) (lf 483379) (lf 483379)) (lf 1712209) (lf 17114816703))) (node (node (node (lf 1409392645) (lf 3375401) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745649816) (lf 7084324429206577840156) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 33539064438813) (lf 96766418878476) (lf 33539064438813) (lf 33539064438813)) (lf 1843297)) (node (node (lf 7527046286980775231620) (lf 3277149) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26940786647049) (lf 1071955127001006092) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208974138999439392) (lf 103364025614356) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1007723)) (node (node (lf 10671546503) (lf 12482797626) (lf 10671546503) (lf 10671546503)) (node (lf 61026184060943) (lf 1112519961656279088) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 8781532981377116962864) (lf 13490512009) (lf 13490512009)) (lf 8389566565)) (node (node (lf 4093911069) (lf 102265856147496) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447573) (lf 6493974564656153624584) (lf 103916265447573) (lf 103916265447573)) (lf 5704933395) (lf 1144052859925168320))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 837764096744439852) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 81373390077966) (lf 106115557187757) (lf 106115557187757)) (lf 1876069)) (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (node (lf 11342749833) (lf 9932529684) (lf 11342749833) (lf 11342749833)) (node (lf 12953460897) (lf 8781388854094412939290) (lf 12953460897) (lf 12953460897)) (lf 110621361578709332299202606)) (node (node (lf 10268893333) (lf 17047249022) (lf 10268893333) (lf 10268893333)) (node (lf 1071953480082833550) (lf 13154312260) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695949) (lf 130855037943876) (lf 1695949) (lf 1695949)) (lf 2023655)) (node (node (lf 846764701413228692) (lf 11543707692) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564857) (lf 7305757404690416893960) (lf 1564857) (lf 1564857)) (lf 14295916693) (lf 3227913))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 99517145063587) (lf 1112479277041090568) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401632412) (lf 8781442890692871716878) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 61029808365639)) (node (node (lf 46731190542357) (lf 3375481) (lf 46731190542357) (lf 46731190542357)) (node (lf 1342130966160048162) (lf 882793492458659872) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 125908377182341) (lf 7674584212968361459744) (lf 125908377182341) (lf 125908377182341)) (lf 202317723467824)) (node (node (lf 17044376608787) (lf 125357412778084) (lf 17044376608787) (lf 17044376608787)) (node (lf 11216124835161333678124) (lf 15973376110) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 5436465223) (lf 17114816747)) (node (node (lf 88521357615247) (lf 12080578612) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639541) (lf 7674485122781442850828) (lf 8120639541) (lf 8120639541)) (lf 14430150809) (lf 3424531))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 286725) (lf 286725)) (node (lf 105014032031887) (lf 123158187999296) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639529) (lf 6051198665889813790732) (lf 8120639529) (lf 8120639529)) (lf 14295834777)) (node (node (lf 40134926082057) (lf 3293509) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692598437) (lf 891787497708085256) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 108861181181966) (lf 4362592287) (lf 4362592287)) (lf 15504007367)) (node (node (lf 83418980840616371454885892) (lf 3506553) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703013) (lf 936836688792412192) (lf 3288703013) (lf 3288703013)) (node (lf 8412670172895966150788) (lf 7231970441589584003104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175194289)) (node (node (lf 1270046982769180699) (lf 98966247473176) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 132503030849709) (lf 6051162634893771505672) (lf 132503030849709) (lf 132503030849709)) (lf 7449731143) (lf 9372081034554964132026))) (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 131956831289446) (lf 53330676293657) (lf 53330676293657)) (node (lf 855787295844221082) (lf 7305631306099873546252) (lf 855787295844221082) (lf 855787295844221082)) (lf 1567320846488993820)) (node (node (lf 1269899) (lf 3244369) (lf 1269899) (lf 1269899)) (node (lf 15503532199) (lf 882782497342382092) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 7674566191972782178324) (lf 1581121) (lf 1581121)) (lf 131956832239816)) (node (node (lf 2080579607) (lf 13087506460) (lf 2080579607) (lf 2080579607)) (node (lf 96768634421388) (lf 12013830180) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535120453641) (lf 7674728330355460833316) (lf 44535120453641) (lf 44535120453641)) (lf 2056403)) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466531) (lf 7231790284410349322248) (lf 1466531) (lf 1466531)) (lf 1513271052884099144) (lf 17114833121))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (node (lf 1008911880453062808) (lf 810733702887145500) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723839311925) (lf 107761535320076) (lf 68723839311925) (lf 68723839311925)) (lf 1843409)) (node (node (lf 9961593105864873598982) (lf 3277151) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 97318121824421) (lf 9530433550) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575601) (lf 108861583835156) (lf 12953575601) (lf 12953575601)) (lf 69826572574827)) (node (node (lf 18143619768341) (lf 14228676692) (lf 18143619768341) (lf 18143619768341)) (node (lf 61026049777679) (lf 936852081955274803) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646789) (lf 130853695766576) (lf 1646789) (lf 1646789)) (lf 16980549861)) (node (node (lf 88521223397525) (lf 131952670539816) (lf 88521223397525) (lf 88521223397525)) (node (lf 6936804533563976614036) (lf 87970057289736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14698602707) (lf 3227907))) (node (node (node (lf 1543626759) (lf 3522871) (lf 1543626759) (lf 1543626759)) (node (lf 29140078370853) (lf 8265042170506912530496) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 6493974567954688507918) (lf 139100906021037) (lf 139100906021037)) (lf 1603336999258325028)) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (node (lf 6789194545579406164104) (lf 792718200235491354) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 7674728324857902694426) (lf 1630403) (lf 1630403)) (lf 140203773452463)) (node (node (lf 101715631349909) (lf 1008892084880957468) (lf 101715631349909) (lf 101715631349909)) (node (lf 26941189365801) (lf 13288128563) (lf 26941189365801) (lf 26941189365801)) (lf 1695939) (lf 2056315)) (node (node (lf 18144022454295) (lf 109962840309806) (lf 18144022454295) (lf 18144022454295)) (node (lf 1466535) (lf 8781532959386884407304) (lf 1466535) (lf 1466535)) (lf 134704470204565) (lf 3244301)))) (node (node (node (node (lf 548871) (lf 3227927) (lf 548871) (lf 548871)) (node (lf 855771900802187406) (lf 125357748158536) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12416622745) (lf 7674512144379207122956) (lf 12416622745) (lf 12416622745)) (lf 117661972889752)) (node (node (lf 9740205152083657170950) (lf 3227975) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6641602578041397330052) (lf 1112503466297262088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 5903651739295679725588) (lf 4228243487) (lf 4228243487)) (lf 131407143526599)) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020201997) (lf 10738393120) (lf 3020201997) (lf 3020201997)) (node (lf 98531217821735768226848834) (lf 8781532972581023940640) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16174948529)) (node (node (lf 120407194837147) (lf 123155503644696) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497320616) (lf 76974940848136) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 7449731087) (lf 16980598973))) (node (node (node (lf 1597603) (lf 3293473) (lf 1597603) (lf 1597603)) (node (lf 10625756967207516225560) (lf 8264843990133075312664) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222026805) (lf 7231862344203410636812) (lf 35738222026805) (lf 35738222026805)) (lf 8523620439)) (node (node (lf 147337511141389) (lf 3342675) (lf 147337511141389) (lf 147337511141389)) (node (lf 15503581351) (lf 891789696731340812) (lf 15503581351) (lf 15503581351)) (node (lf 35738221944865) (lf 7674584206371291693076) (lf 35738221944865) (lf 35738221944865)) (lf 131956832010408)) (node (node (lf 5838725143) (lf 11543273516) (lf 5838725143) (lf 5838725143)) (node (lf 1433647) (lf 882802291974373424) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 108862657576996) (lf 13490512069) (lf 13490512069)) (lf 1728691)) (node (node (lf 1946378253) (lf 98966650126366) (lf 1946378253) (lf 1946378253)) (node (lf 31339638464533) (lf 6493947543058389352456) (lf 31339638464533) (lf 31339638464533)) (lf 8855446076609906966728) (lf 17114603713))) (node (node (node (lf 13221568645) (lf 3309867) (lf 13221568645) (lf 13221568645)) (node (lf 6644080675) (lf 8855301932278463594524) (lf 6644080675) (lf 6644080675)) (node (lf 33538661785629) (lf 8781587004781436207116) (lf 33538661785629) (lf 33538661785629)) (lf 6913040483)) (node (node (lf 927828394254614662) (lf 3375461) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879653543) (lf 806234503185203220) (lf 11879653543) (lf 11879653543)) (node (lf 12953559225) (lf 6051252716781923729434) (lf 12953559225) (lf 12953559225)) (lf 69826572574767)) (node (node (lf 31338296188937) (lf 15033983072) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015240155279) (lf 16577429564) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027399305) (lf 114361826410556) (lf 14027399305) (lf 14027399305)) (lf 16443547829)) (node (node (lf 103914386186389) (lf 98967589650476) (lf 103914386186389) (lf 103914386186389)) (node (lf 9002857884217955877012) (lf 7674584199774221926408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 5704933445) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3277117) (lf 9597689991) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 135803645329459) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557073053) (lf 7674566188674247294990) (lf 106115557073053) (lf 106115557073053)) (lf 125909316706469)) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 3959791651) (lf 891811142845382682) (lf 3959791651) (lf 3959791651)) (node (lf 55531042054213) (lf 108861986488346) (lf 55531042054213) (lf 55531042054213)) (lf 9372026984762365821102)) (node (node (lf 12416393365) (lf 1026927928967725100) (lf 12416393365) (lf 12416393365)) (node (lf 62126769446959) (lf 13959299123) (lf 62126769446959) (lf 62126769446959)) (lf 1925315) (lf 8523833451)) (node (node (lf 34636831121423) (lf 102266661453876) (lf 34636831121423) (lf 34636831121423)) (node (lf 2023615) (lf 8781587002582412951560) (lf 2023615) (lf 2023615)) (lf 5839052823) (lf 3162383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022470681) (lf 139651399532616) (lf 18144022470681) (lf 18144022470681)) (node (lf 864792845361676440) (lf 6936669403027247153164) (lf 864792845361676440) (lf 864792845361676440)) (lf 16846119067)) (node (node (lf 756688309476966532) (lf 3162443) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526040113556504708) (lf 16577003528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 7674539170375017906196) (lf 12953575583) (lf 12953575583)) (lf 15504023753)) (node (node (lf 117110136348821) (lf 3473789) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538393350157) (lf 882795691481915428) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489772093634) (lf 114359947362336) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 111830139851395718072385586)) (node (node (lf 8043618172539944263818) (lf 139648178307096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1080969475564863656) (lf 7305550239107557474312) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 16040714439) (lf 8523833455))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893785) (lf 7379454319987958022172) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504365) (lf 7231916387398939181068) (lf 33539064504365) (lf 33539064504365)) (lf 1576312651909808158)) (node (node (lf 918820095354028164) (lf 3178845) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 22542605918217) (lf 12013633548) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568160) (lf 7674638249566820237332) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8255299691)) (node (node (lf 14429659287) (lf 12080734260) (lf 14429659287) (lf 14429659287)) (node (lf 7449485359) (lf 12013928496) (lf 7449485359) (lf 7449485359)) (node (lf 14027399367) (lf 103365904662576) (lf 14027399367) (lf 14027399367)) (lf 8121131109)) (node (node (lf 2214830101) (lf 94569274638376) (lf 2214830101) (lf 2214830101)) (node (lf 93091568025198314593337364) (lf 84671522357256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1080987069898670280) (lf 139654890127584))) (node (node (node (lf 11074183301) (lf 3309873) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 7084360466799689891884) (lf 15235063971) (lf 15235063971)) (node (lf 95509714830349899919687724) (lf 6493920524759159963662) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 15369789603)) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 11879653541) (lf 891794094777851924) (lf 11879653541) (lf 11879653541)) (node (lf 106115288670369) (lf 87971265249306) (lf 106115288670369) (lf 106115288670369)) (lf 69826438291503)) (node (node (lf 10330428900450345582600) (lf 16107724912) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 131404458745999) (lf 1112503470323793988) (lf 131404458745999) (lf 131404458745999)) (node (lf 876623) (lf 8781541999571487998020) (lf 876623) (lf 876623)) (lf 974951)) (node (node (lf 103914654638221) (lf 123156845821996) (lf 103914654638221) (lf 103914654638221)) (node (lf 516135) (lf 7674638242969750470664) (lf 516135) (lf 516135)) (lf 7852433429) (lf 3383707))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 806229004821676040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 7674584203072756809742) (lf 139100905906333) (lf 139100905906333)) (lf 134705543946405)) (node (node (lf 46731190509587) (lf 3506547) (lf 46731190509587) (lf 46731190509587)) (node (lf 7181131823) (lf 792721498770374688) (lf 7181131823) (lf 7181131823)) (node (lf 11953940559313576148996) (lf 6493992592248802672672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129856716849)) (node (node (lf 12416393353) (lf 107214464286772) (lf 12416393353) (lf 12416393353)) (node (lf 62126769446953) (lf 1071971072536854608) (lf 62126769446953) (lf 62126769446953)) (lf 14027432077) (lf 16980599019)) (node (node (lf 2080563215) (lf 123157382692916) (lf 2080563215) (lf 2080563215)) (node (lf 1515577) (lf 6493893502061884063756) (lf 1515577) (lf 1515577)) (lf 1108003719927611542) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 131956428636256) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341787) (lf 6051252709085342334988) (lf 4228341787) (lf 4228341787)) (lf 8389402653)) (node (node (lf 900812294652502150) (lf 3293515) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 6912598055) (lf 1112479277309526028) (lf 6912598055) (lf 6912598055)) (node (lf 17114325179) (lf 6493974571253223391252) (lf 17114325179) (lf 17114325179)) (lf 16175112393)) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915728511117) (lf 891802890870874148) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466157489704943750) (lf 7674638258362913259556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007219)) (node (node (lf 18143888236565) (lf 102265050841116) (lf 18143888236565) (lf 18143888236565)) (node (lf 417827) (lf 5903624711100845686792) (lf 417827) (lf 417827)) (lf 62127843434569) (lf 17114718399))) (node (node (node (lf 2483134469) (lf 3408169) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837821505688) (lf 7379472334386467536924) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723570860077) (lf 8781442889593360089100) (lf 68723570860077) (lf 68723570860077)) (lf 794705)) (node (node (lf 1171471) (lf 3293533) (lf 1171471) (lf 1171471)) (node (lf 31338833158153) (lf 806234502782550030) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691421873) (lf 7674728321559367811092) (lf 106115691421873) (lf 106115691421873)) (lf 16040943843)) (node (node (lf 14429708439) (lf 13087752250) (lf 14429708439) (lf 14429708439)) (node (lf 3154436111) (lf 882808885621522483) (lf 3154436111) (lf 3154436111)) (node (lf 13490512009) (lf 7674737344151785357360) (lf 13490512009) (lf 13490512009)) (lf 8389566549)) (node (node (lf 33537050976269) (lf 105564391079976) (lf 33537050976269) (lf 33537050976269)) (node (lf 101716973625493) (lf 6936696422425988169736) (lf 101716973625493) (lf 101716973625493)) (lf 12470386349580669698066) (lf 139654084690112))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1006706695) (lf 1006706695)) (node (lf 24741763391523) (lf 8265042160611307880494) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557187741) (lf 6493947546356924235790) (lf 106115557187741) (lf 106115557187741)) (lf 55531981545509)) (node (node (lf 1812127763) (lf 3539303) (lf 1812127763) (lf 1812127763)) (node (lf 101716705222793) (lf 12013699092) (lf 101716705222793) (lf 101716705222793)) (node (lf 7121298999747529801888) (lf 7231916395095520575514) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203907735787)) (node (node (lf 88520954929289) (lf 878287699444989976) (lf 88520954929289) (lf 88520954929289)) (node (lf 1071961176731410574) (lf 16577495108) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1679555) (lf 114362497499206) (lf 1679555) (lf 1679555)) (lf 2023639)) (node (node (lf 846764701413228684) (lf 138550008840236) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515687) (lf 103363220307976) (lf 1515687) (lf 1515687)) (lf 117112149942421) (lf 3260681))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499043) (lf 846775145363636232) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298010295745849426076) (lf 7231970431693979353102) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 61029808136231)) (node (node (lf 46732801155093) (lf 3408249) (lf 46732801155093) (lf 46732801155093)) (node (lf 1342130966965370924) (lf 882803943993278496) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8412670172896167502018) (lf 90170691190816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974511)) (node (node (lf 32437673631771) (lf 85772107743256) (lf 32437673631771) (lf 32437673631771)) (node (lf 11216124835161333678120) (lf 15972884590) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 663631) (lf 17114816731)) (node (node (lf 105014166282395) (lf 138550545711156) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543145) (lf 78074720927756) (lf 4362543145) (lf 4362543145)) (lf 15101255833) (lf 3473683))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 7010483411371519295630) (lf 125357211287616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8120639513) (lf 6493920523659648335884) (lf 8120639513) (lf 8120639513)) (lf 15101141145)) (node (node (lf 9740061028098481635332) (lf 3342661) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125906229469349) (lf 891811141637423112) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523358271) (lf 114358739402766) (lf 8523358271) (lf 8523358271)) (lf 16040911047)) (node (node (lf 83418980840616371656237060) (lf 3539321) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4094042157) (lf 936847139521822752) (lf 4094042157) (lf 4094042157)) (node (lf 1630279) (lf 103364830920736) (lf 1630279) (lf 1630279)) (lf 132507191877809)) (node (node (lf 1270046982634954770) (lf 102264782405656) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 106114751783081) (lf 6493884492663606050824) (lf 106114751783081) (lf 106114751783081)) (lf 5302181903) (lf 2072701))) (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652056) (lf 16107110512) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1126004373065261234) (lf 7674566187574735667212) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 191323345518620)) (node (node (lf 1155085) (lf 3260753) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 882803942651101196) (lf 11745419427) (lf 11745419427)) (node (lf 35738356260913) (lf 87970862596116) (lf 35738356260913) (lf 35738356260913)) (lf 131956832239784)) (node (node (lf 5838675991) (lf 13087522846) (lf 5838675991) (lf 5838675991)) (node (lf 103365905588364) (lf 11006828580) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535120437257) (lf 107763145932836) (lf 44535120437257) (lf 44535120437257)) (lf 2056371)) (node (node (lf 33537051025429) (lf 10469965852) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466515) (lf 7674512142180183867400) (lf 1466515) (lf 1466515)) (lf 1513271053890756686) (lf 17114833089))) (node (node (node (lf 9463472261) (lf 3195179) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 7084387479601361141788) (lf 1335331) (lf 1335331)) (node (lf 35738221912093) (lf 7674737324360576057356) (lf 35738221912093) (lf 35738221912093)) (lf 15101206689)) (node (node (lf 96217938911367) (lf 3318163) (lf 96217938911367) (lf 96217938911367)) (node (lf 92919941079177) (lf 16577052686) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575585) (lf 114359142055956) (lf 12953575585) (lf 12953575585)) (lf 62129856929839)) (node (node (lf 18143619768329) (lf 14362894422) (lf 18143619768329) (lf 18143619768329)) (node (lf 61027123585039) (lf 12616958003) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490495625) (lf 107764756545596) (lf 13490495625) (lf 13490495625)) (lf 16980549845)) (node (node (lf 88521223397517) (lf 11275272232) (lf 88521223397517) (lf 88521223397517)) (node (lf 9002857885867424759972) (lf 8781370829800298774536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14430134419) (lf 3252619))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 55528357437477) (lf 8855446071655795523656) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021021) (lf 6936696425724523053070) (lf 139100906021021) (lf 139100906021021)) (lf 1603345245796859940)) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (node (lf 3154485283) (lf 792718204798894106) (lf 3154485283) (lf 3154485283)) (node (lf 1728707) (lf 107762474844186) (lf 1728707) (lf 1728707)) (lf 9372026984762366017742)) (node (node (lf 10805780629) (lf 878296495940796446) (lf 10805780629) (lf 10805780629)) (node (lf 62125695688749) (lf 13289021510) (lf 62125695688749) (lf 62125695688749)) (lf 1794255) (lf 8523849851)) (node (node (lf 18144022454287) (lf 125356003328046) (lf 18144022454287) (lf 18144022454287)) (node (lf 1466519) (lf 108860778528776) (lf 1466519) (lf 1466519)) (lf 1098995421161226388) (lf 3260685)))) (node (node (node (node (lf 286739) (lf 3375385) (lf 286739) (lf 286739)) (node (lf 855771900802154638) (lf 126457259802696) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12953526441) (lf 81373255860236) (lf 12953526441) (lf 12953526441)) (lf 123159665246360)) (node (node (lf 9740205152083657170948) (lf 3342663) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8412526040113757855906) (lf 9127223304) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 6493947549655459119124) (lf 8523341871) (lf 8523341871)) (lf 131407143297191)) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009357) (lf 16577200160) (lf 4094009357) (lf 4094009357)) (node (lf 98530627489893313900199942) (lf 7674737335355692335136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16174948529)) (node (node (lf 102815008776339) (lf 131951596797976) (lf 102815008776339) (lf 102815008776339)) (node (lf 1080961229026328744) (lf 8781280757807751200776) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14027448519) (lf 16980549821))) (node (node (node (lf 7158066364012550996100) (lf 3326241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756967207516209176) (lf 7379472332187444281368) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026797) (lf 7305649320498383061004) (lf 35738222026797) (lf 35738222026797)) (lf 6510272543)) (node (node (lf 1206988891270258692) (lf 3391829) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8486285992611741450374) (lf 891811141905858572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35737953509409) (lf 90169885884436) (lf 35737953509409) (lf 35737953509409)) (lf 131956697792680)) (node (node (lf 84023517438318590189256710) (lf 13087637548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719399) (lf 891809487940640816) (lf 3288719399) (lf 3288719399)) (node (lf 13490512069) (lf 114360215797796) (lf 13490512069) (lf 13490512069)) (lf 9224480056518695862450)) (node (node (lf 4093878299) (lf 102265185058846) (lf 4093878299) (lf 4093878299)) (node (lf 33538661720085) (lf 6936669400828223897608) (lf 33538661720085) (lf 33538661720085)) (lf 1008921229322191048) (lf 16980517089))) (node (node (node (lf 10000375941) (lf 3326251) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 7379472335485979164702) (lf 319523) (lf 319523)) (node (lf 68723570810925) (lf 130851279847436) (lf 68723570810925) (lf 68723570810925)) (lf 7181475939)) (node (node (lf 927837190347636870) (lf 3391845) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11342766217) (lf 792714901700608020) (lf 11342766217) (lf 11342766217)) (node (lf 106115557105825) (lf 6936696432321592819738) (lf 106115557105825) (lf 106115557105825)) (lf 69826438324327)) (node (node (lf 10330320810210796666888) (lf 15302418532) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 131404458762415) (lf 891820490371940420) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027399305) (lf 130854501072956) (lf 14027399305) (lf 14027399305)) (lf 16443416757)) (node (node (lf 103914386186381) (lf 102266124582956) (lf 103914386186381) (lf 103914386186381)) (node (lf 516153) (lf 90169080578056) (lf 516153) (lf 516153)) (lf 5704933397) (lf 3416479))) (node (node (node (lf 10134560903) (lf 3309885) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 1466487) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103915996946589) (lf 87970459942926) (lf 103915996946589) (lf 103915996946589)) (lf 16443547845)) (node (node (lf 15944596496403) (lf 3391859) (lf 15944596496403) (lf 15944596496403)) (node (lf 7181017123) (lf 936833390257528858) (lf 7181017123) (lf 7181017123)) (node (lf 55531042021381) (lf 114359544709146) (lf 55531042021381) (lf 55531042021381)) (lf 9372026984762097385646)) (node (node (lf 101715631349897) (lf 94566053601324) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416605737) (lf 13960110160) (lf 35737416605737) (lf 35737416605737)) (lf 1925339) (lf 8523833403)) (node (node (lf 2214846479) (lf 105565196386356) (lf 2214846479) (lf 2214846479)) (node (lf 1368215) (lf 130851011411976) (lf 1368215) (lf 1368215)) (lf 12618104419007622332438) (lf 3211535)))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (node (lf 1531963) (lf 7231817308207136849932) (lf 1531963) (lf 1531963)) (lf 137453652033690)) (node (node (lf 900803497552822404) (lf 3195211) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8412526040113757855876) (lf 1071955126732570632) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114341567) (lf 84672327663636) (lf 17114341567) (lf 17114341567)) (lf 15504023721)) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538124849165) (lf 882803944261713956) (lf 33538124849165) (lf 33538124849165)) (node (lf 7896134315035445444742) (lf 8781587015776552484896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023669)) (node (node (lf 8043618171440365453450) (lf 92369446043676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466419) (lf 78074452492296) (lf 1466419) (lf 1466419)) (lf 13893165199) (lf 14093884496544902529086))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454621) (lf 6641602571436743295004) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504349) (lf 7305703363693911605260) (lf 33539064504349) (lf 33539064504349)) (lf 1576329145255313438)) (node (node (lf 918828891447050372) (lf 3195229) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26940786663433) (lf 9396215820) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238779502624) (lf 96766955749396) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 909419)) (node (node (lf 10671546515) (lf 13087703092) (lf 10671546515) (lf 10671546515)) (node (lf 26941189316623) (lf 11812134960) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614601) (lf 7674728336952530599984) (lf 114912455614601) (lf 114912455614601)) (lf 8121131093)) (node (node (lf 33537319477261) (lf 95668786282536) (lf 33537319477261) (lf 33537319477261)) (node (lf 93091568007182266614972436) (lf 8781343808202534502408) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1080987069898653896) (lf 139654890127552))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 15235080355) (lf 8264952087519248678956) (lf 15235080355) (lf 15235080355)) (node (lf 95509714830349899516968988) (lf 7231790287708884205582) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15504007331)) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (node (lf 101716168319113) (lf 891811142442729492) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953526449) (lf 7674584209669826576410) (lf 12953526449) (lf 12953526449)) (lf 110620845065368920025317422)) (node (node (lf 88520954929301) (lf 1597560) (lf 88520954929301) (lf 88520954929301)) (node (lf 855780697969049742) (lf 13153894451) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 876611) (lf 114362363281476) (lf 876611) (lf 876611)) (lf 974935)) (node (node (lf 103914386137229) (lf 125355869110316) (lf 103914386137229) (lf 103914386137229)) (node (lf 93696104730989123072213014) (lf 96766150443016) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 12544308434414017740820) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044227608580) (lf 806232303356608520) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7084401006900703232156) (lf 90169483231246) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1099004218327990436)) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (node (lf 7181131811) (lf 792721503333777440) (lf 7181131811) (lf 7181131811)) (node (lf 11953940565910645915652) (lf 6936714450018637217824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 202317723713616)) (node (node (lf 6789122479188201341064) (lf 1144021520219095098) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11215908654132681343016) (lf 1112519963803762768) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 13758931085) (lf 16980599003)) (node (node (lf 4228112399) (lf 125356405981236) (lf 4228112399) (lf 4228112399)) (node (lf 4362543157) (lf 7231763265011608305676) (lf 4362543157) (lf 4362543157)) (lf 15101255893) (lf 3358995)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 15033368672) (lf 35736342732825) (lf 35736342732825)) (node (lf 94905178124558541550665754) (lf 6493974566855176880140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8389304349)) (node (node (lf 900812294652502148) (lf 3342667) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11342766243) (lf 792710503654096908) (lf 11342766243) (lf 11342766243)) (node (lf 12819226783) (lf 6936696429023057936404) (lf 12819226783) (lf 12819226783)) (lf 16175112361)) (node (node (lf 7822230220957683957892) (lf 3473791) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915460010125) (lf 891811143516471332) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 96768029491236) (lf 1646665) (lf 1646665)) (lf 2056439)) (node (node (lf 18143888236557) (lf 105563585773596) (lf 18143888236557) (lf 18143888236557)) (node (lf 417811) (lf 6051198663690790535176) (lf 417811) (lf 417811)) (lf 62128917192777) (lf 140204578824383))) (node (node (node (lf 4630618117) (lf 3457321) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624773784) (lf 6862999529118679597084) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570860061) (lf 7305757406889440149516) (lf 68723570860061) (lf 68723570860061)) (lf 794657)) (node (node (lf 1216014782356905990) (lf 3342685) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 31339370061833) (lf 936847138313863182) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691421857) (lf 107762072190996) (lf 106115691421857) (lf 106115691421857)) (lf 16846282987)) (node (node (lf 14429642887) (lf 12886040640) (lf 14429642887) (lf 14429642887)) (node (lf 4228243471) (lf 882808893070671932) (lf 4228243471) (lf 4228243471)) (node (lf 14027399365) (lf 108863462883376) (lf 14027399365) (lf 14027399365)) (lf 8389566517)) (node (node (lf 1946329101) (lf 109962437656616) (lf 1946329101) (lf 1946329101)) (node (lf 103915996881045) (lf 7231844327605877866504) (lf 103915996881045) (lf 103915996881045)) (lf 14430150867) (lf 138554573062336))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1543577607) (lf 1543577607)) (node (lf 29139809902627) (lf 8855446057362144362542) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665325) (lf 7231817309306648477710) (lf 103916399665325) (lf 103916399665325)) (lf 64328208785445)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (node (lf 12416589993) (lf 9933086740) (lf 12416589993) (lf 12416589993)) (node (lf 565315) (lf 96767358402586) (lf 565315) (lf 565315)) (lf 132507192058031)) (node (node (lf 10805780631) (lf 1008889885857701912) (lf 10805780631) (lf 10805780631)) (node (lf 8781505959783715618958) (lf 1112519962998456388) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794253) (lf 8781587036667273412678) (lf 1794253) (lf 1794253)) (lf 206716307161204)) (node (node (lf 846763051944411276) (lf 98967723868206) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1515671) (lf 7305793433487435923464) (lf 1515671) (lf 1515671)) (lf 16443416773) (lf 3326217))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229436579) (lf 1112492471180820488) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808193998979228) (lf 103363622961166) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13208400242012121219110)) (node (node (lf 83417800140907063963435012) (lf 3424633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1342130966965354530) (lf 882793495881351200) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7822338331541218279556) (lf 7231916398394055458848) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175194321)) (node (node (lf 32437539397651) (lf 92369177608216) (lf 32437539397651) (lf 32437539397651)) (node (lf 11216124835161333661736) (lf 16577839214) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 7449747535) (lf 17114816699)) (node (node (lf 88521357582479) (lf 105565599039546) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543129) (lf 8781289767206029213708) (lf 4362543129) (lf 4362543129)) (lf 14430052505) (lf 3522835))))))
set_option maxRecDepth 524288 in
private def p37493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209275cc6fd0f693ade0368dba9d6b01b40238098905f21c44174eb38d7e1af43974eb18afa3572068c0a301a13abe256822a9097212c40f81849d5b399c3df4eab802e0094193829093b3138c02685470a0123b637e89d8915f23b44574c838afa320a754c1430231320e2c58c829d4f1de42134ea589d21cba22bc4570b163212435c90b10d53a8620884dc916f399c12144578afa22dc22b8d5d0aea192c74fc5791c0922de45b8d4a9d3b058c04b48b78afa3a6c6ae83630b123584193870313b1115e6a584570afa0d8c45b819b0376028c6878575016a02e40288322916f15f422b85791a2212b474e81e31aba15d474f890b116e16247508d609d3b3444256857d08ae3a74051857901a20cb41bd8853121622dc751c63f0c4d3a8638185b30c76189a22bcd4b08ae06ec68844579d363444256845703c6312405687e312163a7e413863f0455115e74d84569d3b0c0c1888d2d1b8e3572436c8df10d93a6e18a8c489d3321c43f54e978286045a74ac6fd0f321bb2749c8df10553a46429837a908b211448488509d1f242c45b4e8d81423a32745c4e30aee014c339850090df028c74644578146352c1b1857918923a2c485885306f60dfc19682b101a6005c012806d17ce00cc15d80ab1a5a1fa4463886f0386115c1d4832705193a2e05185791d163a3603680cc9d171f8c5f38c491d1300cc0554e8790aa22a2742c5610ab61a1c741c7010dd53a0605487e10fc6242448588190fb2060c73fc009011539f60d28e2e9cf700cc0454e79833e395406c8e26903f237c40f4e778836061273ac04d013539ce3c6878f0e5d39c603985310a3139be2f081189cdb0c641c54e6b8bc2039402b81189cd31bf43df4e67898e13641f94e658aba158c731c3a7074a00ba730c2bb04d9397e0b986109cbb1a1c29785188dc71efc37187b890ab231c42a4e5b917e188a711c03f1c45396672b82cf07e5395e17181690135395601d81b10151394e0ff820107e5394614d82829c9f190c2d446e18aee02ea36ec0590a05109637086dd0ae10f1e1d1845f07920f1c212805504fa03940174e4d809a151c2814e4b8ece1d4c36687969c930e84086840d079138d61d18e349c8f19243df4e45849635da721c0890fdb1fb448487d69c830f7c1ed8210913f227c2ac4e3f90fe228a71ec03f1c7702ac71cc5a31c6f1fac43888aa9c6b126c2124e058a9616ba3edc8f90fb524667028918883f0e6c20f4e3392362462718c1f3030538be06c81829c5b3884055487f921621fa715c6ff0b5938a63f080a89c4f060c712cd7f0fc1388e05484f31c431fac43888869c3f223447c87f09c3b230448488a09c37161c03380ad1c33360c05f487990f221ec48b4e1782d6025a42dc90110b5385607e83b490cf246c43347638ea21d8a709c49f06ad21660d68c928f9f1f3c42c83b49c2308341da4e0f861a34ba706c171012d37e61cc87391bf1382e0b8823e9bf31d441fd8df89c13059c08b4e0789421baa6ccc2c107ae366441d485d8e920f2a3e9c7d310b90ed61cc83b4984b30946118521184d38060d48cd0902b38040a947d18ea220543e889050ec1381648d88fa9bff10143a88dfe858737f4161483f91d220fa701c87711ff240447f4e019bca24121e6c3a1079937c61d18df09bff0b0c3b08dfd907e23a44814dfb874210241e44df98ec20ecc106cded11f9082610483eb041937de0d48c109beb089c3f1890b104d32460d68c909be71f4c43c4df18922109246dc8e911b523b648888108fab1f5447687149bdf37b4408487590ea37b6488885890bf1f5442f83d691ab246c46a4dd782a20f5c6cc880e91cf23a44734c8d8372323200cc0210032375a6f5c74d079537a62a88de782e2026a6f2c7d11029378e1d187590efe1cba6f0c3a1078d0f2e1d083ca9bbf05ac04d4ddd9a3e376e1868c3a9bb3154404c4dd78aa2026a6eac8d51236203a6e9c8d5123620ea1aec30d179d0d6e1ad83e906b90abe12982ae900f237c40343c587420f126e8c3a30849373e3a387909b9b120c6e5c4b907ae36644394dc9801a00040e18d8f8ab202bc6c788949b8f01446bc4dc583a237026e1c10f1b83028402780b4898b135c26283f2910323e44404d7180a635c228cc4e50a3136fe05080530aee02da6dec31b016d36ee05180ce9b7300f418980ab1b6f0de46dac7e31216214a6d9c0a3019a033c04c8097027a127c6d8c4131ae935e60508d789b5f242442247c781561f943e3888109e936b63138dab8fce213646f88ba8f971f2c4264da982c6045a442c8851073231c41c48479216211a6d3c33b018135ee6bd88469aef00f46bb80aa9b4b164437f85b09b47011415d85231b43018c0454d9f8d6e0cd417d4d9d804a00746cdc2e10131222648488889b33246c42f4d97865a1bcc1c74d9585a602626c9c149044d36464228d8f92121f826c6c0670181362e16d80989b1316442d84d87818236162aa82fa9b071f846c0c9090fd905760ae83f29aff242440c4d7d903635ee48587ee9af315d405b4d7784e21f9441ac8f9106916de2c980ce8b6b16d42ad85b69aeb1d6c15283f29ae716640694d718aee14026b7c485043a12e26b6c7590dca35ae15686909ad319343314d6785be0b341f94d6587ee10b425942838c9a19fa13cc279050600ba3afc7510ebd) (ReplayFast.packedGroup 6 0x14127c4c073005d3e1e15c826c9f0b17ec28b4f8380260bea7c0c7cd113d3dfe78c84f49efb04643a68289081a37827bdc55b01693de60b8809c9eef092c7bacf6d05f53dce45a86229ee3172c27f4f6f9e0e02527b6c84f113d3dae385831b05aa0e527b4c57700a602d27b3c4df113d3d9602e8da69ec71e843db4f2d84aa3cb27b0c6490c1d3d7e26d82429ebb230446b4f5b838a3cfa7acc34305f53d5e2f485129eab17743974f5389b61c141c94f51837e00ec0574f4f8d121baa7a6c1c51e0916f62e984f681b7173c2f580db0b793d2e00782709e37015478d4f459afe3d140c14f498b96188a7a3cd7f030e3d1600887fe9e87152404e4f4180960b4c04a4f3f81ca064a788c4c31e213cf601980a89e771ffc3f04f3986a236ea79bcd6707253cd62ca86870dd53cce02e80be9e63055c0b283f29e5f165428b4f2d8cd61a0c32c4f2b86a216640684f2980ba3c5a793c05d06860302131c2630f813c9602e80c09e47004c44f4f218b2e01e40694f0581ca0462780c0ab0002030277dc77f093a109a76cc33b1b193a9e0f98e959c62397600480be9cb300a408b4e578a721462728c6870a31389e03c887a9c0b165c03c80cc9bb701743f08d81018136f6060800b05f536ce6c08d658666363248dcd8100ba244619980c0921f00cc782490b80923962484c06d1b651f1e01f87c6920300ec71348f98af63c0247bc57b1df523d62cc8ed891e7191470248f18d7e3a52477c0491cad23a63aa8e5091a30c146ed4761814236f2141c75505051a063aa86808cff1d5433f44f389be13ca27bc4df09ed13c626f84f089eb137c27a47518ea21d822f7c7570bdd1e5e3a987968a271384289450d89c21432288c4e10a210ec61cc83b087670e641d943b787320eda287c4e10a1d232e2408d64912f0e8c753487b8b2a39723fcc87b0ff1210e43d8842902f21ec40b48719202225a3fdc9010ff51f3643887cc909f21c4427482390e2208a405c87110151fd643887f490c3242c43047c392161f0a419c90b106522ce46588b29127232c44948cf91d22342460c91111dd1f2648887c8915b2444487489d9222233a070c91b01c104be47c812e8f8b23e43e2488d91f222323ffc9090ffd1f0648487c091372424460471591ee1c5244cc8f50e29225e4788714912b23cc38a45bd915a16f22acc89b0ab1218e44c855890c3225c2ac480d913a15623ffc8950ab10f5e43183d68fef21841eb412f901a04ba070c7f701c11fee3fd80e08ffb1ff407047f98ffe03823e4c7f901c100563e480148f871f0c00a47cd8f9a00523e2c7c500291f063e080149e3f071c05a855f032536362c38d8c9c9b01342804e4b89c63932370c0a10dc135ce2478e4a8dbb138c36e4195814a06520c8c0a50321065e0528196833302940cc451d89ca147228ac4e50a29032e05180ca9ae3028c6b940d38146034a3d0c7590f41064e05281928b93139c2e440b9814202e205dc0a1017502ce05080b289ff138c27f40eb874e03aa1e4c3a1079135ae3ad8d6a8d231d6c348451b89ca146a28bc4e50a2d1966274865889fb138c27e450589c61412281c4e30a051406271850084b30e9412c40cd814603322dbc0a30b6d02de05080b6816b028405a45f58eba17d2067c599019d237e2718d70918b237c4624e27834a036471380ae9e3b01cc0b180490a76025a78dc3f302ca0ef408b4f1990fe1f6216ec70b0f790b2e16e82cb03fa07e41f94f1783e602fa470c34907e5231e46388e09e2b19a4337872e84bf097c07f4f138b320d443754f1189aa3c1a77cc5511df13c3e03384e10fb21fbc4458089011602fc060850f024e123414c8f049e1b1f643f78089017e050c0f1823c9e0f01bc7834f0b89863c261a783929e0f01c41f94f059cf602246ccc4031b31374e6e982c09e07148401f8eff0b493c060198f008fbf21c43ef4f019df63bfe4518efd8fc602a277dc5250b493be60b8809f85c2027604e8017013d3bde0318e7a852f0b641f9428f852e007414740cf814601dc1a980ce9deb1d143c84ef38816045a778c20307e53bbe00781869ddb154404b4e9f85c60fca669ccd3036e3a7a669cc270356334a432c7cb104120ae1eb887b10c9206e485881a900708bc046880310553bae02882929dd300a408e4db18c221abc6d886a49dcf1abc35686530d213b96271857309fd333e6678c2103463052667c1b9035a333a771c7d90fc7242c3f14ee189c6016428048bb9176237c4414edf8c961c0c7644e8180663a026dacdb506f53b7632d82929db701b402480949db31e741aa86ec88530e8c24d8428982306ec0e181af18213b5e1d1842890332064080890910013b56256837a811f160c0474ed38ce60a4a768c1d11d9f059c11e48d992022362766c5bf0e5d23be47787149d97061c00782fe9d8f013c0e580e5023d3ac601282909d3f068460c408f811e352a401c8df0fb91fae31184579d1e228a047ceb10c8a3ac404784568aa7242c401408f8aea3a7a046c08f0002023222bc4571d62154c74d8c4903863b1c6a9803f015e1fac2c488711ac2221c38185b50a3e13cc30c8a1c9d93152c2da4ec78af21c242b9853f0b593b163f38e93045d3b0e082880591f22012760c0d9030d3afe40c890910f922c648088b09d7b0a841ac44278746109a75dc8191212)) (q (ReplayFast.packedGroup 6 0x453e4508d811e653e7e06c8f9ea29b190c2d1514b8fbe22aa8a4c7c3228f1f243fb4e45861a39128a2c063202300cc80851438de623e28a0c24b04e144fe44688a4a27b22a42d2513b9c6e02aa89cc379018644de6c08850a267162c89951358d160fca899c1ef018544c6011809aa25f0f7c1ed820e9f2b1f64419887f04da3e542794f7d80a63df2896cfcf030d44ae2c187fe9ddb05ac7764ed78ef23b5a894c1430239449e2f0811c910b2214138512585620e3a81bc585206d448e0278577212544860338587017d447e2f98516a23b00e427980890b963aa288dc55101393df60728ec71efa1b82849c5452125438e2f090e29d1b3a3424f8eb6a23318d42f48516a22f0cec0614897832e225c0c951158a762422888d11109e524262cb80730a32242428b50df80e6437a6d3c58d1b4d444e2e98a1b222322ec860510f9b02442a886c3fb0ea1442e1a18d8ca2130fbc1ac510784961f0a882c883110e201c3ef9101a202040287dc04300c6148c87d51038a724172880c009011143fe2e584f2a1fb052487850fba0be43e678c8a1a9fe3126c0cb4e318fde206c7184a1b80863fc250bca0b142e142450d50f7915a1e2a87ac1e3044d43ce02e90f183de18fc83f50ef9d1e430240cc8191f5143b62e590eba182418c3fa88bea1d30aa43398258a1cf00d402e905f0fb2206c71750e583ce3cca871c52d09fd3e7e270806703ce1f0c7cf4015903e0052870c02f0caf0aa432b8258a1bf14f482e50dd8c661b143ff50db81aa429a86cc2b1075209b26c7c30d0d6e363a74fc2cf1d3d435e0ba816107e54356853863f1afe3dca869c5890ffd238606688e11b75434620683c8a19f202c45f50cd81b2429a865c35306aa0fca864c5e90a19238624f88e0a18f012c0368d94a18b1b7473a82870235430e2e590c18c7e188a85fc0e5032d42f63ec87e31e7942ee27f85010cd23f1a85cc3a904e942de3ea90b5921a1e2a859c6f30d5942c613f802ea15f19cc36e50ad85621aba855c1e91cf142a61ed820aa14f07a40c1425f84be1f02808c1b12022417a852c35501a1428e34886a6a1431adc17d509f8b32033284ec07500ee0fca778c2051de1426e14d8dd311d142663588570a12f06e405487e1212b360483850938bc213fa848cebb044d423e02e9062a11b079c7d18182a11705a4783508183724202844c0250525421e1258274a10b1bb434986f0a10705b40ad83f2a10341dc054507fa0c6089c83ece930fe53c160b58f049bbf01246ef507b8096025a83cc07d07e541de3f090759b02418e2c590629c5f079c717507381b20402838c0670b0e418a837c0670b0e079c0cf906d817e360c054506b8cf21aaa834c3430185225e24d8896a0cf02a4832c7e11b02418e0f780bea0c301740445047a08e02a282fc149011141762ca8e509b0f0ccc1258d86a0b7011c05a50598d160d62078c24b060a09b407887c4a0af1a1c35450559c4216f2829c313015540fe01f903e84c7098c082500b89be402a828c1f3120141168228d8c9f67012c7d9504f8b1607cc061427b814a039408b827b005d413608b874f0231412e2cc80cf1ca621ba824c40b1bc13ce62cc8f38a08f388427a50458fde1f8c0555043822e04643a78de0a083144419686790dd540fe7ff80aaa07b0c347acc6b704963d6281dc3091d11406e184901b1d1140e632d84f4a06f1adc43050358562022a737c0571cdd3c5e2c58f16a06709543428658a06300a4148500d86260aec8068ef69c3f0b5435741218a22387c6c6411b8242006c08d502f9d123b8c73d502d8fc640ae18480aaa05305cc122502783f6034a812c6130e5d408e7958351019e08040ff8e531ace13541c9502180c600cc3f087e511121f6c44085111dee13d4279901f8c9a0a6c33f8741203b235c44e8662a037404c3f0501983f63d6a80bc055052200a408c50158932225a809c6b70ffd401680280a8a0233b8c054500f8626368c806cee31d11402e0df85d31c45402643f87db1f7b3ef47445007902e234a802c7e50fb60222801c30d1d1240063f08d8111b53ffe6d987e09ffb01cc29e8e0c9ff7174c0804faf809a3eba7ecc4e11fb13fe62a380969fef01b42a48e0c9b7b1fa43f087cb1b0236f27fac03d049602bc7f9cd911b3d3fc62e984f29fdf35947f6c7ef0fc602b27f5c7c11fc93fa62a288de9fcf02bc7eece991fb93f963f080ae9fc719247f0c7bf0f7a1dcc3d04fdf893a1dfc3d04fdd8d6e137c2c4889e9fb7162c7924fd98d6e161444f4f278cc6233c44a4d859b0a3c9246dc58d1e4d0f5e46d83d69faf364417d4fd5869a0fca7e9c0cd00ea0fca7e8c5450a013d962c68f649f9f207c2ac4fcd89be018c29187cd110e13ca7e5c0d5030d3f2626f88609f8f17642ef872e82bb05bc0ae4fc5910e3f0e74c80a89f8313cc7dfc88910f93ef601f85231dee3eee13384f49f7301342f08f8c9f6f013c08f4fb580a20c6c0594fb385b602527d8c5c301d53ebe2988073012d3eb60b38fab8c9218427d4c0d90352060a7d3c137027600ba7d2cd81017d3e8e40f87f3017d3e8629185109f3f1fbc05f4f9d82e2192411e4f9b8e96179a7ccc023012d3e5e12582fa8e531ca433b4f958752172c7634f938d0e14527c8c7ff10f93e3e19680c09f1b151c27f4f8b808209dc082865b0b96) (q (ReplayFast.packedGroup 6 0x3abc0a48d4703ae32fa76ac70b1a721bcc181831f1daa351a95dc0790b2e2d645ae919b1c0a127c29d85170a3217cc15683f321ae0b8c04e52b9860a092c1bc885310aa211c45482fb0aaa169295bc0730131443e88788a0a56b1adc27091d2a56717a428e52b18b2e2382957c35123353d1e20d86b71e8d4ab60a1822e88af115c313523d9e4a0a6402e80bf00660224092848d24794aae8a885a0a55305ac04e4fa59f4a0222953c05d0066169445188a1114a1f8c6c087db1e7a02fc044819b03c6050c11f52a5988a0c3c6a352a383c64a86252822a9d63005c758529f8b0a492294ec0730a314a6e46487f5017d3646186903d1b223d4294cc1430c76090a94bc58100ba169494ad14b01154a4e29288f722963bda948c0d903054a3e01e928d861a02aa2dbc06d0b6d4a2e0238d78a513394c0654db7867636dc056528786123112942c7ef0fc64582941c63d1aad155e008855724fa106c940c8210f960bfa93fc1d5063a02ca93ec41b035e061a93dc0e703f2064a93cc40b078949de0ea80b2a4eb06ec7575273877e0a32938c07920b949be3f1926d914649a28c7c05d0b020ccc8c785a6a4d746d48b0423184623812934c63d24cf15f42d352658afa1692931c343241d49860268502876f0fec1db448b8736122c415525f85361a063268680a4bb07bc52c4e838b320d447414ee18ae63b8292dc57f0b49496635a8f26a083019c6c088892082030292bc3a9082e1e1c23e5255895a0dfa0c1c1a303053e3602385771f19494e6bf8daf030a0be48aec1e322b9494601c852709e5493e0368eb79d6e471674691c4a49b00fc27951199136360431f906303de016c88c524b80ba46cc1338e7aa493018c2884fc38c8a16d22e4c6271f8622fa074c0e90b9136ae71280a887a736ac05641558a5e3b820a7c15507a6053a923c033246d41e603d9078a48b15dc27f52439d4e1f82920c5e90286182a91fc52700ba16043f087e51b021f6c06080bf01164854092848d053248f62018dd6a47706ac753523980a6141291bc05d0b0245a68b48088a46b05ac308523380c6148c044523180c2217a917c029003a0472774c0551dd20a52916c2c11bfa1d42915c8a70b4538e671c80a8a453099c67e5227836632fa912c19f1c5d488e03c85970a2d3e4e2ca8f92a443227447e521f8a4e168a90ec0172111486e2bf86f50b49298602a811d00520a4a52ac587238111362c085a2888f0c5c05741118e6e1d42084c111021200ba21dc447089a10ec5304a39947210c451b842d147510c651c8431086e295252cc05d1f4a022a529c0791cad28e651c8a530886296290cd21923f747f48fd5219a3fa30ea90bc0391efe48528ffc11323fd485629380390111484e01f80aaa4231604060520f8b02390e02e8e430181483637e86ae9f6f0e841d38fb6a41722842d2520990fa13ca753cd7f1b02162c7535207903e229a902c83904d9480e41a881ca08f00fc8235201827200ba8ffc74f079547f68fe8d35062e347a8fec3150626348a8fdcc41062230ca6e6c369053237328fcc581018547de2c085a4a21b1ce488651f591fe23928f9c867121947c62a8860e9c5b00fc71684f2a3df15ec2d251ed8eb61d6437351eb806e47a602e808aa3cf01ec28c513d80aa045a3e3c4df0f8d023e1bd808f10aa44f28f2cd811b19478e718904ea3c32b0c6c68b66a3bf3c1c04d51dd8fc202aa715c5911c55386602e8e18a3b706b40c151d9808e025a8ebc1bf22c236ae6d58622a3ab228c43f8a1aa3a715f443051d180ce14428e7d1b31d11473624f8358a39715d405a50e7833a439a8d5c7e31b0246ac05451c98aea16c28e3c03f22d5471604b80990542435a8e1c5930b5d4706033850e921301342988908a37f3b0408284390c5146f632484d3048946ee41188bea37313cc8dbc8bb0c4546d671b85a6a36700cc02e8f25017e39ec044848d024a0d9414c890ea36314848a651af82d246b61dd8116a357000405f5161807645828d4c0630a1d469e71f84f2a34b06b4717c03f015120060a4819d01b204044008d7f1c5d3dee0238f7b1d6d468e2cc8eb69bdf0edc6f781529bff1cd43af4777810a37fa153c02f1cc60a9c1f947758eea1ddc2b8448f891e1e5a8d0c017004a0a528cfc3550402034217ec33505f9467629085a2a33701e42cb8dbaa3331d9c3cb4e158e7a0ffc2228e14a32f1cdc3e88150a32b11cc7244429831610a225ac4010ea2380c25a51938c92182a8c8c5810b4a463e8a980c0a31b0004054518ba27e23da8c4c31b01753bfe0dc8eff2299461e25187a0a30b02a46c1910aa307016c066518180ce02fa8bfc1fb1e7d45f635887fe9f2318f431148d79f22286a3b0c0510ec120f646b867e84a3092c127c251049e20f27aecf5d11d13fc67f88f3e907b0b0441e8662a0471c04811517b94362204452915ea00f401c33151798cb619e415886a6907b227441e51778ea2380c259505f806a417a7aac7db114a45322f2c5e51ea945d60e58f3ea2e7035408e51718af645be8b68e37229945b6019916b837202a28b4d14b0b45459e0b9815f07e53e967d287d6a2cb06b40544feb861a092c7f551638f8a1f928b0c1bf0151457e31e85a2a2bb0cb4068515b8c5e143a8acc4db0489455e26d8394a2ab3e9445051538fea22aa8a8c7ff1141) (ReplayFast.packedGroup 6 0x1f4c48b878a876321dc42d830d07614bc63998750a5df1cfc1da487990f21e2a976c73907654bae3a48de0847308e41ca52e98ed6107a777c4990dd9386670c8f3c9b5f36bc6bf8eef05f14b9e8a9904e896b1ccc25a51dba3b6389405650bd8066017485e808aa5cb14d482e4d858fc236043f487cb1b0941062c3904090db21b43f35001865a0e4a6fdd0011e7904563a781151bf54b8e1868e3aa5c313143db52df8fb6021a7c0c2ed05e23e0296ec00d01813fbe1848fee929325344a4802e876f1ce40a482bb076d4b6e0fd81c71e3e02d4011855b01994b660248e16811f1c24047529ba53618d296bc7f51191219620d927d10ca0bf296ac41307e544de061913706f54b4e6b28d38a57706e4056523183ae0462047c6fd1aae023c5f18d5b24624aec64092cf114622846c0870b1a72369c00692d18d6e474a967c6f324d148c66ab92311ab54b262df85f4a56b0c540e180aca463354c3799269256a228a816c0970d460252791c24b1b3d214601e90528d3b40b445145af85921a2c157408f8e12023c622870b1a721a746a383151d121f8c45186f30b5d1a7634e8cbf011e31148b087e311461bcc428469d8d3a0c0c0478c450e1634e474487e311461fa43e58e990de649a46ab86ff1ab6367c35b85891e4537c602f92308d3b1a7496786f30e1634e40478c451aa64a4c6ab92c9061237c41bc52cf811e311434e92c90e1634e4379830906f20cb4199919b19011a763858d390576349c1df80550d394b3628f92708d3b023c62280330e1634e481587e311461fa43e583090de60ac4146828f048e009434e8d9f1ab61bfc82e8d5711ee354a965c079005d4b2642987e30e1634e4047903b18894afe12582fea57b3604488528383963702905c31124a9472e1828378a31f18f48c751c39b0245fe45092689f9724446c0920a9d770364718408f8e1634e40478c811d763d946ad87031f953ca62c58f289f97023c640870b1a723aec02e8d571dab16044884ebb8de6360445088518e1216ba416c911226e0de22d5c051238508c62ba8dc48163190c2d3408f811e339c42885751d75023e3858d390462342c058819b011e18ec37981cb039e16ac65f8d4700a20524256822f105a3a4c42a88a70b5e35e418192829d7708c4685870b1a7202c4047863b0de616bc455882f03d24af2428c8511a8e16ac74bc051063e02da428c2311a161c2c69c84ad0162066c37985ab00a202dc181841b10a216bc45188a11036211c23e82fd0b32356a428c5932506214c428881b08f908c6058808f0e1634e437981d1038e075411885ab197e339c6a38d5300a2036474b80b70606106c93e8821103e1f2c45382fd1ab61c0c47b8d569d2f02c40ea8d4703a232fc3798575257d02c604780b10c92342a23ec41b24fa003c92940b18e1634e4047863b0de616ac02891cb0b5e228c4558e8f0aa6206c4178ed508fa49d46c98d47197e02c41df81a30306089c06a8e9688fb014405d855f0e1634e431d81e31d7645fc6a3847d197e00d40a4822f094a1ebc23f847b0752105c07f8ec101aa064c673447d9e7e0efc67386270c461e1c2e5847d023e105c7e5517f83c618ec256822f029245fc65f4ed58de61c2c69c85ab00a2472c2d78ed51151470e18f80ba9dab21548e18ed4a2ff3cfc0f48ce69d7706d40d18cbf1e7e339a058c0b119cd364e0da8d92816301441df80e51d8e045c2e581430c4208b43c384a508fd023e3858d39011e16ac02880b1016645fc6a381d5039e075c6858ce7197e07a42ba8d570c864af475d8fa8a2ff16ac028808f0e1634e42ba8d57016202cc379830713aa190c68581d1259232fa058c5751aae157c18f80b11a8e45fc67381af0c7a268a8bfc63d134607040dd8cbf22fe342a047c5ab00a21c2c69c86f3016e02d4181831f1a8e023c6858dc5038e32fc67380d9083649f441087cb05fa356c38192bfa592355a17ec6b705f94a0e3858d390de60dec6f8c3350dfe356a047cdf10a9616ac02880b7063e351c3858d39095a37c428f83030de6355c3218e4f257e023c8e1c6fd066a356a6f8c5ab00a202dc18f8d47016a1c2c69c91c31aae4a0c65f8dc50396342c67384ad0c86106c5028df114014a0e8e18d570b56014405b831f1a8e02d40cd86f32592342c0a49282a593066c0e38ce701b2106c0c3881f114e49a2941c70b1a72355c37984ad0c8608bc74988a70b5f49a46ab45ab8b564a0c6ab85930aea19142d752838e1634e49418d0b0b56349c01b82bb0de6190c94a8d530b2e01e48cd85190a2e1b7c6ad857f0d32169c4e092bf0bfa013c4bf8149197d4a56031852525294a0e2d58d27006e1c2c69c82bb0de64a0c6ab863d0afa49a445088a511361f6c9638d5300c6149404552c78b2e01e47028517258b078c961c5e90c694a0e2d585930aea191c2d745ab8b56152c9415295a52a23da960c8a324c916ae35185ab1a4d4ae620683c48b57147c01b870b1a720aec37989c10b56355c2d488a50fb6022c02e80631902354c8cd832d25711f3e01b82bb0b52228c45488a5106621543ed837f24aa022c04684af0952002c02f8061029209b413887f70e861f3a95cc2bb25714afe455882f1152215495d8be30e1634e48cd8e05065a078c95f92bd01654afe3858d390de60c0c76a83790576349a95ec19b044e)))) (q (q (ReplayFast.packedGroup 6 0x155a8adc7350ea1200601a8800a1c701248d747fb873e1fea070c39f01c11ff61cf87fc8ff30e7c3fc47c9873e1f222dec0430b7936762a78d9ca1270fec97650538b0e4742796c05721253c162cc919e9ddb015c8714ecf83523b0208ac46b02293b0e02992449c3b15dc91c4e17881a47fa6bac74923291af635e8f2c87370e6c1ce82ff8d6e0bfa5b0d2070b4d2d1658185a49663133c1ca4b2f8f821f5c0454b039c7e13d256cc5510d5d2b56249835e959f228c98c4ac9a302456c22641f983f208ea431c2db013909ce1398b790b1a137c5678ad915aa2b242a688631d3a2c22431c27316f2163401f84df073e0e7402d87c50d6e218a56ccec315b52b3e8e3863f03de1f846c0889b0ffe030c369863695932b545818ac91d862b62564c27316f2163435b863d1d86137c8e9889f11463a642d391c70dea2b2477c8ace96431b3431b4b1d8c7a1b1c36992691c3a18da582c6c701812c0e5818ad504e62de42c6803f09be0e7c1ce816b12162d8403387c522c61fc40cd81c30372369c05f8b45160a2cc40f184cf04752c0e56a816b164209cc5bc858d007e137c1cf839d1216154404f8b2f0c7a1bd42d388a30fc61f0c829805b163a0b6c6ef490b80e609ee29d92d8828301cc29d8ddf09ca05ac02480e5038a413413d811711de37849a1890b0be607e40a0490b80e623bc4858d750eba146a575c7c50fe12b561398b79007e137c1cf839d151e01743e287f111b52b2e3238ece951705ac04f4a6d80923bb2139c03f09be0e7c1ce827300ce161c3e087c50fc21fc40558d8d073a137c1cf87cd05d6227a139cb6514da152c82e8a8b1d86164401f84df073e0e5c1ce8023002e016c3e091631062066c0dc827320f21bfc7c986871c0e15842d686470bee17f408c8ac8873305b48d64273873a0e6437f86870d4a1ab432d82b108260b642058273022e2b2a545c75d1f252a160e281fd25fe124411f4a6d94da2c845428ec31516437c56a4a8b94da2c845428a8b15d6137c02d807322c606e45814b218b0200fc26f839f073a019c29087c122c621f445084f30c36168a575ca8500922bac70b4a8b950a29b45758a8b00b63a72545c581007e137c1cf839d26ad2a165368aeb007e137c1cf839d150a1f0454591dc95df149c8af4a8580b6019c02e905d15092a2e2c084df073e0e743e287f101820bac4314a6d96423b0c575803f09be0e7c1ce8ad915de0394782819b038606e45a28b052686162c5368a8b00ba4d5e3e087c50fc21fc44319357015529b65368397009246bc7838e9c9e0b2bac26f916300b6019c82e8b60964306b48d28e2526b52bae9ac9363035a06fc0cd851f007e137c1cf839d16424da492685cb0c36113445187c300ce4d7c57580491e094da628f936791024d96452915e96434d649b181b9038606b40df819b0a3e2c1456c8aef168a058c02480e526ba045c2e583bf1c5a0c345905363835a06fc0cd851f007e137c1cf839d26c61f043f087d710fa2284055924d09ea186c2268ad915de2a2c072911d011601541338b20a6c7019c02e853915094d6628f84df26b2458c717805d0fc62a2c9b0c8a322bd4d669ac851f26c2471c3f188a3261214ec5b053618a3e137c7118e2f1d86172c3f08d7f26b62bac9af935d0a762c0a9afc53b15a94d7602481631e992bae29d8aeaa6b70e7c1cd8186a6b3137c0339163873e0e7401f91631c5d381e70386e68473153c04f870d05c208e42da535785d60302761c03f073e0e648b085d31d8549ce02a9272a0ab00fc82a9160a6ab18f42d35353873a0e6401e82749d8706fc76187e4a6a3137c711534f8aee1d82370c0530dc14d360a480fea69714c472653498aee2762730c39d073239829a3c063242947568ea914ca68b15ec2929248a22706d48895343839210840fe8190a683075c82d533f8c7e475a99ec8bf1d32458274ec0491d393d060b18f409b2b012c6ca533b867636e299cce211ea14cde2c08d8120d14cd686b809aa66702c471b92ba9c1b01b470653318d3a169a997c04d0a92366a996c03f205547160368047016a3dec2ad91c4a657163c28b5329a632481c8665327864636fa434c8ff10d136ce6d988a0a64b369c0058d9ea64740dc45153218326159c0664849906a212298fcee301194c766b38394a2bf15f48af531b80f2440a98cc57d22993a962738ea4a19b0674866510180b6447272dc0e52239202e32185270072174c0a481b51cb61f7c4059100a62f15147455073833a41ca770c5411dc1449619691249dc319cc77053158bee14526c4c7071b1144ae270912aa6271e4c373522b8c4615f4426922aa623162c88c4a2b829228aa987c04d0a6213fa8a7c581229e4532986c87d110e22046c087df114a0304045836b0b49221644284f49b0f0aec182805d006e361a985ca1b02a1470629191c0a53707bc2c5863f25354c262c0914ca60f162c05f4d8781161f5c6c087d9108e361a982c6470b694c0e38685b4a60301b479c507f862602ba80ac1ef20fd1bbe23290148dd31bbc2b486e8a25b106c35b912ca5ff03940c852fd8c9616ca97bc7430769333e39d92f69823304466741138e9e044c86852fb853a1b2c14152f98e6a10143a852f78ed610f43c552f588021d8a979c13d0421245e433885690b70ff43e9c73922ed1cfe1fb873f0766) (q (ReplayFast.packedGroup 6 0x37e44ef4983971a30a46078149130646bc0bb8413081a3b72197c03906d60cbc04587d90fae21fc44484f309ea4924727c74111db35a414188d511990a4e2cc8c3b18524f1c1aa829318820c9c18388ec8527033c2cc8039156a393c70280cd1892009403a88f7252a0fcc45182b1077221fc81c82929c9f00e4614880b181e393c92e85cb0c8216a2727c3bf03c600e46148c1b0c86393c0d185a9114622ac2e5881b105e060c894c22701aa44a29e3c0391b76466c012805b189223dc94a88a3114a0ac443f87db09ea417c32d93c7181d0cc61988b7306622a249bf8b6b161e01b49fa53f78f221eda9fac57b23aa29b457053f38aa21aaa9f8c06d14d94fbe3c986f0a78305a49e04ffb9afe060a198c3311896011c5b7806d27d615447fd8096a7db16649f3510987d644229f5c55105b63ad29f4c4451bf1039e073802ea77b0c7c9ef53298006060a75bc0430ba616a2198c331277a2a249948d110af6340c585804700da154475a80971d6e0b3c86b855b0b3202dc68c83030dea4fa2994ca89265201b45369113196d4f6e2a88eb4a6532a24198804700da028c2a88a6d1d6a025c9ed8943059e0b6c2bc855b0b32398c86b905b016e0c0c9d093e90dea33cc9948ccaa7d30ac42d28a1111521a7c34c8855141a284c50783791bfe1934196829d11f6032c46a84a30cfe1b5450a53e78aa23ada9f2c6f512a94f8e2bf857b1ac14f862d28e879d0e0de29efc1d701654f761358df8a7b7011c03680a31d6e250c73153d9914a4c620acc04902b2038c08c53d7989e486c451884727ab092c4688d9e86630cc46198a8927a70c9446893d18aa2274a9e7c2cf0d121aaa9e6c5e90c194e763798ad886630b6c61d8a890662313c90d88a9118e228c43f86f5277a31242bd806d0aa24f2c607804309ea196c35586790dad0cc60258ab500da0cc41a9835505b64cd292ac30724a94a4625481f1045603ec11643318b3230a455a806d151235c40f182db2632228c40d855127964e74607929118350b5e26f82c7a2a24c620a2c2d7058e0fca097c4a906f9035e19783310fed01a606b8069028a17b409753cb8aa2377a9e4c1cd032d4f1e1488293077e0c9a9e2c7930f6d4f0e09883f2a7830ef489e53358aa24cd29dfc1e916c14ef603680a309ca4ef40238e6322294ef62cb806d151230ec86f853d189e14642bf86f5243619e49d7c8a9271b231c36b51358a7a23bc89a85188daf1adc36b51c580520a325b0c1a11d5d2a365468f21092a128c3dc4a8d8942124c3dc4a8996c247149bf8a89151a148c5b14a898a4e1484544537f8b2e4dfa8e2cb6116e61d743ad851f00da146c2908b6a9ff73adc7fd91c496c32d845b785270a422a445b3806d01461394731804715692d869c68b61275e4eee6ae852317d54ee60078104a76f072c028831f01654ed60d18622a767039402880a30aba157c017917504a63bc29d8c65b0b794ebe5b0851f00da4ebc0238eb5238a3adc04b82db1ff7156c05b8143033601b453693a11a2a34bc6638cef008a0364866881d100a3fea9d7cb6118954eb6024816b01ca073408c53ab859e1a2435653a9a2563dce31f81b50ba63dca9d1c59927454e9e18f9272852f0b2414b53a581ce06629d1c2db27392d862908527271a2d845f3539f8b96050c3064b61a71a4e7c023851f1d6e156c05b85990af2471475a82db00da148453693a11a7e14846888d61198a33b432086f516c243329d0c1cf06454e7e290938d18914e76036804b01360b6c03690a506a60abe34482aea14b05d486b8ef121494e6e0f48634a72b06d49ca539981ca072c08c539781ca073489e53958ba643029c9c5e927231564462938f8c7e18d29c6c5970a3e01e428c868b24e2473670291cd23354e2e8e988a28daf0cd436b4eb780da011c75b538983964bfa9c3c34d01a212541c84c8d837e06b464650b1851642c2818c01b206140d602d90351d614e160d68626a70701dc470538180f238140ff88e0a6ff1d6c3ae80790a394df60fd8194993f070c0df8c9ea36f174c8db8a1a9c4302bc71084f2a6f70d3410080ca9d7f286c75f8fa8a6f30d241a68fd326ef135416f83949db7058c76d4b9d973a4ce699c8a1aa6eb00fc9b9d13b0b494dc62bf857b1a254dbe3ad851ca143092c850536d837243029b5c58523514da62be87fe9dd30efc774828f26c7050c158808ca6bf1adc869520785a2481a9adc1e90309366e03680491b354d661d383a3032d33360d68ccca6af033410188e0a5fb14842d248eb91d61be2976c52123dd21b6324823e88a702bc4368452a4cf0b5c04a525d81ca073402a83bf023d409630a9024a48b01b474e4e3f8c82499a2d4c4f31c7e16a291cd1b50151485e8b3823aa40f0ee414751ff8e9a37827e9ce531fa547763ae813d07e5476e01f8521160647ba8e8d36709e92c761df828e8aab155458e4885808a22127a3c1af1e8d0ec621a83b09b9b0ff46e64def87f237ba7f5c03d1fd53e7e2c38f9ea177151485d4fcd80723f32846c1a32119216e1ba885a9e0316047804865860e21928e0c1ad23b510ee2c5925c886310ec21851b18af646c28d7c527242d465e20391969efb3df470e51ad8afa203286ac1a321a93fd61848ff481b7138406d519f8a9e366a730c0371cc146562c391c0a30315d497e45578026) (ReplayFast.packedGroup 6 0xa5e98d8d3e84fb09f401741a1834204be20d935a80d7018c2bd803911462284452887f11121f6c92884f52492407c045406180c201ac0978cfd052e486c68c837f263634421bfccfd052e486c68c8599057600e4051857b1b464a5490f87d90fae1bcc31d887f1112494427a91a92492172c32d85e90cf2035c305841305ca0fbc1f4835300ee0a7c0bb80d30dd6013c2b6802f06f703941054297914a1f6c6d18d1100720aec045805b1142137c881935f1a3104be030806b22be04bc68880790072228c454887f10aa231c92884f51436174465382970dea0dfa14bc5cb0cb613bc683825b052e15fc1bd4297852e3442097d15f0af600e445188a5025e21fc3ed8d0724a213d450d831f0b96196c7748ca686ff440c68c437b866a1b5c183837924be193480e4297a6363462097c06304b62c245868039114622a445088a510fe215444487db24a213d48d49249268e022c3a0864d024e100c15b87430cc61bd4466885f094e0dea030c06b0f2a018206bc6fd0d4d018698c8039114622a445088a510fe215444d87db24a2035c03c80610576023404581430292002c004812f0dea0a5c40d8833108e172c03c830504da0ea408d8ec70336075c853910314a50a5e8818cca825f20cc15d83051cc20dfc10c82250afa1f3c3a987570c71018603c88a310fe494401c84f50e82137c2e680610dea440c6994061964e2c8c45287db114222a442a88a326be474c7c386b90d7602340458715118205340a38061025e20aa06bc8a310fe494401c84f50e8222943ed88471066137c14b8edd0576368c32e814d028e05240458b6516d2002c03085cd23a60c1435d826d0faa1c5446088571056035c1da841905f140d615d8df8852f00e4451887f09ea49443a088a50fb622844448b23164e34b414b87429f93095c6a74f8785764c6c6994edda68e023415d8d2c930732bc6d18cc490d746a492093468f2b01ac3ca9319101621ac451887f24a2172c455882f114201444c18a6189be4d7a4c1cd4f199612b432093bf0376260c679486b901621aa529ccf319c60c1c6cf479580d61e5498c48858b9629823cac03904b61b044508889114a1f6c451887f09ea49443a087430b9622ac417880b00a21e5444284ad0c824efc98d8cc514a633b23cac80b0f29294e0dd898383960394754822e910b352c03c8256825f035c097486b914621fc928803909ea1d0432d85cb04b6137c2778adb15be17348e986b90d763c9a3cac8a310fe494401c84f50e82196c2e588a50fb6228444486c104b60c7c27790350e86440c66247438af6018c924808b07830adc47643ab834208ba12bd1031a9501ae54a806b178908b602893bc80d701ac26f86d926322f3c02284df114622ac43f882f09ea13cc32d865d0cbe172c50d85cd108e20cc74791d3060a092c3218a93151e1ac435d88c110e22044489822d17ba12b40dd9275045e04940a983ab1f0d08b65d48643152210ac1168743176908b60eb83050496013c0728ec702320ea41dd83c1028609b4116855f0c26185405d872f08be1a0c32c938904ae3bc2116c0e5032e45d420b81e305f20da4116474383461e2c31341e5857207940a944ef80a20c7c277406b89be01ac36ccbef0cf7486c278d2d111450dee19a830706f501ae98d806a89df075c1df8455823e00a414a429381e61f02035c59917ce15ec98c88a31142222444d84550de601ac00080430a222ea433c8fc90d62190c37387930c6e07a40f1829288ab4c64455882f114222244548855114621fc40d857b0b32137c33d80010006010c2888ba90c86474c22a84f109de2f74256830724ea45741bd467b8d821b6435c86bb0f290a4e5da93b71df64e22035c88910fe15ec3608a93151e096c27a84f30e820a4c35c86bb0cc623343ea85b90a1e143403588ec89df172c33d925d03d22ed222ac043175222a442a88a310d63a3c360825b0cb613bc4428bdd095a0c1c92a837b05360bd4476873b0e861152442ca9100a20c7c0eb83bf01760a3c8d0864305b2188c9d981a317691e564508889114621fc2bd825b09ea13cc3a0888500d61e54476850c8f2b228c43f84f509e61d045498a8f04b61e5233dd1d5030619ea442c8a310fe13d42798741114222242bd8a93151e096c28787958b723c9a36cc8a30527137c149467d839642fa33dcba924ba2ed2106cab904190ede26f91508673165c529432f8b2e47341568e56852715ec430420d86622a246148c3b041a30cc9eb8c3b171a30cc15d80cf064a234412589b5110a0b94207840b0826197c1fa89db13a227344c08751095a0524708420d98762a2426f820d189e15fc90d829311410a5e01c921b114621fc27a84f30e8222943ed88a1111222a446386f50afe4d1c92491a90cf619f4331814d028e16e446688d3105649643ea83390f2a1b62149d013189d08361988b8d1852083402a8982841b30ec1988b8d18522a24149832f06aa3b7414b8c41064e12b418389d109ba1044204840f07ea26044ed89cd136a0edc1068762852f033c2cc83bf052e01d407180cd02624c6408e88a30b9621fc9284297877e2ad414b83f3099a4f1e0b684149dbb2e3461489839016303a197cc3b0b321b0412d8331171a2a246dd919b004a016c03a8c490af60cbc4f589831dba3104193830713953b7612d842b077e))) (q (ReplayFast.packedGroup 6 0x31e0308fbf00be4b6c67781e31d7e331c0e880b30606059c0ff820116e62dbc6a080cf1ca6399419680c7200e2fac01c901d1a5e0c8c12583bb0fba046c08b905d0b9603547e68d5ca03b08b41de8d4d023606bc20d85cb1b5e4822803c1671c1a05bc3ee83229ccb033c6e2855b03a2059c96d8cef16e62dbc8d18dbb17d6008c08c81171e36399420583bb1ff734bc1228d4d057618040d78a349f7f017c6254f9d94363e1e9af887c89973efc9b543c38bc60f0c08e405f80c2017c2658f87008e013c36c85270a422ed45f38ba91c0a078c31e8f959cae46ec7d44f878a4e3e1c28f8e0d0a422f9c03c8e05233620c410090589f0f149c290851f1cfe1b4e0238e0c8997018402f86d309953c662e592508dbf0ac483546d38dbe1b4c78c4f77943622ec72b4f199a8a15fc35b864909be4da431e91d310fa230c9288a1b0b9632dc0b381d123264b1411e498390fa286a36cc017003607ec0e393208da71b7c36c857d0dea192431e8a0b0da614e46b046d98afa1694450889b0c7a1b6403c89828db315f42d288a109be4d7c36c8d609307165c702919b239a078c15692b30c691d0e0ea8dce8dbf166436f801700a2013c06681e303f61d0c66f8ebf196d1d0e8af88a3114a21fc3ed8a1b2636260a36fc0cf1e0a166426f92db0dbe2ce459a8cdf22ce3f4c2be863d0e8621f444188811afe222444d87ff109a229435885a10de6395c65b81d101663adc18181e30c6e1e4c3738679268a34fc96387dd083234d275bc0cd0046045c204823a9caf174c0d48622916f192445b4743819e166459a8f0516723f4c9288a1b0b9632dc0e8811b01660ef41dd83228dbf4b6c0678f050b321b0426f86df0de618f48af88a311421d0c43f889b019a49440f185cb1cae19248e986b123da459c305857d25851d0e02d803911462284452887f11121f6c9288a1b09ea022c2e585d105761d0c78c46df8b321b0401c86d90afa18f493285a91d6e22a445088a50b96215444d87db1e3236ec36f832d0576472a78cc02300b601e40448cc50286289e0e881188dbf172c96d8599019a078c72b86350dbe3c6469646df8bd216646dd80cf1e0a084c9bf851d22ce1b7c4c78127232e289a78cc0cf1e0a2dac66291671ca607441de811a9d53106c4ce46d980724a5447b82bb00d5132e030805f0996374c5eb44cb89961b62197c079065e466a36cc4df1ba61b62265c4cb1d513b7618f92769d53374c73fd31b17cd39960678f050b320e842048fd28997137c6e984cb17de1bd499192649cc30cd435b8f768997374c54a8a911e0a033c8b393611e0a16645488a95019e3f4c40d887f14362ea402781d125b602cc5da84cb05b2102c5e7811b008a43fa265c3df1cc20c8c26583bb082939860e88a951522215c78d8bdd01aa49f272bcaf11cca3afc6e28adc89df07442774dd59436404c43e4dd3808e294e2a88e0c80bf018402f851f0a4e14845294a899d3e057404e4a53971a31240b8809d21be0b3c8e6405f80be30ea369ca5322bd0df60b3820d83a60efc08d405f841a017c030408d91d23754985405f8426017c03c8c490af6457c4528a890fb6368a02fc57d15662adc01c821309be374c61982bb0c7a457c45188a91142229443f885511361f6c9288a1b09ea368c045808d0e82173432e8c4900be14e42cb931b23a6145c62786b50bd21bd4460863310221b4c0a883ff06f9374e10984df04b6457c4508a8918924c6c9af8c4e951300e4451887f09ea49443a088a50fb622844448063235214449a3808b024e193415f90072615294e45088a310fe49442e588a510d71f6c444886a9063165c72b48298bd2464a359c6b324b108361068b8c90074d9c50d416f809605bc93347dd83a6132c1dd84ef848a180408d4331859e15448ee860e841b0184036820d14da303a106c63d0ba6286c441884d0c46066c0d48c1b03f63e72097c06d02e23eca030ca89066201841068d41025e345213ec0e3005d04be5f58039025e34bc15d827d198e013c31f84ef1a9a12b40dd91110b961f7467780e5039604640a188028fbb18fc0f493bf104e20a440d87db1cfe060a277c27d198e013c15d803903ae13bc67780e5060a092c7ca824b060a0aec01c84df011a368c0a18d5d022e4c6c1d48d6304da4d7c41844ef83ae18fc027803903d2068c88885cb14a61f643ee881b1d26060c277822694a7075c15d808d0116050c00580090236060c1d48821060a4812277c0d51d5109f615d8149011a1f643eb8833108e21fc15d803909be0c141258d9f04da358c98d8d5d00c61f0407b84f2825f2dcc5b78039014601448898cc70c7e13bc6a684ad037644442e5812f19de03940e58ec702320ef40a1822f104e20a443f87db223a016c03193b31aba02ec272827c825f4efc413881b025d13be01c93b709de294c677887d001207a47fd4a53807213bc78c808b01120ac40a18856919b137c3ff485783ae0efc9d387cf805244f23cac0390292286c2e981b5220913be27a84f30cb6172c27747538a724b1a106cc4b00c30cc4544806104191b5e474829b029a374a23ec32d0dd110660d7847c80c3018420c8d032632351426f8639a6be2282253c1e90c6d10660308d0317ae0a5c98c80630af600e445188a1114a21fc44487db09ea49241bfc08b01af196c33c82b101ad) (q (ReplayFast.packedGroup 6 0x415214bc29701ae017c9dd8beb1aba40846b1830916e22db401f8585201e3a2471687e10fca2224440929f26d613d432685b90e82496446650219aba403c01f86c12056160c810429781ae017c14b90a51e3a38140f181fb198e33bc1848900a14b0a5c0b8806d01ae017c26f8b6f16e635742c18551159e027469782e30626412c7308d629b57067c6d58200a01313a412a802e9cff17d4306459d8742047214bc0d700be029c14b8d630b3a035c02f8d1500da4f2c6638e519caa1f9c527c84d272928be35a87fe91d718ec8f8459d85b634bc42887e90f964f5214bc5510b3a017c06b8d15052e34bc42887e7109a1fa441c831300da00fc475914105624f2c9ca8cc691d7345442887e7109a13b49b6459d80be035c68a82971a5e21443f288810fc235fc2cc8b7316de00fc27a865b0b3a05ac66390cd19de4f3c852459d8cb6345414b8d2f10a21fa442a83130b32029c2ce80d1065a0c945278a2f043204bc1bb459d9a2a2dcc5b7806d03c6483416782e31de233bc73c8a6d198d0a5e5b98b6f1a2a01b47d993a302d633bc8558cc68403067c853412f8562483206bc0d70a4e04bc5eb812f01ae147c036859d0b2e4dfc28b85f3052e05c4437809d04022cd474f429780be035c28f812f052e167426f803f11d5295e1d78a5691d7165c03685170bd23514681857f0c8206e405487e10fc6226c45190dd1c7d167609780d70a4234fa14bc0d70a420a5c097c0d70a42149c09786f50b3a39fc5f7459d825e035c2ce859f0a3e017c03688eb0b2e4dfc28b85f31ca20bf40b8886f013a0804804885120273ba43f04e5191d6165c06b851f00da145c2f985e9025e1bd49bf859d0b3e1bcc02f803f1ca22dec68c902b0fc21f9c44d884d03724e5431a8627199618cc0f18787226a1e4c79084930f6d39462cb806d1ca123ae09786f501ae148428f8d610b3223ac0b88649202621ba475c05f007e035c290812f0dea358481587e7109a1f846bf87e91072147c0368d1111d634b4189936d272a13b4662914105624f2a84dc9190f2d404e8f88611027a4b22475cd1116d62d9c0368fb3274605ac67690cd198904be02f80d7025e404c28f852111d6149c01f8e7f17de165c03c85190afa416633c9007a00e40aa809c05f01ae149c28f8521025e2f9c475c06d05fa05c404e82b111d6165c9bf85171c0a466c2f98201065a36e4804cb251d3d23ae158806d1a5a2d9c5b58db9059e0b8c1969288825f035c29085270a3e04bc4758be7178a2fbc2bf86411c7e2284774c89b258d23ae02f8309025e017c01f80ab0fc6228c774857f00be035c097803f01561f8c45188eb1dd2147c2cb806d0a3219e4803d38d0fd13ba671f8d1891d7035c290805f007e02ac09793e31ac21f8426f9012825f035c290805f007e0c2405587e311464c6c71f8d1081af017c097900701ae4162435c61126c61aba418d13b23dd035e2be8bd7217e1bcc59a8b3901ae34fc03c8597263620c206bd0bf0de600fc26f80d71a8a192442188eb10d613d443e8889268a1b0c3ff48eb89be1f643eb8889268a1b0c430486b8cb60c0c01f8ef70562099c3538d1f0cf24d1444587e310fe02a4774924c908700fc0558e2d0fc21f942e5886a81af42fc031803f014e1b0406b900909ea46bc43e888711121f7c9a28ef708060a6c42188d10581210e42188eaa0131b0484d90090fca40843ed82671ded426e43e888711121f7c9a28ef7268e100c133909aa0134934360806b0b4600fc30d80a880d7228c452900900d5035e01f80ab0fc21f9444487db11024d1477b80d709e942fe01f80a7217e35142bf85a526ea228c45283030fc621fc3ed80a9249a13d432d8ddd1dd3172c80581c3196e3ba469a50bf8d820a5c2bd91db23de4a4c9ba826700d54166803812f00be41646818bd71a8a15fc8b7505997ae0a5c8b88d02a03f0c4c696501d8c7a38f2418c8310a72192434585170be6399c3df87bd0ee61e848c384a11e41401e02f83091ff700fc7dfc0ab1ef71f8c9b04edd8afa45ba6c5c40907e51a7634e85a4825f3b746c5805f025e347c05393d29dbb017c6c580a7025e0c2419293d09b17017c6c5803f1a0606e436980a89ccb0b6c9064d8b80be01b40538551159e0c9418489d2959f012c6c546d38fc62b3a265c65b0d5d0cbe3208e3c818f014476e406180f2165c28c919b055a473202fc4cb00c2031c28f8fbf0da6017c19793ba8db30eec08d44cb80be031c030851f1f7e1b4c98d93ba85fb012c70641ff8db24b6a064c41b05f9031e0308fbf00be031c00b80470db22fac67780c903c603342cc81ff1ac5032602f80611f7e031c36c8cef009e3afc66340c780be2dcc5b780611f7e4b6c67780c71c0a35742658e651ac63dec5f581ff00ee03246ea8cc702ce074475b823b09263f4a6eac58509be37520ffce051aba03342ad8dc503fd3dee6e980609ccb4b6c67784cb16e62dbc2cc8355019e03348b38075116d132e7028d5d01960344036855b0b322fac6e28d6303ff331c7bb8ebf143618bc26540c780be01847df92db19de350426f81e31d7e331c0e880b30606031c6b1858903fe0cb47328e611a5d39961168d4d10ca1adc3eec00f1ee907fe6e2855b03a2059c0ff820125b633bc5b98b6f1b763dec011807717d6046408b8f1b1ca6102c1dd84091ff5) (ReplayFast.packedGroup 6 0x36ac6304b318a9e0e3c1ca8493211508e60e2811683f307e4683864b012907e604a81f900920c0c17082390e1a153c6ce919f072a506c93984bd09923c1c1868af283f307e404a42eb861a2ee20fcc2eb03f2066c0e98bc5217a411c158865b04ce2c7467e41f985d61c340fc8b3105620b5485e835c83f30c0c77e82d521c6039481884cf26864d8c0fc830d165107e61668d671e6207e2871c1ad21c548a60d68cd49dfb3bf41754b3186062cc45e2940d217a48a48234efd8e1a0c0c5988bc5281a40c2175c30318de4e8ca1d409585d63bf404a9419282a353291ad235089950661709415061a34bca04cb1d0cb606e482353238a7a145a931c30d1a59438e1868cd8812b3bf404a82ea9e370efc939802902d6045a04ac0951df2341a04ac2e106063c6c0248d1516de2dcc0e98163099e0e2c04a823b004601c4037849f21c60fca892c7ef1b0221fc45084f30c36113278dcf1b208e0b8432d8b1d060600fc05487e3114647dc3798b3120613c6e170830328320c0c170819b1e3640c61868cfc9e37058c2678b3104760e2c37981e3065a4c8a77ec2eb1dfa31fc17081b9208e196c58e943a9dfb0bac63f830328760b8493980251e8231ba638c65b05622c725e4c7e326d50bae1758f1b1a9a2f2412d8c7f0b0200fc5a58bdd168e405c77e936a97930bac78d8d4d007e31c45e480a90fc6228c9844bc99792405e2c0803f042a085c90f4f1b86065084a1d8e0f06ba08862c08303007e502410a86f3089a449427a8217015242f43f182672881085e10b82211f490bae175944b1a0e353463f85810606015416a942304b600fc5a68b4b17ba2d1c9b587e310fe02a427a819b0cb6405c14890310286055c1299263241e3c6c6a7832d09861c041c6512590fa221c6c087df2249512e175944a97930c345e4544b861a348a638c30d18e10bae17583bf04b60c0c01f82d5051e196c27a887d110e22046c087df114a512c9d18b0d178a3454584858123654e8e1df805505aa0a3412981d3241239b426784770e024e8aa25c2d518de321c92d9208a89347dc3799124a88f41842c0844d017e050c487c63b121d44968f491251e49511602e91e90b0247dc06082b11b2d510e31384170f0e11eaa20cd2f0b0250fa92dc6f30e02496c64542eba876137c175543f964e2c8c9b58bcea87b457c64342eb861a2c9c5918bcf1a5e16049b5915f23a622841758d811e4950ee1868c7684fb091c13e508b80920264845809ca0d741ac829447d8cf211f2a1cca550c5e4482a1bd41b00e23b9aa1ac3f306960e4ca19c4970dd94aa62a892a8a02f13d4279865b0b96405a265c4cb09e950c61a4834d21ad50be194838ea82f01cc9e5434b8696505a2cec3a70b3950b626b838ca46b18ec2a89234a8570c64a105429897a3c1a944c03f2511509e2688394a84b1544863542387420e94146542189a24f52a0fc70f1f8550762a692a8a8371d6c3564a8b8a9e2a2aa0cd273004a4292a0bc34f07e550569848e379c6e471aa09cd8d0d96414a8aec54b22b950466b3838ea81f359c35751978a96465a2d8c5350b1e16c2888c54b22211f1e01f80ab0fca1f6c2a58e2d0b961f1c32d91109b170e846c5540d807e2c741df92730cb600a427a913d110e050c3ef90608b5b14d42d6540b81561f8c45187e11b0216047718f3304361132a04c21523ed4ffe38593fea80f1c2c3535405898a1ef2157c077055d500e29c94018e161aba9ffc4d1071940e643f9038842b160445188a1114a1f8c6c087db1e7a3ccc10a9060a7fb21248a053f78e2e1c7c3ac93f6a7f7072411d53f98ac23a0a9fac70b07254f8e86988a0a7af4d7c0e18fe4a7ab0b543858394a643071499053d38a661462903c319240d48b6202922c9cdb133c736485d88f6217423b53cf9106201c08353bd8cee1aaa9ddc025003a025a868c74d21a14ede039851a868b0d1405453b39e220e4a9d1c49906c13e9602e8fa4a72f1d64374538d914222946c087db23651f3e1df87cea6eb00a400e811ea6d71f643f791b2a6c70e841d18476a64716048fb91530185415e29a9056a643039478d47cf8f9e49ca98fc32926ed3b8e7448ee320c12c7618c8b1ca5b7172c7a65209899e4822968c51f1ef30b4c7bc52c38eb21ef295bc58126e522564738894868b163402e87e10fca36043ed80bf01820d1404452778f261eea8e6c70b0b2a1a1c93b91e7239a359a959d27b1acd4a7e32492050f7d4a262c683431b7b36f405552778e1647ba933c7bd0f7e497e3b984a10f4149668128198a4ab162c3ff51a7a34e1692920c53d256d482618c8394a40b472c3a286aea3df1a1c35651cd869e1e7437451cb8d5e1ab43298676921f078c11f4345824a12341a2890ea35f1a1c3534daf883606ac6d78fe4a0030ac4800464b8e16192c76451a38aca15742d9512980f2145a100c20103d244a28cbc7091f85457638486aea27712941175135877e4e5a888c7090c8a21aa882c06d159d06960d280a8910b00fc27a924d0cb62212880c023220143fe15d931f10a105be20d8dae81af01b40b7904a80bf035c02f8d40a17f154456750a582d63eca810c6490f790a5e26981c9047d017e02f830900be00fc05587e101ae0a5c98d8d6309be1adc810437b81c60dea810d0d31ac51b7e36f837885270a4c044500f8cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c8e54adfa36a02aa56dc51f218e2b6c38582e1014e50ba56dc51f05c24c041a4870b28363b9a3e3c19903bd0aae1df82aa8d67402c6524537a0162e9a155c0550555132e0e181ad19c511be237811c88ab008c08b444da1a20a32162c2d1058a0fca1a2c1e71cba060a173c1c30372341a155c4f509e6196c2e58454854f286c441884d100e174c75f80d91cae078c94c810084bb01cc29b932a849f15ec8ce40ff854e0aac1f9408384da002404180fe84430f7479840f58af6487c035c57b007e228c45088a50fc621fc3ed8fbd00d613d427988cd01df1d042e686b2812b025407782e101ea1c34110854f007e02ac3f288810995088638682e106060e3c1ca84930a9e0274208941b137e402c56e8f071b2a32bc1338265141a37ac4f8414b861e353207ac09501de03d40a5900b194e5054663414b9df203ba07acc5b267203d4643854f0e1a0b8404e8ac715860c0c1c783950822124c7838d95287503d677c8c6f03620b8472a87e3208e228c32d855124b61aba077c095089a02540a5825d007e137c1b1805d01de03d47718e891c5a1f843f28d810fb6220404584f508061d04871805d20c6329a07ad00b0e1a0d8c65381b915be2b6c01f9047217a02a432d826705621f8c1a2936b1996161c82b8cc481df017404a836301de03d4808906b1a2903d656d8cc715be1f1a077c05d007e137c1b1822120223454127858100ba40445868b09007e137c07784f301f603d483082e7241d08866538adb198e2b7c1108581202e3cf412d8bc884bb316c5cb879518dd052e32580950296097401f84df06c602ac71687e10fca1f6c44084f50e8244445f58cc71dc601748f4840321c544461098363089a41ae01f80ab1c5a1f9444084f50e821f6c3f084df1dc601748f4840320d6438e1288292a0d72b6c56f923e84bb052c04a933918b5052e04a906b089a052c8058cc68297017401f84df06c6160412e90471c4602a485e916302961f8c1338adf26d5097612e84cf2016390e0e18cba889b402c5d4425d8336160401f84df00ba438c27a84f31c86160401f8adb15be449430d924b22961132127d0471c46052e05487e50fb61f843a0805d217a41841498267029503be02e803f09be221c43f87df26d641848f4825d01de1f320a5c14b049d390e07d80f520c2390c173c7d905ce1f0a871c05d10fa221c4408d810fbe2294a23506b812a402c62d4fa5835a3a9a2d6c58f0b5939de0f38e769e630f6c1b04efd82ce14e47d5490f8806017479280bf0532243a6cec0e5038a065a633c8711663239437c4a2f8372070c633484383a6133c12243478af6210a139c81702a1025604a8273068e0b84a0e82e1007e02ac71687e10fca1f8c2e588891102228c27a865b246a15449e5807320d63572442c0ab0fc6228c3f088891b0250e4226481385c2505a3fecd81111250e21aec6b725110d1e139809505c25074643834705c200fc05587e10fca1f8c4448881114613d492d865b0aa24f2c354805b00e619e42888c84868f15fc2bd8c8b21be3212139c273012a0d743fe8a2f0ffa00fc1a347fd85aa00fc1b18ee31d12050c3f28881110a0efc02a803f1dc6050c71685cb09be3a243f0805d04b61f943ed91e9110213d42018741049e1f0406a8119024616ec07680a71662204c3fe815102f2084c0ee4b31807e3a243f287db23d2220427a8ee3080638b43a0824f107e0b0414c8d848f8f3a2401f940b247d09ce04a835d04e61f1c517c03f01561f846c0864b178a152c2c5906300ce2f9c2c79118921f04942468dd684e70d7404a8273121e2fac5e28581065d243e076803f1d1201743f08d8120c62c2468a8b0d247d09ce01f8273068f3efc5f54273842603b401f84df1dc63a2402e87e10fca38b46c08d7f0fb622048f484f50562100c32d827322c60d1c6ce8299121e34bc5b882610b9a1f040918151101e217c0708489091a0612487c7e50fb647a415887e11112084c275923f0eaa414c5b4853909b64a7a1a3ce2d007e3a243f2888109ea1d0477187db23d2100c3f08d8100ba137c3798701256e358c6978b710b1a0ad4130865d1e4a02fc3e08347024a16ec3fb8a2f118109ce01f8e890fca220427a865b1dc61f6c8f48403056238b43f188a30fc236040a1805d042603b426f819b1662367414c8273099e243c6978b7116da09840d685cd067e1f040919146921f1604226890f017d09ce01f81c304e62d2c91f8d4c9b3b3c946c685810b1a35748d78d62966300fc7718e890fca1f6c8f48403110213d43f08d811c5a017426f86f30e024adc6b18d2f16e22db42c682b504c23c9405f87c1068e04942dd817b228d0d7604a8b9716620d7401f80af0fca220427985cb09ea196c3ed911096630d7432581b918dd0d7601f80ab0fc6228ca1e41f98c3638f204ac30f06ba07e404a830306c62d3463f8b490e1a36745ee82e1166136765a38b4b060600fc0dc9047015242f432d87e30562099c691936b068a3ac42c38fc89517162c7d24a35a3da50d21aec35d151602521aeca3505aa0d740fc8a3505620b54a1d81b9217928d60fc940906ba0d8c04a81f90e1a28d401f84df00ba06e48b19047015242f432d87e304ce50fc59383450b0e34cc82b8d2c946b00fc5cb81b9208e02a432d87e5163a1f6c63b8267011600242a58a35039a) (ReplayFast.packedGroup 6 0x4ea212fc2eb065e30341a48b8b184e097c87d8c4284bf301412f432f85d6097c19786b306922e9c29b851f201e450a359c32f05d6161429186b30d6e13840dc8f3b1c5d0cbe12f82eb06920cbc6028be0865f097c16a82eb21a2147c1978cbd0ce65002197d289065d450e16a9400a1a3097c16a82eb21a22e7465e50d1a28a0cbe68a82eb85d60cbc856c58509c240468a891b09dcf1e4c3da432f9dce0cbc1754ee785d62834653852120150bae175825f180a31126c7c54528010bae12f82eb2022363a711c64324d5363e1a48c0517c50bae12f834905d62efc602c2d5173b1c2c5c242eb84be329c16a81bf22860baa5c2c6730a8a1aba175d1610fc2222468593450ce619e4354425f8692097c1758b85195a33ec5e68e2318612e161a48521173a2e146028c1d00c60d1a5ceca0d0a42402c64d42eb84be13ac6c78b9d05d6097c1a48b8d00c614846078347868e417a707c52126322e96031852111462284452887f11121f6c27a934522f2022a5cec2eb04be0cbe60185210b0a45ea175c25f05d60c342908585065d0d1e3ed93d885d7097c1a3834905d60d242908b9c868f0c3429085851c7a18ec1a3425f84be34bc1a48bcf0a4a018c7078c05183a052401a8ba50111383e8088cfc84bf42b412f8e0f1dce3d561868c289dcf383c6148525006e1b0e2c284e101564dcc3f08e9911124d14361889e8d5315143544e0fa02214940318ba520be303a5d2c5250b0a3d5212fc25f1a290aa606c8fea84bf312c6638ba5215a383c0a481b9006e018c2c284e10d8202bc3f087e511121f6c402905f010e147c158825f01aa138c283834901461c2ca0d86af0d5a3b9c33c83ef07ba01dc154851302ee00bc2f484fb0c19431e320924aa15b0d245c6834917524a245e24ba5953616145d280631aae14948568c0b184605247aa8088a15b14948088ca11ef64582808c5250b0a45ba5d2c349177e2e249448ba49cbb196c8564e238a4645126c7cd57028e363c02785791a9a129e2c284e10d6e0c2c71184a719dd388e35b858509c203940e58dc10abe227c0cb884f218d363e9d1852309c21b046c78ca51436397443e4d8fa746148c8898cc68d9f0c2c86841479aae40446c781471895129e20d889f109e405a0a3c0ed00c6148c022858509c234545b68b7122da06e48238e230fc21f9432f865d0b9a222444d87db2492022404588cd0d9e051c13086b50f821c5431f84a70ff1363e022834917862e2c0dc858509c2363a808cd572746148c0319010a77b4f3c50d53a386922faa9c8c7e7109a4302808cd1518964044663536b8fc24c06270935ea53f03949e450d18836405a5afc67905621ab2580cfcf1f5116de20282c0869350941a485b72602027c5808b5e9fef01347fb4b0180da4cba2dbc06d265e3be41a4809f160216dc8688aaa8b6f0d2404f85b716aa4dfc5a88585163600f4170929f0c821d6c2d18e3f0a3e42ca9b1c51f258d4ce60e58f68a6573a644645235a46a433294fc8a30fc64a321a4c349014601b4955929ea5630c0c7ba52ab89c60134731529f813e2d6294cc56703314a262708e5524b74d7c3f04fe59e8a3f92925c1e9033e16246d580a900221f843f1889b26d2228c31b86c51c7d48fe2a392d8888f00f42234349a7e20d228a8c6b722a148d69cd91b99046232289dc04d0a8e435c04b4349a1a20d22871c197218f105c80bc24b05fd0d2677c83489fab069c20d824b0d6e0c2c9408ec0869301b499782e1013e16dc65f8d571a16311404781b1202e39543f38e930aa202740a190d706920e4c320913a953b0ebc13a4a9b9536302c0208c2c953700f401d8ca88af30c749ef409fa7e23f548dc809f0a3e0b8475a409f89d616dc28f90c70af22a6c54e90e3233650c404f51b99df243448dc51db85c237628dcc579181e15e48898c28a33f2b8456e83f2a2c718f42e991b89fab3f54868c2e127b53f567ea93010af2313a7eacef909d616dc170857918963f54290851f013a05d40b0825b09d63b8c2bc806d156a4ac46244fd58af2434412d84eb0aa23b8c04e816102ea096c2bc857d156a30a432086b722c60d247ea516389be4aac3798393071e134419451478096508a894c6b7272144962a886aca223201c41b50e39862148461750d1984e444c606506b85c2446a82bd2b90139405e036834d019612541c94ccd837233322bcc4eb0af216de2a785b69c8706fc7214fbd96f62dfc1f94e3783f64fea6cdc1710c923d7a648c415079a1c643a48f629793070c6484adb861a2c92506ce37236115e62a8857891c306640c981c9084d15e677c82e1218e2384275857906920d3404e8ee321ae0e8438e872b164a19dc50689bf04d227c22bcc8e100da36ec2bc919b05c2366c8638adb0606383c9319031071e1bcc4df91db1e06099c0d88cae95b723840368dbb0af2366c56d8bc89e6311940cb4bc9998e0cbc6534adb91c24ce2386c8c1075a1fda2dbc5b70692164c863930105c21c3404e8ee30b6a3b9c2fe912891c3147c170809d218e13ac036817502c22b6c9bf85971792238256dc51f05c2027486384eb26022b6c1a4834d1dc6435c38e872b1ad619dc38586a89dc71d6c38b872127792b6e56d84d105c24fd272ed35f1a2d2b6e28f82e1013a431c2758adb26fe38148cd8349093e0b8486b8bc98e3a)) (q (ReplayFast.packedGroup 6 0x18ac4e0822f13ea280450f81ed0866216a576c0a1008e3e2457691b115d226ce2bb8dbf1ed23ee44d7c31d03b515e655a83e307ce05e41038578935b011c7c4457983ce2d3c56e804f0e4e1c741d183a1135e26b42bc8b490f2210e44d94b4f8142160406c8b4f211a2a4403380471f122d9a5a7d0e71002147c29385cb1d862d6229bc31b00a214da5a1c24b00823e7a56bc0010006423255dc3e307ce0e8c1d3820f03212abe0f7914e952f2a5c05f4a99a0c62a5e6c088a126112a1e293880295030e941d08ed294e70c347444a71806616043f087e50fc636043ed88a3289126163f487cb207922c6169914681bf037c585472d8fc21f9444487db0a8a0b5e2888b5f1cf5047e02b83a1074e00cc2f0811d023e050c0cd9004831b0e841d39126828f0ebc20d89ec81bf2cd40c6814681bb07a4320857d0066492c6d5819f0022037c06e8f3d0fc21f9c3f18d7f11361ffc74988a326b64e6c31b877104564c6424087970a4a247445885ee828f166c1f183e704163cac7028b67028e2dea0c6c641166a0d240c6915f1146229445587e31d1e1f6c41782d727f61cb44c28a9920be364c03181e31c0a2aba4c2ce8f06921f8c9fd872d014629c45ac8053130929c61f283e307b20f9c889919e930b0f941f183d907ce138c731805b20be467a396c34914e629c488981b515020cbe19790c085af2cd41a48a91166a06342be916f05ae2ad499c8b5885af2cd40c6857d22de1cb48af88a11112228c43f859b074249442e58ec7155e051c9a28abb0cf23a0c35882d68e5b457c45080a3074a0e9c2728079005e015c0278aa709be14e4938935f1575063605183a5074e063439685250a4e2d9c2728079005e015c5ac472d86922a420c6c51f0c8215f41a480a307b20e941f383a702ee39fc4c28a73036a06342728079258e00bc46180531d1e4e54540418d869219042be80a30b362a1c27081470a422a5c3968a811e5616642e584e30aee3da40c686230ae245f445a49858a3e19042be83a10a4a149ca038ad7169e05249a78dbf130a2c7c18e83af1685501e05183a5074e139403c92c71c0a00bc46481e300a620bc6c98ad29cff39fc55a53fb9caa45b45394e7f86920f9c1ec81770a3e19042be93fb14e639548eb87e10b96226c963872d8a3e1cb41f38e7ea7f706e41a483e707b205dc28f86410afa1cb479e85250fc21f9c44d8e93109a4db42e593fb03c6381473f53fb8c6a364c2f4922315ad38e601d8e389f130e941d384e51f114d963ed9364a7eb13941d283a700923e229efc06d25554f6e1d183a1133a266c216899ea7b3036484653d78232103408f53c9833e4f229e7c7e1238d4f266bf90d30022429a9e2c0e508464f22874c5970a5a01e428c85e100ae140c32984e501460394874802ea1eb39543f38e93036243d29d4c2270c6a226c41253a391464b067479394a51339cc9e28632a35b004c869500fa01e50028bdcef107e60d340695179898a3f82871c3491789097e1a48147178a097c7c3c5250d87161427086b710c24d82175c0330a4a1b0a12fcd15028f3e1c12f814722f2013c2bc858509c20d245ee86b70376438c18180b303960bac5da50e3809e0d2435b857917ba438c5da841b113e44b4427800f05fd438e1a486b701ca072c7da8dc1235a2f3c2af87cb21c540de0e58fb49f0f051c12f903706923e1c6ea8673179e458e1869162a2f30d240a38beaa2c7138492d92baa06f051c9d1834917c628347c3c3491719129e18793d6828f129c12f91230b0a13840a3852509e313c48a64147828e355a72cc6731bab015c2f085450a05129e8a186b70b0a13842538c4a919b00cc1df805500c63bdc04482b10286396493942c785aa19cc58e414784be0b1c0a385a1809e15e20a3c8cd058e1adc275825f0b0a13842d084a7028e30c22d0c0390a46138416a8b1d0cb63e1c27a44a79e7645b2163c6b70a46161427082c70b42097c6a68dd504be35342538d2e9bab3ed40cd81cb0d6e161427082eb19dd168646685a085af148c16b48cd8d6e148c2c282d68b431adc2c28d4d1896070c71788cd0fc114de16a942285d7106c7e7935a84bf0d2481b8bc5206e329c12f82eb0a6e40dc67e85a11b7e342c6ea82ea8b4314942c284e106061adc125863d23a63dd444588a3268a1b2c2d04dd58a4a37528a8d1d3258140de29b82eb04be0d2481b9143179e2ea41a484e122a236fc5f1515186920104181831d17c62f7435b824b075e46b441c826d04ea0ac432d8d8ea28716142928fe9229943462909112a10f23f43af5037a15a0baa707c0391c1d0ede35b83b6a02323dc7f4c8a31f3b138481b4b8b89ae1efa404c65b0562501a29bc537194e097c29b934f05d613841a48809177e14847ce480984be14dc7da819b269e0bac292803522c6342a29bc53704be4d3c175858509c2404465f453784be4d3c1758349068e14dc2908be28a6f097c1758347269e0d248898be2868f018c292834685d7345466383490a6e2fac28f82eb04be00d40a485231aae3da46df8ec311be066c181831d0b96196c6a68d2f075e041c4048839210d14de175825f0692444c6ab8f691b7e066c181831d17d6353401a81491a5e0ebc1258fe90cb609d441b88070a6d1ace2e58ec28a6f041c197c5cb0a8a3b0a175ccc71a2a097c9a78d570d6e) (q (ReplayFast.packedGroup 6 0x273c21c879113b90aa603384e107ca0f8c1ec83e707460e8426784770336074c0e4919f05522bc2010c20716ce019c2708363017a024c10983a30142029449c8ab515e2106c20e8b49099e24fc1fb84b1004224ac17483b105da478401d80d915d500860508ab50042081c033830313fe4cbc5484207908a2b0c06f84e3074a0e9c051802f00f2016c4f1809307ca0f8c1ec83e707422a445b38b350a4a081c59282e5006e0aec04587d90fc6214455a85771ed226e46e281d5233e0ebc5a4420781be138c1d283a7014600bc03c8b6713c62a4402d8207060627fc98b8ab493ff00cc4ff4207874a0e84103484581be138c1d283a1074e2b0c0518349005e016c03c8a9116ce2114592934f156a00cc4ff830305aa0a32422c0df09c60e941d380a3005e01e45b383491522016c04983e507c60f641f38037108a0c0c4ff8ab524fe07fc2bb8b4915e237140a3919e93ff15ec2928093015627963f087e511121f6c28780890a8a274e2f481431ec121161a480df1522096c27183a5074e028c017807916ce14946df8ab515b615144e940df81be2114561497f899e11da422c04d108a2a4402e8059164a16040188017061a092c05587e10fc636146c0888911460d0c05f8b7b10f62d9c292890194aa18bc2d1484580a62ad2041c00b0105037e02680df15211cae0e4819081bf015c06f8adc86f321141bc414787460e840a344fb83f606420f6c5cb023f18f48eb40df80b2014c018801701261cac39383e507c60f641f38ab5023e2cd479c8fbd0f42037c5b386910a4a2b6c4188545141e1b2450a40df9c0a2b6c06f411f80a62ad402c8b25002e0c4c42882bb0fd21f8c42a88a3023e07b437a814316f643fc881852516cd07b602c8b2500a62ad442887e311461fa442a83d9009a0f941b182e505760c4c049811f0de619242a286af09f6184208fc09311ee0de45b3832d1e42037e0f181fb12022bc2049c59b07ca0f8c1ec83e701be0d8c04980a300be2c2c5ac84e313c62a4408f8e6300b2015c59282e5233e05dc15d814912fd047e04980df06c6166c02f8b5913c62a4458581ed00b601e45b38525228a047c56e49e381464f7a0f6c1ed1569024e56180df0666024a4f0cac323c23c9486f8a909397228c45087e31b023c02049c1ed01be024c4e0c3091569024e06f836303da0f941f183570742277c4e5832708560c9412d8df913d502460498091005d26fe6b686ac937b148482349b780722e924d5c2bb228126a632d91408b3b190c8db4437866607bc89b42198aa227920f6c219135a07b45ac80df06c6166c02f8b0b16ce2b0c2908d651b02228498c42199522086459281ed0432037c21b83d907ca0d8c17283e70576167457e89a902ee075c7db86030c8627024d4c3a1074e25fc0a48ad3009e075c08b459d85760d8c2cd83e507c6017c1ab89b7158510de06f81ed043226a41b183d907ca0b9421b8af9167e2c4c29382bb137e190c3ca89c115a2181c02786010b3910de06f81ed043226a41ec83e506c60b941d183a1086e12b457982bb137210b44dd443781be07b410c89a906c60f8c1ec84dd07ca0b941d183a113de27fc4de843708360aec9ed8af3162e2b8c29381cb0f2a2b324d4c36307c60f6426e83e505ca1cac38e83a114ee29e453e84ad14ea19dc503421981be0d8c1f183d9043213740f687270e3a26a457e8a09167d26a606f83630b360f941f1805f06ae086406f83630b36017c1f183d909ba26a41998ac293530e8c1d089df13c2278c2168b48843307b41168a9d161507b61d283a100a62ba40f6831f040f19cc14a41ed81be0d8c57485770af20f941f183e703da01b41ab8219040e4d044d48af3157a2b8c19981e7135526a6574857903da01b410c89ad16160f941f183d907ce467c5b38ac316862bc210cc1cf157507b65928ae903da086458541ed83ae07b210cc0df07b20f941b182e507ce05dc10c8a9105762b740da8a2a84330f9c1ec817701be0f941b182e515d236fc0e7846d15220f8c1f382bb137a25fc10c820b13512bb6292905e95d32d2406f8b0b06c60f8c1ec84dd0e4e1c74504c4ad0f220e8c1d089ef13fe10e450449b7866626da53ac9bd04d227ba0f6c5e11f6d037e59a80df03da2c2a4d6c0a1135915e605084e300a6398a0f6c1ed158508562f08ec283db16040f68215033e15e456b80a894e3228c8d588a08af308540f6819f2485085610a857900ce07b42c0906515e202b40cd8aba949f148404a421789a21e4210ac57903da0c0c10a8a9111622b6a10ac5810066149410a8a710b46085c79e457995e2293c0f68abb14ea15e43f04a7583363cf45484a4f83da293c3f08af1014a2aec0cd80a9015a00c401e83031f1222c458f4a4f9b02418c0f683e507c60f641f3805b00022d9c57881b9014a02a495593f50fce2d64527919e83db2ad405081ed14ea011c7c4907500ce2d9a53ac1ed0af341d402e8a9083db2ad42bc88a1116a07b453a8abb15e129d60cd85810c864c2428f8aed14ea487c57490c31d852bb6984851f0c86066c0e58a9d1e923b0a54ec3e507c60f641f3919f16b2202c54841ed91422ad40508579008e3e245768abb033607b45b391b116b107b62a38ec30b960b8404e81430c0607b250fc24b1403010454e41ed916a2284412858107460e8432180b1044e) (ReplayFast.packedGroup 6 0x4932578c04d1ff12bae2a7870926092ba602182a695c7006c7cc4add837e36b47a84adb8386111a569c7930c652b460f1819b04792b36012801d01312b0e49f8358957b127c1af485d893e477224cc3db097e126442e4abb807e3f1427b4a7d8a7e29f254ec1b521e12a060f98fa91afa448253ec5e11dc929e69b681b921d622fc0008e9922d529de30a93c494eb193c79341a5807639f471281a494df06c46fa8e54948f07bc31e8623116a22fc4268d81105e229c061822b06da49a2520c0d921a928fe01a82929473052480a4a2b86a23d4a50ac6f51b0222840584345903636041a24a0f80e6146434b8098941300fc26f8a0893ff1fbc44588a313fd28263ff8a078fc245924ffd41323ed27be0eb8dc0913f1c9c44f4919923244324f0c03313bf1f8c8b249cf835a3cf24e0c6f50afe169a4d6c033015d26ae0e785aa933b079c890497f860a398221ac7550c9a3d72218ca39086210d451f842f148110d62208435148d04ce09881330199062660481a91829042e09b818902163ec249fcdbb093e033249cc04b2112026a49ac1d120b524ae2cb9380916314948b841398b8e04e4075487380a24622422c05d260d1cae18492ba8e4f208c4278eca8e3b00f495b4579a3164d1229bc0790b2e146211cc049047113ee2bb8dc4874f036412587c5103a49f211cc3a1074e058c11c40158496106c02080d90aae005476744ef9af64282258c3a1074e3822244d21b0dea228c9b9884708ef00146cf441d807a3efa04fc09f01290f9e29391d087c736041d8c8a122bd0e964db915e872f14e48f7435d8a4e486c8a98f6485d30c241ae42a981460e941d384e52595099e0b88f60840f17d47b0418d8b9605ee0b880df8aa23eaa010c0210126166c1d083a716b2037c5488123158605ec55a8047135a2d9c290818d166a0ccc8f087ef10fe286c56e81d11b51063606f8a911df2024a0bdc0df1522024c77c802116b200fc053859b01be2a440918ac30b020f941f183d907ce2cd4199817b01561f846c089e106ba3ef20bdc9c11669048e1a4805e81bf15f406f8ab500422d640bd8123033638bc3f188a30c7a487a0bdc59b166a017c0c68ac30fc2160448d412381be2ad40108b590a4e024c1d183a7012a048c27d8af08247037c55a80930746048c592817b169206ac754417b87460e84267831908ed048e0108b5901be2ad42938363007229bc049821304b62b6c05587e50fb6220427a81231692133c0d6839707460e844cd899d133e09a420e83f7011612c40a3cdf110e5048e1d081ab13364f6c4cc82690712265a06fc0930746037c59a8537164a048c56181ff15e2051c0bd8b49083606bc4ce417b87460e8418e897e828f0f941f183d907ce07440ea919f028e2d22091c09301be2cd40108b590b020174091887d110e22046c087df114a02fc90a921f03c6050c31d8f5e824701742c080df166a024c29b8b2500422d6401c852714de494427a817b024602fc0f1820703e62bc2103c3a3074e071c0c8412380ba00e429384df0126084c1cb83a307421fc43ed921523d20a64201826904c227b43e28489024603cc6eb417b80422d64293803909ea494402e858101be2cd40498537164a137c1f283e307b20f9c1d0920f0182050c3f887db23d2099c1348261139a277c4f887c5070613bc079919e81bf00845ac80390a4e166c1d283a106c6017c561858100ba0ccc06087ef0fe221fc3ed84f523d2196c15882bb1dd62c92010c3e507ce081c05e858100422cd419980df15ba05ec548805d01821fbc3f1818d0af215dc776807e831b2cd455a89c11d1105ee06f82e915b9037e1038021166a0ccc05e80df012605ec548818d156a45843f08d8123c23e2405289c120a22bc20c6c57720b626b40be81d523c22bc45a487ef01b2206c93e417b840e008459a83330b0202f406f83e507ce020402e803501821fbc3f18e8f1066458455a85790aee01fc29684ff0a02172c32d8f910336070405d8b4906060c7c4d58b2480430084578820701be024c1f283e307b20f9c0bd919f0352063455a924322c1063693f85371692051c592417b81be024c0b3818c804300840bd80df014a3e2454884e3074a0e9c017805b040e160404983e507c60f641f383a30336071c0e28ab5233e3cf43f08d81017e078c0cc852d0abe3dc408f417b81be029427183a5074e00bc02d82070b020e8c7b4819126b22ad40f1855f017e1fbc3f191611dda2b72010c207017a037c271809307ca0e941f383a1074e008449a802f00fe05ec578817d156a0aa44cd81bf1b522b72154c3a1074627b4393871d03922d243c889fd0866136c4f7417d8aee071c82d417b81be0e8401083a313da024c0be8ab524fe05ea0bec3a1074600844f683e507ce081c05e80df09c60e941d38935005e01fc1548b2516ce019c2708581007a05f40c0c7e1251905f66c080bf02fa06047f542a991620c640bdc41b169100861038b6700ce13842c080bd01be138c04983e5074a0f9c1d183a7004200bc03f82a906060ec493f8319156a2c94125803d01561f846c087c1017e078c3958af101b206040bd8add03a62672395c3a3074e1caa1d8cb4901be0f941f183d907ce0ba48cf83af164a0b4c54042e981be024c0b1818c8553081c04987270e3a0e8c6df88b1156a2c94154830d1692)))) (q (q (ReplayFast.packedGroup 6 0x272c73189e51cc231fa4f2c27b1a8e352c1498c41139615dc7dc8f8d0b9627946838cbb036a019c8754a158af6285476c49e59cc63be499349cb97ba09ec6a38293188215dc7968cbb006a15147458d231396341c6a580630a4a13847b481c719c6092c06c87c326c1272e6a58bdd00c6149413d8d47052631042bb857b229a22943ed905f13950a4e6a5829313ca341c57988b117b92bce6838af3197639543f08d81168e41c463f4b479caa1f843f3884d04f6351c2bd8e230de63a642a3804d169a2d2c5a38b49069201b469a86f51a9e4eac8958ea3023e036c358873d0ed2172c47a878b1c964cd4489865b0ce60ac44388d2323fa09346bb4af384f6351c6838547009a029c2f0816b1c962bcc0ee81190236008c3a6809b218a4122579c27b1a8e1784725816b0a8e01342bd80e5023a1d345798d231bc200f4306840b015217a46ef87e10fc6016c44488a30a2602c433c90b295e709ec6a38a598bc2289e3398e4a93cb0a4c6a5827b1a8e27945ee8ff718fe3be47f78d3493cb15ec13d8d470a4a00cc03189e51e790a4e1498d0704f6351c3fb84ca93973cb465d47f79c860cde02b81670bc23d32149c21305cd09ee1498c411396341c13d8a0d1a9509ee13d8bdd0a4e166c19b82931882025428380790fee3f224e5c27b17ba149c2cd83370526310404a8b4d16921fdc8118d4e8fef09ec5ee86398a4e0dfe26f863922bd0a4e31e87f705262282153c05d06864842149c2930d6e137c9b442938b3609ec5ee833706fe341c5a68b491a9e0a4c8118c7e852709ec5ee85270b360cdc6a78039052613d43808a58852709ec5ee805d0a4e0dfc683859b066e353c4e582a71a460a4c671803909be1c0452c92510b962bcc79487f10fb641848f4814304c2289c3e14af38fde3ca252cc27b17ba166c19b837f1a0e149c01c887d110e36043ef84db16b1289e06a80d91976013c51349cb8b3609ec5ee833706fe341c1498ce3169a2d243fb88a11b02408c7948c7e8fef09ec5ee857d243d0dfe1498ce30b3609ec5ee83370a4e00e432087f718fe272c6a783511e72466c02d8d4b0af6467445188a1114a21fc44487db09ea0dfc9a249cb84f62f74320852709be15fc35b93e30b451fde0f38ed485271fdc13d8bdd0526341c293819b0396167465d47f784f62f741498d070a4e4c6413d8bdd0526341c2cd83370a4e2d345a488a3114a21fc3ed92510b961fdc63f89cb14b232ea4e5c04f01ca3b1c94191010232156c20693568fef22846c0827b211e2f72149c1790b3609ec5ee83370a4e00e426f8b4b168e07fc0e38c7f1f6a160402e8d23139618ec2d18ed5246e228c45088a5024a21fc6c087db24a213d4060808b091a0ad415e82610fee0a4c3e285bb0f91272e13d8bdd03fe31fc02e8581038e149c01c8f0d10fe49442e585d31976059c0278f4c84f7368c4508d81114621fc4e5859b024631fc5798d0703de418c890805b0002352c27985d304f632ea579c9cb15e6286c65d4da3a2be272e2cd812318fe16042908d4b21be353c4e58d351b46341c0f78db70fde41a26dbc5211a96272c69a82e1282e32ec6d192c11a0d272e2908d4b21be353c2cd812318fe160437a89cb1a0e07bc71f9153222d272e2cd812318fe14846a590df1a9e0cec37a836300e6147c0b88fb323b231048fe89cb24d12bce57985211e392bce5798f5118812bce2cd8123014e025469a83631882166c0918c7f16922bcc2908d4b00e6050486f9417214a132c6a782b123fa1bd46db4af398822bcc6718f7b23492bce6208b4926ba05042e58d4b26ce2bca7a8c9350abe457c4508f531b02338c7a881e322e93d4e2cd812318fe22846c081f31ea3166c0918c7f22423c7678e8d4a9dab160402e9155243d368e2938ef917b929664058bdd069231fc2c091d4854f29647da819b03a2071c26d8cbb054e338a52cc04319763ed40e886431a0d223e2f485cb1f822952090c6ed0dce0cb433c8120866f34d46a6805f18fe223c19b8d4a911f34d46a6805f18fe149c01c888f2436353c2c085a50de6017476a87ef0fe221fc3ed84f50116196c15891ae911f01742c092bd11410cde02e85270072223c9a28a5911462284452887f1b021f6c27a84f324223b646d18741066e23b252cc0390a4e223c9a286790b0246a48ce88f70c5e1bcc7998a590fde0ac481c86a6911f0174447888d0fbe1fd4452808b24220dac47b4d83a0c6360c8b64f498b1636043ff800d20c53c9e04e8ae320860a0408b4f09819e3c147e9419da19a19040ce81492121136626c90289e0345b431f901295af06b42c681e71e8a1f8456b916a9dd70c2469a4ed3807e14844184ecb8a6201cc16d86731cea4d2c930855b1f093aa60a18fb29cff01cc5674e7d82e215444314e638a923a2a1a2c8a3068a2282730c349264d3826038806f21ae37d62628f089be300dc15d808a9baf0aec8f54dc18b4a452c8304dad8a8a1ab26d4c6bf217535f63c38c1589b61c2c7234ba583a23ed25bdcf3900ea0d4438093872821282635b8a0896cf14e48e64b5f80721f6c4408fbb23d12d662c0805d018240048f446a99cf619e415886a8969f15ec29291689687153c6d24b3f9c0e0d5a592c52320812c7e2f491f0962f16444794a7d80ae29f2589c5411c552bf629a8e2a95f3163488b4af38a42) (q (ReplayFast.packedGroup 6 0x1ace87386b3100145161698f429bb7376c74451378e122d22893c33b0b1a20b288dc527252d44660338587067620b26bdcd7b2421445e0ea8f68a22b160441646bf90f6005c2978f930ac21afc27f85010b7e3c52882c48d024a217a880c5271b81435627384e30bcd37de3c28ea4999b33346fb8c28a123138c33b42c396de10141614f5f96de1d9c3998f5e9c031cdc3af4ccd861a3332646c4e309d219da60bd0d5212130066468c009817305c0d48c0a9927324c7008ca09927068c0da8c929bef068c60d4c01980237dc6014c01836a068c60050ff8352304a87bcd41060a34ba877c047016543560dc81bf194143161848cb6a18706e40df8ca6a17b06e49145077892a124c83b50b385a6428205dc575017537062c08dc09bbb017c69c4609861237722e1c1f31f2904e609c80eb0b861822850ceb1159d427e1f89382a13306e465248bf8c7e22fa848cc23036a302a844c95512660dac494507780da032a247c6cd091d0f0e1e18c3a923f247c37c50758c7e18f46804cd183b606ec0d78cd0a07b35340e081af19290d661ab909f06b136be1878dae979306ec0d78cd48313059c0c481bf1791062681e8188a0d30a649164bc184be2f02832c75b0d55414634886aa997306fc65c4cd399a63532824c7590f69362e3ac84971b1540f681e81c1035e300281ec1bd179137f62db87331bfa1d7a81cc491084d01de03b80ca8bff1b2c47642a38bfe14642fa429f85460a7a359c51f0d6540a601c858b217a402c05487e50fb61f846c0923c9e8705c47a14f2782e2446a779c09d15c63bcc793501382e201cc29d91d89b8715dc6e15005a1de2c860f785810c861fbc45188c301862c8405848bfa72a06d445f882f044d40062f48f609ff306d48604ff1836a43aa577cf3d0fc6228c5774fc98ae623ca7e2c5211e193f0e2c988f29f8341dc72a4fbfa6221f827dec05d25353eee3fa908e951707bc545412180ce161c0904ec5a2da06e47624fb7808e02da7d8c1ef15f13e7e2cc806d019e025c04c893f02664b52480c58110fa22046c08889114a24048904da19b021f6c4878e7a85030a046d04f9988561e2a14fc29f005d3e4616d92a89f13174c8eb435f85420d7a7c2c39d073e1f327becd710ae13dc629785368a8315042b98da495d306a457447398e7244347afd0f711f909de01b808684df09dc002826e9ebb15347e14dc39b863b0a32ac65504b13d5e38c87230ced21d612c86570caa1a921fbc3f7119610b443a92f69ea71b046b5491f91ce247a7a8c3e907b60b927a5c581068a4c2278ec7e31c863c72791d12122a6093a78ec8a3049d3c3e7c9905d0bd2016c94d486f83f621ba5a6c5e90b1606e45a64f0d80ce2a62780c6b910e1294e0248a529dd706fc71c4ec79f5246e431a42ef8f8a0bbc2ac42f785ee3b3a080cf4b02012d3e0318b4e9cc33b048dd8e569c871ff43f04e11813a026403890d69b53019c7ab4d718ac236a21aac3551ae1372e30a86131e2936de02083a69b4745940d69242883f1dac3c591f3083d368620592ea90bb0a8442e4d838eaa0ff414d8dca896f0e8420583f2879f12ec1e784b69a9f159c2b487849a971ce4708910c9a8f01cc298804d1f5e02642fd8697276d34d66e3805e965f13840318525165d348e8318d07a2a638fa671c57720b524ae01b82bb1b4106760f4819c89b3192426c43c3861e3baa164c2a922290abe16482ae83d701541e1406983d601a211cd37f1255050611c81409977072c7be4c7f860a3c8a620c0e51fe124264f1890897bb153c8824b6f880a4bc2583c093160d2d260108b6e92bf161c78742638082098a3fbc05d1b050a4e0a48a9c83b7076c8cb8d4c851f03640d491e284f70aec01988511aee1f9400592de84af013433982db0a060a3c0898e7483b71fdc683829304f6351c0ed8bdd0a6201cc283857d12be31041738b490a2e17a45a68c7f069234d465d87e31146095c0584cbb83b62f741a487f705ce3bac0564b4da2324a6c3f0918c9693156c2cb930f18fe28b62e58a7892bf0a4c0ed8bdd0afa09ec6a38531009a1fdc68385771d863bb42e58cbb036a430445a8d8112be16542cb8d4f18fe07bc7a485550185257e6838b4d1692493c88c8c7e83b71fdc683829304f6351c2718b4d169214b46718c7f0146165c91185370afa1904691857711be3b0c77686530b9617ec2fb8fc7197606d40a490c1145a257c45a81db0ffe185484c4d23852609ec6a3852d19c631fc3fb8d070afa3c046204ce384f6351c14987f71a0e190c02e81ef20c61fbc3f987e31d2645b46c98c411976272e2bb8eec8fef1fdc620827b1a8e272c6718b59838e3da25a5c7990dcd272e5a58c7f04f6351c3fb8c410aee272c5ee82931e5207cc3f7881b1f523bb465d4b4b84f6351c3fb8c410aee18f42be829303fe338c6e28e051976078c7d4881b0a5a230c96347f793962f7431e857d05261fdc67184cb139e1f843f1889b1d4e228c63f8b47a6c6457a4f2c1fb1c091fde4f28d3513962f7431e827b1a8e1fdc79e87e70fc62134451862724d21e1c3798af389b6391a4f2c9cb17ba18f4149827b1a8e2d345a4852d0fee3cf43f387e3109a228c31392690f0e1bcc37a8d4f20ba192403e807b1d59272e149827b1a8e01cc0b88af084af095c37a8d4e852709ec6a382931882) (ReplayFast.packedGroup 6 0x24f435686a71bc6181c300874d1242251470a893687072564494870b12ae1ccc1b1802d003e009c01589490f7e1ed426884d70df624841fc89430eee48b412d83830d2a253c13489371bc21d3c9b4438392b21c2c3df87b512ae1ccc1b189290eee48b41c1893312aa2dbc48188e712a21b2c37c438384b61c2c49484e909c613941c18d6d125e1a9c13293090ced1dde27484e505320a6c4998d6d12a10fe64ab892906c6147c3bb83f9053224ca37dc9590e1600b4015801f004e2524494895512ae18144a1859f16de240c47383630df5181630293698c3225124bdc4e909c61cc439d87330cee25ea6ecc01f004e376224dc3fd090210cc24d5367890210cc25952338c8a468a819c73b0f150fb624b83ec9dcb00e491940c9860e03225eec34917b91a362ca868c8cd719ac81941558ce60552648c58f27a50d4e0279398855f0d4c15745af80fa16ba2a1c5431dc91a3e2ca868e92bf0f6c648406b8a4601aa07ac52101e908060cf8200906b00cc4af433185c60cc2078c83501e1020e0008082a6c718fc9d44eb782ca3ada896c589225910666bf8418a69b010c9de4f038af63c0a12bc54904ad16760da859c980300d49a649bf832e30021fcc4e909ca26fa07cc42b126e24bc1fc846d01f224929adc1f319a937de14e8932846f37dc11b89249bef00b400f8027005625221f6c56d0ad60fb42488df6a6b3118c77d5287a50e34e29a0c56d0aca124ca19533d988a0c346934c0b90b2302a99bc7470bcd3a96203915a96a700845a949178eb21dcc75243b3922e0eca81fc0330a4a3a243f1895e9caf0c2481f421b9cae41cc10d8fa8a64736044449412a62b06ec83e530d854a1a42364c9510d92256a984c74d126d25a6217842d12d104360868936a60f157400f80b708da02d2388c6430e214bf649b842d12794bde4a08959088a24da882c6f525f920ee882883b05814bc6007826c9e3b148478e8e2e9da70c2437a8ed2a5df14946c34415a2ce10528ecc1710aa24762597c24b05762cba8dfc1a7008646fa973c049039602ca96fc07326454b5e99b88a0a3e71e643c2507d8b06019c0f780bf181341f475743e780720f9a42cc1bf10b1205660481bb1029463699e8628a31714bc7c951898826463287fc1bf21fd3b5e18f86e0984332840de8c229813327c40a81c1180522be3bc8790817702ec6814815902a06e46044815993e3082073c0a500de039a2ebc407102a04422dcc5b9231222bc2eb45ff853a17fa1c3c38723e5126e1ba84b28317062c24d8ed6850311c41404ef388c6462a750c0491de508d611a8ea0a5ab120c2594e03881211a426e44b9880212e4701915aa13b151c73a40d3a13a034a1fcc3f925dd122e092848aa59701148d352bd8dce0ab43764c09836a06ec60449ef8b02190c59091d30d8e1b1406192d70c6d1c462c083450b4d199e2bb89ee8ccb19943888666a5174ff463f48d186064a2c304c60911a230ca772c04d1dc94ae63ae860ea31b0a848c652b79fd24992873c1670bc2439a56fc58115bd1a3629d868d253946d68da8850a55704f42fa51aba35621426a5c75d0eb6145213dc31304f51a7637a869c98db104c307446f88de04622d5c1d70b5531ae1d4826e91e7138c63484e518d615742b288f287f70fec6a548f38a4223cc63651bf81b2174c50d887d110635fc403884d237d492e2bd852522991b560e7831d0dc116de14c836b0b6d0a8e14e86d50505043608692b8826b04d415147158ae613f2327c73b0ed2193c38a4a978b022a5a921c881114a221c3ef887d1b025112920c2e1255128e60da8a38a47b240450d522b8a9a507a859c5cb1c9318f49154acd914e457a146c2d321662b3404e828d0e9a3922914c70105c23c2c0ae520f8c7a49aa900c7930dd94036039853d01352d7e292900c89df0d0c9088b5f09dd47f602e85810072149c98651f78de649aa8f9c40f05420b92718ce311e513b8633985450db93aee05d830703b534d6224862685db3aec79440bb861230a4181830519fa014405d8cd5039e02ca05dc30918520c1467e8363060602ec6378d35262e342a05dc303061230a41828cfd00a20ccc1768ee123e602ec0eb828f194d47ce5e28d150a4e36fc6854ee18a3e4a2c68a858103e618f4827828f0fe6360465388c51142075c31a89c10dc217a468c8d0b1f263c8c68842ed86660bb468a92e722bd0bb6181830918520c1467e8051251602ec5e281d700ba329c01a82ed1dc2342a176c0d909be286c43e8d7f0f820bb47674b5f8a4e01745af87f1242147be49f820a9eff00e47bf91e8a3d7091c6bb468f80fa1a3c28c51e3a43623b49a24bdd97ba017a8f0c52112010de61bc8c7ea3ab15fc8ddc4df12fd446637a9118a373228c4238c7ea35f38ac34393149b4b153c2ba8da4a3571fa43e58c7ea17342e408e4d9580e614ec6ca4b7b8b322dea4d7cdbf135e3da28d2c63d049d11de18484772055467e6dd8075071e4e1c162519d843e12d28c6c49f2785462e0c58e34827f04fc9005189824e054a76bc4671dad2a26170924082bb0574038806f1511057604b8099059e05725ffc5810afe2ffa8bec523249145c60428ec4a2d3043c0bb5155868600f41868dbc9ebb2d2489b8f5c9afb35f48a7c63d0b91451e0198da2a1cf15147d5429380ba0a4a400d1971691))) (q (ReplayFast.packedGroup 6 0x7c013894904b604344948957080a256416689410f7235bc4939367127a099497b8449046e24ba132c25b03b60f3c11189250dee11844978265126d08de2ae801f0efe117c21480b50655045612d895901f20b343d987a91282256c24384b308561124191892e81f3043408a80f9125225644aa894107fa1edc4ab87631206241c4738df3093624f41fc8fde846b0a2434040f981f208d422c802b0ad611ac0cb9307022a0b3426989251a0630ec0cf8cde846b08d407c84090742043416684e909ca13741f483ed26821d348514235846a0454166855d003e02dc1e1892e846b043411b8115059a08d4195892912b224cc12d82991bfa255a11ac0f9046e102408a855d1b8a0f141e4823504b61cc4499906912ad08de07c8409059a124c26e811501f2043427484e51252256432487b512ae1ddc6b68dfd0d4e096c8ff4235821a24a208ac10d1252256407c810d06ae0b344aa908906e2124c4978e0308d208d40ed893d087e249411b811526d108d62ae801f1ba20c9c0e380b481f303e408683570ad600ac494895512ae24dc1b8892f046a0fec07682c3260e134c236845b137e2492161c95712b224dc11a83871df6256c3b38738846b03e4086892912aa0dc449783572112124c49b8959059a15b4013856508560e0c21c893d1df63bcc0668359257a0d6a07cc10d059a0f4412d892912b2255c49b826501f22484161842b07064bdc21c8235092224f2161c3d104b6255c4ac810d125224dc13280f912422dbc4838df3125e101416684e909ca076c1fd82c30d5a11443db89411ada4b5449944518ad600ac983846d08b624940cb90fe85872564016801f004e00ac3038605129103e6086892912b22dbc47d8e3307aa0b0c4838df311fa37b44978405126e11440ed83fb01f2052425d894088a30b34215832287a30434494895912ae24dc88688fb1c660f546fe438392b224dc2288924870324a449b8269129d0d5e494895506ea250209ac0270aca04d2142c481083d04361c0828507060a84166855d003e009c1e8835707be0f6c205835909c602dc086847e89c70b3437b832508f2073c0ea820a821b066c086895907020d5c20586a3059a250427184e512aa24bc350893706e609ac69f8d39187626f46a0435787060a84166828505ca1a8c5a48381021a1c641c182a1059a007c3db84a106ae3af42a88f9e8def157400f8463016a0c921e8c285059a0c8c2ae801f016e4864497438187060b341428380870f1ce43b5893c8703103c1c38493004e0e0498391d909b90e06192844e850b256412d83d1050a0a1c4ab892f070224da350c94112ae4fa449b43d192b20e0c08684e909ca1a841e886f71ada1eda38cc7590f6d1bee37a8ddc8def096c4908941129e25441ff873b1ad2227447e915b12ad0f4608686a307060a8416684e307a22b5402f8d391ab64f946ab43d18706124c20786a104b6256408682cd09d21394490894f0e760f446b687b512ae256c3b38ea50c9223f426e88ad1f311a86351810d16920e0c16686a109261bda1e8c73b0d8225446b4895711da22741e888fd0ec51bde150856d004e15941ac8ebd23da4622350c6a3021a2d241c182a1059a009c3db875909421a82351c10d24651a868c483588d372f145f1911317511a4684d910c870704342b2856d07061bb4241895912b624cc4aa89511ae6247446c88ff25f6253c4ab910d126e0a1c340c74d19190e0e086895907061eb4013802d003e00ac49989551292255c340873312aa15b42b286c10dd61a6c3af89431206167c47386f68d031ccc24189510d961d7c47d890311aa239c97d894f0d42250c2cf86f6890713a4272930c870725640868941126625541b684830ada15944ab873308020e0c37582a50d361a5c3a891f50d210e0e20087331fbe0e0c49e42a3805a007c013802b128225241128920821b1a7c086840f0f661eac4ad8699226e00b400f8027005625444ab894f129237fc47d88d5054618c4499862d124e21744a3444f8c1224ba09acac306b5043637e82cd004e15940868dbb127e3af2086c941089e1bf434f86a30d320b34016801f004e00ac09a895912a2250c4ab894f12f610043a888fb11aa0d6c499829d09060a8c141868112b60cec28487a9128e252434a8927043a12d4479842b088a0904086824286bf0a8455e41358d46250c16686fb12821a644a882cd089e1bf434f850912b2255c4a7894712f6100409a86950ea23d4449388fb120e0d7c46a8df312660a8c6b7895b0f52253237dc4e51a7d1a5627384e5255504d634c801f09ce009c2b281352059113e12d869f0d3225644a88957129e250439984010c9a1d449108662870710cc8bb4381889e37e2166c38306c6256438582cd12ae1ccc3af890311ce0e04348869712a20b544aa84e90df21b0436486cb126612843d0871921211a464aa84e909ca1a9434883f98d821be21c0c38312b2255c399875f11fa22b448188e711f62354385895506c61a8434d894f12a24bec37c89330d821b241c0892f199e3f7c49e43d589d213941ea829905361ddc499895112b635ac360919887072564494836309d21394385895512ae2dbc47d89031c66239c1c183f912b635cc49986f90d8235ac36443f992521c2c4aa895716de241c6f988fd1bda13a427384e50f5a25041c9849b1ada) (q (ReplayFast.packedGroup 6 0x17c63284050de60fe2202c03915ee2bd429283fd817e23da15fc3fd080a149415f86f3074a342a15fc6c100c615ec292929511ee15e415f88a31142229443f88890fb646a4044808d824e342c0468b4487fb0ff4202c0391a150ff61fe84018dea34621fec5250af623dc45088892352018c45287db0112049c451887f252a0afc2bc8d0b168a4c2c40788d514c223a215bc2b723c50fee292936506b10fe683a818884e700e42bd852525da4a545a291a70af2228445287410ba6193444487db0cc646a477288d3024e100c13943d5803e014c6b8857701420d442cc83d50ae10fb61a18d7b1eb10f562bb80530a8a42ec46f877d21090cfe308813b0c1d02fe02e8581114222946c087db018202fc8f49061067e0cf40928d9887a3097c68843cf86922f045e34379866a0aec18283788793007c0728057005d0e7e372925e873b0e741cf87c0878f1d3c20583ca878711c497543b5891a04946c1438783e6162c0d6906c82771d2c7664131875e4ee45004107803e0394027867d03263104107912f026204ec82683c7022d040e083800302050e0e0338587211a000c8374381a2a63ec21b6d2ff1eb6185481c428788160a1c8ff436990ce4ba21acc52512550d5e2e5871485bb14cc91142a38e6a13b415142cd88be044a161c4450e7d0a8e330889d210d0a6643492e8852b06e48334289807a41b2140c35111e109962928be2846f019c691823583de27ba10ec63d1e45062e2bd824f227e14420c4c57b136e168a09ac03922010456033929a822326dc127410f976a2f147a58b9681fb4e5466240f9867600fc822402d8376291a015c02b0a4614845f5402b97ce149c6ae40279d3e1aba00fc01f022a03e42b684e909ce15943d787a50312009c33c86e712ae100401683a10e9200ac4aa895b0d92121c07e84b30856043c39787650ef21e5c49e891d085e23fc497915b0315043e1f08b3b25d60b549ea82890d4d03f643b88ff03124bd44ab402b805a062407c801f0f5e0454015402d803e03e43d2895b12ae009c33c8189003e03e43d287af090e00b410e82950ede255449b86c90d2100b64ab802d126e24640c4848712ae10040138679003e03e43d287af12aa1b2449e8797221a1f4c38988fb08822354497867f0dde37da016c189090e255c49b8401085a1f4a013c957004e03e400f87af12a9009e4a8875b004e00b40c4801f01f21e9427484e712b624dc4948487221a216c481844125fa20fc49783a30ef21bbc39789330e8a0e042db402d804e1d6c0c4801f01f21e943d7856d09d2139c2b284830d2e1bb44008e73005a24dc4a7892f08824f72016c18901f21bbc97e81da80570d5c140821c804f007c07c87a503121d6c3a484e909ce0e843978779046e1d94272802711f638cc4ad848f0f2e3d4c4994027a5ea062200fc0fd04ca00b4015801f004e252408a80f9021e24dc1d08749122e1ef2087c1151282044407c801f0aba02dc05a8475021e0a5207ec13501f9062e11a894e826b00b4015801f004e252408a836301f2044449b83a10e92245c16e4111822a25044ab840101f244344838df31ade232c493893d031624941118443079d043e21681da81fb04544a080fd01f2044423a81db01fa0444132810f042604d414a80f908ea24f43bc818b1dea249c4a784850972255a14ac0f9127a2554377836d126504d6216813501f203f408884750f221dcc14c4111822a099496180f909d2139c4008e73052a1d244578110852b0994087821301fa08742738115258603e427488011ce6076c4b4802d003e1ef448b8745052a0a8c90c896d0586121425c42c392d6062c4b342a392ea11044b8426581f21e8c14c4237890e12044bb410f821e255a10ec92f06e62552088c1db125e10bc49e410f81f2043c132811109d2139c5878e728223043c0888327125d044675d8d02821f03e407e81150546043c6ba894d128203e4200821d128a24dc08889270e6e23f40c58ded127a10b41da909301da096c0f08475089d04d607c8749126d03f608a80f9003e00ac09a82a3048a08dc3a3878f0e92413440a895d12c6258407e8ca6846f045409a82a3048a099411b429985322532132d13723462c1a0c4c115128104d609a8189226e468c5a44189805a00ac00f8027129206243c780f8826b03e42b5802b112e04d211bc02d0056007c0138949031303e448b8298826b04d40c48924826b3044492410f821e1d1c86a411581f200b400f802700561e9c3d88236821b0c3c0ed40f9821a376407c8959005a007c013802b12ae09944a08115124a04d430e8948826b112c3d4895b090e187c8ce89450c06248208ac10d1252045407c8959058624cc132894106de24bc4ab8733080a1d4447d8e33059a009c2b28135129a1ea44ad8767090e1e5c3608359086624f477980cd06b50d664a687a91ebe256a09ac10d1252045407c8959058624cc132894106de24bc166863b0dc61ee41ac93590c7625044ab893d0902186425a81352212251410982a307ba45a21acc42b08663bec49e426581f200b400f802700560992161c02d003e009c0158369128209963d587b3046f256c1328948822b2564086892901f200b400f80270056255c202876311f6241c7198df307aa37f408a8949046e1eac14cc95b04cb18c4493862d0d2a251a11bc02d0056) (ReplayFast.packedGroup 6 0x3e9a07fc01f01fd04fe00f813e8123007c048429f803e0a7a2b8c01f2161138e00f8774884b007c2124471803e15c213cc01f04f100be00f802e8213007c2a4804d05b6026c33992610212094c12a9050859b187c05d808d178a01b4166857b1a06346420085470ce60b6c8528ca70d5600ec82c42cd9a0634648d58cfc8227152433986bd05b6138c43189d924c2428490e855f0ac2044c166840d08e23c1c7e3879f0f0918b62a486731cc9138e2a48ace889b019c2bd87ef1116228c56443f985a6012c85f924120d600942268eb0817702342cd861f0176138c685426380923c6a05dc61f04c615ec2cd8d031a1602ec1fc932d0a4238f47218c6e8c3b007c47a806d0146012413e93cb0cb63a7c35280e321c109f600f804900da23d49e582b11d3e09f4138426384c6342a23bced90fde111e3f1884708ed098e131808d0b36187c22384e3978a048c527444789c63e4464f85211e06327c823865b0de6111a271c5210af62eec184901c888f0b6c56c42a380da4292131c61d054602345df834918d212046118d0519f2138c61084470fc22a6c03387e30fca20143f4883919420ebc18b84e103c24d843168263143d18b60468bbf069231a41f68d0c8c3b0a8c27184810c3a0234316464d86163d6230ecc030a42205430c42a38c3a342a131c51f0cb64834158927904da2914005800f049a0a8c131461d89c61204614861d03c2327c2908551134116ee93c905689c7138c1b184e1090202343268c2315fe2bec5df8cf91a0a0d2401e8317038631a422380670fc21f9c3f1884d11464d841f68feb24d2167c895914f0c461aec35c87890df216ec44a464d89c6023430f862d8c5a1934328c521013d1936290857b011a2ef418b901c8c5b2ee467b834903863c74631461f890230a2271c48106421874271859b03b6187c2908c2519fe070c7f793f118d1187e0ed830b27a1138e2bd8cf5183a33e4271852120391876240857b011a2eec5df8bb9177a2e0c2908311008a117a302c2e10a92370c04e45b78e4e3d9a288c6f50b6d120623f84810a2236fc18e934f03b633f44d9933909ce329a236c46d13e1139e1d78f69033636fc181857705c215244ec809d1d86196c0a185cb143e1216888810289033444288848108fe12142738d02890b14446df848508fd14466888d0b08fe1204288861c820f157c08345118a42181430f831b19fa01148f085108c3f1484973923d194d18766888d03090211fc6858d651b0222843f8888d0fde21fc2908a1b049e2954653863b0bd205ac8f846198ba63922259c58109651856270938b22bd181626e8cd48b6f0cec8c8456d8a423dda273c5771d760ccc6b287ef09ce33540e789ab108e019c270857701262c3c67e89d91b96092c17c84171f72065c65380d500821f0a2b5cd712176108c3c691f28a23286c2798511194d12062408c6e8acb174c311455d87c63592288c5cb02d60d4a274c8a31142211c6c0932489cf15dc5408fb9194d139675388a089c70c141838cf689bb07cc10e44bb8d6e0cd418388650aae1f7225cc4df1ed912d67d1818489673b648a99104890302348718480891b0c7405b4481890211fc2cc8e8d00da12340678093161e44ea24dc01f1b963df2247c1c11c9112362cd83f8890f18f431344859cc60c8a240cd1108fe12049b88d191a06398c270897f19f9120e06c912c890302342cd8bc50246342a23fc08d178911f633c8f1288db177c1e6446b8d6e106c3938fd8857f360444482bf224111a68af8461806e018c27088a1073a1146450845111121d549a241518eb64e5a05bcf39002e16643808b7b016e15848f6408d811a05446888c29006e3d542bd852508bf18f471d445b806e228c45088a510fe1f6c27a84f30116098451f444186160fb215fc62f23510a462bd84e1114236044448d8d268a1b443ff408d82a20afc6888525052202343608b0d161211046378459a2be114601b80630af6149427088a3114222946c088890fb6363489093452352022c14e848d025a0af441588dd0cfe19448e94441961e1102046cd11057e054404685250b36346412f8c6f26460ec2227c30b143d0a4668882bf02a2023437982911a15023601b80630a4a15e447b92950cf2228c45088a505620af443f87db0112113c3808dad0d8214942bd8889011a46a2227c8f7114236042cd8d1904be442c637444b806a1f0a0a8c15119fa301415f44498c7a3baa222c035017d110e0318d811112484423e93448883024c1ea443f8af20a7429292951b82100c41d41519a1605446888b0d161230a431e80f482a30544685442d86360d442cc919e82a3344415f815105831bcc148c52507490546216831b06c60b5468585250af623dc4508889235222943ed857900a2018c2708039168a469c77292950cb6100c093829b05220b0412388411bca28fc0a8442d8a4a33e4216842f8de60e92216c57b007214942bc9295168a19e44044429a2163e743f7440b806e14941868830880b2d1472791a6857f344415f84051a062d7c61444059a06018c2bd85250b3630a467e8ebb006640bc9b98e8905620dac37987e11b0248445c28c6f07f3017c68542bf9a220afc1fd8d02857f344415f931719f90afe15f8d030af614942cd83590fae1f6c45285a31a16017c3fe8c6e857f14942cd82bf19fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a60a1906a82a702340a980670c8615ec270832f0de63f1428481b500824f64673856b0856073c1258911060a0ccc3f787f31d1e211c3e18e9305f2035420b86230c4e06442ea80f303c60a14114456b836a190c83e81da8a13285423f836300ce02f4321857b197e1424673824b12220c1419987ef0fe6360442388c511420bec17c914d0d62105c28f93890cfa078c2b393ab0c6e384c900450980ce190c023857b133a079c84687ef0fe603547478e9302d64ed493a85cb2462076a23fc0670a12356a197c57b1b6602c20a9c0670a12349a098c12b0126054c23f808d0c8617740988c790c0a3da462d8765135d04c604686430bba2b1c2a48ec30b9615dc4ec865b008e024c19786f51916187c62d81b5148231846e5856b03b6430445e88b910722014098456b958e15dc049856a8c3f15dc07687368bbb1524761857713b2011c0368eb5012e1a5c350432f8a923b0c2e5857713b2196c321857b01620cbc45188ab158e3a3c2a98833105e4ed46308dcb0c3e076c2ee8ff918b517762ee8a771e29187e93a813103c645d462d447f8aee31dc594854913b20d24761847f1a3e0cbc37a8d3282a704ac2cd876f011a166c0a981e5024643442d4cc792482316a0f2cc81069234e20a9c08d012607940a986f30b5232045ae93ec8b5315ec2cd852102461bdc02290d12362196c62d88a3114205ac43f88890aa21a9427986790b96187a0a9c08d03ca024c2a88153190216643bb41538af602c4455882f115221544518e8f0c860204270859b0a42048c37b804521a216a432f865d15822b1462d85cb0b9a05ac1a98c610346218431386bb0c9e1f5440b890d02a61e2a0f2c59b0eea1bd42cd87750af646e40584153a4162d840f281528eef011c6408b5d249d1dd664581231ab51dbe63b81231a4d1d960e784e703b504c60208311026114262908a98865f011c0368eb5012e1a5c34f85fb144a28442848a1883670c746df412b811a04ac0d986ef065d1cfe0e78f68865f02345f1832f0e7d1d5e36a87498882076a39fc067017a15ec5da810f27b2147c10a8ba8865f1cfc5eb86d503b606ec83887ef1d1e0cba39fc3631ed24e846df450d86a2054224dc7550eae14320d9c08d025606cc049859b17c62f3c5cb8a9509362f5c12f83d517dd126e04686430126126c5f785a3a372270224dc0530aee2a5405085990b46147c76185010b96126c7968bb514822ea22d1c6430af6168c4518e8f22462ea40da832e8957172c9da41b380c6149492588a50fb6417c455882f0c86166c0d9867f006e022c1588419095615dc39b825f0e623da438083511e56066c95183928e6f3cb462d47319e5a332a255cc81011e32fc12f8d5b0b420d4479581db0726078c0dd92a0883332dc8918d388367492c0318525114a1f6c82f8d27224632ba098c1b302610eae0a48a8a82a712b41d5412b811a1484786808d236222ac41788a11112228c43f90d10c861cc4290857b09c2024c39b804509e6173439f874917522e5c05b85991e723cac2d0830300b6078c12581db0a1e1f040dd8419025608ac11387c9095620440a947498e02383c046473f8b361cfc3a3cb970e8b097c5f7473fa362228c43f8521008a13cc2e6857b0dee197c45287db114222242cd8063268a022c39f8a6119151cfe270825f16f210d439cc6bb10c11cde8d887390e6d1b5e290806300722d3c9a2808b0dae13d239cc701136e2f3a39bc59b18ee097c69947318a421c64786859b00be31da38cc59b00be14847868b970cfe31e2371c1430dc51c561ac87fd0fad1c4e00d91308def14848d8804516051bbe292806315311b9603384408dc7172c1a9450b89c2433406c9235103a142c3e246c9a5361a8e87890eb0bd24e7a350c6030bf6285a33fd24b22960d6230fd0c90c19120627a84f30e82173453a447f808e3e7a22ec1bb03462eba1e7c14306a506662f0816b245d02360468d1081cf108c6a740bb861e02b2046c0e7011a1c0405d847f0a920b8433f8198871b1e643dd419981ce023405d847f0c3e120467e803d069231bc03387010a920b84a0d84e1012640c412580ab0fd21f8441c8d810f8244846c680d503c60cb434a8ca701b233541e78dcb032606640f0846308ba0e3234ac04d1baa17840b5865b21711a462a4867f8ce61aba25ec34f071e0e4c25e8328879f1524170827d8e021aba046c0bb08fe039c1708b9d01ce02342cd83cf18de019c68c861f19fa40c41f640e79a06039c05d808d0cfe09f2340c54702d62b8c737467f81262f1458781128cc701342a28f2d0bc237540b5923f2552156c2b08ae300de01c434f8697023a47b470384b684fb187c184827d01ce02ec04680930cfe198c05587e11b023594637467f9e5a37545e28b0f0ab6158491f92a900de1a7c74f86971c0d198e01e803b19350b362a3806d009a16640518fb902d617846ea88ef1bbe1584167869f0d2e47b4703860d07e6195409f427d9a0602ec046861f01ce2f14036827d19fa3b8485285cb023e329a13ec093009a2c3c6b8854700da0c24051803d10a21fa441c926f0de623d49d590d7266a0ac474f827d194e047c2e585030c1a196c8f5813e84fb01346b880a31baa196c13e40e79a06187c166808d1a322f141848c6f1db244643f782b10fc64aa48b08ca6803f007c0734661803e) (ReplayFast.packedGroup 6 0x15be2ae8bd689231b04109847fa2be00e445188a108c221fc6c0888904e6494427a8d8d20a617442ff445188a21062235d12317c51146891855d1a7110fe45084611b02359468f4419814e141c05b84190a42149427d8be2883304ac360859b0832017c217d15f18f22e5c08986f3136d1066010812b014e141c05b81d1009e15ec20c859909f63c140678dc5011e2d745f18fd30ac23adc0f1863d22be2284444889b268a18dc33c93128833448c640435998f22e5c1ac8c768477058c6c08889208244846c69053205a078c1968679004601bc038823b0de2362c08b4327a0960b8c76d4219a4f64c82095c0a70a0e02dc2cd8327025613ec3ba8d5b0a4202f477c8d4506b60ccc10c412b864e04ac5f743278256029c28380b703a2013c1938ba50b4202cc0ed83031df22f3c1978bb503fe1b945cb4327814e141c05b81d1224610bc0b190ef06060c9c28f8521248a027469c841919010c9e2179123064e10a463c835b066a0862217d1230256166c5f18bd700be12cc5cb4419856244621e0c42f0072018c292857b0b4a464421f88a10ffa3c8a095c5250d8604aa197c1af08d50c9e2cd86fb256d0a6e29286f5243622844528d810fb63b641ac8273190104ae8918525014e141c05b81d1009e166c6ad812b1916017c0ff8fb51b8a168467980b31a66156c0ed824b035e106c181915f24a62282095c16716f20744027812b1a8a2e946998451049e062631d9158825715ec01c816716fa2de429284e1022647f437992510b963d3408c9193031233cc06a85e90ffa186c8d487d711160d6440d8861030e1dc42404113807215e494a82bb053502de088812b04c602dc04982db0ce61524832811284af0c9c12b40b784c60234088812b016e0cbc8d88c44865f0f045fe8bdd1889098e088812b016e098c197808c87834254450432f8dde2e32131c08d022204ac05b826324962e32131c111025602dc5fe88a50fb62284444808d022204ac05b86c104b6024c1318b8d1572018c9a28aed078219e46078c451d0601546b84263914a1f6c0468111025602dc1318673171a018c576874484c7044409580b70b36017c6224237848e00ba05bd317011a02dc033857b08fe08dc290832f197e06d49ec8ce70832098c69c4419846e1484047851f05b6019c2bd8d650fe2223489286790d46144a197c2db0c8603b40b5832f0832215c98a81da846f0b6c033857b229a2a5c7a588a103c636044448d8d20a60cb433c856f092208dc2d490d125a516a66b28cb68adf0b6c18d8701071d08de8ba82372712159c2b78efb0de112466b28cde88ff3c34132c52104c902de98b80b7011a024c32186c104b6320486891b118b6228c74783c1172e0b6c24881db08fe16a2248c1d7077e08dc9d393750956318223fc2db236222ac41790d118b61484563864303763abc25681e3045e050c2a890a50e2601bc038847f03d2318223fc1cb27124f04524849107e50f068d888a50fb6228444488a310fe148432180630dae00e4928934509ea022c2e883c0816f4c5c04685990126166c05b805f08fe2d749f340b7863602da23fc59b00be34e45f18063249622943ed8aed197e11fc3bbc22d03b511fe031924b114a1f6c5768cbf0a4a22ac4178643037612b493a822f028607a467390b306a510160a1810284c70c6c23f423783960c7c131412b8256044411b84050af602343398c4f17fa285461d82d522163604450924b01624e745c64405822204ac11b808d189e2ff4622910f236108de98b84e1011a10148568237190111fe2b583f8880b11fc645412b811a190c088812b189e166c12f8c3b1fd22702095d317011a10143bb859b02564fac5f14777a2860232202c59b080a04ac6ad44058c86096c92588a31142229443f88890fb610141b186d71ab510162cd8764853700e4292857b252a0a6c202476580be356a084c0a300da04223a2cdd5181d1c6620b92588dd31e4c374413182622f2a33fc1e517c504ae091874500bd0446088812b011a3f14622867f01191bde35181148cff30cc3778b8d0a92019c2bd867f183604542f486f7033606d4607816b1cd51bde875939f21e11a860b580e5039a39ba33fc24b00ce13840d1899d03ce4f6484687ef096a303c06a80031066218417886948cfb0d8c90c832b0789187e47e8dfe8a173cb42af929e8813206c8664111825602345fe8c330222311433e8c4f011a30cc30f8b8d009a15242858349064a182461d8643157215ec04982cd1ae2303c0da83c50856102493085cb0c46213445380b10de623d435280270cae007a204c06d156e2acc55c857b09c2102405886f311ea4eac99a8655003e3a7a204c1b511463a3c8e990c11d461ae435d85cf0baa42da1e2c1db03c212b41d78a3b146e10241e2450b811a15ec619861f171a0d2430485490c86024c192824b059a306c0d18c0f03b201042858a3c8cfb30cc0888c450c3e2e341a48c3b0c86168a30fc6430b36492c33f8037114230ec5a7888904be05249a28c4f181e19e49fc8f2c8223190c2cd81230e322e3412f8c4f0e0204420a9c5770692338c9d08fb6826331cc1a48d1a825704ac098815300ce02342a48ec30b9643ac2eec19b1ed114260da8a4682a70234098812b02a63f1469c8509065d15ae18e81cf21dd1426033906b02862a72197d241197d)) (q (ReplayFast.packedGroup 6 0x15ec14d826485ef228c45287e30fb63a241b88e7a8537457c31e88a11c7636041b380c084cb00cc292857b252623dc9b988a106ca47920c4c5250d82037c0c492ef04c7037c619418988d230aa0bed22703b504ae0e38fb481bf029c28380b702fa39f40c480a70a0e04ac131817d1f6a071c13280de8257029c28382630312099409582130312166c06f81ff190207945cb829b085d04ae0c4826502fa062412d812b065e157417b432f842632fc5d48cb7096611fa17bd15f114621fc50d8bd3165a2cac222418982fa3a2c28f82f682fb029c283817d016e1484292851f025606241978b591b7e237c88b83030cb610fc0ed8ef9179e2ed406c8a1f240649f20c4c189014e141c0be80b704ca141c28f8456825f196c0974457a3b205c40378fab08a34b247b043598c7a115c9344189814e141c1e180b682fb0d6417b817d014e141c05b8ef901be071c0ff812b19022e5c62d8a1b110e22043ef88a5268e093c0a1818886b30bdc0be80df0256029c28380b703fe071c1ac80471902316c50d8881114a05c4228824e86b3037c0538507016e07fc17b817d025632041ac90f918b511ae4018c5488330d2463b42f781be029c2838b59016d05f60538507016e05f417b80df038e3da4033812b083211ac5f18d271ab615ac3a4441984261064148847e8833356c148c29122bd0bde06f81c702fa3da409582f7083211ae91e843f9df22ea220cc0df038e3da4197cef917c50bde360821308fe1b042348d2685df3be45e5417d85ee037c0e3806702fa0bbc3708303065e347c1f68d44865f019c28884691a650bbe09582ef05ee019c0958511199648f46ad42f782fa1b0421f915e82fb037c17b817d0add0bde095855d05df32dc91e8d3884e72a6404641e59bba31e206fc0a70a0e02dc06f841900a649fc9a782730256325c0ed81e519b109ce029927f04e6036425f427380a649fc0ed8dbf06060cbc7b4819b100204ac5708ccb20460bdc62d41e5875e11b206fc0a70a0e02dc06f8ce70832037c17780c706360d8c0958cbf04e60b4c0f280d90af611ac3f788a31b1a365c2d24273825632fc5f182ef063615ec270806304e50bbe177836303ca0bbc023927f092213840338d271b6e076a177cbe309c215ec248806309ca09ce01a81a901b209cc0ea82ef133109ce23587d91146022c2d282b104e50bbe7c08ecf103a207c17744e5892200d403184e1063a349c1d381da88d7206c235441989ca106406f80a70a0e02dc2ff931719cd18660ea8ed68bff036406384bf897e076a2ebc643011916a602081c106220ebc9788311075e3e2a272c41901be139469c8cdf035215148598ec28af3400452a44e5814e141c05b80df09ca0f0c67344e58aba029c28380b70832037c1e184e48a1f445c0ed446d8a8a11b476144e589ca374c64044e581b22f8c6938035165d12fe93e881f15991256020910688d749f40ed441988d61062248c12b197d11ae09580df262e32fa20cc0a70a0e02dc06f812b197e0f0e88b932685ef13948af40df814e141c06f80b6856f2ea40918c5a84e71bcc8ab40df81be0adc7da819b0c32084c12d82f704e61bcc3b0855b063600840958ae1192e137462d831fa6f2467a17bcfb503361864095859b1752325c091846a856f037c12d812b05ee200c2cd805f196e0adc62d42f781be04ac2cd805f05ee10644808c6085ef0bdc0218a1b0ba603640d491bf10fa220c0ed8d7f100e21340ea831f1d9e041492b862885ef04ac73e8ba881bf037c401812b192e00840958ae109ba316c8af88a31f3a408c66540df81be0bdc2cd83c31436221c3ef805f19b231846eb8cde878704ac64b42f78af613841e18a1b0ba6036446b887d1f9a35fc17b43c38256166c02f846a81bf200c06f812b192e04ac1e1834908d7137462d43c382562ea206fc0df02560f0c2358803191d11ae235812b09ba374c62a43c3975a11ac5d040df81be166c02f40df878604ac06f880318a1037e095849102e218f48af8f771146314c43f804509e6172c06f4491972211ae31e856c87871374480812b078605c46b287f11b0222344508a55049e17a447544199436325a1e1ca1b17350ade01c91fd1aca494427a87f11b021d043ed888d11420adc8f443998e2a093a193c31d03ae1b8211dc31103b504ae02780a70a0e02dc0e88021083213ec0b190ef0256147c2908ea11d3a218c04e8ae316ba023c1cc806f1d3e045c1e184bf1c8d04ae0538507016e106449a85610ab613ec010812b03a2013c2358b5d04760c9c640423b84760ec2235c0a70a0e02dc20c89350ac2156c09581d1009e11ac2484451958e008431d8245047a12542284491926a166c0918ac70ac2156c0b184fb0102008402780ed0af618f48af88a111123c9c8ec855109220b6c02d898b0de61dbc509850f024e175c9654491a3b2154402d815d031619e4703446b82c6008411d88a125da093c379863b23da0484122849708a315440ae4419814e141c05b84fb04ca029c28380b70042106409587011b8a15842ad91ed204613ec5d286c108a22f8c5ad8b57190211646934451883204ac38083a5014e141c05b8021083204ac3808dc50ac2156c8f6902308d62e5a20cc451083111ae02784dd043a2ed40f180e51e3d1146290852508d5106622884190256029c28380b70922) (q (ReplayFast.packedGroup 6 0x2e1c603935d09ba304a0c6c01f0226024c06f8c2b0a0e0444290818d170e0b5c37980df0a4206341d28b8685af037c2bd852125da4b2c45085cb0ba6222460382f9235106365298803180d01ae035915e8127024c0898d1e8127007c1868092831328340464113822606241314113803e062408986f3031a0b5a17cc16710510b5e29080df0b362e3411989b70731063600f85070312063408842cd8a4205c4324817b111e47c20c6c521008a4694451887f031a13ca089c2cd003e062406f8113171a007c2838189022215ec2908045031a469a166d1d5003d08ce02f8bfc8313007c18480938a423fea00fc093003e0f2a079d1d324d9007e049801f1a8a024c0c480f30a0e08cc2a28bd7059a439c65b42cd80c614942bd81bf22c223e43f087e50de622243ed82d68313024c0c48d1e846f434c8bf41898312141c8b1808c831303cc0498ff718f226140c440f38126007c69d80f31f0e2f4a079c0df012630d468d803d003e34ec0798d3b01be30d4283808d26d645aa079c0df186a15ec270928f0c7a05c43f087e31136434c45185a70d8a18cc3248b1e8127024c07991ab046e007c6ad4237812603cc8d5809301e6007c42887e1113636043f48839062600f42bd8507059a01342a482f9011a190c1b28fb90bc205ac2b1860d0bd24e6c8388cf31916039403682370d290d962bd88510626141c04693330c8606e45bc8b7d0a9201343f3884d1d261f846c08e9901be332c33e842b1aca322c0368077037200f49b6912b229e036c2e585d50ed249843c5865b122635dc126887085f3152402688510fc236047068d6519150b365af8bee81e7024c00f80f31a521bd42bd8507059a0be45e583651952154437a924518e60f168e18ed886cb1bd42bd920e85f315ec29280330d3903ce049801f1a661bd42bd850701e60b3617c808c84cf190c0dc923881e703cc7fb8365179e15ec292869c81e731dc76c87ef0fc645848738cae8127098c00f857b09c225fc06f8c4e803f007c69c80f304ce007c166809319010be6184933281271bf42bd850701be10fc04681b90c82024c2cc855116ba349c01e8851062617243f487e10fce0f4c41c87cb1afe226c8958e930b961cf435883fb0c3a0c943768cbf04960f1419690cd25220be4215841e887f16642a88e0d248a21bc0188c0b015210463f087e71136213431e837087f7154437e93ab0f261e7431990d727990dc62a881710c920dc2166c2cd17a6346c01985250af618f497143758bd22b4a1b8cf611f5617a42e586330c421e4c3c38eb8859b349c5af8be280ef0ac41ba92ad0135007e13380f30a0e008400f80771a3e31e40c48ff7059a1f8474c808d196e15ec71181b91a3e00f459b8b330d82047c8a7912b01b61cf43b486b918cd01de2838077046702344588bd680ef347c01e8bd700ee149402b85e102ce457c7a688a313be337a03bc57b17ae32dc2928448803f03cc13380770af6141c00f831310a20dc404693330de606e43f3884d0fc21fa441c8e990a8a4db4751912b0b96498432d93530d62151402685cb09fe156c8f6856324c200849d5823300da23d486b93350caa183409f8e9e84671da439e8507011a037c56286630466316a1b8c1711fee15148738fab03da316a00fc04d0042151463b8b291fee01b41668d71011a32bc321916124d61f843f386f311ea35fc42693ab266a3a7c9b690cd0b9633649308655003d01de079826701be15ec283863d00ee023445881b9179e00f442883132472453c3f487e10fce3a641e988390f9644ac74983711baa196c549832513b6092c8a08e0106d60dd415c82b3120e0be4117848b04550dc65478a930ed21cf4283808d01be2ea4119c67d01b610ac3c58f01122501de01085450c7a0dc45af885106261f843f1912b11461ac493486f3172e2a54873864911ea2ea408f8add0b961e1c7d58e690822057c8b38233219601da1b8c63d0a8a1bf4873864906e22f3c292806305ef0bdc8af43718af6299c9358525173d0d960198bce84cf141c08880f301be099c5fb8c2d154e30d4555836507f62e221b2d04b05c63c9a133c0df1876141c08880df065e099c131432f9fee2ff2133c0df07f62e320c4c03d065e459466f41818fc24582079c37106ca062431e80f31a3600f40c0855100ce15ec13340f380ce037c27085071a3e00f41c38cdf065e1fa43f088391b0241c404681711a3e00f4192860904961f0406a8695196e047c0798980865f458456d8cb70d42076a133cd8101820cb437e80670af6141c6c08889113641c4197808d0bd2099a217d26b195d0dc61b2818900ce141c1b8855d0a3e10fc31e817100ce15ec69388510fc23604444889b01820cb4217437180ce141c2a48371087f02340dc86c886e315240b8863d00ce15ec37e90e71ec23eac2f485cb023e32bc42887e10fc60dc2217c6fd1ec217a4197436586ca0f2e06f8c3a86cb062428381110aba147c31e80df06ca31121b8cd811f1e0d9e44588c3065d0d962838c3302e219248738f611f56303c2df85f50bbe2a041ef813d0796306c14b92190656295c0ed432f8a2618cc33c86e8831306245eb832f03122f3c7ff8850865f062406f8b8c83130624360852504ca457c019852500ce15ec27088a31142229423087e31b020e743ed8b11239d0996019852500ce) (ReplayFast.packedGroup 6 0xd8c33f8cbf0547019c7e04109837e330206bc0b7003e141c15181090546035c6a2421d837e06e40d681c3196e023410e8cde85e719cc16d8eab04ad035e05b8fef01ad0abe16d8b8481af0a8c06b8c8a821306fc0dc81ad0386332c046821d19e5035e06b801f016e15ec283867305b604240d28ccb011a4e7471142a381ae18b400f428394ee179492e40d7816e007c28382831a72356c179851f01ae32047f7818d838606e40df81ad03b6023465f818d19cd035e5ae82db0042012c06b82af00da0a8c0469335013632fc3218355028643d2179c2831ab634e405b801f01be15ec28382f30aba3202179cb5d0042035c046914d11461f8c94392ba857f1f8c3954283816e007c2838a0d057e023210ec1db031b058c89a412199ba44d40ed40b78a0e048410980b6831302340678f2b0e0a136c32492c314560b44729413185aa2e12089c54502250486090818d0a42037c5598ab70311048606f8b8d003e012c0c6852102620484283808d01be240410e84dd1436078c60d8f7902e2303c7a69135038a0db43008e0a831b037c00f8507011a04840c685250505063617e80df0262019c226861522be1ac44508d811b1a3c5c1798c1b0262360489081e300ce06340908507011a037c2708705088641043cc879d0ace23847ad80d50896303a17ec1210a0e023400f80df050731148a28b8c831306248af4131824220040c68507011a037c0988bfc846718f431041218242037c11982830a4a007c12d82fd153e2a841e08c3485fb08cc17e8282824308cc141818d003e016435e86730a8a3b846ea85010bb2177c17e8525003e096c06f8b3515462a7c5508c070e5e00d41fe85610ab61bcc3cc812085fb14942ae42bf80960b6c0b8855101360a760378551052305c4228817a85070a0c11980df1876037c283808d171a31140b885510a4235943f8888d0af10a0e00f86730a8a063406f8e65171908ce06f8bfd050614940c68507011a007c06f859b052208cc622429180421af402c86730a8a3b842808ab91baa172c7e3855f181e39240cd81a90382306c0ed842326f90a0e14180df17f90a0e0c68507011a007c06f859b05060cbc5c6420d8bc20832141c05f154e2aac06b8b888313149400f825b0af613840c488a284c717442e684348487497c1c9418d81be313c0c6824301be10a45fe424381be0d247c38b8c831b141c046818d01be30ec5fe86f50789063606f859b00be007c61d8c45031a2e340d2c54905f9063637a9010831300e443f873909022182094cbef1a8a19446ad41118c92456204fc1e30349022e527867e80d731e47fb8bd6803f007c0358262803f027c094801f006e018c292857b09c2240427a81111b0222241ce82bf1b1a4484924824f03ee07d43aa829d1146229443087db0da2022c14182bd07ad044629283b0803f04a404f801f0a0e01ac0888189031a1514292915f006e018c292821306c615ec27088a1114a3604444839d057e1f6c6c69121249248dc04584db0c920ed4532418d8a4a037c5548aa508b10626292829082632ae48114129813e149400f850700d6044440080df17fa2ae481186c3189d027e283806b0222007c06f8ef9171901ae09485210262027c5938b2300d5027e0948507031204c400f81290a42027c53d8801012a408c3618bd0826304a40c6813102521484369418d8a0e023400f81290a420254098880101be1f8c451824f25da1bcc31d84db15e64b0c3de877320461e84250849d230e4dec06883910482090c011856708ea059c3e34131861a484a094c18d1162007c094818d0262151416b8129003e0bbe20c8bce826322c41b181311796154416bc1b9059b019c37b418d82520634283808d003e0b3477c8bce859b00cc292857b0c7a11248af8b4f1146050c3f18f3d139e32bc0cd8e6b19b10636283808d0252007c0c682cd02522c6458a801f0af63be45e58525271a457a166c12916322c5400f8363207e0bba0c6cb1b06c62004283808d026231cc29290230d8634a2094c2cd031a0c34166803d01561f846c09071059a007c283808d1df200f405587e106c6019c27083ed04962fbc3e087010fc23604890812917de2a4c6c6832d0fc60b5a0c6c525061a063216bc8a300ce13841ce857b070e18f4895926906ce1ae435d85eb166221c43fd85d5023d0b3616682d708161bcc53980630a4a15ec39642d785ae0e621d2c1b9272202a216bc01f05ae084c1d283510b3200f42cd821304be0d241b1857b0372190c91c86f322d61f9c42687e111364db4751912b0e7a1da45498a8f0df21ac435c88e50dda21c43c985eb0c650e962cd83490e8d0e6600f82d7007a45ac3f09301172e0b3400f803d19162004026857b0372190c91c86f30a8a0b84a0d8d7122d61f9c42687e111364db475185cb0f0e13fc1fd855b0f6e1bb42498e1085af141c16b808c86cb4dec17cc4db1fc50b5e77c880105ae0be45f780938e02024a17cc03d061a4dac05542d79df22e5a166c01f059a22c41b1867e859b007c18684e10a0e02341668ef9100200f45c98a8320462f94186925b01550b36292841c85833604487418d807a2212089c70110020b84026941b2451024e1a881512045007e06f8507003e044c0498111185606345fa80df008a0b5c16682c1170d0b5e06f857b0a424b2c16b85cb0ba6)))) (q (q (ReplayFast.packedGroup 6 0x9a44cb4451838246da226c31304960ccc6c242c18cb6391214dc58100ba00cc14a863d0a4e402c90f829b248e228416092968897136c43643b18b020ec2224c05b220511160e986d8887f3cd43438539087d10d6881807b0869110e2f4851f1f2510fe1a791e7086b359c1cb4423835e3a9a20fc91b0fc110769b28dd6857b0ac404342b580ba0a52130c1f30c7a3b520fac52709be00dc02e863d22be3b5445188a508b607d40fb887f0fb6494427a91e90b9a0af415a8261229110668f780cc881715f41fec63d1d8d0f5e25292768797209c412881b1b023a521e2c53b1e5d0f06004906c876b012404543b1a2d63bfc3f0851f26210e7632b851c86ef01dc1bb43999b020ccc8fc436d8c86079c7ca429da0260a748ec41bd8b7a22ec2b24105875e06f4082436b8c7a1fac9344367823e32ca090c12111450d561a784c307210cbe0b891bc85ef19841f94105a5e20412178c5bf0bcd0bae01e803b19590aae0d78c1884cb07bc9ad424f9e2e335a10ece250341083607281c5208507e674f933483db00cc1c340f5a2ca45ac66a40df83e612d205bc333060a20b2045c0a501ca00ba044c553106616a2035cb3f0dd5007e04480b7011606fc00f806b0a4a1b0c665408b834a01aa00fc06b0a4a007c07a80df22bd007e00f80898116022200fc06b0a4a15ec05b80630112007c33981ed037e458447c87e10fca1bcc10e41ed83f208340f6421d91121f6c3549248841b01ac29280b700c60bdc65b41ed83da07e6283806b0a4a15ec05b916f011a069411b81bf035a3cac0fd8c9683db02dc03580330a4a15ec47c9373037e4312035c06b003e022405b86731baa2ea40c6c1ed1dc1061e0b3820c82af0294072880100b20c641df8283201219b48d0412190361f8c0d6886122ca02b41788003030d04260d68bb481ff070c5d140f5816e00cc0318525003e096c2bd84e10fc21f943f18d8111120e743ed88a31b1a126c73d85a506d620d206fc0b71d1200cc0318525003e096c2bd84e1114222946c08889073a1f6c24d91b28113063429280b7003e06940cd80f501120c6407f936511990226044818d034a037c28385250af602dc8b7808d003e03fc132812081ff02240c681a501be0aaa07ac0b7011206340d281bf0386037c292857b22de019c5a08b3d0c7a457c92388a11b42229206fc0b70066019c2708f1d01be0e7431e80f481bf148405b887d1142493430d824e811302dc0c6852502ae007c2bd850722de02340d281c3035a06fc0448c7d18be0bf462b4089816e03fc0c681a50336141c292857b22de0234019806302ae007c06f915f114a04243ed82eb1cf6022418182b102864a9426787cf1c6e2162084c0ff0a0e0634292857b016e45bc04681a50386018c0ab801f01be228c45287e30fb63a2473d8303056204241a88e6d2549069610e80b68213066c0c6852502ae02dc00f8109119a35220c6c1570349062e12091890489055e05b803f09c2055c031863d049e03d47c288aa82af02dc290900b00d6055c0e18ba903f2076a07fc0b701fe059405b821d034a055c07f80b702cb070c0ed4157816e38bc3f188a3234904860b3812081ff06340c582ab004201ac05b801f01be15ec28381b9035a023407f852500664a1c22f40ff80aa2e4c5418bb1014607ec80c80e5226a159c9a1815702ca03fc06942ab816e06fc65f418b831a062c0fcc0b7007e14840cd806b003e15ec2838a0d035a07e404683030556221c3ef88cd176a0bf60b391348317148405b859b2016017c62d40f580c602dc290818b0eaa03d20fcc1f91c5906360c680b7034a08762928f7b1e7906960358be2831b02dc00f85070a424d442e58a0d011a0df405b852100d6402c5d48aef016d04860e181ad024104a61df81d32279035e0b8860e80d701ac094808b9cb2007a035c0b700d60d24527801f0a0e063405b806b0692293c06b808f0252007c16986c10a0e022c28f94372149022e05b806b069202041b1808b01ae27fc3f180ad060602dc0358349149e04a400f82d301be42940129273254904a6035801f05a62e7405b806b0692293c00f836301ae020406f808b025232fc01d918480d7007c10e86731baa007c10e80d7016e141c035832f037202340d28477046d01ae00f821d0ce60b6c2a48081016e15ec2838cb722c21f844448ad927e61bcc33c8e23011a05c40358da91ec108de0df8c5a843b035c05b801f0af61384283821d1a72063417e421d803e035c05b850706aa087411b80d686ab02dc2cd8f031e3a1bd40f2432f81ae02dc2bd84e105fb1adc1848f3b015909f61848488846f3b4c05b416f8dea1adc11b412985a6023c65f8c17037a48240ed40d78a0e02dc06b81290372023400f82d30692293c7a1818c8253007c06b816f016e0d8c040812904fa3964665427d82de02dc06b8363010204a400f82d30af6141c2a38f79011a388c379869082df05bc06b801f05a619cc2a4827c82df007c06b80b70692008452782d301be141c5ae808f05fa0cbc0468f0b1e824824038806f1e22076c9529321072602b4673832d02de1f82197c0d701020d8c05b8349149e19fc0338a990a3e0b3217ec0b701ae0d240108a4f011e2d7404083630cfe007c169804b0a0e32fc8b087e11b02363419682fd011a4ecc6f442fd816e035c1a48a4f0102) (q (ReplayFast.packedGroup 6 0x9b407b8622820b15dc0508b4916e614b477688df1d86331c2ef8471029206d48798c8680d3002c0298b4916e601a4260854902ba0fac1484069801636fc1818069020a35742c18beb1aba018c69782bb00a615dc5a48b7321ce42ec2a28cc70e4a1c8c46f8ec3099a196c2e58d4d03820ebc044826f111620dc3368807080a3d82082cbeb1a5e014c2bb80a10a5e237c76186690e9614bc15d8b4916e6439c2fc85d90842331c6b184cd190e3d946a680890fdd01a698b800b8506041415782070a9235746258d151a5e00f418981b90c7e1a748b585c90b961f843f287e724c244ac749865b0ed2002c15882b305721cf431f81b90a922dc45b682d7190e01b49e5909d198e050c9488069045e217c25690b4801700f40dc863f0b9245ac3f0912b0ed21f9c74987e910721f94189869d0e7a160c5b88b6d1aee09bc005800f048e092412682951b56321c677806d0436331c2e7929100d21c32157c20718963454697831317d60aec2a28d5d00c6160c01e869d22d60a542e587e90fca321c41c87db014609dc0a181490c1a331c1dc80571baa047432d8c6a840f312c68a8d2f007a0c4c0dc863f0d3a45ac2e485cb0fc21e1c44d8207009a01cc298930f24c2156c73885170bd2437c34b8d63201a16242fe8ee70c6507e603985f303f217f454642079a2a312c01e916b0fce3a4c3f08d8106261a742e5863f03722d245f582bb211e321c2cb80791c0a466c49f81e31b2649d41138cc703b6050c02b837b0a5a04742379223077621744da41058506312c69782af089a15240268d5d189600f41898b4916e63fdc0b8864923e2439c0bd8c870b7e331c2e5885100ce0e1c2fa82070fd21f9467783eb027a477c41c8805052e0ac4082444d9aba160c697831316922fac03182bb1d121f843f288890fb63bdc13b851f028619d47b085d90cd90abe6258d2f055e21443f487cb21be31fc6b1428b82e2192414591f0855f312c697831317d63a24157844d190d0abe6258d2f06262fac74487e5100a1fa441c82bb007a2d245b9852d244614dc2f8867521ce1a1426685cb198e04160828d4c8507312c1418d15055e45b43f3884d0bca4db2141c2831aba312c2fb82af855e2faa2fbc69121ce331a141cc4b16922dcc0aa8ecb0bee157c2b08beb190e19ac019858b00ba0e1c67786a9198e0a0c7ad8d4d03c6070c83646a9969245843f08d810bf23d946b14691806619cc8b087e10fca151444487db170a1a9415886790d2117de0aa85610cd6156c339852f0dba14dc2ff85df0bb21a2c5c282d90c3510869bf82a908e107f60e183d2832b07f42108194871b17647e384d31ce60e32238c597244614dc2fb85fb0ca611c419f44c18aee1302351d30f0ab601342988a0f0a051a760dc863f07a504ee02982a90275040601b81b50292430445e88b910722014080461b8c92352c397861b09211a563c393848d23160c031851313a6021a103c3df02e6081a33ec2bb1c8919d63248fab0286057c13d865b0d5e3d446d8466d8bd217d428983df07de19e417286ac8cc73f1c7d54041808209da09cc1390caa0242328c577009a42ec2a48ec300da3ad457882cf21ae180c83b86148c5b1584035461d8bb204fc7b0428b8c9205ec02682f7059e01cc3ae85f303f2399c72386152176373c2ad828a8c37399c30a43c79c2e0f1c04d46158f361ef21fac3f514d50ee601483b887eb37fc3b1910d14d20fd46f58a6287cb14e41f2460b8a7a39fa1f2c687072e1a94158865b07c9133626984cc8bff14e40af85f31ec1146e0aa852f0d1e0e5c17283d90bf113367398e46893f01cc2fb86030a361a5c80642c9808e0b2209dc0a10aee165c2978ec311be01e428c8685244604ec2fd866f08e3138c2fb87b50ef6127c23844c193b2351c987428b8a72352c96f929d0be21a2c3428e730f7e1304266828a8bf3151443d8f930d0e165400b875d0be21a946b88b4b1e29018629780608bcf0d6c52f45e58b963b822e3c68f00d514163c88dcf0cea1412094c1630251069e01b81a68b8b0f247e945c1866a0c242238e908b7b163487245a98bd214e4911457b94c24f3a0dbc1b71e7915e663f8c2e834f0ebc18583a70836069c7608821010620722b7c30915bd158e02e84408abb16346c08b0524a914762c6824b0d6e0d0c1858f7485e31f846c087ff0d8e3c9206bc61105e2035a28ac03f094d144629c847f092113962f88514832b07240ca445f88be3744052847089bb166478440ff837e03fa12bce6304ad0a1621982848773006c1dc413b8eba04ea1f2c5271efd0f261f284dc843702941e440f1a0923ab2021c0430435010602080f0851b012c14644dd87de427a108c6610421130e917811b076a077225fc08d1a1d0d9e69e8367186d12ce0ed8307061e30da24fc7590efa1cbc2e285c10c190ee62e3813f827e17d217bc0730a76379a145c07308fe14ec248427f877209fc14582f6893b352c248449b983230341478bfa892341e488f83f28917006c8e244898b8a17043054481807e388223fc75d26dd118603c84610a6d0aae1558d4c88ef128c24f86ec8557070c155446da65645b2234c05d0b1647a43f680c088c317e428e41bd836a06f222fc783084d07d613081f488b73bec777842688b301f403540839072201404144578a5a488a134c99b134a) (ReplayFast.packedGroup 6 0x286c3ed81c71cb63312078c05f0c7a15f411e80f1172e098e1f38527243e196c45188a510fe1f6c78c829081e3017c11e8b490a7218f432485ff04c62a5450e86f517de0e5c343868f1ea21a9473380f122ce3d5c12287431f55098e293835d07ca1074699424980be007c31e8b490492098c13cc649143a1bd429c82831416149c5f74263990a31245b28b6905362f9a124c05f047a18f45a485390c9217fc50e8a0b0dea149c5f78a95171a0e5c3478f891ea20b945d4908300ed08f600f802b190a34b420e8be6828b0a7473e80c31692002c0a280278a7605c43248f610bfe05ec95c85f1004e14ec0b88649257205ec2ff90df282e0b3c74f8e670202185412481d31b9d051600f863d0afa31246968851236a1bd42088d608187017c643858b028a345431f81ef04c608f419980c30fde1fcc7478e93272a49d43bb8cc6847b312c01f823c84c7017c64381451a2a07bc31f858b09be34bc022826317d6423c15d843b1f7a1fbc3f9851f005617a443088c51f2618dc6b186c5067627a44e2835f1361098e02f8c871a2a34bc2c582631aba34bc26f897f21be358a131c04503de18fc2c58b7116da137c08a91210bd217ac3f787f31d1e21fc4308e93118a4e5493a8637198e1db40b585510c1a172c27b86210cbe197485b423d9a2a18fc02f8c870b16312c15a82951f122fac0338cc7121635720a2c05f190e162c26f8b49055e0b5c73e8beb00ba0ccc06087ef10c2051435b82831ac505165f5805d0b1603043f8888d0fde21fc01c8b6d09be00ac6ae84691f3a1ce427984f504c63e8209bc1710c92136411e8245098e3c1c7b78279026e051216bcd2f00be321c2c584df053a0b5c29c90f70666092c4bf8f751ac61ac42ca820685af2fac0158d86855f017c643858b189600fc1748e5720560ccc6b18d5d0fc2360479290df17d5009e99b81011f36009a148c6490a7221aa044c6110112183a141c6870b2a1af429c85ff072e139434786a505b219c430d423b86661fbc06141fd82d6215a080c7bf092e1ed2044c5bf027d01de45b84d9038a3902005c08900ee002c08081fd0a923b0c2e5808d003e2dac2bb8b490afa3ee43288cc50a1232120fec1010112398c1e141018112002c03b81010a9201345a4857d003e31245b58d2d0c7a407c42891b50fc21f9c37a889b109a35840fe808d03721a7475185cb0f0e13fc930855b0ac20fec9d590850dce1edc249869721ae02720fec89b0c7a15f41b841018a9242bc2e58101011a007c62483090d3904062a490af0b960b6c339801f189218f48eb8cc502c639d449c8eb1077e0c0c0fe81da811301dc00582830aee3cb41578089011a007c5f38cc51a5a067415d8ced0a8a237c761865b0b960404181823b039e1b82044c2af1692007c5b58be7198a34b431e808922be270428f8d6111be3b0c324866f0cd20e3414840898576014c2bb88a30112143a157c5771d1619cc28f8e1d0b960abc2d581db09f602340dd8e48855f0abc046801f198a06d472442af8c32076c00f848f19890a0e03b800b0afa007c6248be70c7a00cc99886f51ac20a0c69682bb055e3314160c2c11ba90abe00f8be70c7a3124019857d203e38ec69688510fce3a4c3f287db0a3e0aec5a4811f0b9619d404682b50292364c642808703c616648c14283803e19cc0c68dd5198901de03b84c100ee14bc76185cb0aee2d24005857d042a146c15782830dea1004665813b036a291c6454283801601dc29782831d850b360cd836a855f14bc76185d9042a237c334866f1d160a0c37a8d3319962dfc31e8649099a0a460ed83cd075e27d2141c5cb0bba0daa10cc05d057608ec89342078d0e171a03bc00b04323b2c86f863d00ee30cc2d18c4e80ef002c141863d0432437c765853100e6013410386f5080234cc0dc8851007a0c4c1e987e90fce172c41c8e9324c201dc4d442078c7a15f4765804d236a081c217824d8ab63754a0b86971ce109263de8fe1094608fa10cc00b169215f410c852f0506093412488a113820aba124cd8111364b1c124424d850614bc005821916920934297857d05220b342ca918b20ba1a1c6a585e900b61afc79a86e7065a1e4c31988c311921f8c3fa921118de45b45cb42cd8dea15f42008c8b17de0ad601982b485231bd42be9271258e10042368bee849b002c2be85a7236a228c3f18e8f049a4ad40ed424d8856093467e916d179d0a0e5a4800b05061bd415782910432076c18a81c307a6172c770832b0c922752148c00b05061bd410c8b4905220abe2fc8c4e8523002c5a486f509a6192487385f91c8e2814665878706e62b72141c2190c922872126c95301e613ac02c86731442140c33285cb119e08cc48a8769206509266148b8d211e2ff210cc63d0015081e987934b0a62141c04084eb1dda127c5338529112624141fa415d8d46351c2fd934b0ab6145a082d223258a3c8207bcc41043101a63df839f0f79002e005806901ee04146ae8d150aee2d245b985471f72331c0da8651059a321a082cd151212321c0f7858b0aee4c3c2e585312696014c7dc8cc70c7e06d486f849f1ac63ec43f787f31d1e3a4c4628625045618dc3c383d681ef002c034931717d634540828d5d17d615dc07b8f2d198d03de31f806309c234bc01b82bb029206d404387d91d1e20cc87b824b092a))) (q (ReplayFast.packedGroup 6 0x8f409186490016321c6ae8d2f00d2358a11ec6fd005108361068c7484770c546da80ac845b0bac42880a9037e32b2108c8a3108e15e204dc3130e3a147c04d420f803e354a106c24f00ce34aa094c1711f66008c094409b86761bd44288db90fc20ac46c0809b00b6369a001c1ad2382000c1e041bd8fc236046438ed91ab9060e31e8521236d051601e907e82770cec2c686b70612111c6de87ef04c504de0e18cb881f332247d28cf080d30c4c07c40298012009c6a080291a06007c69f80690aee14b4776813b1d8632dc63c85cb0c8206d47f8862306d6003445a8235262216546a240699a82079469c806909be2f5c00f8d3f02ba32dc09b8cdf028a1c420aec01f1a7e137c0da85d306d6051611a90df1a8904de29d8073008e0284a0b80e5053e06f2014cd41100200a45eb8051003e34fc02985770c7a0284324852d1dda237c7618cb70e96172c2ec842118f205140ed81c10c4604dc45a81c70846337a0a2cb39030504de02e863d06d6188c4b288b50aba17e46a2405197ae350431e857d16662cdc0f28d3903ea0984293921f0072347c66f88a3246e014443f81431436494496d8cb6805305746a0880103ca34e401490131a7d00a605e863d0a42011c0508b390c9205c40a28cdf0ada32dc0e88ed121de13641978245026e131c014414582e2011c0508b39038e43bc26c832f026e076c1068451196d01a66a0864103ca051469c40278012350461d80271a06007c69f86410afa01a45eb916d22de0ad43f0851f1dd231e2034c0091a8230ec0138d03003e34fc320820f1a72084466f81e91cf201a2108cc3b1a06007c69f8211196e00ec08f85cb261e156c1d8890918f1084603985e1282e05ac3508e4b050e130a107cd411876007c69f8f8900d3242c65b40278012009c6a0863d187615f4400801f1a7e14b41078bd7042201e42cb8069204e041466f89e1118501a629692230be614dc3248b39055a399c034421197ae350461d801f1a7e19244008c79143a252c87385f9196e35141789160841f007c1458d3e804f350431e821318762ccc59b880103ca34e47c48cb702ce19240138bd70a4e3b545689028804f007c0138d3e83f301cc1e241bda14a09220c1c669099905762608047014219240b8854727760222014c20d208600a4108415980be149c5578bf4828b07bc76a40fd9f5e01cc298815c81e34dfc5a840c38072446a05bc641047901de16d900c801f3cfc6208159041d002e16d804b02e23ecc2a88019004a0222004c00b0012003c6408d57003e354c31e857d06724c6c33c87650dea4ebc4e0403187523002007cd57001e2f8c00f8d530c7a01740618d5b0062342c7de8443153100c66ab863d001e2f8c0618d5b017a007c6a98b490c9200c414180b700ed030e7b29153138101de5f1801f1aa614e469380770dea356c2ca86870d1e0e5c35284e505ca3e6c72f40b7803e354c31e86490a7217fc05e81671f5a07442f1804f016e0a0c6ad86f50676179a05bcbe3003e354c29c8b5d1a4e472c7a880770dea356c3479103096e115203bc2bb00ba15f405b40319aae2f8c00f8d530a7217fc3248b5d1692311450e86f51ab61654343868f05060e5c35284e505ca349c33a817300ee3e6a007cd571692003c0618d0b1902355c00f8d5300e618f42be8b5d169214ec29b92230592437c3458c450eca06e437a923906b246d401887870ede07e47d940c39aae007c6a98b49004d003e00f8d530c7a003c685823d005b437c6ad400f803e009c6a9400980be030c2be863d01e200240078b9718de149c90f880b22de228c45288ab18b62ff443f87db105e49442e5802d045a076c0dd84ad277e08bc1e78c60805b007c6428c771be214e402d8a1122061bd4645400f803e18f401681ef1daa2f9c007823d17dd00b65e2808d06ba0f9468c400f8a723c3a004c0f10186003c004801f00be32140398c6f0c7a0b6c8528ad918b6196c0de4009801e03c4061863d0afa002403990df214a060a004c01f0c7a15f404682db0aa203f411d8e8f10364e54662816b10ae00240ed85cb005903f66248f911f123312007c0c3003e03c431e857d00be002c007876f18de321403990df0a7a1dd437a89c1236a228c4548bfd1d1e21549ca8c5b282e0ac4167920b0492076c1048c6103ae07a40d18a32801f03c4061863d0afa2d240a280fd21be003c0c1c1830c7a08ec7479395199608f61c089c08307329c200823d0b4e0ac44518ad910fe4ec2007d0df0a7601cc31e857d282e0ac4167823d04763a3c40d8833049215f400788a1068a36047d88cf2801f07bc31e857d24d2457c4e08d33008a33cc0d193b503060f2c11584ed001e0dcc1384249808e21d4045423d9d76100468c85a706763a1a07ec01f011a08ec74780fd10363a3c2a88b6b0c7a15f40b58009255229b42e582e31e0e291c9da819b19da416c2af8c40847707bc2be823a801307bc30683530bd233b494d80090305051631e81451216437c12489c11146228411e8d8104c700046d34249989e3e24665423d8c7a1f8c747823d1f124e54614423d994e45ac6074145803e18f42be808d189200fc14a8f8900b629b466240f1818618f42be805f0016051400f824901e208f45cb8263190908f6028823d0c7a2d2413c423d803e00ac5f3915f04c201748fe88a519da) (q (ReplayFast.packedGroup 6 0xc7407881d71902339c02e85bd03ce068c3f783cb045612d474784a5288503c601880f1197e017464990fc81e3317c0ce8c56806300c42cd825f1a1603c40be857f1aa6076c03c919b1c0a06ec35b832d03c606f465f804f0396022c0598923048e4ac20dec1bb0afe05242d4936282fb0c740e785a1016602e400d80170ab6157c0478cbf032636ec9ab81b5029213244be9189072900c60de803102fa31a42b18d0482fb06f4640805d02fa076c0dd90f10dc643aa0becc81037a017465f817d21f900c668580310336072c640805d21fa32fa018cc81041a1bcc2bf86c1054e1fbc3f98d810aa63a4c450914d0a3e349c321801f063621cc2ad855f16ba354c16a80310d5a32fc3458c4106c250b424841bd9a1606f411986f3190215fc35b824b054e0d0c3f787f11b023a3c42387db11420c048a684170a3e073c18e864300ba096c268847b1f7a1e1c90286210bd20ac42e5860d028609da119c20d18d208b68e182a6841b15fc05888a11b020a9c64041bd8afe1b0464082a70fde1fcc6c085531d26228493486f31a16453428f8d270c86073c18e801f1356156c2af8b5d1aa60b549ff80310d5a088415681bd197d00c60da8d9303c6064c06a8031091507de0e38701099e0c7405c839506aa157c95941bd988212420bdc5950a7205c66a591cc820b06a417640f98a721edc1ba9222813731145f18105013604a407c8171037a07dc801857f15b61fa43e58839038600cc634864302f645ba0fbc57f1a0a0ad463e41bd8afe31cc15a8cf882e306f40b8900318f906f66398d21038637ea0c4c1c31af905ee8a78163862e00cc1259017087210cc8b8826c81f304a42bf809b1a4e083c07c8d0b0c86058c8b740f9842603e20b8c1c3006635f2082c10517c504de01e89852519041604d8105025232048018d268253007c6a988011ab62d745b34105803e04dc0828d530066190c09b857f037248e4379916d0fc2226c8b7801f01e220040944163a2da1f9c74987e90f9620e40dc80330d6e0c341258f97202e0cb479081e30456364c11380851c8a0fdc13641298a3e488c2f4853709a217c43429288820b007c6a980f980f21b04685808f06c9026ea158801013603e462240bb8fc602ea07ccbe3025204140ed81c301f23cf2094c01f025204dc2bf916f05aa147c07880a31aa605c403c85970a6e488ca0080e50d1617cc2b884c5278e45ea09bc01f1aa64c6c6ad4129803e342c6a9807905aa007c078823926f60f7426a83bd0829026e622809b0252041600f8d5305aa058c6ad409ba856200405e809b0cfe007c6a9864322da1f9c7498105197d026e04d86c1026e023426d870b182a0b541219020826f04dc685859700f21b044f2937b1b76077c9528999070a0be204dcbe30136007c0bd931b1aa505ee8b687e71d26190c00f8cc11aaa04166c9809f83c6381204dc01f0136027c9578bde813f0d4409b8f3d0fc21f8c44d88a30afa18f48af851f020a062204dc01f1982343404d809e82e3037467341638e020e5a04fc01f1aaa33a404f8e0482532f8c65f916101f31f846c088db1901026e4f281fb1e563552032c1bb0c7e07bc6048fb08017026c0328549009a05c400582db1f6642bc00c80250c39002e032809b0016445c01486f301f215f4873817b0b96007c1b38129189103e60328ff702e2026c0059117047a439c0bd864923e217642fa813d052e03e461c8bfb189a0cec24d40f980ca026c11e817b0bb205c432491f10bea002c269813d1c16066c14b90e71fee0bac05487e90fc21f2c6c080f9041a31fc6a041298c7a04a20a0d20f196d04a600f91b524d632aa005c00b1fee0192085c10b005d002e005809b80ca0134014809b05ed002e005814f1a81026e34c869f1ce2156c9a5400b80ca0134014854700160bdc34c869f1ce2156c726400b8052019404d800b0492312a04dc54711be1a7c7a1400b80ca00a43798129047a05c4324800b003e01346b08d2d01363212094c065014e0bcc032823d21ce08b40de8d6280cb0a740328c3b025201940f2855102e200a437981411f56172c08f8cb68283007c69f9269028222847d28cde829f007c69f412980ca350206bc57f18f5019614e80d700be019406bc08f0051019606b8065047a39f45ff84df186625fc62740d780521bcc032812901ae316c0df85d306d5035e06b804b05b60bdc0328581003e04a401486f3241e331206bc06500521bcc0948163029e134c29e90df02e219240bd91f101ae172c2df93370e9e1ee47ef82cd08f1053e01f91fb029d058e379803f003e407c0a7c63d15bd04a60a781290466053c0e981630092019401486f30dfa2ffc2698649047e078c12482f7056218240fb8bfc8493007c6244233829e019401484d3003e074c0b18049226e04a4324817b1c16172c1248c8505ee0cc425187b90f0e182490987e7109a08ca124c64909a6074c70581e302c647c409e817b0bb604a402486f30b0217d417b82b10c1207de1999138829f01247fe816301da019401482130102007c0fb8f271f221a7c19589d71302276c0a78735080e1f420fbce9b03b501a673387b880cb0a746ab8c4b024600a411e817b0b9605c4379808100d2141c0398fb316da2dc46438d2f1ac62144189933b0fc238b415c82b31b0214ac6d38af9112201940fb885e80d3) (ReplayFast.packedGroup 6 0x1e1c2858ccd090d03d609680330afe03d46378643037248e437984d1028f301463b916d0fca1f6c3f487cb10722b1456080330d6e0c341258f97202e0cb41a0839305623914136865b1baa316c0a483ad1d8a09dc0a388ca81eb00cc15390030fde1f8c79e916d01ea430c587815719f904c63858130825b04b406e414d835a06fc64b4131899e192460a82f925860652096c12d026208b45fe4131806615fc31e92692472228c45087e31b023a2446d830d046e061c63b412d8d6e14bc0968649033904b62cf86f30d6e133c360812d17fa0a9c1a18649182a40843f7925f12e6474a096c59f0de6133c0a68013001a04c4744812d0fc21f9c6c0884d11b6318434a8c1482630c3409886c118ee0d0c3248c152042497c4b9412d839200cc2cf86f30d6e15fc74487e90fc21f943e58d8111361f6c1cd82ff05f6236c20b86cd158a142c31b86330c9208dc0f1812d047d053635b91d326be1fbc3f088db1e7a439c11b40dd829a03742cd825f0a8a136c31e852509c21b0435b8f9d22a2222c37993450c92305481086cb24be297206ec0dd0a8a057c04681a704c631249a7821511be3b0c69681db198a196c2e581f182920ebc242844e8367180c52141a7836631220afc57f02be31249a78b591a5a076c1138cec82bf445c62440dd82be02342eb80dd0afe45bc00f8c051a5a076c8b687e7109a1fa43e588390372058c75140dd803e069c06e8cec834f30140bc8d2d22da1f9c42687e90f96498c80b84170a1633140a48ec503724db475185d50509032e06580d100464a620afc03321ce007c0d3414d82be0534046801f0a8a3214624805d262e08546968cc50d661d5c676414d803e3214624805d1b7e2d6488b934f09f60c0c67681db029a33120afc15f22da1f846c081f082bf057c04641f1803e0a9c642415f803e00cc0af81a7848633120afc03300ae059c2f08c851e9a01741c38cec802b00c400a815f034e07c4138410b8a5e042a0f8c1f10a5a313c085c53700f2028c2bb8053269e3b0c05a8657021638120f8cd190a5a488c2f4916d0fc6228c3f0889b0372190c019857d229e4e3c934863303e2247c8cc4271834e06f2131c19b03763da461f41a7806200540af8e27011a175c00f8b6b06a2166440083d50afa007c624803322da06e48b787e90fc21f9c8a792390a3e1f2c42686f30c46172c39e86f9215e23c447288e311fe22b43af81a71a5a31240ed8317065225bc52887ff05ea1ac422d8a5a834f34b4215878b24c61aec3b592be82bf2004078815f037a069c9a78c4e834f27946278dbf222e13ec18181db19e634cc6658557034d057e0af8033037a466c11c89e5065a19cc67992071b5e076a119c57d0c7a2d1a0afc15f037a01e42cb8e050a5e145c0f185e904661f84127c89b0afa18f431a4233939e3a241868cda82bf007c4f28d6081e32004049401580620054078815f046506563c68194847f084c11f8143010e3734526859f1495090e0df8d7c834b305438584db20421dcc6e787911f5619bc0a182bd1b1d06560ca93430abe0692119cc4f046619cc7708dd50b96047c66542339a660c3431e8c1521ce1e1c56e8cca837b007c6b0415f81e22004324870509b64b0c2a290210f3a1e640de8669067e057c8b38d670d1236b20dec70509b640843cc879d0a8a1924961940f0d4a057c3418662834b006c85d419d8c7a457c4bc938a82530c643e740f1802a200407881291a32026c04641298252160415a8c4e8253160415a801f01363122078cc8b003e3214400809b8b2a14b46a587010d0e1afc7038434802b20042bb8053013636fc5ac8dc524fe0c0c18d8f690336076c041805d034a03c400a8cc50252332a00ac14d02520054699414d802a34b2078ccf3025233b2041cc6118b631dc01a80d924fa155c1d78821103a020c1d3409b81360674078814d011903c632180f10b023d2c872851f0fde3b0c74784aa81e3007c0788c84833b06a406c819d1c6231ba0c2d3b5219e41ca094c59500a614bc38086871a9610d46b88e068137200404d8cd518c20a4c00f857719da3bb464b409b81361b5400f8129011a321402e81db198a06ec8768cba829b15dc7768ca6825315dc0bd873081e315dc7768c5a8137026c04685d7036a0d1c0a48c8500ba405204dc09b01e205ec68c40f180ba190c51c409b82f6322a018cbe30252026c400803101e205342bf8185037a076c69382278d6e1b3c18587cb0aae2032106c6f305f106f60ff8ce6830b0c6c3b0808f16ba156c18f414da4fe0c740ea80170172156c9bd84cf011e2d741ca82df0b8903c6078814d1902339c00881da829b133c93f831d018e07542d080170172156c0478391072a4ddc00f8499054214446a940f1825603c464081db0ac6349a078c1c7099e49fc18e801b01724d0c2af927b011e2d7498e40318252026c400803101e20534685417d8b2e01e42f98418829b166c12f857f029a33446738d5303b6381435b841b03c638d449d8fcf03090536321859b04be15fc2d08c9319ce354c65f8e050d6e05240f182271e8a2092078c0f11a1500462bf86b7054e1fbc40d8861002249f2078c801013604a401880f119a2190c2bf8c8100ba339c2de81e7211a1fbc1e5822b096a089c0088e8f029a21849da862726ce1ad439e843310f103c601886430afe))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec04a809326363b7404640fb81c203ec98d824881f70384001801f0072149c400817b17f22ac455680bfa2be07d405f40e181c2000c07d852709be18e40908edd1a31048600f8d6113ca15f4679812122bd03ee07d8002826318f48af88a111361d4a07dc52706fe313a070c0030a4e025407040c38426160401c8527234e030c09a92a7121e18ec07d8e3881c3313c001852701c2025412440e18006149c04a857f0006149c26f80e1026213c45f94131800615fc01c85270c7a487c45188a510fe1f6c27a91e90cb60ac4a0140e197fa0174109852709be038408dd15f0aba2282070c05d0afe00e429384df0b4a2d148d380c3026a228c45085d10ba61734201887f1b02094479987c3024a4c2c407826101c1035e08d8bee80231c2c810400380062f5c001814f0022000c69c40118006004471380608023000c06b80110aee1bf428d410987c63ca207bc59b00d5035e0018c79000600442bb8dbf02aa0c0c6a2805d07da347a035c6f3005100462cd810900d6035c63c8011056a340a035c06b0b360422035c06b002218f407b803301f249a491c88a1035a360462e82a719c103de5fa8c131e52360445080f924d101ae03580f6825b1bf410341098dfa009a035c595100215f431e8c7900ba21ec297918b0d0e01f46a585e90d7e042403588a1259d04362f481099b02226c0608633065a4fba07bc011100218f42978c3b006603e42d392391146066c3f18e8906b618240aa85af0ab6157c6a580f7028103e62cd86f3004d035e1ad8bf5187a0a9c1a186b70fde24c48e940118b02035a001c011000600c2041c1ad025900566c080148063007c5f34003802200c4001810b0105027e5f7857f0261020e0188011013e020a07ac7e310364ca48b5409f9c4e000a041c0310022000c40080f5021a03e4041809f02110436400800317de03e404180bd171a2ed45e290c7007a0b1c1774109971e2edc5e390ab175503e65f7857f021103d640080310022000c07a800310022fbc041810d013f15fc31e8ba9171a2f140df803b1caa027c2e487e10de61e1c44d84d101f1043603c937f02ae086c32b8f7081eb2fbc04180f503c220545d481db171a00ec49184a681eb020c31e80790436076c5c68bc503760c3c1e985cb0a5e42bc07a40838472279470281e30106043422b85e902e62eac2058bb682e7279470281e30472020c08684570bd215fc5da83fd175104362f0810c82132e340ed8bb5021204b635b830f0836155c44f40039002000c04d8bee8007000c09691170e7e0c9c5e28b97176a2ea42048b20825b04b40014163972e057e5e28711176905367a38bb4825b04b42bf8dbf063604c60ed8bb5044e2f3a096cb9716b2272c2978ec30b96076c5e28ba90382401200ac1ef002a3d22001c801171a000c098812d172e2ea48b087e316422f12096c2c7025904c60018131180a05345cb41318d8204c2096c12d172d05365da8bcf1f4a00f4503412d8afe046e5e780ff8d6e455205ad269114200be6c0834325ba4d7a001c003005e20540f08923171a02d45e280dd846a2e5a05ac57f013f2f147118ba8805f000c5c680ff175200ec6be400380062e3477682e70ab62e5c5e2857f03de0ec45388007046a49a2001c3370afe2e5c5c681db176a132c91d81f30fc222d400180a9090e000421e80de802b15548fc40118062005406e8011021600c400a801101ba2004017812d016a027c296817d2445027e31e8801013e02d429692230bd238140f180330b2e01e49bf9357099205348b6811b0fc2226c119414d8afe329c8fb857f194e06fc8b081478b921f843c3889b01f1027e05a852d244617a42bf8c29181e06d40a4809f26c502d629692230bd218f470281e300f24dec4f2857f0d8202d4019814d041a48e2096c5e1021a14b491190e902f9043611c8173088903d632b8536816b306c7638c0e805f165c03c937f016a14b429b92230be603d470281db0d1605f40f080a3040a3bc40a3866f0ce60f3432b8329021a063c09684f9005d051e6b38d8e8237093c45040f58a5a488c2f9853726fe015c2f085031c0a43a40ee820b07d20f6c25180f5215e19bc2fe8de1023504b6213878108bd043626b843081eb140c3499404816b08e4041c9e50a5a14dc04181df09b1020e29680570bc2140c3498673263d004606e80f50022020c88b873f18de190c2968ec30b9615dc39b8c61006a05240c2408381ba03d400880830aee05542bb8eed016a31bc0da8c5a816b14b476185cb11be196c2bb873718de076c0f88c768107014c2bb8b591b7e3714181831b016a066c04181da802303d406e805d0022043418e873f064e1b840cd852f1d86172c8758ca719aa0d0c147410d802201742bb852f02aa3b0c0ed85cb021a06ec875410d888233f2008c05d16b2445c6df831b03b611040088cd881eb15fc08680f5025a057c5178f3d0fd21f2c41c81db18de190c8b7870b180a0c3c0a38c770652058c4ea87b113b9057e07a810d025a0b9c6fd410d81ea0434096cbfd03b601742208c051865043607a80dd0d6e0434297857f1d121f943ed803303b637240d240f5825a03d45fe805d1852348c6028c33006e13443798c2900ba1b0435b82a70686092c1f687ef0fe20c0c74788470fb60e441ca830105420ac420b8361010e12840a487b7181e) (ReplayFast.packedGroup 6 0x279c332889d0c3e27aa03fcbfd0a5e42bc2e585e1023e316a020c01500060d8c03080270c120c94496804101ba0ccc02e8581018244543f782bb0fc63a24619404186c618245fe8c771d120aec72287e90fca196c3e587db1baa31fc62d8c8b10f6016c0204061804e01e443d80150006009c1b18060804f005400183630b36023c0044015813e00542c080bd004e01fc5e280b301ba057c05880a111464b045d440b3804e02cc00f8be701ae2fbc54a8a9116cd01fe31e801500fe037401392691142137c07986b1003e2f9c06b8bef0b0201462ca8687220614e40288f92813f009c5c68031013e00fc00a80dd0c7a15ba00ac0270b3600541b1805f01ae08f45cc4015804e02cc00a880101be041c246801f02f62e52083c02701ae2fba06fc09f0062009e01380df00ba160429380dd1f95037e01380d70b360d8c02f8c8b0b3608f206ec3630b361bcc00440d7820e035c06f807f178a1adc06f84df01ba03ca06bc01501ae02cc03f85a1003e037c2bf84df178a2f9c5d48e050d6e16740f1851f2726488a06bc11b01ae166c09083630dea017c0868b81170607bc6838af8821b166c090836300be046c0864121803e046c04f8be68237009c293921b11461f8c2cd836300be0d749968bfc81af01fc06b8b8d00fe166c1b180d700be04361748b9681af007c2cd836300be0d74642859b06c6017c293835d2436228c3f180d7021a2a1c5f8410d846e3cf206bc52700721bd42bf80d7234d041e2bf863d076e270206fc0270a4e137c33d40d78b963bf204fc027171a20040018027016601fc04f8bc5012a15f401f84df04ce03745f7851f0b2a05c204fc02700fe2f14001803f09be18f48e387e10fc6228c98c851f244617a404f931b004e2fba04fc57f04ce226c86e407f80fe009c018408b8e023cda03fc0150166009c001880100fe49fc00b808b0a3e417418e81d50172157c2ad927f002e006c26780d713ca4d0c93d809f0325035e93f8017063a075405c855b0116147c28b851908fe031c2d084cf01ae1a2c06f849907221a641c540dfa5e6485a06bc4d90471022e93f8017063a075405c855b08fe157c00d85a1099e022c4f2934324f6064c0fb84cf013f11fc29c8d670a32145c1c5868b04424772045cbb515d22ea203fc0150166009c001880100fe05ec5c689e5172e15f431e8f891752059c89a80d680ff02cc013800300fe2e34957803f172e2ed4224838680ff009c001857d171a2ed45048bee802b02cc0138801020e037c04f807f0166009c001880101162f142be8bef09be037405888a1002a2e5a045c01f17ce04340458bef1c0a078c26f857f0236147c91185e92251046e275869a811740dc045410f94c23dca086c4df178e023435b8a6123a62284461823281bf02cc013880101be041e54a8b670061038635b91d31641037e0ed8003004e01fc5c680df0af62fba06fc4df170614545e3409f804e01fc05980031002027c00f810701c2043c28f810d01be2ed2086c51f14fe47345ed40df803e106c5cb8be70afa417402d80de81c30384083c01f013e076c08392af17cd041e5e28bb517de190c00f857f17ce053420d86b71c0a209445a85b703c634d411540e189be2f145cb8bef046a058a061c51f24e200aa04fcbc908ba2ef203fc1db018602cc01380031002027c0ff812b09be2a545e78b970a3a2fbc03f8ba90382060c5b38be680ff04ac0ff81c7009e37142ad855f0ac23674620927b1df6109c3918701257a1b9c12c807e813f166c54a8bb50c7a06bc070802b083639845d48ba51b8a027c2ad8561023503868df81351751030e05980270006076c5c6803f031102fe01f84df094d02ce0138bd680a3016c086402780a2009c07080030b36017c29390750afa487c45188a110fe360450d80b3014211ac8478c9c8167149c275859b00be02fc63280c318b9028602780a103964a0c08380b28187166c7a581e480a3009c070800309d6166c02840bf84c200e42938ae515ce02fa013c0e10006166c01380c302b2307a061c0e1004e000c293857d22de340a013c0e10006084c29384eb0b36009c379812109a630ec0f28b37166649948a980c28243166c29384eb03b630ec0f28b371666070c81440fb8eb61c5c39086770d4d038607080030072149c26f801f02423cac9578f3916ca2da40f1805b0afa18f48af88a31142229443f873910c2226c3ed84f30d7218d490a85d10b9a226409388b30bdd03be49f80fb1c09022e2cb807926fe028402780ef01164d5a090c0030a4e04841bf81bc8243038400185270afa04c207dc20b07be1442045c59700f2013c0e580e527ae022c32b846081df01e42cb8e05083204f41ce866080ff1a1c03f808a81c303bc001880101c2007c64286870e021654563852709be457c45191d3086a1ac470340e181de03840018527028203ec090801f011a167466240fb803e03ec0908b6516d207d46964141826a0174293812104e504d60e881670221048638083e482371c0421f41099eee3182077c00301de18e464540ef81c2000c077800300ba149c54c80390a4e2c2458680be81df03ec0778b7916fa07d469940ef81de03ee01c852706362e9409592431436042464b40ef81f601742c080390a4e137c5918b2723a2046c8d380ef22a103ee02e84ee81c3000c293880101c2)) (q (ReplayFast.packedGroup 6 0xc55f4007990e000e001859b005a048c00f8007190a182c03f400780420374020859b000600841b1800b005a001c0918ebb18de023499687e90f96182c86f8cfd1eb23462003c0030b3600b40918021003e137c0038077190a437c0b7877480ef000c03f804b04b600b401084df0b0202dc16d80e101be03740fe80f700ee437c0a180b30c8602c42e981b5114622ac7478553105e18ac081822f0e720b0a07bc02101ba00b400f8cc5274602c206fc02101ba037c0ed40e180fe000c305824881bf0084256858101bd02de2c080030b3600841b1800b1d76023406e90df1a3213a49aa40b3804202dc665407f80fe000c2cd800701661dbc001859b005a048c010801f190a001c06e8e3f1146211c86f8c7f0ee902ce03f802101ba010601080411c7d01fe010859b00060d8c005808d005a048c6378cfd21be34642c091ba8043000c010801f1a7e01cc07b807f214a32da03fc0210166000c2cd802d0246057463c4021800603dc059859b005a048c00382d30042293c03f8c8521be505c3ba8c5b1fba395203fc003005a02cc07b82d309be01fc07c90df282e038466540f980fe1604001859b005a048c0108a4f016600fc07b8cc5020e429203fc0b3004203dc001864103de3f0403f8a6e804303dc05980030b3600b4091808100422ff47da831b1b2a321432185211f220fe415b81cf0211008600180f7003e15440108f911cfe3312010c00301ee02cc00f8551005a174c1b681b500423ed405a8e7f039e33b207bc0b30006166c016812301ee029c01f801f01fa31e469f8581121632dc0d8864101f248e207ec0f70166000c2cd802d0246043407e80ff1026316a07fc003021a160417090df282e332c07f8cae81fb03dc07e80b2821b000c2cd802d0246025428f801f007e32142c082e101fa33146ef810780b60a5207ece51005903de05980030b3600b409180fd18f2160400f8d3f0c8207bc86f8d4501ee4b5c2d340fd8166000c2cd802d0246041c0868bfd01fa011c2b5864318c215b408d410d820e000c00f811f021a011c2d08120821b043408fc01f020e00b4001811f008e15ac1b68a8919d9047e01681b50ba60082083c1070006007c08f8047248204865448cc4823f041c086c0030492204c607410783b6000c2cd802d0246001c083876f17fa011c086852102372a24642410d875e00b42e981bb000608a49a64107805a174c07681db0376190c001859d0a3e008402385bb1512007c0018d2d20d60ebc4fa860313e5008601684df004209240bd8c4f046a0daa07ecbfd0b42316a059c0030b3600b409180fd0166025428f810705a604340469417201e329a086d2d10005041e01680030b36048c059810718de023467e858100e6440c07f8d18820f000c77c80fc816703f400180b301fa000c77c8c2881fb000c2cd80f38016340a016c0070b36023c016800986c60022016c007005a311400180810cfe34e400f8d5300e603cc685853b0c8207bc07e8d2705a641eca0b814314de32fa07ec007005a311400180810cfe007c6a980f31a16160401e83b1052a099c2ca800d046a356a079c00700063be469c40df860e10da016c00701be000c2cd83630016342c00f8d530592320405b802c81bf001c00180471a722a2410740d7863a509a059c047151202cc046405180a20e5205acfb506360a32059cef90005027e4fb869313f101fe02d8ea8800f166c03f823d000d025e23a8f3080ff000c2cd8b49000e01862a382e10e024cbc835941b1c1100c603f864c800f007c00380311ac1001e00f8031000601841a4809f000e15fc2cd800b011a025c25993331891025e00180610692001c0368dbf04ae0c8a003c01f0062018400180970692027c2bf859b0016175c04685a71142099c003935e813f1bd469f40978062025c62485771d2e34b204bc03100c2096c001834900da028c0268549013e054c75a866711be3b0c04b860302c20b3c09c409f8b36000c00585d7186e08444e0407f9092113a030c061006202342cd80031df2002a030c031003e358400f8061006234fc05b8c8480c3018401881bc80c300c40018061003e36fc18e81db269e34b430284e7198901862bf8031003e312464280ff180a34b201bd2bb006e36f2028c4c92851010645081ef073100de0028fd6806303f4001402788361c9a00ac08512f9000e0138031002a000c00f80271aa601040289317003e34b401b82bb00c2147c46f8ec30cb6172c2be863d01ba169c1b588a3033620cc37083032281018600f8d2d0576014c2bb8d6116d6008420e8c850b320c1406e857d27c20cb447890ba80a30054001801f004e354c0288c4900c2147c85785e1031a3312030cf7b2075014600a8003003e009c624901f1d121f8c451807e80830054001801f004e354c0209317002a000c00f802700a1010600f8c4900661bd42bf80610ce60c242238335008209f2030c01f00a31bd41bc8d2c8083401c28f88530dbd009e0138061172e005400180dd24d200845f18a950b0201045f7863d11421afc0284041804e01845cb8581002a000c37a80b4804f009c020857702aa0054001802700c2010404f80dd231d027e29788df0cb631dc01b82bb060a450441c88a900ff03749344041802a000c0308027008201fc12d83630a5e0554339855b0ac204b41b1835b0666) (q (ReplayFast.packedGroup 6 0x16542998d4b25ca1a1c7c9821b0046005c272834f1c0e3a147598afd049e17f4352874d023901be00c8539003208f42ca8d4b10022d9a028c99b1bf2269a00cc6fd003100e6575800a8057056c0b6908306963d3a012cd0b056a2f8a00cd197005205bc01c80bd012a00ac01c80bd012a147c028803b05c24f2c012816b00320124a00912504e2194c33b813f0bc61832028c039017a014477c816f00560252028c039007605bc05e8095005602f416a80950a3e506c02881df007e023c35e880102d64294389805b00e201bc0f580fb038641b40f192591df622bc97040fb814e0994103906c811f02f42c38c8280a30b5440083bf06322c74939865b04a60e3c1a79083025248bc0cd85cb157500e607d8051011e191c575803b0462164405e86ff0a9638ac6228b8d0ac200e41338c48807300e42918b250fae21f48f4812f09e903ee028864b011f08f401d805102ce07040e8811080a303ec028808f188903ee0b7808f811e03b68cb8188811f03b4047803b022e04548cb81df00ba423c3f787f1103621fc3ed80fb0342049a07dc801232e013c04081cb01ca05ec07d41178076168408ac051047903ee015911c81db465c0e0408f811e01440478115171a30a407681ef183618fc0d1858b1d4e0f2c45a822b1d4612943c387030c8a1efa076c54d0b2200ec61d863f01da076c0dd825120fa3122076c58b187618fc55b8ab3156a2ae4072817902d6012426f80ed226a073453b8c33022e413408c80450752172c2ed88d10e5e0ccc125868d22663dd407d8c48822b023c5c6880102d200ea047c08f047903ee3f78067022a3a3c41987c30bda17ac31082750ff2193a047c193248200ee01d80fb197e05d40b781590c8e311404791610fc2071c6a985330b69071e0b786470b22023c139851f0b6905d607d816f0b2232fc047803b230205661498d0a81f703ec01d81591dbe152c37f8591194e3ef42f48f9302ea33120acc0fb00a2056437f854b0b6a18ec7c4415981f61bfc2c8803b017a0a4c614864b04fa056462440fb8076020405e80fb038208f45a4809502f600aa07dc03b030e09e411e8b4903ca03ec5b3818c81f7148c50d80fb10fa049c6c08889038e21148ca81df0c5e114213ccb49007202040c483ab005602d605a817b030905d601c852304e61f5c43e91e91cba13d20acc52304e6260a07dc1f31d7d02d61b1823c807700ec5f1803b04f22f9c03381931752174c7f88edf178901462ba8b16807709e40ba80510b22023c65f8d530a9a2bac2c380671a164724622803b0529014611e816300a202d40ae82a300ed02d677c815e80a305645a98551008e1c0417080fb23b6014405a417584f209fc142828b02ea0a341478aeb19450a3e5758e5719390a36662803f212d0a2e142827f04f20a34145817515d6395c681428d9ca209fa145caeb1a2105d605e80950e0e147c6c485610b2205d2142c18704fe08f42e98ef914f2062213fc27904fe36946078c490ba6019c5758ff1185105d67ae82e120d605d40b093ab146909fe13f823c8507079c580427f84fe070402380fb90021c04170855123b603ec708807100de37d213fc80103821d8418d855b0ac20b4c38090bf07f247b40284279a1be2f8c86f827f175216542998279178a1c0c982427fa1be064a13ec64704cd09e69888f72832340941d18190838f071c4008701063a133c1aa83950172156c2af856124f647b46b341138226002a13bc573162509ce2c384e10ffe1ac482040e180160382138c71b0e51099e37f8afd0ac2099a0e9c1d30251099e2c8868708b24b9203ec6ff0b221a1c97285b100fa18b2131c58b056a2fa2130c5cb0a8509662c7931084a307bc988882524e9014618c8050849f164429a91ae8467138c1194169849e1c1c16985910a9e2b3c4318b4300e201bc0b485611469093e383854f05c23b8c25e908a84933fbc0b1423b837212b418a823b25761fa43f388551d260dda121c2b1224d08fe0d181b9033908de09c833b0612376a0d8c1b1041504de09b818e80131bcc0044235812a147c981422987c208a2017c58d005d08ce02c8504845b0f741e440e98c2603a2114c3d9082908861d0827e84371c0421a40438ba6010a108d28511b500c632d8030841f0aec059400380060aaa106c00305d5082e0019098840f000c66941fd800640f20fbc00321ed052e001814a83eb000c5b841f18006358a0f2c00316e5077e0018d4c83bb000c62641c18006312a0dec0031a2d06be0018b74834f000c5b641a58006309a0cec003183106560018b768327000c5f5418f800634ba0c6c0031ab906260018d14830f000c6634185800635020c1c0031a6d05ce0018d4282e3000c5f0416f8006355a0b1c0031aa1057e0018d0882bb000c65e415980062d520abc003199105560018ba682a7000c606414f800632920a6c003196905060018d58827b000c5f6413980063402098c00319c904b60018c94824f000c6774121800633c208fc00319ad046e0018bb2821b000c67541098006357a083c0031985040e0018d2a81ff000c62340fd800634f207cc00316c503de0018bc281c3000c5ea40df8006349206ec0031a3902de0018bcc8167000c67d40b1800632b2046c003186101fe0018d3080ef000c6214041800630e2016c00318b100860018c88803f) (ReplayFast.packedGroup 6 0xde47b3818f0c3205ba01cc12f030a02dc0c387ef036a18fc74788470aca31fc03e816e805f05c42b58182804b06a406c81d5099e090412281e302862062000c025005e003c00081f0806f15ec06f4001800200bc09b4019849a3ee2000c0191df200dc00c82d3005e0254039853b282e41ec105814f028604f400090f0806f00ec01c858d005e0254083810d097e05ac1a186b7226a052c01b403b805e025401d818702d606e401c801905a6163401783430d6e442c01b87ef06060c3c3f181df1c5e0efc89a9273033204c201dc067007216340178095029e33540b58343226a077c0e1830f1fda030201cc01905a6163401786b70072505c01d8ad7085212fa01dc16b05a6074c04181de80731adc00c802f012a2b5c77c814e805f48ac00cc03b00720064017803f027a340a01dc01905d200ba00cc02f09d60064040803b15d6044a01dc02f09d600646a281f11a32153472b8d610b1e2d3412e402f812a003c017800b007602240af814f061206f491f854702d6016c04e8009048502260178095030e00ec01780890372242c124408982d601242a385e10a06027434f8028807700bc2c5809501e605340c181ef14b248fc34080dd00b6066c144402f801e020404a8aeb014a02240f7802f14fa34ec0dc8a790c7e04f40888001104a22d494d90f1007608aa052caeb014a02b45758a7d02760562056c095194d02961848025014a003c04a8a792576172c3f0854302223302052c0a514fa15340078309037207bc0568e1b0fc209646aa40a59f620afc3f74089993a29f467f402f812a056c6584025805e046453e810101c2022401280a51a71009608b802f023229f4044858d0c96009208cc101005e025408c864b196d046607080950fee329a08bc0e1014a0222080c13b011100be080802f01c2022408b9003023d045e8a380e0820300bc0708033012a04046d1812c820300bc070803300ba022405381010bc21fdc1c38dfb19aa0df400141018066368c0528130805f038401980890202077c0e1802f0151040607087f70112163408082370112038408c809500260532080c0e10fee04040f1811682330bf419b9003014a037a08bc189012a07242258167030d040607081010fee0622080c095030e022407088450fde1f8c74482fd066e029c052933c81c3064c070803f011204f45e2810102ce191c070803f09be02241748bd71086129c0ed4101812a2ea2070c09517c629f45d440a58b1a1adc03788da8113003c04a8ccb001e07c4007810119e6046400780e11ab6022405281670c8e045c71781c31a66076c42888431a89045e0e287e11b0221140f18aca814b01742c58033052a3462044c119001e03846ad805d0b1600cc14a8d1900aa071417e84b101120594717408981ca07140b3913d077a07ac3238a8500aa029402e87e10fca36043ed8881108a44740f1851f1e7e4ae40c8900904aa41e40444101a28e0462070c119001e00cc02e8387012a03840908a7d1931038604a805d0066332c53e8337210206f204ac129022e14cc04a858f1f7e395204ac129022e163c7e48129022e14cc2c780951616342c2e990551f12038432d863b0f0e1c248ae86a50f7e0404152840f093900be01787e0822f003c09f8095022e34620acc0191a19045e0ac84e1022d056604a813f22c21f84007802f1a2504fe09f8158827b04f48b5415b945a150a0acc00f1ca204a41518d5514f20984131413f9caa04f63f081119b020442094c095031239543f08d810312003c0f88111868644ca05bc00f1f6207c204ac111025e04a405b858b012904a63258111001e3512088c211016d03860df918c816f04a409e81111df203846c880b681c304a407081111df230140b8413d825204be00781f0825304a45758118825316340708aeb0c8e2f8c2b9853f0c962f5c0df833b22c21fa43f087e7118e36044268ed91b4e2be45f3805b0b5a324437986790db618c4311869306ad04660078bee81c3038426f8117a6be060208acef90071038608a81171df22bac0704117822a13ac00c80bd027a2f643238234822b13ac00c836302262bac5f74113801604f2088c00b032504160f8825f031903ee0f88127031e106c42586ce81b7497405940bb87a206f2002c0051ee9026e7ec818c80270c240198589203640ac0098ff280c312b43c5400f8032003c030864704ed01860308127001e006408985450326017404d8187042a07b40e0409b820a064a04ac41f22c10186030823c811f20042a287011e2a503a030c0190a8a0064400809b011e0064007809500c2064c19b818722c21f846c08fdb0fce2134444858b037e386474c81a703ea0834360818d00ce44ac06d8c150f0e172431486bb0d720cf431785d5118220f4289406183ca2004030409580321c043398e1e811f00640078b59038101f698b818e80c33d0c1658d9a801f00642a0818900fa025403e800f024e0e0c047818c801f00640308fb90abe1784725854702d601f402b80bd01ca1a84007811d03be066c1438ddf00b6418c05d87ee812b1fdc0c9408f803201342a38a790b9613fc2ad8b4d03f101f600c806122460702030c06103120a4c0c34061832608f400c880100c101c62c58fbb1ecd01be3fa8f6680773a8c1ff873d0b7100660378019007602f403e403b80de006401d88010e0e)))) (q (q (ReplayFast.packedGroup 6 0xb14194404b800e01d410180cc8093001c2c9834d040a0342022c0a3000d010e9e48e28800b162435b8005094d01068cb8192805f00bc0e0403f8ae63f0a01ec645226e3b2201bc67300b23f42009c01303e100c61078138805b461c3d084a101a1000600080ba803716241134007a32e001a005c01b03be064c003800b00da028c018802d0246075c0e7816f0a8e176498b934915e23ad4167865502c203ac04840318382064c003800b0b960d2434e802f8612061200dc01b032500969bf80f880434c5c0b7401b8856001c00d818f00da0d24010825702dd006e0c9842b042600bc00d8024805f001c1a4825b00424c9c0b7402d800e338c091816e804b084c012401b8326001c1a4801b0376096c215802d03c20c844cc402d8016172c003806d247e4b640b7851f090100960dd800700da002c12d842b0c7e007c0a981e1075e00840b7804d0a8e2bc41e381b2803f4fc4003401b861a0c44020400182de006c00f810f0001007e00d816f003e043c31f802501621d8402f40258d6e137c2c48559118a25fc0a6825f0ea6041a00fc16f0036043c01c86c102a638bc01287e08037061c0b7801b003e001c091805f0326052479581e3117d007e08490fb003e048c0c9401b82de174c00d801f005a064c164933f03b900b600f80790b2e052445f81e30199006e0b7801b0246064c96687948037006c05a40218246001a000c0010059007e00080208037000400f400b800e017402d8031006e00fc005807700360772005c0370062016c0038349007e0c14125800b00da00f40228ff5028a06f40a087e90fc21f943f388391afe2014426804b0242010c0ab804902d64f2c158826d075200bc08e404b8062016c0038349006e00fc0228ff5049605040a287e7109a00f43f48839001606f4182806d00ca0ed40b593cb21b248ba022c0070692002c85e81c3008a4eb40ef403f800e0d240798183008205cc0dc803f061a3f9a01bc0070692016c018803701e6060c020857b02e500de003834900b600c4005803703be019c025806f00e200fc7ee8309015e1cac06d804480e30c2435b807102bd01be02d8031000e0d240058077034a023492e810f02a5012e033803100b600dc0ef80070692002c03781a5011a067411f804b000e0d24005805b034a00c403b86b70b12043c7b3815310460efc0b59173214d01be03386b70062001c1a4800b061242f403780718e561fa43f087cb235a367a037c15f007e3f9a033c03100b600dc0ef80070692002c0de814100fe077439587e10fca1f9c6bf8805109a019c09080431f22055a033c007006205041a4800b037a4974032d39502ad00de00383490102002c0368307006e06f40ca81af028201fc0ee84ad03761cac01f87e10fce35fc749884d00ca048431f869d272a08bc75785d102ae050c09281e3076a03946f7825503d61c642294065800e0d2400581a1037900de0038349001600dc2c484bb026206742bd8cd4806f001c1a4800b006e057c05f81a4806f0cd4183800700da18fc01b804b00ca01dc2a8823a80cb162419a86b7000e01b426f810f14c23dd43f082470e560ed40a94037806e023202dc007024600c4032805b0282037c00382c902c61614270834912fe060a032c00700bb0d2411e405ba7d6001a022c1bf041500ee31f81888063289c0268f8d1c96151c27f855b0ac2151c00383490c1200c40e0818f000e0d2401e80ab0fd206143e58c7f03e100e60d881b502a500c64f1804d00da3e7c04c869f23d9001e0008006805f06e486d402594c2055a00dc589237500462c985750b6500068cb800080130f7c1f5807b0a21000600080090381003e324870b09b6499a006c4db002100260178031007201140068009030e174c007801b024e009431d85c280370034004800f063a075405c855f24fe006c01c8031025e16340cb841706861adc12584b90601003e01c803109be003c0974039801a00e427d816e807300c4006812f030e05bc88b8b5903be3f540934031801a002401c8031031e4d3c0b74039974a063a018c4df0012003401881df025e063c095818703fa120c0934031818e063a017c009026a0032007c51d03bd00360078187005e09940078009025e16341a186b7031226bc0188fa9103e1fcc062800d050500c60878130805f003c0c48039001e061c004802f03be0624097810f02de4d3c2a3818f0062237a01cc1870526064a017c0090ad61b54017815f01ee017409786b70686163401c402f801215ac007802f025e1adc01d807102a900ee087812e805f002436a836302ba0a4c017400f8012003c2d081de801f003c0dd8188801f062401d8009001e02f40f78fb5014203ea01dc12f0b1a072c093803b03ce106c02e84b4807704bc35b80090b1a049c0c98e771366208c02d4009807600240c28065001604bc2c68193066e1adc7b2806f02dd019605e803b0142002202dcf6702dd00ee093812f030a0cec004800f017a07cc01d820900b6077c0eb835b1462068c0c4403b825e061403287ef108e00ec06481de807700ec0c2406586763d9457c904f0236002c132403980de0302004c03903be00240c2805b825e01940c44009807204bc00581850326002410c818f025e3d943fa858d262e05bc35b8f66807300e40c281890077002c097858d03261adc7b280090fea) (q (ReplayFast.packedGroup 6 0x4c005897d001b052400640178026465c005802d095a0004109801900be265c01582bb081a0142004c013094a002410f80168027465c0098023800a0702009c0ed00de009c009802c80430f841f8801a8033017c209802a8023000c4c0400793aa260411289d0800b001c8cb802d003e2d240f2800d031215dc88b8049000a077c09380d910ca07c401d804300da00fc022802907be459c3248069007a1e642448616800f465c026802d001605bc0298577001a00d4003818f05761514280865b004601bc0f84007809a0082001c02f0006007c98b8064800700bc1818d79004a001c02785750172371c0018307060a076c6938caf03aa073c00c801121f634b2017d197005d00ae04081768037020400d4027822a0102012c0470081008e182928a80333aec015400d8002061a003d197005900060038001001a001c0008071097e002c013802501fe375472c865b0cfa040a006c04d02c5001e00f806b001a003c00080070a5e015c02e805b0d1600646ea80410d2e1a4c02a89c51422420c042898e8003007c89181c1003e00c40c780710002002c0318033005a0aec42887e50fb6021c0a187e910720c4c02b8f2d0bc237542ad865b04de0ea408e802301c603940334071a1ce007e026816e800301340b78025034a007c0208031016600041604031809a39640b74025809a448c0b74007804a001a000c001006100be000802e80d700040354045808a08ca037c001047900a6000802880db137400340678832001a032c00103ed017e099800680bb14dc003405b8552001a02ac93f000d0136003800100bd01260ff800680873c14003403f819e001a01ec045084900ee2cc8006805b00040c2402b8002340a013c00101f9006e00082e4801f165c003400d80f2001a002c0010785000e01f80068003003c3258007001e03c400381f1003638140f18003000e1adc1a48041001a00cc0008127031e16240d6830d1fc9000e00380450006003c400801b0472135403c937b0b2e08b4702937f05a2481c11082288007001c0ef81f10036466c196800d014e000400180070692010400680330d6e0c3c05787e9000a1f2c7c1401b8e16006c007800d0002049c0f8818f05aa48240ef814b0d6e06ac013809a803707c40008127000e0d24020818d00c61384003834900820034019830d0496026c74c884f0f9a02bc0bf9016801f03b48cb800f0002049a007c007001a067c1a49197003607a4007802b030e00b40ef803b02de030c003800d069201047408c71208d00ee0039197001e00ac0c3802d03be0efc02a81e9001a067c1a4804100661784054803b01ea1f844138d7f040100b6003800d0692010410e81b6805707a473c800c801f465c0f4800d001e39e40c3400f800e465c0c7801b2636001c8cb801b001a0d24020818d0b06003c0b792250fc222248958701009a45f2007c007069201048cb818d00c6138400d800d033e00cc186824b135a1fa43f088390f82035400380570bc216641a48041001a465c40080330e023cb46ea802d0ac2196c13a83a9023a003c015401b8036465c0f8401ba32e00040938007001a0d2402080330d6e067c0214017934601244be4011800e05f416e400da32e1c2c40081c1001a00443b0831b018e156c003822d270e136c9fb915705a23f4a008c1c1001a004493f81df000e20040008127031e024c00d81f08023001c00688010002005c029804f0022133c0ea831d07220e5405c855b019a078c0f28127030e05bc0c5863b1f29004600380171e72013c00081df03e2049c0c78fd5030d0036003800d0002165c116880100f203ba006c007005a2004006842d00c90036003802d1002000403281270312063c2cc8f2b1e72033c125800d00ea0fcc9c3847706060c7435881df08364a040d0400f800e35c447a400d87be42a2004c97d131a088c4c44001800e00242cc835111e20044385800d005a20045b38001069201040e08189031a00cc8b683a509c2018c2c187e10b9622243ff86b111ea3c4c33c868922fa144c01e816f0bd20f7c074808e8013001c0088001001a07041a4804100661c2c016880100ca07c40c4803b0b2e0ce434580090b1245b40dc84c5028d0036003880103f60034049800f1fbe032a02cc00704064e92026c6b108f900f60038ef101a500063858000805b001c012825f0a1a0652000c0010a8a36fc36a806728360e249fb4001800e200402e803d00020d447958151040a0162000c00703fe0044000802504be0652000c007007a01740008801098a3dac016834d1ace0fcc06b804d0d5e48147ab8f62809b181c300835312bd00b6003805d03fe0044400919b0726359c102804d01a1000600381ff0022200402d806700ba00f426287bd0f7e1dcc03692671fbe00b48c3919b2712156c000406d800e0d443ce808a80cf001c0ff80111002042c0298577217601942cc828080cb0414003403d800e07fc00880cf045a156c2cb803c80bb001c0ff801100ea080c0258f391c0a01362ad803da5060002008c0070e1e1914008803c802b268400a8996809308944cf403d800e00f42c9804b009208b4387864500b601348bc405b8e2e1c7c96182172091013600386450b261c3c2d985610abe00f40258049045a3ce41a891ed00460fcc2628b8b0722025c0264059898a022a026c3930722) (ReplayFast.packedGroup 4 0x183c3dc81d90bea3f7c02c400d8026465c00580010426385c2fd8603000e31b401583ef0035001e01391970002004c10986ab000e00340ec8179002100360099197005a12b44d382691bf2266a003d197002600b425681df094a3f7c3dc846508ce26641b789968007465c009802d095a077c109801f000a002c00080290de6005c0ec81790096001c0a18019005610342a280330d5600442318003001900468cb8013005a12b40ef800b00220aec1b7800d08ea00d404f8df9144500d60099197001600b415d84a9095a12bc01a8a2913f6280c39d83b325d100d60099197001600b415d84a9095a4be46fc88fb13da0da44fe4011a32e004c01684ad03be271c4e189b9002237e423a826b136900ce8cb8013005a007c002800b0cb619cc019827b038100ce8cb818e8023004c8cb802d095212b44e389b9139226ec14c910c801b004c8cb800b005a12b44ed89cd206a26d2003c017232e004c01684ad03be00a4252800d08ea1ebc0018006801b005c8cb8013001600340098213232e00b425681df000a00040ec8179095212bc4c889930e661d4447d886725d2261c23180108063465c009802d095e00bc4c8899513261ccc3b3875111fa22b4030402f8026465c006800a802f001401380170049009e8cb80010026084c01c4025a32e))) (q (ReplayFast.packedGroup 2 0x11cc00440118006465c00f80050ab600ec01b806b0a8a13f400680290f521ebc0184001a32e004c01684ad03be084c00f8005000600ec03585450ab600dc27e800d0a0200742ec85df005244dc2b48567001e009c00580010d32008432c8e730e5e00243d4802501ce0762004d1970002004c10984a50012) (q (ReplayFast.packedGroup 1 0xb403585c08003000401780328003465c009801f005a12b40ef80050006156c01d80370a8a01ac2b3800f004e002c27e85d9001a000400a8011000e) (ReplayFast.packedGroup 0 0x1197004600a437e81f10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37493 : (runProg 6 (evenMask 217) (s37493,get4 s37493 0) p37493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h47 h52 h54 h72 h85 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R (R Z4842 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1401 27),Z6901,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u108 Z2260 108)⟩,⟨⟨Z141,Z3635,Z141,Z141⟩,⟨Z920,Z5990,Z920,Z920⟩,⟨(R u27 Z1554 27),(R (R Z7134 u54 54) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2618 u52 52)⟩,⟨⟨Z481,Z3861,Z481,Z481⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6312,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1761,Z7426,Z1761,Z1761⟩,(R u116 Z2892 116)⟩,⟨⟨Z630,(R (R Z4736 u8 8) u72 72),Z630,Z630⟩,⟨Z1228,Z6713,Z1228,Z1228⟩,(R u37 Z1962 37),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3447,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,(R (R Z4890 u8 8) u72 72),Z790,Z790⟩,⟨Z1476,Z6935,Z1476,Z1476⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3689,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z967 91),Z6055,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1597 91),Z7192,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2689 116)⟩,⟨⟨Z511,(R (R Z3976 u8 8) u72 72),Z511,Z511⟩,⟨(R Z1142 u85 85),Z6369,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1819,Z7512,Z1819,Z1819⟩,(R u121 Z2936 121)⟩,⟨⟨Z674,(R (R Z4758 u8 8) u72 72),Z674,Z674⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6752,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2032 u38 38),(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3514,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z827 u72 72),Z5116,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1511,(R (R Z6989 u54 54) u118 118),Z1511,Z1511⟩,(R u47 Z2444 47)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3750,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1011 u52 52),(R (R Z6157 u54 54) u118 118),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1636 128),Z7255,(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2806⟩,⟨⟨Z560,(R (R Z4008 u8 8) u72 72),Z560,Z560⟩,⟨(R u21 Z1163 21),Z6495,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u116 Z1856 116),(R (R Z7664 u54 54) u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u46 Z690 46),(R (R Z4792 u8 8) u72 72),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1352,Z6784,Z1352,Z1352⟩,(R u121 Z2096 121),Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z887,Z5587,Z887,Z887⟩,⟨Z1532,(R (R Z7065 u54 54) u118 118),Z1532,Z1532⟩,(R (R Z2562 u52 52) u54 54)⟩,⟨⟨Z429,Z3824,Z429,Z429⟩,⟨(R u116 Z1034 116),(R (R Z6224 u54 54) u118 118),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7341,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2840⟩,⟨⟨(R u108 Z600 108),Z4140,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1200 u85 85),Z6569,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1892 101),(R (R Z7794 u54 54) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z723 u110 110),(R (R Z4814 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1382 91),Z6840,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u108 Z2158 108),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z772 u111 111),(R (R Z4857 u8 8) u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u91 Z1421 91),Z6906,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R u108 Z2270 108) u124 124)⟩,⟨⟨(R Z163 u8 8),Z3642,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z927,Z5996,Z927,Z927⟩,⟨(R u27 Z1564 27),Z7150,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2627 116)⟩,⟨⟨Z489,Z3866,Z489,Z489⟩,⟨(R u21 Z1098 21),(R (R Z6337 u54 54) u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1773,Z7445,Z1773,Z1773⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z645,(R (R Z4740 u8 8) u72 72),Z645,Z645⟩,⟨Z1238,Z6721,Z1238,Z1238⟩,(R u47 (R u37 Z1972 37) 47),(R u46 Z3177 46)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,(R (R (R Z4901 u8 8) u72 72) u124 124),Z800,Z800⟩,⟨Z1496,(R (R Z6943 u54 54) u118 118),Z1496,Z1496⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3694,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z977 91),Z6063,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1614,Z7205,Z1614,Z1614⟩,(R u116 Z2696 116)⟩,⟨⟨(R u27 Z524 27),(R (R Z3988 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R Z6392 u54 54) u118 118),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z1842 u44 44) u52 52),Z7529,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u46 Z678 46),(R (R Z4768 u8 8) u72 72),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1307,(R (R Z6761 u54 54) u118 118),Z1307,Z1307⟩,(R (R Z2037 u8 8) u38 38),(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z833 1),Z5138,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1515,(R (R Z7006 u54 54) u118 118),Z1515,Z1515⟩,(R u128 (R u108 Z2480 108) 128)⟩,⟨⟨Z345,Z3757,Z345,Z345⟩,⟨(R u116 Z1019 116),Z6173,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1643,Z7270,Z1643,Z1643⟩,Z2811⟩,⟨⟨Z576,(R (R Z4022 u8 8) u72 72),Z576,Z576⟩,⟨Z1180,(R (R Z6522 u54 54) u118 118),Z1180,Z1180⟩,⟨(R u116 Z1860 116),Z7695,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2979 121)⟩,⟨⟨Z700,(R (R Z4797 u8 8) u72 72),Z700,Z700⟩,⟨Z1356,Z6795,Z1356,Z1356⟩,Z2112,Z3323⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z898,Z5839,Z898,Z898⟩,⟨Z1537,Z7072,Z1537,Z1537⟩,(R u116 Z2570 116)⟩,⟨⟨(R u65 Z450 65),Z3830,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1044 21),Z6254,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7360,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2854⟩,⟨⟨Z605,Z4320,Z605,Z605⟩,⟨Z1206,(R (R Z6591 u54 54) u118 118),Z1206,Z1206⟩,(R u101 Z1896 101),(R u57 Z3110 57)⟩,⟨⟨(R u47 Z728 47),(R (R Z4822 u8 8) u72 72),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1387 91),Z6854,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2170,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z776 u111 111),(R (R Z4864 u8 8) u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u91 Z1426 91),Z6917,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R u108 Z2275 108) u124 124)⟩,⟨⟨Z175,Z3652,Z175,Z175⟩,⟨Z932,(R (R Z6018 u54 54) u118 118),Z932,Z932⟩,⟨(R u91 Z1580 91),Z7177,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2646⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,⟨Z1106,Z6355,Z1106,Z1106⟩,⟨Z1788,(R (R Z7458 u54 54) u118 118),Z1788,Z1788⟩,(R u57 Z2916 57)⟩,⟨⟨Z665,(R (R (R Z4748 u8 8) u72 72) u124 124),Z665,Z665⟩,⟨(R Z1251 u72 72),Z6731,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u101 Z1987 101),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z807,Z5059,Z807,Z807⟩,⟨Z1503,Z6951,Z1503,Z1503⟩,(R u47 Z2392 47)⟩,⟨⟨Z293,Z3719,Z293,Z293⟩,⟨Z989,Z6067,Z989,Z989⟩,⟨Z1627,Z7228,Z1627,Z1627⟩,Z2700⟩,⟨⟨(R u91 Z544 91),(R (R Z3995 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1150 21),Z6461,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z1848,Z7544,Z1848,Z1848⟩,Z2946⟩,⟨⟨Z682,(R (R Z4780 u8 8) u72 72),Z682,Z682⟩,⟨Z1328,Z6769,Z1328,Z1328⟩,(R Z2060 u72 72),(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z5428 u124 124),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1519,Z7037,Z1519,Z1519⟩,(R u57 Z2499 57)⟩,⟨⟨(R Z350 u72 72),Z3780,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1026,Z6190,Z1026,Z1026⟩,⟨(R u128 Z1647 128),Z7297,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2819⟩,⟨⟨(R Z588 u44 44),(R (R Z4032 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1184,Z6536,Z1184,Z1184⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7733,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z708,(R (R Z4802 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1364 27),Z6804,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u46 Z2134 46),Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,Z5954,Z906,Z906⟩,⟨Z1544,Z7084,Z1544,Z1544⟩,(R u116 Z2582 116)⟩,⟨⟨Z462,Z3837,Z462,Z462⟩,⟨(R u21 Z1051 21),(R (R Z6282 u54 54) u118 118),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1733 u38 38),Z7375,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2858⟩,⟨⟨(R u108 Z609 108),(R Z4360 u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1214,(R (R Z6619 u54 54) u118 118),Z1214,Z1214⟩,(R u101 Z1904 101),(R u57 Z3123 57)⟩,⟨⟨(R u47 Z734 47),(R (R Z4828 u8 8) u72 72),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u91 Z1391 91),Z6884,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u108 Z2198 108),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z783,(R (R Z4879 u8 8) u72 72),Z783,Z783⟩,⟨(R u21 Z1449 21),Z6924,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u46 Z2341 46)⟩,⟨⟨(R Z190 u72 72),Z3665,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z941 27),Z6034,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1590 91),Z7186,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2680 116)⟩,⟨⟨Z507,Z3880,Z507,Z507⟩,⟨Z1132,Z6363,Z1132,Z1132⟩,⟨Z1814,(R (R Z7486 u54 54) u118 118),Z1814,Z1814⟩,(R u121 Z2931 121)⟩,⟨⟨Z670,(R (R Z4753 u8 8) u72 72),Z670,Z670⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6746,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2000 101),(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z822,Z5090,Z822,Z822⟩,⟨Z1507,Z6974,Z1507,Z1507⟩,(R u47 Z2407 47)⟩,⟨⟨(R Z297 u72 72),Z3745,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1000,(R (R Z6092 u54 54) u118 118),Z1000,Z1000⟩,⟨(R Z1631 u64 64),Z7238,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u91 Z554 91),(R (R Z4002 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1157,(R (R Z6484 u54 54) u118 118),Z1157,Z1157⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z7649 u54 54) u118 118),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u46 Z686 46),(R (R Z4786 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1344,Z6779,Z1344,Z1344⟩,(R u57 Z2067 57),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z878 u85 85),Z5443,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1527,Z7045,Z1527,Z1527⟩,Z2537⟩,⟨⟨(R u1 Z411 1),Z3787,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u116 Z1030 116),Z6201,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u128 Z1651 128),(R (R Z7317 u54 54) u118 118),(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2830⟩,⟨⟨Z593,(R (R Z4044 u8 8) u72 72),Z593,Z593⟩,⟨(R Z1196 u85 85),(R (R Z6558 u54 54) u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z7746,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z719 u110 110),(R (R Z4809 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1378 91),Z6827,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u108 Z2145 108),Z3352⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z910,Z5974,Z910,Z910⟩,⟨Z1549,(R (R Z7115 u54 54) u118 118),Z1549,Z1549⟩,Z2594⟩,⟨⟨Z471,Z3854,Z471,Z471⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6306,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1757,Z7401,Z1757,Z1757⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z618,Z4563,Z618,Z618⟩,⟨(R Z1224 u8 8),(R (R Z6701 u54 54) u118 118),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z1958,(R u121 Z3138 121)⟩,⟨⟨Z751,(R (R Z4834 u8 8) u72 72),Z751,Z751⟩,⟨(R u27 Z1397 27),Z6892,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u108 Z2251 108),Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z761,(R (R (R Z4846 u8 8) u72 72) u124 124),Z761,Z761⟩,⟨(R u27 Z1402 27),Z6902,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2262 108)⟩,⟨⟨Z149,Z3637,Z149,Z149⟩,⟨Z921,Z5992,Z921,Z921⟩,⟨(R u27 Z1558 27),Z7137,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2621 116)⟩,⟨⟨Z482,Z3862,Z482,Z482⟩,⟨Z1095,Z6313,Z1095,Z1095⟩,⟨Z1762,(R (R Z7431 u54 54) u118 118),Z1762,Z1762⟩,(R u128 Z2893 128)⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4737 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1229,Z6716,Z1229,Z1229⟩,(R u47 (R u37 Z1969 37) 47),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3449,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,(R (R (R Z4891 u8 8) u72 72) u124 124),Z793,Z793⟩,⟨Z1483,Z6936,Z1483,Z1483⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3690,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z970 91),Z6056,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1598 91),Z7193,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2692 116)⟩,⟨⟨(R u27 Z515 27),(R (R Z3979 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R Z1143 u85 85) u118 118),(R (R Z6389 u54 54) u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1822,(R (R Z7519 u54 54) u118 118),Z1822,Z1822⟩,(R u121 Z2939 121)⟩,⟨⟨(R u46 Z675 46),(R (R Z4761 u8 8) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6753,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2033 u8 8) u38 38),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z828 u72 72),Z5120,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1512,Z6993,Z1512,Z1512⟩,(R u46 Z2450 46)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3752,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1014 u52 52),(R (R Z6158 u54 54) u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1640,Z7257,Z1640,Z1640⟩,Z2807⟩,⟨⟨Z565,(R (R Z4012 u8 8) u72 72),Z565,Z565⟩,⟨(R u21 Z1164 21),Z6498,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1857,Z7665,Z1857,Z1857⟩,(R u57 Z2955 57)⟩,⟨⟨(R u46 Z691 46),(R (R Z4793 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1353,Z6785,Z1353,Z1353⟩,(R u121 Z2100 121),Z3319⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3577,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z892,Z5634,Z892,Z892⟩,⟨Z1534,Z7068,Z1534,Z1534⟩,(R (R Z2563 u52 52) u54 54)⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u116 Z1035 116),Z6238,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7350 u54 54) u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2841⟩,⟨⟨Z602,Z4156,Z602,Z602⟩,⟨Z1201,Z6572,Z1201,Z1201⟩,⟨(R u101 Z1893 101),(R (R Z7815 u54 54) u118 118),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z724,(R (R Z4815 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1383 91),(R (R Z6845 u54 54) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2159 108),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z773 u111 111),(R (R Z4861 u8 8) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1422 91),Z6907,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R u108 Z2272 108) u124 124)⟩,⟨⟨(R Z164 u8 8),Z3644,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z929,Z5997,Z929,Z929⟩,⟨(R u27 Z1565 27),(R (R Z7170 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2630 116)⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨(R u21 Z1100 21),(R (R Z6338 u54 54) u118 118),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1774,(R (R Z7450 u54 54) u118 118),Z1774,Z1774⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z647,(R (R Z4741 u8 8) u72 72),Z647,Z647⟩,⟨(R Z1248 u72 72),Z6723,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u47 (R u37 Z1973 37) 47),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z801 u8 8),Z4905,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1500,Z6947,Z1500,Z1500⟩,(R u46 (R Z2355 u38 38) 46)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3696,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z979 91),Z6064,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1618,Z7206,Z1618,Z1618⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨(R u27 Z528 27),(R (R Z3990 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1147 u118 118),Z6453,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7531,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u121 Z2943 121)⟩,⟨⟨Z679,(R (R Z4770 u8 8) u72 72),Z679,Z679⟩,⟨Z1318,Z6762,Z1318,Z1318⟩,Z2054,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5141,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1516,(R (R Z7013 u54 54) u118 118),Z1516,Z1516⟩,(R u128 Z2481 128)⟩,⟨⟨(R Z347 u72 72),Z3763,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1021,Z6177,Z1021,Z1021⟩,⟨Z1644,(R (R Z7290 u54 54) u118 118),Z1644,Z1644⟩,Z2813⟩,⟨⟨Z579,(R (R Z4023 u8 8) u72 72),Z579,Z579⟩,⟨Z1181,(R (R Z6523 u54 54) u118 118),Z1181,Z1181⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z7702 u54 54) u118 118),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2980 121)⟩,⟨⟨Z702,(R (R Z4799 u8 8) u72 72),Z702,Z702⟩,⟨Z1357,Z6796,Z1357,Z1357⟩,Z2117,Z3326⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3599,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z901,(R Z5847 u124 124),Z901,Z901⟩,⟨Z1538,Z7073,Z1538,Z1538⟩,(R u116 Z2571 116)⟩,⟨⟨Z455,Z3832,Z455,Z455⟩,⟨(R u21 Z1046 21),Z6257,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1712,Z7362,Z1712,Z1712⟩,Z2855⟩,⟨⟨(R u108 Z606 108),Z4324,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1208,(R (R Z6592 u54 54) u118 118),Z1208,Z1208⟩,(R u101 Z1898 101),(R u57 Z3112 57)⟩,⟨⟨(R u47 Z731 47),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u91 Z1388 91),(R (R Z6860 u54 54) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u47 Z2181 47),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3436,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z777,(R (R (R Z4865 u8 8) u72 72) u124 124),Z777,Z777⟩,⟨(R u91 Z1428 91),Z6920,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z2320 101)⟩,⟨⟨Z181,Z3658,Z181,Z181⟩,⟨Z933,(R (R Z6019 u54 54) u118 118),Z933,Z933⟩,⟨(R u91 Z1584 91),Z7178,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2674 116)⟩,⟨⟨Z501,Z3876,Z501,Z501⟩,⟨Z1107,Z6358,Z1107,Z1107⟩,⟨Z1791,Z7459,Z1791,Z1791⟩,(R u57 Z2923 57)⟩,⟨⟨Z666,(R (R Z4749 u8 8) u72 72),Z666,Z666⟩,⟨(R Z1252 u72 72),Z6738,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u101 Z1988 101),Z3211⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z5069,Z809,Z809⟩,⟨Z1504,(R (R Z6956 u54 54) u118 118),Z1504,Z1504⟩,(R u47 (R Z2403 u45 45) 47)⟩,⟨⟨(R Z294 u72 72),Z3722,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z990,(R (R Z6089 u54 54) u118 118),Z990,Z990⟩,⟨(R Z1628 u64 64),Z7229,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u37 Z2712 37)⟩,⟨⟨(R u91 Z546 91),(R (R Z3996 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 Z1151 21),(R (R Z6481 u54 54) u118 118),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1849 108),(R (R Z7564 u54 54) u118 118),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z683,(R (R Z4782 u8 8) u72 72),Z683,Z683⟩,⟨Z1329,Z6771,Z1329,Z1329⟩,(R Z2061 u72 72),(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z859 65),Z5431,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1521,Z7039,Z1521,Z1521⟩,(R u121 Z2516 121)⟩,⟨⟨Z352,Z3783,Z352,Z352⟩,⟨Z1027,Z6194,Z1027,Z1027⟩,⟨(R u128 Z1648 128),Z7299,(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2821⟩,⟨⟨(R Z589 u44 44),(R (R Z4035 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1193,Z6538,Z1193,Z1193⟩,⟨(R u37 Z1878 37),(R (R Z7738 u54 54) u118 118),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z709,(R (R Z4803 u8 8) u72 72),Z709,Z709⟩,⟨(R u27 Z1365 27),Z6819,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u46 Z2135 46),Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z907,Z5962,Z907,Z907⟩,⟨Z1545,Z7085,Z1545,Z1545⟩,(R u116 Z2583 116)⟩,⟨⟨Z463,Z3839,Z463,Z463⟩,⟨(R u21 Z1055 21),Z6294,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R Z1734 u38 38),(R (R Z7395 u54 54) u118 118),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2859⟩,⟨⟨(R u108 Z610 108),Z4395,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1216,(R (R Z6620 u54 54) u118 118),Z1216,Z1216⟩,(R u101 Z1932 101),(R u121 Z3132 121)⟩,⟨⟨(R u47 Z739 47),(R (R Z4829 u8 8) u72 72),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u91 Z1393 91),Z6886,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u108 Z2205 108),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,(R (R Z4884 u8 8) u72 72),Z784,Z784⟩,⟨(R u21 Z1455 21),(R (R Z6929 u54 54) u118 118),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u46 Z2342 46)⟩,⟨⟨Z191,Z3666,Z191,Z191⟩,⟨(R u27 Z945 27),Z6046,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1591 91),Z7188,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2683 116)⟩,⟨⟨Z508,Z3881,Z508,Z508⟩,⟨Z1133,Z6364,Z1133,Z1133⟩,⟨Z1815,Z7502,Z1815,Z1815⟩,(R u121 Z2933 121)⟩,⟨⟨Z671,(R (R Z4755 u8 8) u72 72),Z671,Z671⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6748,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2011,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z824 u72 72),Z5091,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1508,(R (R Z6979 u54 54) u118 118),Z1508,Z1508⟩,Z2435⟩,⟨⟨Z298,Z3746,Z298,Z298⟩,⟨Z1001,Z6094,Z1001,Z1001⟩,⟨(R Z1632 u64 64),(R (R Z7245 u54 54) u118 118),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u91 Z555 91),(R (R Z4003 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1158,Z6488,Z1158,Z1158⟩,⟨(R u108 Z1853 108),Z7650,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u46 Z687 46),(R (R Z4787 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1345,Z6781,Z1345,Z1345⟩,(R u57 Z2074 57),(R u128 Z3314 128)⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z883,(R Z5451 u124 124),Z883,Z883⟩,⟨Z1528,(R (R Z7050 u54 54) u118 118),Z1528,Z1528⟩,Z2541⟩,⟨⟨(R u1 Z415 1),Z3789,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u116 Z1031 116),(R (R Z6221 u54 54) u118 118),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u128 Z1652 128),Z7318,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2831⟩,⟨⟨(R u108 Z595 108),(R (R Z4048 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1197 u85 85),(R (R Z6559 u54 54) u118 118),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1889 101),(R (R Z7766 u54 54) u118 118),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4810 u8 8) u72 72) u124 124),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u91 Z1379 91),Z6830,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2147 108),Z3353⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z911,Z5976,Z911,Z911⟩,⟨Z1550,Z7116,Z1550,Z1550⟩,Z2606⟩,⟨⟨Z472,Z3858,Z472,Z472⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6309,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1758,Z7403,Z1758,Z1758⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z619,(R Z4684 u124 124),Z619,Z619⟩,⟨(R Z1225 u8 8),(R (R Z6702 u54 54) u118 118),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u37 Z1959 37),(R u121 Z3142 121)⟩,⟨⟨Z752,(R (R (R Z4835 u8 8) u72 72) u124 124),Z752,Z752⟩,⟨(R u27 Z1398 27),Z6893,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u108 Z2253 108),Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z764,(R (R Z4852 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1403 27),Z6903,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u108 Z2264 108)⟩,⟨⟨Z161,Z3639,Z161,Z161⟩,⟨Z922,Z5993,Z922,Z922⟩,⟨(R u27 Z1559 27),(R (R Z7142 u54 54) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2623 116)⟩,⟨⟨Z484,Z3863,Z484,Z484⟩,⟨(R u21 Z1096 21),Z6317,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1763,Z7434,Z1763,Z1763⟩,(R u128 Z2894 128)⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4738 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1231,Z6717,Z1231,Z1231⟩,(R u37 Z1970 37),Z3155⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z796,(R (R Z4894 u8 8) u72 72),Z796,Z796⟩,⟨(R Z1494 u85 85),Z6937,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u46 (R Z2352 u45 45) 46)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3691,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z971 91),Z6061,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,Z7194,Z1606,Z1606⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u27 Z518 27),(R (R Z3980 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1144 u85 85) u118 118),(R (R Z6390 u54 54) u118 118),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1825,Z7523,Z1825,Z1825⟩,(R u121 Z2940 121)⟩,⟨⟨Z676,(R (R Z4762 u8 8) u72 72),Z676,Z676⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6754,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2034 u8 8) u38 38),(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z829 u72 72),(R Z5124 u124 124),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1513,(R (R Z6998 u54 54) u118 118),Z1513,Z1513⟩,(R u128 (R u108 Z2478 108) 128)⟩,⟨⟨(R Z326 u5 5),Z3754,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1016,(R (R Z6159 u54 54) u118 118),Z1016,Z1016⟩,⟨(R u128 Z1641 128),(R (R Z7262 u54 54) u118 118),(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2808⟩,⟨⟨Z566,(R (R Z4016 u8 8) u72 72),Z566,Z566⟩,⟨Z1167,Z6501,Z1167,Z1167⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z7685 u54 54) u118 118),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2977 121)⟩,⟨⟨Z698,(R (R Z4795 u8 8) u72 72),Z698,Z698⟩,⟨Z1354,(R (R Z6790 u54 54) u118 118),Z1354,Z1354⟩,(R u121 Z2102 121),Z3321⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z894,Z5710,Z894,Z894⟩,⟨Z1535,Z7070,Z1535,Z1535⟩,(R (R Z2564 u52 52) u54 54)⟩,⟨⟨(R u65 Z437 65),Z3828,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1036,Z6245,Z1036,Z1036⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7354,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2850⟩,⟨⟨Z603,Z4163,Z603,Z603⟩,⟨Z1202,(R (R Z6589 u54 54) u118 118),Z1202,Z1202⟩,(R u101 Z1894 101),Z3105⟩,⟨⟨Z725,(R (R Z4816 u8 8) u72 72),Z725,Z725⟩,⟨(R u91 Z1384 91),Z6846,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2163,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3425,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z774 u111 111),(R (R Z4862 u8 8) u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u91 Z1423 91),Z6909,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R u108 Z2273 108) u124 124)⟩,⟨⟨(R Z166 u8 8),Z3645,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z930,Z6000,Z930,Z930⟩,⟨(R u27 Z1570 27),Z7173,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2632⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,⟨(R u21 Z1101 21),(R (R Z6339 u54 54) u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1786,Z7451,Z1786,Z1786⟩,(R u116 Z2904 116)⟩,⟨⟨Z648,(R (R Z4744 u8 8) u72 72),Z648,Z648⟩,⟨Z1249,(R (R Z6728 u54 54) u118 118),Z1249,Z1249⟩,(R u37 Z1974 37),(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3473,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z802 u8 8),Z4914,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1501,Z6949,Z1501,Z1501⟩,(R u47 Z2388 47)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3706,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z980 91),Z6065,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1620,Z7207,Z1620,Z1620⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨(R u27 Z531 27),(R (R Z3991 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1148,Z6455,Z1148,Z1148⟩,⟨(R u108 Z1846 108),(R (R Z7536 u54 54) u118 118),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u46 Z680 46),(R (R Z4771 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1321,Z6767,Z1321,Z1321⟩,Z2058,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z840 1),Z5144,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1517,Z7014,Z1517,Z1517⟩,(R u57 Z2490 57)⟩,⟨⟨(R Z348 u72 72),Z3775,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u116 Z1022 116),Z6178,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 Z1645 128),Z7293,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2815⟩,⟨⟨Z582,(R (R Z4024 u8 8) u72 72),Z582,Z582⟩,⟨Z1182,(R (R Z6524 u54 54) u118 118),Z1182,Z1182⟩,⟨(R u108 Z1862 108),(R (R Z7709 u54 54) u118 118),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z703,(R (R Z4800 u8 8) u72 72),Z703,Z703⟩,⟨Z1358,Z6798,Z1358,Z1358⟩,(R u46 Z2122 46),Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z904,Z5922,Z904,Z904⟩,⟨Z1540,Z7074,Z1540,Z1540⟩,Z2577⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,⟨(R u21 Z1047 21),Z6258,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1726,(R (R Z7367 u54 54) u118 118),Z1726,Z1726⟩,Z2856⟩,⟨⟨(R u108 Z607 108),Z4348,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1210,(R (R Z6617 u54 54) u118 118),Z1210,Z1210⟩,(R u101 Z1899 101),(R u57 Z3116 57)⟩,⟨⟨Z732,(R (R Z4826 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1389 91),Z6861,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u47 Z2188 47),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z778,(R (R Z4867 u8 8) u72 72),Z778,Z778⟩,⟨(R Z1446 u124 124),Z6921,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u101 Z2322 101)⟩,⟨⟨(R Z188 u72 72),Z3661,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z934,(R (R Z6020 u54 54) u118 118),Z934,Z934⟩,⟨(R u91 Z1585 91),Z7180,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2676 116)⟩,⟨⟨Z504,Z3877,Z504,Z504⟩,⟨Z1109,Z6361,Z1109,Z1109⟩,⟨Z1812,(R (R Z7465 u54 54) u118 118),Z1812,Z1812⟩,(R u57 Z2929 57)⟩,⟨⟨Z668,(R (R Z4750 u8 8) u72 72),Z668,Z668⟩,⟨(R Z1253 u72 72),Z6739,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u101 Z1996 101),(R u47 Z3225 47)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z815,Z5078,Z815,Z815⟩,⟨Z1505,Z6972,Z1505,Z1505⟩,(R u47 (R Z2404 u45 45) 47)⟩,⟨⟨(R Z295 u72 72),Z3742,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z992,(R (R Z6090 u54 54) u118 118),Z992,Z992⟩,⟨(R Z1629 u64 64),Z7230,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u37 Z2714 37)⟩,⟨⟨(R u91 Z548 91),(R (R Z3998 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 Z1152 21),(R (R Z6482 u54 54) u118 118),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u116 Z1850 116),(R (R Z7640 u54 54) u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u46 Z684 46),(R (R Z4784 u8 8) u72 72),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1330,(R (R Z6776 u54 54) u118 118),Z1330,Z1330⟩,(R Z2062 u72 72),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z866 65),Z5432,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1522,Z7041,Z1522,Z1522⟩,(R u121 Z2523 121)⟩,⟨⟨Z406,Z3784,Z406,Z406⟩,⟨(R u116 Z1028 116),Z6197,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1649,(R (R Z7304 u54 54) u118 118),Z1649,Z1649⟩,Z2824⟩,⟨⟨(R Z591 u44 44),(R (R Z4036 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1194,Z6540,Z1194,Z1194⟩,⟨(R u37 Z1880 37),Z7739,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z711,(R (R Z4806 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1371 27),Z6821,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u46 Z2136 46),Z3341⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z908,Z5966,Z908,Z908⟩,⟨Z1546,Z7087,Z1546,Z1546⟩,Z2587⟩,⟨⟨Z466,Z3840,Z466,Z466⟩,⟨(R u21 Z1057 21),Z6301,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1735 u38 38),Z7399,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2869⟩,⟨⟨(R u108 Z611 108),(R Z4460 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1219,Z6622,Z1219,Z1219⟩,(R u101 Z1935 101),(R u121 Z3136 121)⟩,⟨⟨(R u47 Z742 47),(R (R Z4831 u8 8) u72 72),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1394,Z6889,Z1394,Z1394⟩,(R Z2222 u111 111),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,(R (R Z4885 u8 8) u72 72),Z787,Z787⟩,⟨(R u21 Z1461 21),Z6932,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u46 Z2345 46)⟩,⟨⟨(R Z192 u72 72),Z3668,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z954 27),Z6048,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1592 91),Z7190,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2685 116)⟩,⟨⟨Z509,Z3883,Z509,Z509⟩,⟨Z1135,Z6365,Z1135,Z1135⟩,⟨Z1817,Z7504,Z1817,Z1817⟩,(R u121 Z2934 121)⟩,⟨⟨Z672,(R (R Z4756 u8 8) u72 72),Z672,Z672⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6749,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2017,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3509,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z825 u72 72),Z5092,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1509,Z6980,Z1509,Z1509⟩,(R u47 (R u46 Z2437 46) 47)⟩,⟨⟨Z300,Z3747,Z300,Z300⟩,⟨Z1003,Z6114,Z1003,Z1003⟩,⟨Z1634,Z7249,Z1634,Z1634⟩,(R u101 Z2738 101)⟩,⟨⟨(R u91 Z557 91),(R (R Z4004 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1160 21),Z6493,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u116 Z1854 116),Z7652,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2952 57)⟩,⟨⟨Z688,(R (R Z4788 u8 8) u72 72),Z688,Z688⟩,⟨Z1347,Z6782,Z1347,Z1347⟩,(R Z2086 u45 45),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z884,Z5544,Z884,Z884⟩,⟨Z1529,Z7056,Z1529,Z1529⟩,Z2551⟩,⟨⟨(R u1 Z417 1),Z3792,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1032,(R (R Z6222 u54 54) u118 118),Z1032,Z1032⟩,⟨Z1653,Z7333,Z1653,Z1653⟩,Z2834⟩,⟨⟨Z596,Z4052,Z596,Z596⟩,⟨(R Z1198 u85 85),(R (R Z6560 u54 54) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1890 101),(R (R Z7773 u54 54) u118 118),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z721 u110 110),(R (R Z4811 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1380 91),(R (R Z6836 u54 54) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2152,Z3355⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z914,Z5986,Z914,Z914⟩,⟨Z1551,Z7118,Z1551,Z1551⟩,Z2613⟩,⟨⟨Z475,Z3859,Z475,Z475⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6310,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1759,(R (R Z7408 u54 54) u118 118),Z1759,Z1759⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨Z621,(R (R Z4733 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1226 u8 8),(R (R Z6703 u54 54) u118 118),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u47 (R u37 Z1960 37) 47),(R u121 Z3143 121)⟩,⟨⟨Z753,(R (R Z4836 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1399 27),(R (R Z6898 u54 54) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u108 Z2256 108),Z3407⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,(R (R Z4853 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1404 27),Z6905,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2267 108)⟩,⟨⟨(R Z162 u8 8),Z3641,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z924,Z5994,Z924,Z924⟩,⟨(R u27 Z1560 27),(R (R Z7149 u54 54) u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2626 116)⟩,⟨⟨Z485,Z3864,Z485,Z485⟩,⟨(R u21 Z1097 21),Z6318,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1765,(R (R Z7441 u54 54) u118 118),Z1765,Z1765⟩,Z2895⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4739 u8 8) u72 72),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1232,Z6719,Z1232,Z1232⟩,(R u37 Z1971 37),Z3158⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z799 u8 8),(R (R (R Z4898 u8 8) u72 72) u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1495 u85 85),Z6938,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,⟨⟨Z247,Z3692,Z247,Z247⟩,⟨(R u91 Z973 91),Z6062,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1608,(R (R Z7199 u54 54) u118 118),Z1608,Z1608⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R u27 Z522 27),(R (R Z3984 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R Z6391 u54 54) u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1831,(R (R Z7528 u54 54) u118 118),Z1831,Z1831⟩,(R u121 Z2941 121)⟩,⟨⟨Z677,(R (R (R Z4765 u8 8) u72 72) u124 124),Z677,Z677⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6756,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2035 u8 8) u38 38),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z830,Z5127,Z830,Z830⟩,⟨Z1514,Z7001,Z1514,Z1514⟩,(R u108 Z2479 108)⟩,⟨⟨Z343,Z3756,Z343,Z343⟩,⟨Z1018,(R (R Z6160 u54 54) u118 118),Z1018,Z1018⟩,⟨(R u128 Z1642 128),(R (R Z7269 u54 54) u118 118),(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2810⟩,⟨⟨Z570,(R (R Z4020 u8 8) u72 72),Z570,Z570⟩,⟨Z1168,(R (R Z6521 u54 54) u118 118),Z1168,Z1168⟩,⟨(R u108 Z1859 108),(R (R Z7694 u54 54) u118 118),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z699,(R (R (R Z4796 u8 8) u72 72) u124 124),Z699,Z699⟩,⟨Z1355,Z6791,Z1355,Z1355⟩,(R u121 Z2106 121),Z3322⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z896,Z5770,Z896,Z896⟩,⟨Z1536,Z7071,Z1536,Z1536⟩,(R (R Z2567 u52 52) u54 54)⟩,⟨⟨(R u65 Z443 65),Z3829,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1043 21),Z6247,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7359 u54 54) u118 118),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2853⟩,⟨⟨(R u108 Z604 108),Z4196,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1205,(R (R Z6590 u54 54) u118 118),Z1205,Z1205⟩,(R u101 Z1895 101),(R u57 Z3106 57)⟩,⟨⟨Z726,(R (R Z4820 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1385 91),(R (R Z6853 u54 54) u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2168 u110 110),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z775 u111 111),(R (R Z4863 u8 8) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u91 Z1425 91),(R (R Z6914 u54 54) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R u108 Z2274 108) u124 124)⟩,⟨⟨(R Z167 u8 8),Z3651,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z931,(R (R Z6017 u54 54) u118 118),Z931,Z931⟩,⟨(R u27 Z1571 27),Z7176,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2639⟩,⟨⟨Z498,Z3874,Z498,Z498⟩,⟨(R u21 Z1103 21),(R (R Z6340 u54 54) u118 118),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1787,Z7453,Z1787,Z1787⟩,(R u128 Z2905 128)⟩,⟨⟨Z656,(R (R Z4747 u8 8) u72 72),Z656,Z656⟩,⟨(R Z1250 u72 72),Z6729,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u101 Z1985 101),(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3475,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z803 u8 8),Z4956,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1502,Z6950,Z1502,Z1502⟩,(R u47 Z2389 47)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3708,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z985,Z6066,Z985,Z985⟩,⟨Z1623,(R (R Z7212 u54 54) u118 118),Z1623,Z1623⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨Z534,(R (R Z3992 u8 8) u72 72),Z534,Z534⟩,⟨(R u21 Z1149 21),Z6457,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u116 Z1847 116),(R (R Z7543 u54 54) u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u46 Z681 46),(R (R Z4772 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1324,Z6768,Z1324,Z1324⟩,(R Z2059 u72 72),(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5212,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1518,(R (R Z7034 u54 54) u118 118),Z1518,Z1518⟩,(R u57 Z2493 57)⟩,⟨⟨(R Z349 u72 72),Z3776,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u116 Z1025 116),Z6185,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1646,Z7296,Z1646,Z1646⟩,Z2817⟩,⟨⟨(R Z587 u44 44),(R (R Z4028 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1183,Z6534,Z1183,Z1183⟩,⟨(R u116 Z1863 116),(R (R Z7730 u54 54) u118 118),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2982 121)⟩,⟨⟨Z705,(R (R Z4801 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1363 27),(R (R Z6803 u54 54) u118 118),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u46 Z2124 46),Z3331⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z905,(R (R Z5943 u54 54) u118 118),Z905,Z905⟩,⟨Z1543,(R (R Z7079 u54 54) u118 118),Z1543,Z1543⟩,(R u116 Z2581 116)⟩,⟨⟨Z460,Z3835,Z460,Z460⟩,⟨(R u21 Z1049 21),Z6261,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1732,(R (R Z7374 u54 54) u118 118),Z1732,Z1732⟩,Z2857⟩,⟨⟨Z608,(R Z4359 u124 124),Z608,Z608⟩,⟨Z1212,(R (R Z6618 u54 54) u118 118),Z1212,Z1212⟩,(R u101 Z1901 101),(R u57 Z3118 57)⟩,⟨⟨(R u47 Z733 47),(R (R Z4827 u8 8) u72 72),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u91 Z1390 91),(R (R Z6881 u54 54) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2194 u44 44),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,(R (R Z4876 u8 8) u72 72),Z781,Z781⟩,⟨Z1447,Z6922,Z1447,Z1447⟩,(R (R Z2325 u110 110) u111 111)⟩,⟨⟨(R Z189 u72 72),Z3663,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z935,Z6022,Z935,Z935⟩,⟨(R u91 Z1586 91),(R (R Z7185 u54 54) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2677 116)⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,⟨Z1112,Z6362,Z1112,Z1112⟩,⟨Z1813,Z7466,Z1813,Z1813⟩,(R u121 Z2930 121)⟩,⟨⟨Z669,(R (R Z4752 u8 8) u72 72),Z669,Z669⟩,⟨Z1254,(R (R Z6745 u54 54) u118 118),Z1254,Z1254⟩,(R u101 Z1997 101),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z819,Z5089,Z819,Z819⟩,⟨Z1506,Z6973,Z1506,Z1506⟩,(R u47 (R Z2406 u45 45) 47)⟩,⟨⟨(R Z296 u72 72),Z3743,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z995,(R (R Z6091 u54 54) u118 118),Z995,Z995⟩,⟨(R Z1630 u64 64),(R (R Z7235 u54 54) u118 118),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u91 Z550 91),(R (R Z4000 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1154,(R (R Z6483 u54 54) u118 118),Z1154,Z1154⟩,⟨Z1851,Z7644,Z1851,Z1851⟩,(R u57 Z2949 57)⟩,⟨⟨Z685,(R (R Z4785 u8 8) u72 72),Z685,Z685⟩,⟨Z1331,Z6777,Z1331,Z1331⟩,(R Z2063 u72 72),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z872 65),Z5436,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1526,Z7043,Z1526,Z1526⟩,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z408 1),Z3786,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1029,Z6198,Z1029,Z1029⟩,⟨(R u128 Z1650 128),Z7312,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2829⟩,⟨⟨Z592,(R (R (R Z4040 u8 8) u72 72) u124 124),Z592,Z592⟩,⟨(R Z1195 u85 85),(R (R Z6557 u54 54) u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1883 37),(R (R Z7745 u54 54) u118 118),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z714,(R (R Z4807 u8 8) u72 72),Z714,Z714⟩,⟨(R u27 Z1377 27),(R (R Z6826 u54 54) u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2141 u44 44),Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z909,Z5970,Z909,Z909⟩,⟨Z1547,(R (R Z7092 u54 54) u118 118),Z1547,Z1547⟩,(R Z2592 u118 118)⟩,⟨⟨Z469,Z3841,Z469,Z469⟩,⟨(R u21 Z1060 21),Z6303,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R Z1737 u38 38),Z7400,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z612,Z4512,Z612,Z612⟩,⟨(R Z1222 u8 8),Z6624,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u101 Z1938 101),(R u121 Z3137 121)⟩,⟨⟨(R u47 Z744 47),(R (R Z4832 u8 8) u72 72),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u27 Z1395 27),Z6891,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u108 Z2250 108),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z789,(R (R (R Z4886 u8 8) u72 72) u124 124),Z789,Z789⟩,⟨Z1470,Z6934,Z1470,Z1470⟩,(R u46 Z2348 46)⟩,⟨⟨(R Z193 u72 72),Z3670,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z964 91),Z6053,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1596 91),Z7191,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2686 116)⟩,⟨⟨Z510,Z3884,Z510,Z510⟩,⟨Z1138,Z6366,Z1138,Z1138⟩,⟨Z1818,(R (R Z7509 u54 54) u118 118),Z1818,Z1818⟩,(R u121 Z2935 121)⟩,⟨⟨Z673,(R (R Z4757 u8 8) u72 72),Z673,Z673⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6750,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2028,Z3252⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z826,Z5115,Z826,Z826⟩,⟨Z1510,Z6983,Z1510,Z1510⟩,(R u47 (R u46 Z2439 46) 47)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3749,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1006,Z6138,Z1006,Z1006⟩,⟨Z1635,(R (R Z7254 u54 54) u118 118),Z1635,Z1635⟩,(R u101 Z2740 101)⟩,⟨⟨(R u91 Z558 91),(R (R Z4006 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1162 21),Z6494,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z1855 108),(R (R Z7657 u54 54) u118 118),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u46 Z689 46),(R (R Z4789 u8 8) u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1350,Z6783,Z1350,Z1350⟩,(R u121 Z2093 121),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z885,Z5568,Z885,Z885⟩,⟨Z1531,Z7058,Z1531,Z1531⟩,Z2561⟩,⟨⟨(R u1 Z424 1),Z3823,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u116 Z1033 116),(R (R Z6223 u54 54) u118 118),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7340 u54 54) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2839⟩,⟨⟨(R u108 Z598 108),Z4095,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1199,Z6564,Z1199,Z1199⟩,⟨(R u101 Z1891 101),Z7774,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z722 u110 110),(R (R Z4813 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1381 91),Z6839,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2157 108),Z3359⟩⟩,⟨⟨⟨Z139,Z3633,Z139,Z139⟩,⟨Z918,Z5988,Z918,Z918⟩,⟨Z1552,(R (R Z7125 u54 54) u118 118),Z1552,Z1552⟩,(R Z2616 u52 52)⟩,⟨⟨Z480,Z3860,Z480,Z480⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6311,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1760,Z7424,Z1760,Z1760⟩,(R u116 Z2891 116)⟩,⟨⟨Z624,(R (R Z4735 u8 8) u72 72),Z624,Z624⟩,⟨(R Z1227 u8 8),(R (R Z6704 u54 54) u118 118),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u37 Z1961 37),(R u121 Z3144 121)⟩,⟨⟨Z755,(R (R Z4838 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1400 27),Z6899,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 Z2258 108),Z3410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37493 ok37493)
