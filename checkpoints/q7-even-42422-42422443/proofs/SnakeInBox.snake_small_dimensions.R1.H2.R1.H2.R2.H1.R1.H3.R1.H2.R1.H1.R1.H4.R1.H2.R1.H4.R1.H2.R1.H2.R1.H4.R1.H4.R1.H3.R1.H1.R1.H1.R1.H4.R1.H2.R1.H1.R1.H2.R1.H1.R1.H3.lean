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
private def s33842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 8265006124671624741008) (lf 1080980472223924296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595545776) (lf 7231763265011608305676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1639378441399468076) (lf 9445723865418042146884) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1206988891270258698) (lf 131956428505099) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403519221927) (lf 990890333708189708) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 8781713105571002810380) (lf 16040714383) (lf 16040714383)) (lf 16712114389)) (node (node (lf 10671546515) (lf 1144050654458658936) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 1818803) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 96767358402586) (lf 1794139) (lf 1794139)) (lf 9445872513900345131196)) (node (node (lf 846764701413228684) (lf 1080969474959999016) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139100906021045) (lf 8117206978352254140424) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490593) (lf 1153043561135996960) (lf 141302345490593) (lf 141302345490593)) (lf 3260681))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 9150621013826612281444) (lf 97318121824393) (lf 97318121824393)) (node (lf 954875284611965060) (lf 8781343810401557757964) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13503584176538450182222) (lf 1062971572614955100) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 87420906365063) (lf 1008892088102420508) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605737) (lf 1112510063769780238) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933445) (lf 999887087736193038) (lf 5704933445) (lf 5704933445)) (lf 2023639)) (node (node (lf 828750302635278472) (lf 1135039057694261272) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 135804585639984) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 999906879751094298) (lf 68725718605909) (lf 68725718605909)) (lf 9445881521099734106334)) (node (node (lf 88521357582479) (lf 1135039058768003112) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808193998979228) (lf 7231844327605877866504) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315693637) (lf 13153992772) (lf 7315693637) (lf 7315693637)) (lf 3195157))) (node (node (node (lf 9666265043505212620807) (lf 3244397) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 128655344107682) (lf 12013600776) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490495625) (lf 120955675049996) (lf 13490495625) (lf 13490495625)) (lf 141303419363565)) (node (node (lf 97317584773263) (lf 954857688666898476) (lf 97317584773263) (lf 97317584773263)) (node (lf 132503030800529) (lf 1062947928685772826) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761491) (lf 8707655914397899292686) (lf 1761491) (lf 1761491)) (lf 17114816731)) (node (node (lf 981886983952621714) (lf 1080969474154692636) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819341499) (lf 16577708112) (lf 12819341499) (lf 12819341499)) (node (lf 139103053717661) (lf 103364830920736) (lf 139103053717661) (lf 139103053717661)) (lf 14167680482238421467232)) (node (node (lf 1318945) (lf 9298167914032467279916) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 792708306576998408) (lf 12819325087) (lf 12819325087)) (node (lf 8121016421) (lf 15973728366) (lf 8121016421) (lf 8121016421)) (lf 3244321))) (node (node (node (lf 9740205152083657170948) (lf 3424633) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304007577741) (lf 639588116323221516) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 8117450174931155845132) (lf 14832738501) (lf 14832738501)) (lf 2056439)) (node (node (lf 1946361875) (lf 1135012668878323776) (lf 1946361875) (lf 1946361875)) (node (lf 11363716799950966136882) (lf 12013928496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711868569) (lf 999920073085517838) (lf 16711868569) (lf 16711868569)) (lf 141304224768221)) (node (node (lf 51129505521677) (lf 9372080982320913285148) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 5903588682303826657288) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194654) (lf 882793493264105504) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9482770506747171700960)) (node (node (lf 123705863954589) (lf 8265006138411358617658) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268019740704) (lf 1152996279988125704) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040960235) (lf 1153043562209738800) (lf 16040960235) (lf 16040960235)) (lf 3359031)))) (node (node (node (node (lf 286727) (lf 3195211) (lf 286727) (lf 286727)) (node (lf 1859747) (lf 9150611991234194735176) (lf 1859747) (lf 1859747)) (node (lf 9445602263833815416992) (lf 8707502790911056789516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104396091621) (lf 8781713136357328388164) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552966797) (lf 756688309945958424) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745419407) (lf 1062926485860220940) (lf 11745419407) (lf 11745419407)) (node (lf 184723389923400) (lf 6493947546356924235790) (lf 184723389923400) (lf 184723389923400)) (lf 16980549813)) (node (node (lf 7895918115861830975622) (lf 6346391613663047041048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466519) (lf 15972810803) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 120956614574106) (lf 14967087323) (lf 14967087323)) (lf 9445872510601273245884)) (node (node (lf 990895282651873420) (lf 8486403086197690269736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138605) (lf 9445372551661757775880) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821409) (lf 11811815472) (lf 17248821409) (lf 17248821409)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 96768366002312) (lf 1144050660901109880) (lf 96768366002312) (lf 96768366002312)) (node (lf 15503909065) (lf 6936696424625011425292) (lf 15503909065) (lf 15503909065)) (node (lf 132507192090799) (lf 9445795936206219739228) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113811198713999) (lf 1144000076923781148) (lf 113811198713999) (lf 113811198713999)) (node (lf 1369129474381414440) (lf 1112519959374577678) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7852433477) (lf 96766553096206) (lf 7852433477) (lf 7852433477)) (lf 16712114361)) (node (node (lf 85232590831888008332066826) (lf 7379454319987958022172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 122058407641139) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 990876586591518746) (lf 53332555767837) (lf 53332555767837)) (lf 9408965512754617893054)) (node (node (lf 122608365609119) (lf 9372080988917983051816) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592287) (lf 8707583853505326350344) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260036) (lf 130855037943876) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424537))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 59927477755949) (lf 882803942382665736) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 140746884644876) (lf 745551) (lf 745551)) (lf 140753663541484)) (node (node (lf 97317584773257) (lf 1116987275252531244) (lf 97317584773257) (lf 97317584773257)) (node (lf 8855234388183685070992) (lf 16577200160) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967038163) (lf 999902480899211278) (lf 14967038163) (lf 14967038163)) (lf 2072701)) (node (node (lf 33537319477275) (lf 9371846795140289593372) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001394393243) (lf 135805524607056) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344028) (lf 14899478560) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304359002305)) (node (node (lf 53328528793625) (lf 7084387492795500675124) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325151) (lf 999902480496558088) (lf 17114325151) (lf 17114325151)) (node (lf 8121016361) (lf 999902483180912688) (lf 8121016361) (lf 8121016361)) (lf 3440941))) (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189316623) (lf 806232303625043980) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738445) (lf 9445615748240659480588) (lf 14832738445) (lf 14832738445)) (lf 2056403)) (node (node (lf 5704687641) (lf 131955623592020) (lf 5704687641) (lf 5704687641)) (node (lf 134152768102578) (lf 16577429564) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711852233) (lf 1062971567380463630) (lf 16711852233) (lf 16711852233)) (lf 139105067049149)) (node (node (lf 6241624093) (lf 1080973872335487006) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311901) (lf 630578719991365640) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 8781532972581023940640) (lf 1843297) (lf 1843297)) (lf 9482770504547611443392)) (node (node (lf 123705863954577) (lf 1080987068354265146) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197744801) (lf 9445723832432693313544) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040943843) (lf 8781532987974186729532) (lf 16040943843) (lf 16040943843)) (lf 3440955)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 1144046260170244168) (lf 15503532199) (lf 15503532199)) (node (lf 55531042054213) (lf 84671790792716) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104127393965) (lf 1071977664975962192) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453732493) (lf 711654512695427100) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452239) (lf 12013649934) (lf 16040452239) (lf 16040452239)) (node (lf 14698586323) (lf 8707556835206096961550) (lf 14698586323) (lf 14698586323)) (lf 9298276040562678857908)) (node (node (lf 10330428900450345598984) (lf 7379454317788934766616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1368215) (lf 882803945067020336) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 792718202181648410) (lf 14967070931) (lf 14967070931)) (lf 14093889002893308969022)) (node (node (lf 17044242358287) (lf 9150593959243499175976) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472861) (lf 693629114774667272) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772459235) (lf 130853695766576) (lf 15772459235) (lf 15772459235)) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 11745468579) (lf 1112466082901360648) (lf 11745468579) (lf 11745468579)) (node (lf 126458200129670) (lf 999887087601975308) (lf 126458200129670) (lf 126458200129670)) (lf 132507191861423)) (node (node (lf 927837190414786694) (lf 837761899331797032) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849705) (lf 846775146571595802) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832804037) (lf 120955809267726) (lf 14832804037) (lf 14832804037)) (lf 8389615707)) (node (node (lf 102815008792731) (lf 1080959578549895196) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 122058944995396) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 1153006175592775706) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841345)) (node (node (lf 122606218043535) (lf 9297969755648862617644) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 103363220307976) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260036) (lf 15838576720) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277083))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 12685025453) (lf 990866690986631176) (lf 12685025453) (lf 12685025453)) (node (lf 12175328519692063621130) (lf 8707655913298387664908) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140753663525040)) (node (node (lf 792721505079378056) (lf 864790094165835828) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 434227) (lf 87968916832288) (lf 434227) (lf 434227)) (node (lf 14430150857) (lf 8117450176030667472910) (lf 14430150857) (lf 14430150857)) (lf 70926889492541)) (node (node (lf 6241361947) (lf 9298167905236374257692) (lf 6241361947) (lf 6241361947)) (node (lf 9224227824150620029082) (lf 122060555608156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195679) (lf 792721500716531744) (lf 123710025195679) (lf 123710025195679)) (lf 141304358904001)) (node (node (lf 53330676293657) (lf 8265006135112823734324) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221944865) (lf 999906878543134728) (lf 35738221944865) (lf 35738221944865)) (node (lf 6778593321) (lf 990888681219424304) (lf 6778593321) (lf 6778593321)) (lf 3506479))) (node (node (node (lf 7379454317793767399558) (lf 3359103) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11142328850567662002214) (lf 16577036300) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449747535) (lf 1071933684510752780) (lf 7449747535) (lf 7449747535)) (lf 1728691)) (node (node (lf 10182981059645553131524) (lf 1135030261064368224) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 417815) (lf 16577495108) (lf 417815) (lf 417815)) (node (lf 15101141145) (lf 9445795893325266255886) (lf 15101141145) (lf 15101141145)) (lf 141304224653533)) (node (node (lf 121506840682651) (lf 8264916056523206393896) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714830349899919687724) (lf 8781280757807751200776) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010214945) (lf 1062937480238071840) (lf 70925010214945) (lf 70925010214945)) (lf 3227907)) (node (node (lf 123705863938193) (lf 8265096213702441074752) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557105825) (lf 8781713103371979554824) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056427) (lf 990899676335702084) (lf 2056427) (lf 2056427)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1080990369439334496) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 693631313797922828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007368015970476) (lf 140752387571792) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961448981879698046982) (lf 837755302262030364) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450033) (lf 882803942785318926) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 6493974567954688507918) (lf 14698569875) (lf 14698569875)) (lf 974935)) (node (node (lf 101715631349897) (lf 1080987066072563736) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 135801497845808) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 7231970438291049119770) (lf 16846119067) (lf 16846119067)) (lf 141304358887615)) (node (node (lf 88521357615255) (lf 1080989266169593896) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697964) (lf 8781343808202534502408) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1053968771944571042) (lf 120958896275516) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3260687))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 15772115117) (lf 720650710592782344) (lf 15772115117) (lf 15772115117)) (node (lf 44535120437257) (lf 96766418878476) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017742)) (node (node (lf 88520417992845) (lf 131952670801960) (lf 88520417992845) (lf 88520417992845)) (node (lf 132503030833321) (lf 135800021450778) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269653364932) (lf 140747018862606) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599019)) (node (node (lf 837756402579759250) (lf 7084387479601361141788) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 120958292295760) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766869) (lf 1071978767440527386) (lf 139103053766869) (lf 139103053766869)) (lf 70926889590881)) (node (node (lf 8191210140627843104918) (lf 9298023798844391161900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 14899281928) (lf 12953575599) (lf 12953575599)) (node (lf 16040911075) (lf 129757136912476) (lf 16040911075) (lf 16040911075)) (lf 3473695))) (node (node (node (lf 9740061028098481635332) (lf 3539315) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906349229) (lf 135804585312264) (lf 15906349229) (lf 15906349229)) (node (lf 1794255) (lf 999902480764993548) (lf 1794255) (lf 1794255)) (lf 2056437)) (node (node (lf 10403111059) (lf 900825488254632000) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 122057804480544) (lf 1482931) (lf 1482931)) (node (lf 16711950551) (lf 9445615749340171108366) (lf 16711950551) (lf 16711950551)) (lf 114852675792889672658419804)) (node (node (lf 2214830093) (lf 1135039057962696732) (lf 2214830093) (lf 2214830093)) (node (lf 68723839311931) (lf 129757271711852) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612319) (lf 7231970441589584003104) (lf 140202699612319) (lf 140202699612319)) (lf 141304224686273)) (node (node (lf 10625756967207516209176) (lf 1080987067951611956) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862469153) (lf 990866690986868744) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621361843262521384) (lf 999920075367219248) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3309873))) (node (node (node (lf 221195) (lf 3309953) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 882803942651101196) (lf 12819243183) (lf 12819243183)) (node (lf 1958095) (lf 8781641047976964751372) (lf 1958095) (lf 1958095)) (lf 8389566565)) (node (node (lf 5838675991) (lf 136355549151352) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 14764703795) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008923978503880856) (lf 720660608143589402) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139104664527037)) (node (node (lf 103914654638221) (lf 7379508369780556333096) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187757) (lf 78074452492296) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490653) (lf 8707854082677108604960) (lf 141302345490653) (lf 141302345490653)) (lf 3457287)) (node (node (lf 7084274890716363292816) (lf 1080989267780206656) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197695665) (lf 5903597691702104670220) (lf 141300197695665) (lf 141300197695665)) (node (lf 68726792429613) (lf 1153029265336959044) (lf 68726792429613) (lf 68726792429613)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 1080987069293789256) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602264933595545760) (lf 639588118269378572) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057873125) (lf 1062971571004342340) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9887652997285959254020) (lf 131956428505155) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015240155279) (lf 122057804316684) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412361) (lf 9445795892225754628108) (lf 53331750412361) (lf 53331750412361)) (lf 16712114357)) (node (node (lf 14429642899) (lf 1144052853481914492) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 2023646) (lf 2023609) (lf 2023609)) (node (lf 8255152219) (lf 103364428267546) (lf 8255152219) (lf 8255152219)) (lf 9445872513900345000124)) (node (node (lf 990879889489084556) (lf 9298023796645367906344) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 103916399599773) (lf 999877191728742408) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821469) (lf 8781713116566119088160) (lf 17248821469) (lf 17248821469)) (lf 3293449))) (node (node (node (lf 73733) (lf 3178845) (lf 73733) (lf 73733)) (node (lf 101716705222793) (lf 1117024664285020260) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026932878649892996) (lf 9445426597056309575692) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13503516619794991923246) (lf 1071978771869712476) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96216999387271) (lf 131951865495580) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369121227842879528) (lf 122055320559630) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 64327672045637) (lf 8707583856803861233678) (lf 64327672045637) (lf 64327672045637)) (lf 2039929)) (node (node (lf 1269787) (lf 8264852999531353325596) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 1112518862144634928) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 8707745992987516633114) (lf 51133398294557) (lf 51133398294557)) (lf 9445881521099734106302)) (node (node (lf 122606352326807) (lf 1144046258022760488) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564735) (lf 720650712538939400) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 120959433146436) (lf 7852564549) (lf 7852564549)) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124066) (lf 16577003528) (lf 128655344124066) (lf 128655344124066)) (node (lf 1646729) (lf 14899314700) (lf 1646729) (lf 1646729)) (lf 132507192107185)) (node (node (lf 88520417976457) (lf 1008900884195442732) (lf 88520417976457) (lf 88520417976457)) (node (lf 132504104607889) (lf 1153006175592538138) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827031) (lf 8781442890692871716878) (lf 1827031) (lf 1827031)) (lf 17114816699)) (node (node (lf 1286173) (lf 9298023790048298139676) (lf 1286173) (lf 1286173)) (node (lf 138001528627387) (lf 129749620490291) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053652125) (lf 107762877497376) (lf 139103053652125) (lf 139103053652125)) (lf 14167680482238421270592)) (node (node (lf 18144022470681) (lf 1080989266438029356) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 999895883426693128) (lf 17114325179) (lf 17114325179)) (node (lf 6913040457) (lf 17181687936) (lf 6913040457) (lf 6913040457)) (lf 3277089))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884109) (lf 806222408020246540) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480325) (lf 999906878811570188) (lf 15906480325) (lf 15906480325)) (lf 2023651)) (node (node (lf 5704458259) (lf 1144019868133081152) (lf 5704458259) (lf 5704458259)) (node (lf 103366442524850) (lf 16577331248) (lf 103366442524850) (lf 103366442524850)) (node (lf 15101239497) (lf 8707854072781503954958) (lf 15101239497) (lf 15101239497)) (lf 141304224768189)) (node (node (lf 51131384602653) (lf 7379562407478526738462) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977645) (lf 76974940848136) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 8117450185926272122912) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506747171700928)) (node (node (lf 88521357598865) (lf 9298023806540972556346) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691421857) (lf 999920072682864648) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906726115) (lf 8781713125362212110384) (lf 15906726115) (lf 15906726115)) (lf 3424567)))) (node (node (node (node (lf 548871) (lf 3293515) (lf 548871) (lf 548871)) (node (lf 3154452519) (lf 9150620998433449492552) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 8781289767206029213708) (lf 565315) (lf 565315)) (node (lf 132507057823917) (lf 9445804930211334963268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774704907479523460) (lf 774702708455473176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 806232303759261710) (lf 16040452263) (lf 16040452263)) (node (lf 184724396580942) (lf 7231817309306648477710) (lf 184724396580942) (lf 184724396580942)) (lf 16443547861)) (node (node (lf 1253401) (lf 6641539518842936737816) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 15973376110) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 14899429402) (lf 14832853203) (lf 14832853203)) (lf 2089087)) (node (node (lf 990895282853224588) (lf 1080973873006575656) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139101174472885) (lf 5903651732698609958920) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214564941984) (lf 120958090969136) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244301))) (node (node (node (lf 565253) (lf 3293533) (lf 565253) (lf 565253)) (node (lf 101166412513416) (lf 1144052859924365436) (lf 101166412513416) (lf 101166412513416)) (node (lf 126458200178888) (lf 7231844329804901122060) (lf 126458200178888) (lf 126458200178888)) (node (lf 140203907735783) (lf 1071986468585324652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113811198828687) (lf 900806796556959774) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524526737) (lf 1112477079225761818) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832804051) (lf 103363622961166) (lf 14832804051) (lf 14832804051)) (lf 17249018041)) (node (node (lf 85232590957989897477251082) (lf 1080956280014962716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 107764152664132) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 122056126103578) (lf 68725987057693) (lf 68725987057693)) (lf 2105473)) (node (node (lf 87421577519247) (lf 6862999537914772619308) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 8781370829800298774536) (lf 8523358271) (lf 8523358271)) (node (lf 134156258156770) (lf 140750642741316) (lf 134156258156770) (lf 134156258156770)) (lf 3162395))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 74772159815688) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 792710505600253964) (lf 876623) (lf 876623)) (lf 1153054011731837104)) (node (node (lf 720655664502898824) (lf 1135001673762045996) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8855301943827497320592) (lf 792721498770374688) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631447) (lf 8707709957593427836942) (lf 122609976631447) (lf 122609976631447)) (lf 70926889607277)) (node (node (lf 51129505521691) (lf 1080980469271134236) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325083) (lf 135805658841168) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811278492) (lf 129753110380576) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358969585)) (node (node (lf 53330676293663) (lf 8264979113515059462196) (lf 53330676293663) (lf 53330676293663)) (node (lf 9371810785588751483038) (lf 8707709954294892953608) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6912811049) (lf 882802289357127728) (lf 6912811049) (lf 6912811049)) (lf 3457325))) (node (node (node (lf 7379382255801213173892) (lf 3391869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637904994319) (lf 9395658764) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480269) (lf 990868890010124300) (lf 15906480269) (lf 15906480269)) (lf 2056371)) (node (node (lf 10182836931263069306884) (lf 1008923973939626070) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 134153036538034) (lf 13153894451) (lf 134153036538034) (lf 134153036538034)) (node (lf 14295834777) (lf 1071978766635221006) (lf 14295834777) (lf 14295834777)) (lf 141304224719085)) (node (node (lf 51131384569869) (lf 1080989265498505246) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 8117197971152999383048) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 9445615759235775758368) (lf 70925010313297) (lf 70925010313297)) (lf 9482761497348356702400)) (node (node (lf 88521223381137) (lf 9298167921729048674362) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557171377) (lf 1062971566977810440) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846282987) (lf 1062952873400860732) (lf 16846282987) (lf 16846282987)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 9298185950421209350228) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910847266882) (lf 6493947545257412608012) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9298240007368016167116) (lf 1153042459476590672) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828892453707908) (lf 756690508969213980) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403384938639) (lf 806241099852414990) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 8781343811501069385742) (lf 14295916691) (lf 14295916691)) (lf 991351)) (node (node (lf 88520954929289) (lf 1080956279746527256) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023575) (lf 1112496871911751728) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 999895884634652698) (lf 16846151899) (lf 16846151899)) (lf 141304358985967)) (node (node (lf 10551816850933027127318) (lf 9298167911833444024360) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 139100905971885) (lf 8117261021547782684680) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 140749300564016) (lf 15369789603) (lf 15369789603)) (lf 3162383))) (node (node (node (lf 107761535877253) (lf 3440993) (lf 107761535877253) (lf 107761535877253)) (node (lf 12550791341) (lf 806222407751811080) (lf 12550791341) (lf 12550791341)) (node (lf 126458200178822) (lf 8707583855704349605900) (lf 126458200178822) (lf 126458200178822)) (lf 140203773485287)) (node (node (lf 927837191354318991) (lf 864783497096069160) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751783057) (lf 882803943590625306) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443482325) (lf 14899331086) (lf 16443482325) (lf 16443482325)) (lf 8389615675)) (node (node (lf 120407194837147) (lf 7084360458003596869660) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 135804585803844) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 999920073890824218) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808609)) (node (node (lf 122608365592719) (lf 7084387488397454164012) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 107761266884616) (lf 8523341871) (lf 8523341871)) (node (lf 134156258156740) (lf 15972810832) (lf 134156258156740) (lf 134156258156740)) (lf 3326235))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 11879686285) (lf 990890333439754248) (lf 11879686285) (lf 11879686285)) (node (lf 1695949) (lf 8781442889593360089100) (lf 1695949) (lf 1695949)) (lf 958515)) (node (node (lf 792721505079361672) (lf 131953476108340) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 483379) (lf 135800424103968) (lf 483379) (lf 483379)) (node (lf 16711868629) (lf 999906878945787918) (lf 16711868629) (lf 16711868629)) (lf 70926889361469)) (node (node (lf 33537051025421) (lf 9371954881531346681884) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 135804586000476) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 999895885037305888) (lf 140202833862815) (lf 140202833862815)) (lf 141304224751857)) (node (node (lf 10625612834976808796184) (lf 1080969475765305396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862567473) (lf 8707745983091911983112) (lf 70922862567473) (lf 70922862567473)) (node (lf 8120770601) (lf 122057602498608) (lf 8120770601) (lf 8120770601)) (lf 3178801))) (node (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 91277957943850287122137102) (lf 806241099718197260) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465167) (lf 1152998479011381260) (lf 5436465167) (lf 5436465167)) (lf 9224480056518695862450)) (node (node (lf 10182981059645553180676) (lf 1144037460319125600) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 974911) (lf 655411) (lf 974911) (lf 974911)) (node (lf 16711950489) (lf 9445804900524521013262) (lf 16711950489) (lf 16711950489)) (lf 141304224653501)) (node (node (lf 103914386186381) (lf 7379481348182792060968) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899919687708) (lf 9445363544462503018504) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1585337444088905760) (lf 1071944679627030560) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3252619)) (node (node (lf 123708011454621) (lf 8412724209487914467392) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728433) (lf 9445795890026731372552) (lf 141300197728433) (lf 141300197728433)) (node (lf 1941613) (lf 122058944675908) (lf 1941613) (lf 1941613)) (lf 3408193)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 1117024664016584800) (lf 2751782921) (lf 2751782921)) (node (lf 125908377215173) (lf 8117261023746805940236) (lf 125908377215173) (lf 125908377215173)) (node (lf 9298226494919463764140) (lf 1071986461069115472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593097067773902854) (lf 864776900026302492) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941189365801) (lf 882783600276701198) (lf 26941189365801) (lf 26941189365801)) (node (lf 981902380739747986) (lf 6936696425724523053070) (lf 981902380739747986) (lf 981902380739747986)) (lf 2040055)) (node (node (lf 10805780617) (lf 1080989265095852056) (lf 10805780617) (lf 10805780617)) (node (lf 3825639449) (lf 990888681219186736) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 8707709964190497603610) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358756543)) (node (node (lf 88521357615247) (lf 9150611973642008690728) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697948) (lf 9445426594857286320136) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 14899707964) (lf 1876069) (lf 1876069)) (lf 3293455))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 102266259734690) (lf 806232303356608520) (lf 102266259734690) (lf 102266259734690)) (node (lf 4899512329) (lf 103363488743436) (lf 4899512329) (lf 4899512329)) (lf 8855513644349823500462)) (node (node (lf 97316511015053) (lf 1134999474738790440) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 990876586591281178) (lf 106114751766673) (lf 106114751766673)) (node (lf 1540295949585891350) (lf 7231916388498450808846) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16980599003)) (node (node (lf 981871590655615122) (lf 1080966175619760156) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9150449853405299277976) (lf 135804450734160) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 121510733455517) (lf 1153043560733343770) (lf 121510733455517) (lf 121510733455517)) (lf 70926889590849)) (node (node (lf 8191210140627843104910) (lf 9371810775139363586092) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 129751499767816) (lf 12953575583) (lf 12953575583)) (node (lf 15504007335) (lf 130856648556636) (lf 15504007335) (lf 15504007335)) (lf 3490079))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906218125) (lf 1062947927477813256) (lf 15906218125) (lf 15906218125)) (node (lf 1925327) (lf 8707709956493916209164) (lf 1925327) (lf 1925327)) (lf 2007267)) (node (node (lf 14161207443) (lf 1008911879311720512) (lf 14161207443) (lf 14161207443)) (node (lf 1532083) (lf 135804585508896) (lf 1532083) (lf 1532083)) (node (lf 15101255833) (lf 990869989521752078) (lf 15101255833) (lf 15101255833)) (lf 114852675792889672658419772)) (node (node (lf 4093911069) (lf 1144046257217454108) (lf 4093911069) (lf 4093911069)) (node (lf 33539064504365) (lf 130856783339630) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579551) (lf 8117414157129253093408) (lf 140202699579551) (lf 140202699579551)) (lf 141303956250849)) (node (node (lf 88521357631641) (lf 9298167918430513791028) (lf 88521357631641) (lf 88521357631641)) (node (lf 96716463925156082222497824) (lf 122054918144008) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 8707854091473201627184) (lf 1925227) (lf 1925227)) (lf 3326257))) (node (node (node (lf 1155085) (lf 85771571191836) (lf 1155085) (lf 1155085)) (node (lf 11879702671) (lf 1112496869495832588) (lf 11879702671) (lf 11879702671)) (node (lf 1695887) (lf 9445723834631716569100) (lf 1695887) (lf 1695887)) (lf 8389566517)) (node (node (lf 10268893331) (lf 138554572406908) (lf 10268893331) (lf 10268893331)) (node (lf 1515699) (lf 14765416540) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227672) (lf 8117288053041151606810) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139104664395965)) (node (node (lf 121506840682637) (lf 7084387486198430908456) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187741) (lf 6936615357632695353352) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025212065) (lf 9445723845626832846880) (lf 123710025212065) (lf 123710025212065)) (lf 3178761)) (node (node (lf 8264866511433774596240) (lf 1117024661869101120) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197695649) (lf 78074720927756) (lf 141300197695649) (lf 141300197695649)) (node (lf 1639378441399517284) (lf 999920076709396548) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 1335331) (lf 8486529204579442917448) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 8117206980551277395980) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091627) (lf 1071978770259099716) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95117487743109) (lf 702645114417414168) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458762415) (lf 135804585345036) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513262256791076936) (lf 9445804899425009385484) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549861)) (node (node (lf 10671546503) (lf 5829873772398985314328) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 15839158380) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 107762474844186) (lf 6241869851) (lf 6241869851)) (lf 9445872513899808129212)) (node (node (lf 990895282853224602) (lf 9371810772940340330536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100906021037) (lf 8707502788712033533960) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 103365904662576) (lf 15101304993) (lf 15101304993)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3195229) (lf 4630585349) (lf 4630585349)) (node (lf 828759099802173576) (lf 1135039062794535012) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1026937276696404100) (lf 87970325725196) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13503584176538449985582) (lf 1153043565162528860) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 96217938927759) (lf 1116978479159509020) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369129474381430828) (lf 1112518859862933518) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6241820741) (lf 8781370833098833657870) (lf 6241820741) (lf 6241820741)) (lf 13872528070710259515448)) (node (node (lf 32437673631771) (lf 1080950782456741916) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 882808893070671932) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 8781532969282489057306) (lf 68725718605853) (lf 68725718605853)) (lf 9445881521099733975230)) (node (node (lf 105014166282383) (lf 9298275998224501112872) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592315) (lf 8117288043145546956808) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681093) (lf 14899773508) (lf 130307497681093) (lf 130307497681093)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 806241099449761800) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 129751768203276) (lf 13490495625) (lf 13490495625)) (lf 141303419363505)) (node (node (lf 97316510998665) (lf 1035922481959714860) (lf 97316510998665) (lf 97316510998665)) (node (lf 7084346957107568115856) (lf 10737836064) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967038103) (lf 7231970431693979353102) (lf 14967038103) (lf 14967038103)) (lf 16846119099)) (node (node (lf 2214830107) (lf 7822320292945868685340) (lf 2214830107) (lf 2214830107)) (node (lf 12685107355) (lf 129754385449040) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344076) (lf 10738073632) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304359002361)) (node (node (lf 53328528793629) (lf 1135039059036438572) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819226783) (lf 7231970428395444469768) (lf 12819226783) (lf 12819226783)) (node (lf 6913040425) (lf 130857722298476) (lf 6913040425) (lf 6913040425)) (lf 3326241))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877965025420) (lf 639588120886624268) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13758931085) (lf 8707745985290935238668) (lf 13758931085) (lf 13758931085)) (lf 2023603)) (node (node (lf 3557007385) (lf 1026930675867746376) (lf 3557007385) (lf 3557007385)) (node (lf 1098981675520925874) (lf 12616958003) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950549) (lf 8781641049076476379150) (lf 16711950549) (lf 16711950549)) (lf 139105067180253)) (node (node (lf 4093878285) (lf 7822284265248361283614) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311925) (lf 6936606350433440595976) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918370892693662) (lf 999906880153747488) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770506747171569856)) (node (node (lf 106113677910169) (lf 9371810782835944980538) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 8707854069482969071624) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846266603) (lf 8117450201319434911804) (lf 16846266603) (lf 16846266603)) (lf 3506487)))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 1117024662405972040) (lf 11342766243) (lf 11342766243)) (node (lf 811075) (lf 9445372553860781031436) (lf 811075) (lf 811075)) (node (lf 139104396091565) (lf 122060555386960) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918820095555379332) (lf 864774701003046936) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226767) (lf 1112477078420455438) (lf 12819226767) (lf 12819226767)) (node (lf 184724396580936) (lf 693632413309550606) (lf 184724396580936) (lf 184724396580936)) (lf 16443547829)) (node (node (lf 1677910025) (lf 6862900447727854010392) (lf 1677910025) (lf 1677910025)) (node (lf 1564823) (lf 846773490995847216) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 129752707727386) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186634747966)) (node (node (lf 1302559) (lf 9150485872852442087464) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 84671522357256) (lf 106115557073053) (lf 106115557073053)) (node (lf 106993846205060452603936802) (lf 14899609648) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3260685))) (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802173576) (lf 135802302988339) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 117661570236550) (lf 720652911562194956) (lf 117661570236550) (lf 117661570236550)) (node (lf 132507192058031) (lf 1153051261878141036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206245908614) (lf 774711504548495400) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783081) (lf 10335182874) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 107761669537806) (lf 14295916741) (lf 14295916741)) (lf 1153058410315284664)) (node (node (lf 85232590957988797898440714) (lf 7822194192156302082076) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622837) (lf 122058944577587) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 1062934181703188506) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841401)) (node (node (lf 105014032031887) (lf 7084360466799689891884) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 9445453616455050592264) (lf 4228341807) (lf 4228341807)) (node (lf 129757741859012) (lf 14764703824) (lf 129757741859012) (lf 129757741859012)) (lf 3195163))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 98415418146824) (lf 59927477723149) (lf 59927477723149)) (node (lf 647179) (lf 8117360102938608271372) (lf 647179) (lf 647179)) (lf 132507124990128)) (node (node (lf 792713258540826760) (lf 864786795630952494) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8855301943827497287824) (lf 87966299349024) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967038103) (lf 8781496933888400261134) (lf 14967038103) (lf 14967038103)) (lf 70926889607261)) (node (node (lf 1946378253) (lf 1080987066340999196) (lf 1946378253) (lf 1946378253)) (node (lf 16845889723) (lf 122060555386931) (lf 16845889723) (lf 16845889723)) (node (lf 9298154428528259072156) (lf 130852622024736) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358969537)) (node (node (lf 53328528777241) (lf 9297996781644673400884) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 8781496930589865377800) (lf 1581121) (lf 1581121)) (node (lf 8121000009) (lf 999906881227489328) (lf 8121000009) (lf 8121000009)) (lf 3359023))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026184060943) (lf 12013633548) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097415308) (lf 122055186579468) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1859795)) (node (node (lf 10182981046451145162756) (lf 131956428898400) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 516147) (lf 13154803780) (lf 516147) (lf 516147)) (node (lf 16711852185) (lf 1153043559928037390) (lf 16711852185) (lf 16711852185)) (lf 141304224719069)) (node (node (lf 88521223397517) (lf 7084324435803647606824) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570810925) (lf 999876092217098248) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 990879885126402080) (lf 53332555735073) (lf 53332555735073)) (lf 3162371)) (node (node (lf 106113677893785) (lf 1080989267377553466) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171361) (lf 1071978766232567816) (lf 106115557171361) (lf 106115557171361)) (node (lf 1958123) (lf 999920076172525628) (lf 1958123) (lf 1958123)) (lf 3309885)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 1080987070233313366) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 6936669403027247153164) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368016167084) (lf 129757271130192) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 774704907478728732) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1112485874513608718) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 9445426598155821203470) (lf 14698602707) (lf 14698602707)) (lf 1040503)) (node (node (lf 10805780631) (lf 1080958478769815576) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 96762392371248) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 8707655920994969059354) (lf 14967070875) (lf 14967070875)) (lf 141304358985951)) (node (node (lf 10551816850933027094542) (lf 9371954888128416448552) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139100905906333) (lf 999883788798607368) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 107764756545596) (lf 15772475619) (lf 15772475619)) (lf 3211535))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 15772016813) (lf 1112467182413004808) (lf 15772016813) (lf 15772016813)) (node (lf 1646665) (lf 8781370831999322030092) (lf 1646665) (lf 1646665)) (lf 131407411994799)) (node (node (lf 927837191354310790) (lf 900812294115098664) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030849681) (lf 84667764465690) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416773) (lf 129751902421006) (lf 16443416773) (lf 16443416773)) (lf 8523833435)) (node (node (lf 120409073885339) (lf 1080962877084827676) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 1153029268759904324) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 8707854079378573721626) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023808577)) (node (node (lf 7010483411371519295630) (lf 9297996777246626889772) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 9127460872) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 17180917840) (lf 1892455) (lf 1892455)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 122054917906440) (lf 15906250925) (lf 15906250925)) (node (lf 1794253) (lf 7231970430594467725324) (lf 1794253) (lf 1794253)) (lf 1007667)) (node (node (lf 221203) (lf 864793392700719162) (lf 221203) (lf 221203)) (node (lf 417827) (lf 990879885126164512) (lf 417827) (lf 417827)) (node (lf 14430150809) (lf 8707745986390446866446) (lf 14430150809) (lf 14430150809)) (lf 68727329366109)) (node (node (lf 51129237069837) (lf 1080989265364287516) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 1071977664975962163) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612375) (lf 8707655924293503942688) (lf 140202699612375) (lf 140202699612375)) (lf 141304224751809)) (node (node (lf 10625756950164884652056) (lf 9298023803242437673012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862567457) (lf 8781532959386884407304) (lf 70922862567457) (lf 70922862567457)) (node (lf 1621361843396968520) (lf 1062946276331094064) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3211569))) (node (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 11142328850567594819598) (lf 846775145632071692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731087) (lf 999920072951300108) (lf 7449731087) (lf 7449731087)) (lf 2007157)) (node (node (lf 2080579607) (lf 131956697333860) (lf 2080579607) (lf 2080579607)) (node (lf 974887) (lf 1466448) (lf 974887) (lf 974887)) (node (lf 16711753881) (lf 87971265249306) (lf 16711753881) (lf 16711753881)) (lf 141304224522429)) (node (node (lf 121506572230797) (lf 8264925063722461151272) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899919622172) (lf 5682236760618164142088) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1585337444088807456) (lf 1153009474127659040) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3318163)) (node (node (lf 106113677861009) (lf 1080987068756918336) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197728417) (lf 9445804897225986129928) (lf 141300197728417) (lf 141300197728417)) (node (lf 59930565189677) (lf 1062957271447371844) (lf 59930565189677) (lf 59930565189677)) (lf 3440961)))) (node (node (node (node (lf 89070240841860) (lf 3424599) (lf 89070240841860) (lf 89070240841860)) (node (lf 3288670217) (lf 1135039062526099552) (lf 3288670217) (lf 3288670217)) (node (lf 117111747289221) (lf 999883789067042828) (lf 117111747289221) (lf 117111747289221)) (node (lf 9298240007367613317292) (lf 1153051255569743952) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961593105863866925062) (lf 900805697045331996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 990869989521514510) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 7231844330904412749838) (lf 1744981) (lf 1744981)) (lf 2089207)) (node (node (lf 12416458905) (lf 1080990364607496216) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 122057602261040) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 882790194729222170) (lf 1810525) (lf 1810525)) (lf 140204578824415)) (node (node (lf 105014166282395) (lf 9150620980841263448104) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401632412) (lf 87970057289736) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778806341) (lf 129754989428796) (lf 6778806341) (lf 6778806341)) (lf 3326223))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (node (lf 128654538801314) (lf 1112477078017802248) (lf 128654538801314) (lf 128654538801314)) (node (lf 5436416009) (lf 107761535320076) (lf 5436416009) (lf 5436416009)) (lf 9372026984762365821102)) (node (node (lf 88520417992841) (lf 810742500590780460) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030833297) (lf 990890334647713818) (lf 132503030833297) (lf 132503030833297)) (node (lf 188024407908374) (lf 8117360104038119899150) (lf 188024407908374) (lf 188024407908374)) (lf 16980598971)) (node (node (lf 981886983952629915) (lf 9297996768450533867548) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 14898823219) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 8781713113267584204826) (lf 139103053766813) (lf 139103053766813)) (lf 70926889394241)) (node (node (lf 8191210140627843072142) (lf 1080980470344876076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 130851011411976) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 140752253354076) (lf 16040911015) (lf 16040911015)) (lf 3178785))) (node (node (node (lf 9740205152082650513412) (lf 3375481) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 1071955126732570632) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 8781496932788888633356) (lf 1925339) (lf 1925339)) (lf 2007251)) (node (node (lf 14161240211) (lf 131954281414720) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 1112518861070893088) (lf 1466531) (lf 1466531)) (node (lf 16711868617) (lf 1062927584633421838) (lf 16711868617) (lf 16711868617)) (lf 114852675792889672658288700)) (node (node (lf 6241394717) (lf 9298275991627431346204) (lf 6241394717) (lf 6241394717)) (node (lf 33539064504349) (lf 5239505895649074839560) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194702) (lf 999902482107170848) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141303956250817)) (node (node (lf 88521357631633) (lf 1080989266974900276) (lf 88521357631633) (lf 88521357631633)) (node (lf 96718788228421268288241712) (lf 1062924286098538504) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 1062971569662165040) (lf 7449976939) (lf 7449976939)) (lf 3375413))) (node (node (node (lf 1206980094170578948) (lf 105562780491840) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040468655) (lf 98415686582284) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1062971567246245900) (lf 16040845519) (lf 16040845519)) (lf 16980582645)) (node (node (lf 10671562903) (lf 139654084034686) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 16577691740) (lf 1564857) (lf 1564857)) (node (lf 1117015867253129368) (lf 999887088541499418) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139104127525053)) (node (node (lf 121508719763613) (lf 7379562412976084877352) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472891) (lf 7231763262812585050120) (lf 139101174472891) (lf 139101174472891)) (node (lf 17248821471) (lf 1062971568588423200) (lf 17248821471) (lf 17248821471)) (lf 3211529)) (node (node (lf 8265006124671624773784) (lf 1135039060378615872) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 6493893502061884063756) (lf 141300197630113) (lf 141300197630113)) (node (lf 1639370194860933164) (lf 8707854102468317904964) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3195205))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 1080989268317077576) (lf 1368227) (lf 1368227)) (node (lf 9445602264933327044768) (lf 999877191997177868) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127639781) (lf 1153043563551916100) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 95118293082253) (lf 711652313672171544) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221903) (lf 1062926485121556492) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513262256791076936) (lf 84671925010446) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549845)) (node (node (lf 14429708439) (lf 1080949682676662296) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 16577822828) (lf 1466535) (lf 1466535)) (node (lf 12765696388745191374874) (lf 10335420442) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 9335178535360133824700)) (node (node (lf 8117414157133615939724) (lf 8412616109902717845544) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 8781289765007005958152) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474209) (lf 107763951239216) (lf 141302345474209) (lf 141302345474209)) (lf 3178765))) (node (node (node (lf 106501) (lf 3244381) (lf 106501) (lf 106501)) (node (lf 101166882300070) (lf 1135043461646352504) (lf 101166882300070) (lf 101166882300070)) (node (lf 1026937276964839556) (lf 6493974566855176880140) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13503584176538181550126) (lf 8781713149551467921500) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 113810124972175) (lf 1134992877669023772) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369129474381430824) (lf 1071955127135223822) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7852499029) (lf 9445453619753585475598) (lf 7852499029) (lf 7852499029)) (lf 17249018101)) (node (node (lf 85231410240267290920763402) (lf 7084306414808068325404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 990895278289027123) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 9445615755937240875034) (lf 68725987057749) (lf 68725987057749)) (lf 9445881518900173848766)) (node (node (lf 122606352326799) (lf 9372062974519473537064) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592303) (lf 999887087333539848) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079493) (lf 129755526299716) (lf 134706081079493) (lf 134706081079493)) (lf 3326229))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350157) (lf 846775145363636232) (lf 33538393350157) (lf 33538393350157)) (node (lf 647235) (lf 130851279847436) (lf 647235) (lf 647235)) (lf 141303419347121)) (node (node (lf 97317584773261) (lf 131952939237420) (lf 97317584773261) (lf 97317584773261)) (node (lf 8855301943827497320616) (lf 12013797408) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1761431) (lf 8117414147233648443406) (lf 1761431) (lf 1761431)) (lf 9372081034554964132026)) (node (node (lf 18143888236557) (lf 1080973872201269276) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845873339) (lf 129750358917200) (lf 16845873339) (lf 16845873339)) (node (lf 8265136760400524181660) (lf 120957017227296) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304359002353)) (node (node (lf 35736342749209) (lf 1080973873409228846) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325167) (lf 8117414143935113560072) (lf 17114325167) (lf 17114325167)) (node (lf 8121016393) (lf 140753327095916) (lf 8121016393) (lf 8121016393)) (lf 3375405))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 806229005090111500) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 8781532961585907662860) (lf 15906611405) (lf 15906611405)) (lf 2056419)) (node (node (lf 5704491033) (lf 131954818285640) (lf 5704491033) (lf 5704491033)) (node (lf 1098981675520925874) (lf 12617932860) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101239449) (lf 9445723835731228196878) (lf 15101239449) (lf 15101239449)) (lf 139105067180221)) (node (node (lf 6241361933) (lf 8412580075608140677150) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311917) (lf 7231754255613330292744) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 8707745996286051516448) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506746634698944)) (node (node (lf 106113677910161) (lf 1080973874214535226) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197744817) (lf 8781641045777941495816) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941739) (lf 8707746011679214305340) (lf 1941739) (lf 1941739)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 1135039060915486792) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 5903651734897633214476) (lf 1613893) (lf 1613893)) (node (lf 139104127590605) (lf 1062970465587003472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401540) (lf 131951597060120) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583343) (lf 9529876494) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 8117261024846317568014) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 2214797321) (lf 1080950782188306456) (lf 2214797321) (lf 2214797321)) (node (lf 2023615) (lf 1112492473865175088) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 7231916395095520575514) (lf 14832853147) (lf 14832853147)) (lf 14093889002893577470014)) (node (node (lf 18144022454287) (lf 1080987067146305576) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472877) (lf 6936669400828223897608) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023779) (lf 129754184122416) (lf 15504023779) (lf 15504023779)) (lf 3293453))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 101166882300040) (lf 806221308240166920) (lf 101166882300040) (lf 101166882300040)) (node (lf 126457663258758) (lf 8117288045344570212364) (lf 126457663258758) (lf 126457663258758)) (node (lf 140203907735727) (lf 1153052361389768814) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927828394321764486) (lf 810740301567524904) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318524493969) (lf 12013748250) (lf 97318524493969) (lf 97318524493969)) (node (lf 121510330785989) (lf 9530114062) (lf 121510330785989) (lf 121510330785989)) (lf 8523849851)) (node (node (lf 85232590957989897410068490) (lf 1080958479038251036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526441) (lf 122058945486916) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 1071941381092147226) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023841377)) (node (node (lf 122606218076303) (lf 1080962878158569516) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 96766150443016) (lf 4228341791) (lf 4228341791)) (node (lf 134155788370116) (lf 1818704) (lf 134155788370116) (lf 134155788370116)) (lf 3244315))) (node (node (node (lf 1171591) (lf 3309935) (lf 1171591) (lf 1171591)) (node (lf 1351139265865973805) (lf 135798813491208) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 876635) (lf 999895883695128588) (lf 876635) (lf 876635)) (lf 140753663541424)) (node (node (lf 792721505079378060) (lf 131953073455150) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8855301943827363070096) (lf 98417028759584) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101255893) (lf 882783597659455502) (lf 15101255893) (lf 15101255893)) (lf 70926889492573)) (node (node (lf 4093878299) (lf 9150593952646429409308) (lf 4093878299) (lf 4093878299)) (node (lf 16845856923) (lf 122060556099676) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976408625308) (lf 140748226822176) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358904033)) (node (node (lf 53330676293661) (lf 7896071253637961613364) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 882780299124572168) (lf 35738356162593) (lf 35738356162593)) (node (lf 8120999977) (lf 8707746005082144538672) (lf 8120999977) (lf 8120999977)) (lf 3440943))) (node (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142112670088899641358) (lf 9396215820) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 1062926485121794060) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 10182981059645553180690) (lf 1117015862554853472) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 417831) (lf 13154312260) (lf 417831) (lf 417831)) (node (lf 16711950537) (lf 8781713106670514438158) (lf 16711950537) (lf 16711950537)) (lf 141304224719037)) (node (node (lf 103914654638235) (lf 7379472340983537303592) (lf 103914654638235) (lf 103914654638235)) (node (lf 95507501207548606221221916) (lf 8707493781512778776584) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010313249) (lf 122056528756768) (lf 70925010313249) (lf 70925010313249)) (lf 3195139)) (node (node (lf 106113677893777) (lf 1080973874617188416) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197728441) (lf 1153043559525384200) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925347) (lf 1071978769722228796) (lf 1925347) (lf 1925347)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 1080989269927690336) (lf 15503515783) (lf 15503515783)) (node (lf 11953940559313576148996) (lf 7231817308207136849932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855504637150434525356) (lf 130856782774352) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43432789794823) (lf 810733704497758236) (lf 43432789794823) (lf 43432789794823)) (node (lf 8781505959783715618958) (lf 882783596854009870) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 87970459942926) (lf 14430134419) (lf 14430134419)) (lf 974951)) (node (node (lf 10268893321) (lf 1080973871932833816) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 98418102501424) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 8781442897289941483546) (lf 14698569883) (lf 14698569883)) (lf 141304358887647)) (node (node (lf 10551816850382935736334) (lf 8486529186987256873000) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7084401006900703232156) (lf 8707556831907562078216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 12617121852) (lf 15504007331) (lf 15504007331)) (lf 3244303))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 12550774947) (lf 806229004821676040) (lf 12550774947) (lf 12550774947)) (node (lf 5436416069) (lf 9445453618654073847820) (lf 5436416069) (lf 5436416069)) (lf 140203773452463)) (node (node (lf 79724190736521) (lf 1008898685172187176) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318390276241) (lf 98416626106394) (lf 97318390276241) (lf 97318390276241)) (node (lf 134705007206597) (lf 130851414065166) (lf 134705007206597) (lf 134705007206597)) (lf 17114833147)) (node (node (lf 120409073901723) (lf 9297969746852769595420) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 120952453726259) (lf 16711622825) (lf 16711622825)) (node (lf 123709890977949) (lf 1062971568185770010) (lf 123709890977949) (lf 123709890977949)) (lf 70927023611969)) (node (node (lf 8191075032088930599054) (lf 1080969475228434476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 120955406614536) (lf 12953575611) (lf 12953575611)) (node (lf 7449927779) (lf 14899970140) (lf 7449927779) (lf 7449927779)) (lf 3408159))) (node (node (node (lf 40134926082057) (lf 3506547) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992653) (lf 122057804283912) (lf 12684992653) (lf 12684992653)) (node (lf 1925325) (lf 8117414146134136815628) (lf 1925325) (lf 1925325)) (lf 111830139851395718072385586)) (node (node (lf 1812127763) (lf 131953878761530) (lf 1812127763) (lf 1812127763)) (node (lf 417811) (lf 122056528519200) (lf 417811) (lf 417811)) (node (lf 15101255881) (lf 8781532962685419290638) (lf 15101255881) (lf 15101255881)) (lf 68726792364093)) (node (node (lf 51131384569883) (lf 1117024659453181980) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 1153042459476590643) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610245099679) (lf 8781442900588476366880) (lf 122610245099679) (lf 122610245099679)) (lf 141304224686305)) (node (node (lf 10625756967207516225564) (lf 8265105214304626065460) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35737953509409) (lf 9445615746041636225032) (lf 35737953509409) (lf 35737953509409)) (node (lf 1621351947657871400) (lf 1071953475720052784) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3244337))) (node (node (node (lf 122891) (lf 3441023) (lf 122891) (lf 122891)) (node (lf 11879702695) (lf 1112492471449255948) (lf 11879702695) (lf 11879702695)) (node (lf 1827023) (lf 8707854071681992327180) (lf 1827023) (lf 1827023)) (lf 8121131093)) (node (node (lf 1677910023) (lf 131956831551590) (lf 1677910023) (lf 1677910023)) (node (lf 974871) (lf 2023504) (lf 974871) (lf 974871)) (node (lf 1117015867253227720) (lf 7231844337501482516506) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139104664527069)) (node (node (lf 121508719730843) (lf 7084360464600666636328) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714816837451367415836) (lf 5903597689503081414664) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101321437) (lf 999920074293477408) (lf 15101321437) (lf 15101321437)) (lf 3383707)) (node (node (lf 123708011454609) (lf 9298167925027583557696) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 5682236762817187397644) (lf 106115288670369) (lf 106115288670369)) (node (lf 68726792478765) (lf 1071964470836330564) (lf 68726792478765) (lf 68726792478765)) (lf 3473729)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 3825541129) (lf 1144046261780856928) (lf 3825541129) (lf 3825541129)) (node (lf 1026937276964864197) (lf 8707556834106585333772) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1957999) (lf 1153052355081388112) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873598986) (lf 954848892573876252) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622121) (lf 990890333842407438) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 8117288046444081840142) (lf 51132995625029) (lf 51132995625029)) (lf 2023655)) (node (node (lf 12416393353) (lf 1117024659184746520) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 122057804611632) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057755) (lf 8117450182627737239578) (lf 68725987057755) (lf 68725987057755)) (lf 140203773386943)) (node (node (lf 122606352326811) (lf 1117024660258488360) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298010295745849426076) (lf 6936696422425988169736) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7852630117) (lf 140750105870396) (lf 7852630117) (lf 7852630117)) (lf 3178773))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 128655344124076) (lf 9127223304) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646789) (lf 9395896332) (lf 1646789) (lf 1646789)) (lf 9372022478413690945710)) (node (node (lf 97316511015049) (lf 864785696119324716) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607913) (lf 122057804431386) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038163) (lf 999895883829346318) (lf 14967038163) (lf 14967038163)) (lf 17114816747)) (node (node (lf 981886983818403986) (lf 8265006121918684200988) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 14899634256) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218653) (lf 96767761055776) (lf 139103322218653) (lf 139103322218653)) (lf 70926620958785)) (node (node (lf 8191210140077751713934) (lf 1080987067414741036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 140746616209416) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720846502) (lf 15839510636) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211553))) (node (node (node (lf 9740205152083657170950) (lf 3408249) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304812916909) (lf 1153019920025387016) (lf 130304812916909) (lf 130304812916909)) (node (lf 128657491869900) (lf 882782498147827724) (lf 128657491869900) (lf 128657491869900)) (lf 2007219)) (node (node (lf 945853788618670227) (lf 1116998270368809024) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466515) (lf 1112519960582537248) (lf 1466515) (lf 1466515)) (node (lf 14430052505) (lf 1071934784022380558) (lf 14430052505) (lf 14430052505)) (lf 141304224768237)) (node (node (lf 33537319477261) (lf 9372062967922403770396) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 5682227753418909384712) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 8707709967489032486944) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141303419248833)) (node (node (lf 106113677910173) (lf 1135039059573309492) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241696) (lf 1071931485487497224) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255299691) (lf 1071978768916922416) (lf 8255299691) (lf 8255299691)) (lf 3391797))) (node (node (node (lf 1206988890263601156) (lf 1008916274136809539) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524477583) (lf 135799081926668) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 1071978766501003276) (lf 14966972559) (lf 14966972559)) (lf 16712114405)) (node (node (lf 10268893319) (lf 1135043455203901560) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 1818675) (lf 1515687) (lf 1515687)) (node (lf 1117015867118911640) (lf 8707583863400931000346) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445872513900345131228)) (node (node (lf 121508719730829) (lf 8265006128515753967656) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665325) (lf 639585919246123016) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101321377) (lf 1071978767843180576) (lf 15101321377) (lf 15101321377)) (lf 3227913)) (node (node (lf 8265006124671624773776) (lf 1144046259633373248) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7121298999747529801888) (lf 6936615359831718608908) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1639378441399517228) (lf 8781641078763290329156) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p33842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c41788450bfd1f66229843f085a131c26086a1085e11942dc85bd1602115c22987d910ba1aac35383150ce6245c147863c922f115c22a8753069a1b1a42ec4ff023a046c18a83e90ed219143168e7510ba03345c18cbf043a22d242eced71c711f6638987190ce60c54353811d09fd09ce2308465090611c4239844d089611242b4845304e615b46bf8adb15b235f4650843f009e10b421784c1098e16e42de8efb0fb2245c27f885d0c561c4c50086730a4e14a450789470dde062a42ecad915b6119442e8315023e0cc406986450ed121762328c3108ae114c14a8e390c7a06b43228cfd1aa6034c0aa824b10ba3b3248bc45708a61aac18a8719052a38e477e863c8fb311946188ad915b6115c22a849d09a612d4339802702ce1c4c03e87910fde20b429986c90dae1d943638d5d076e0fbc18a427388c211942b484531c4231d47118b53169e33846bb843f009e10b421784c1098e16e42de8efb122e38e413986450c56034c6ec802f0496271c03782191dfa3b643c7882f108a1f642ff82a90d920f343b24efd88ae11543a986ab0d4e0c5433983c10d8d271e26a8ecd02b221762cd8ed284e711845a78b531c462d44232872b08ae114c31e89c70e261c6433983150cea1a9c25a8317141a13fc352811f06620cd442e80d317c627bc4c5887305320e9c10d87cd04e5245e14380a5052a18b4069831512d2047c0e489169df702c431688e69cdb008410e8e6c9df30a4405a4ef78d561daa77ac76b0c5e1d92775c291016108b6241847108e6118c23584671dea08b47758cd31c0a37ec631804f0c8215b44738d65052238e40cd81dd1a4205544a34eeb9dd63bd6233846308e615a422a84531de23bcc7008cd10ae23b946b14ef388e615a422a84530ad615b466c8ee51ad53bc67038eef8ad637ea116c46708c611c4239856908ae114c1168eeb19a638146fd8b33165e013c320856d1aca0a4471c80b10c7618f41e481a103c610a42de83150d5613ea776c82f0fb13bae2618eea845b3bb41164ee78e2e1d82116c49d08ce11ac231847108e6114c6698e051bf6318c027856d1aca134422184e908662f4401081670c8211342248569045a01f43c887ef105a14cc36487610ed618dc0f781df015908b6233846308e211cc22684490ad2114c7738eed19a62f447028dfb009e0084320856d00fa228c6b287910182134427487ef1b9a10cc416821d0b7a14cc495822d0d920fec3b54eed89a23bae233846308e211cc2b4845508a6157c2ae87171dd337fc66b856d034e35a2773c46b08c61154229889f1296191c32080cd01a63814772c4c31dc7069c2af4ee1903220b424384490a5d3a960148ea49dbf004c76ec46b01253b6e2338e5c9db301d4013815900f93b5e0d081a506293b562b6848c9da7009c0418e3f0bf93b4641788448acb119404945618aca11642b04ecf88b611742af47e18d3a0f0c3f047258d3a1c921c2c3850d7a1c02766c02f088a1092765c05b0f271e4c432877a9d930c0417e81be9d8f15ec2a5480d901a1142762c7fd10213b0e2438ec18f221fbc40c4ebf90b61dfa75ec7951d77219c41f4eb986020bf40da4eb790e621c2356c69b066e1ab275ac30d080d3ace0f984049d6307bc2024eaf81aa04a2756cea300fd1ff643387fc9d57210420b4ea981aa01f40948ea79c821e1a752c07d082a3a8e3c887ef10092e2e0aa8b8a9d430c340904e9f8d361ab274ec11b00d53a1634d8e849d37130c2af4e99895619ca74bc3bb080d3a5634d83371d093a4e1e3863a90c31a7435b87208717054467b42e785b20e2c193868905cd1fd63fa886310c13a46342870285d70b6417541bb879206d20dbc1b7061a06ea747c151181d3a363c487bf90ce1efa745c14d18e91ea643187a89d131a6c341832d0d593a1e17f82fd0e46199c2df47f38fe61f7e43687de8fc31b0c39247778eee1f8417c4e858cfa1ab2741c68d05d13a0608d806e9cff0b6c34e86c30ce50b9616c82e485d30b6417443ad875a392e359833f85a60cfa4bdc6b70e4525de40087a5909a1e92384c50f02750b8e16c82e28e0b1c2432c8704924f249c4bb835d12f51fc634287070b67199c2d545ad8d0e1c1a1f0c3a707c2165e17c8e4b0fe1084e34f82130b2e16fa204c5ad0cb616ca202c40905fa101273ec2fd061608aa73dc9fb144e1cc45144e79980e33840b58cc89cef00c40464e75866a08b2739c3f907ce0c52738c4c3085938de73285a11077200c2eb87758eea20ea420c8410fff216c3ff44bd8d3212f24f2c0311c6d1f3e3e788630fc50ece0188465011d08be1d383ad07662792114c22905fe08ba737c2150b1e16fa736c07f1cd70a8c734c78910ce1f52733c0af016201b40358107078a0cd471e4e658816168401284168ee701fc3c587730ffe105a731c5a10bf939863c68e5f909a20a272ec5e708bd396e2f0845e9cb308243394e5784b6185a72ac5110ce5394e136809c9ca3145422f420d841a089a03fc07500fd027603b809c9c9f09ec0584853866a089a25dc4bb0cae206c43688529c9b0b8417c87dd1c9721cc3f04e49821e0752723c7871c8b21943c94e4382260c52720c8650f5538fe422882f0f1d38f634f8211062938ee1e186c306a138e624080b49c6f11942114e35842216fa719c051086538c618c835507b9) (ReplayFast.packedGroup 6 0x236c39988de9ecf15bc2984f6585b60d427b1c2910bda08f27b0cef903a51eae3d580ed10ca1e7a7afc3d105493d762f886729eb70f4c1ba4f598bda08fa7abc16502d231aa3edc7ef0fb53d5624786729ea7087402c4843908617fa7a8c6ab0ec93c9e14885ed1e4d1eee41a87ba8f9f052460c427585f21f3c13a4f4f9e7a19ca3c0c84d0f013d3601485a10ee53d2e77888109e930614046483f907e219c4084f0b8ece3c2c31e47a1893a1532257c461095d1dfe43387a080c3216c3bf805f80c2000402f4f4784ce39b2755ce630b423aaa257c4af0a893d161e487249e871e3477c81d8895f12dc2578f2c9e8303c43d1c85b0f453cfe3d588650ff52076431881c9e7b17bc22f4f3b8be23ce62f786728f7b1eac43287bc9e6f006411d4f35808602dc0584f3385223ba273cc7171cf13b1e2848ec69e6312340ec8f2f90321f163f787c49e5b117c795c5eb0bd219ca772c43d1dc93ca61e881d69e4f090c00c80b49e4b134c3b24f23805e11142114f21854a075c133818d01693c7e0cf8cd89e3b0cf41204f1b8a2a04f278cc2090485245e2c089169e2f1c7c2b14f158e2e18f2789c67d0e0d3c462848ea89e1b05b4786808c9e1f0cc41ff4f0d88aa04ea785c267079a0a92784c01919cd3c1e009813e9e0b11741214f03893a14ca780c51502811fae42687ea8f231fbc3c84eff8962151a77ec01901613abe0a2844d889a11247574ef9909a1f0a779c5ed04ca08fa778c86710493ba62f6863c9dcb087402e48439086397c2984ea98bda117a73cc57d0ac5382e28487170af2158a6f6c6870e01378602180b7015d37260b185309ad715c46aec43d0919349e02180bd015d33f60108c5899cf17b41214cd98a2a04ea65dc469017205ec0464c69804201fa62cc44b04e52df6350869d0acd2d3e350869d0ab925260d983c7016921762d08dc490770c1c33785be890720ec20b422d80fa1e1c3c4886510ce1eac3be8129000e0172108c47304222d3c5be8461045a120c2b88c5919cd120e1168b7d08c211945a7848308e211cc2b4845508a631a442e8c9f180a130c21f855f0aba10ac4a4862b11ce07740a6894698d308b45be8c59809e114c62c422d96fa11845a78211045a120c23884731c4a33847118571009e10fc6bb8cbb0ca2376447380bd16b62f8a5becb4f045a11c4239844d089231a42b88b7d1b4933260be82029977114c600c0c117430a1c0584b7d8ad2115c22a845318022e8400c8049009e2df442e8cd5193a0084261855f031a067c6458cc9048a092c11e827d1975332603f878710ca1eac0a68eae9803115422984c30abe30040d38d6308d230aa600ccd108d230025d0c5691742115422984c30abe069c6564c8f89661aa427d4ba188aa114c64e84c31ce2157c221818d035e2e8467b8021029a3aa2634cb4f042211c4239844d089215a422a84531c0233647058e0708d231a46478d6b0986157c0c681af10e2349a647c04f08a62d460d38ef8969f0844116848308e211cc28e856b0ada2d3c7798ef0969f15a45a7804f16a2114c6c08c59887e39c25a8c04f0ad2114c5a88e2f087e10bc77d80c1017a37843288bef16b70874114898a96a311542298ee4969f119422a8453181a33cc6768ca7098610fc2af855d0856067c3158c9511ce05540ee8946954f008402e4a0f868a04f2438c14710e23b623d8c84d0f6120ae31e864504c9084641582109293252464f81af19f525260d3819f191d084610884710ad21154229894908c211a463387171403130c2ae49498422130c108847108e615a422a84530abe157438b894908ca302c21f89c7809e10b24a4c47108e63ba248bc7170ac520ae108822d08e211cc22684490ad220ac48b46ef805e01ba371c6e30dde19ca4a2c049088210ba48bc45508a6130c2af855d031a1c5c42e804f034e06bc7388443087e2f546b48d250042051c75448718f0e21943d58eae90bb335c2308ce4905701ec23884730ad21154229851d0ada11b4261843f0aba10ac216869d0e2e1c6c10b804f00a232945538315023a1f6635584fc883b092c139c71100fd0846116848308e211cc226844b089236941398211009e32ca117c6d7049a05ac2ff8e3f0101084623084650ad2114c21f842d085e1a8426084c70422127420e84d3096a1f642dc85bd108a19cc38983e90eca1da436486e30c5a08bc3228cc91cf233a46708cbf049214cc2ff8ed1105508be38981c108a63bec05e80c11c72066c0ee822e87d30fa41fd8314908b0b7c16e801c845f1b2439586e30d7a08bc6ec8ddd1786313c6e4802102ce093403e87119c7e17fa117c8451c422d4463a857317c637b4699824b1062053c7368873129208bc4388710908b211463e8beb02ce087442e4845908a2db462c821d02d221761148928908b092c2ff8843109a20a40b385328fb3114c21686a1085e31fc6758e231c56009c0b3807d0f221fbc41685330d921b5c6f783f50eca1dac3ec864d018216fc058866705061ca23ecc453042a193406080b08423114c21f842d0d4210bc23084650ad21f6463f8ceb1c4638ac4228211042a02c405e80c117da377c326821d131521165ad856908a6211427f86ab1dae02bc05a80bd0182099c5f68ddf049639b2422cb5b08a6047476b80af004e059c06081eb00fa377c4a2878f0496)) (q (ReplayFast.packedGroup 6 0x408a838ccf90ce6179422f506f8522090a836c16700f941ae231845ea0d3185c30d90678de2193a832c2550c2d418e11488b4a0c317847d4505f8a1a143c7b2505d98d23dfc553505b8bce095411e5059823a080a82bc19b0169415628b8672a0a7119c30990518dee33e422f504f829a3f92826cf7f00f9412e0b384a510c54126235802d0186411e12d808ea077108c210903b08bd411625280eca02300bc80850438dd619ca820c6f10c2540fe064802f0236404281ec4a508291c4e3899022a077144c2d29022a073031c13083b2a06f1dac3b486b70e5140d605881dd016940ce1e186c30e5140c62c785bea05f114c22d8616a05b02bc0258314a057178432186169fb711d47ed50298b36185a813c21d087601747d58414a04b10fc4f25023895a12d433950218a0a04b2721c1191c85407e2d7861aa03b1e4403e501b898e042280cc02f088201248088423084201b42d2883b09aa10c280bc3bf1ec9396609a85170a323964120501588c6169c30d8687084d404e01585a11f994046220804900d5403e38b855ca01b03540a88128a0171b141a850098202041400e5007831a1fec802ce450135400e3d88799013540062c2854a9fff0c2c1134ffd8d9e18027fdc7fd1c6917de06382531fee005404545f5894a00ac2fb85f50a6620a47e64ff9802e01aa7fbc2531f093fd61028ce69ca311f47284ff3813a1e6c77682a29fe3099c04e4fef88423fb634585aa9fd7012400e4fe98d9e17fa7f3c4d508593c76261842a801f035428280771fce099c04e87950f5a003c7de82051e393f9e11e823f040a0cf43b887af02593f9606a81289fc7046c0384fdf818e3f7a7f0c253011539de2328e769fbf094c1d94fdd87fa07fa7edc0371ca53f660aa80809faf03241004fd584f20c527e9c27b01653f4623d804f04ce02d27e7c5ff089e14c2428c0150479165e28a885087bf165c1ef4fcd894a10627e5c67f1f93163c2d54fc78e2e1d9a089c11310f13f1642786229f8700bc024844100d93efe72085051f7e04a27e0c16701013efe00687789f7b14147ddc0d502593ee62da8fb78e1618827c8c3e51f213ed6010807c9f6709dc18a4f7b806e026a7a6c24b18d13cce23c842c9e2f0304143848101653bee01b809c9da7116c11e4ea588f6013c7754e8788f6013c05a4e718f12399e013807e9c6f01fc000809c9c63099411e4e0b800e026a48bc5dd04da189243cc22104460c52439c47b009e02ba438c0370f0e391404e486b88ee21aa436c4811e4d21ae2848e9a8907102c241486789023bea432c0431ccd218e03a8ea490b701e4438485980ea3b4a3b9c0290ee5215e2058f4c90ab10ec71b485188fa245a424c47d1e2d20de34e8e868d4b11dc73844158816105220cc40b0831104e2058412882f102c20b46938d261a92387c6950e1d1c3634a870c825f01e4097412780f2049a096c079025904ae03c812a825301e4094409f80ee027a170c2d105c1026603b8098813701dc04d43a5874a38c203ec07500f9020603a8080810701d4041483589023cca417c47f1ef51fbe23e8e0a8fcb218c3f2476f90c61dba3d9c7ef0f651e9e3f787a68f3b1fbc3ce445190ce1142007c867001d141e41a8506903f20d440f404190a201023e5c8510f952086436886a8f9b21cc3e647b590e61ed2405c82f10f11fb641787ec8ee3216c3b8458d90ca16323bcc8650ef11db6432876c90132194424465790b2195a403c8570cad1f9642a86568b1b20dc2c645079042141a228c80908a11f8e40584508ef3201c22842f98fca0be23b7c7e305f101063bc8040801f1dbc00747718ee2003a3b6c76d001d3e36205843b0b4200947c64e6f805e108a4bdc69d12f5399634f8e6e9c6b10ec73247218d3a1c82394c69d0e511c8e34e87228e4f1a7439340df85be037a41dc69f1c6916fe34f85be8527120414946658cca20ea7d8c49d0a8d3ebe0608fad809e11ec7274fab8ffa1df27ccc40b1f32105277fc5851dfd3ea623c845e99f3143467c4199844608840ce819906293bfe2308efe9f4f11dc74d4fa588a611642a34fa384fe0c52427c82f109d3b8e23f85090af63b8a7d0c481050e18ea5d0c48117413e7e08d82029f3b00bc23084b11f3711142104f9981ce016a7c8c3f71f213e5e35e82409f2b01dc3be879500b6026c085818d03f53e460228f909f27031c234817b04a602427c4c0c31f113e4602383149f1f17743124f8d882e3e2e42085fc9f1311a40bd8f87805a02323c2c7ef0f0901ce0b8870880e301c400880729f0b17b413e823c9e271b5c2984293809a0a4c0584e3b83560c5267cc50b0ce51fe671d8f328f9f1fe40af87ce8ff330b40a98cf88fcf0be43fc87e68f871d9c78987688f5b219c3d647818f021f0a78cc5ef1e313e0e18a804d051202d2412c53103b21efe3df88249ef714540d78f7a9f03087402f4f7f8efa1e2643387889efb0f6436788e0909b0b6c71d44478056112422384a50a661054414c829109a20027bdc13b1ef3005c0574f779eee31d40ab8c1c9eef054c0b58d329eeb1b043924f738dae17fa7b8c021043a01fc73482a8845b008411649a5934a264c39989a89edf047418a4f6d9cd20a927b5c28d06290d4616d83c106a13da61488e389087112c22486d71085238e36b88e091bf05d40da48db91c6) (q (ReplayFast.packedGroup 6 0x4945588ac1096216a44f641258a121a7c67c8b590a92049425885a90d3e33e42a484b112d30b644ee89478b422bb2092c5491b2e12c40928437164904964f38947024a25a24f6c9dd0b4234124eeca2513da0d7c4ee51d9886e168450351d7829e47564ac893506be24ea8e9cce71e320b7467c51d18c6e18b43b0474983fa117422c85390eaa1d243ac8639085213ea511d1d1133e174451151d18ba617344cc51cf9316281c2e78a0c8213004c0088108a39b02141324429885213fa8e5c6a10a1e142408381bf20160c141e28f1919f14726286850f08aa11641488f171e4e402c7798ce7002a32ea793c1fd13123c9a8e3c49d238147162ee84710ef1470e01b90050f0d470624685fd086a166c21251bf82de46428dec18d0abd46ee02786a4a37305542828128a36f00b4061806aa36b059c83691b39cc214ba8d8c8110ffa40f28d7c4c3201d153e269842c8a93152422a854ea1bf051486f51ad828e092c04051938f1239148c9807ca35700a48a551a980d601b41078116a1df00b487751a782fe097404851a5802602328d1c33504551c463888082a34314540cf855e90cb00bc2208864a33f3ef4078835f0a654036282900ca33b096c8cdc5e7048146664148532a32f1054414852ea32b3b0424551938002026a8c8c45708aa0d148c7c13f231b006c120506d804e41b28c5cec5082946260aa9187805201f2870c10f028a0354076879f1c8a390487051858022005c287817508be04fc11c8092a3070d1409f50ef88d643ba30ec44300de138421646158c2a115c30e51818c5a282e10a85be8d77083c113411181ea072408846b98d721aec22f4a09852a06940594a0588c2117a4c6c46902f6151a4c4c3b71ec91c36027847b016119de357870c87bb19dc39a83dd0d25261e09883508b8328144c689890b82261a502ca090b9e17245024a0994161714504517f9c6a3e343ff844b22fb204c244517b88e612243ce809ca2f3178430c46b78d6e1c928bbc0c7012145d6284847d08bd45ce67c86e50a8945c6239916f806e44c44098ebf22a545b623884889e2f09ec2f6848118023c5c22f80190336402c673516b8b0a05c42a2884d08b218fa8b4c161224e44c28b3c3c90e5145962b58484a257160c895513b8f1215c489d51638bb61b2430c451f8a3e17ea8b0c779107a17fa8afc45b1d9e15741e48722a2bb03040d38200a2b71424892515988ba185a8abc1711f33143c2a347f5804a204440987890ffa3afc7cc807c87bb1fd41ee51558af2403a8a9c0232131454625584b320f9453e8a68ec122614536010914b82c201f28a4d12f090d451e0bd908ca28b143c09f5143823a045418a500f88fa403a8a0d0050ef51dc63b8878aa27f11fc0d380aea27b067c0ff513b9022121a89cc3fd040544de1fe82cea26b4014407479d8f3a2062899c18f013544c62b68486a25f1e1440c512d8e2e1582826c021209944ae3788544a2531224893cec100f9449623f855e9c7f00842fe8e3f00fd448e760807ea2431414228511f834e3c5a88ece450fa53aae2058eaaa23714540de50f58bc218f2837c5ed20dd3f1672290f48fc73f143f151198b361b2430d504788d6411a889c0bb04a6444a88bc78500b944560d880aea22709ec04780b108ae006411e51118b1e19ca872c51321c9443e289851121cd4436263842c9dcf19147734de19bc20f1479a4f2d88f23cb2885c26d013d4426221886588f6012421788650859441e02484430d49435601690d49ca711d4729510588d205d404651038d9e15bc29a51018b2a10ca87fc4c30b7e10ca87ec801100a1e943c290f9a1f203b287dc54b0a8e1a1c35c8672a1f3001c02d50f78a12130c2bb84330c6615721e1c6c307861c8a87ac18d1ef543ce21d90f1806e00ac84c8fab207b00ac81e50ef818a43b6130808ea1d717c481150e98a32145c873c5a50b4e19ca872c5f108bd438e427879aa1c300dc22650df804600dc84c877d0ef61eb4722844ca1bb063c7bd50db896210fc21050d984a6024a86bc03108ca43560628253011d434e2bb8544a1a3119c30b50cf8bba17f285dc043217542f6085806e823f00bc2318e6f0842169483990bd2045045e08f8117062943363c48ed8a197142423385770a8e12cc25590b2a1931a142d550c78a123b6a7d1c0af1f4602c2862d07f0105430e3d3882ca18315dc2a34f6b85123daa85fc1b103660c527d1c3c51f4542f628c845ea17702fc72744cb8996126a42cc5dd10b142e62c18544a09b05648269098a097102c82550b78096013418a4e3b835a38ea85ac47b1db542ce83e845e8f7b14140c781290f7a0752801c505031e400c09450b19e563942857c18d013542b60298314889b063c226809aa157035407650a9897e126a853c09b1c8e01f2852c5e11ca1428e0878884a14300dc02d509f8052168484ed07f00f9426e2f68e50a133043c02d5097847a09041079095877e0a5a847c46b211d424e11e80150125424601680c30119423e12d8092a11b11ac06382610121422e7518fcca11301f43d2878c8b3308242cc427784ee08f2843c6bd06a142160d3847f1a4d420e05e908180863bae2408eea98031204600507f9d46105a83ec5e50bc619ca834c46720d141ee0a6807ca0f31a341755077841216ba83ac6470de21862839c5e50bc6) (ReplayFast.packedGroup 6 0x22b420b48c5a2f628ca460d17b1531222e0128aec89c31a6c35380850672143c22e8459022a13b42708cf909ea1d7478c884d0c7a1d4c27a8f1908ba11542a485b922d51d76145828f062913d60be86f50a91138616c82db09c205f41fa86f507351386353866f0d361fe422e82db0482021408d84f509c213b43ae85af0a1212dc13e888b0a921bc43a988ad13ce281a456c9471609222e29e817b23b51d7622a845908420044216461d8de21d7211bc28b051e390a050c24104fa0992042c2370a1e1434042817d02f614f48e480a1053223140428143115a028430e824b01021e3c77682370a7a099c512461d915a028414c91c9046e115422e850f0a1a02140be817b0a7a14ec464828f1eca187413291e104820054213868d0cfe3bd40f788c1111603a445e4a25854a0f343538ef48c3b02140be845908ba143c286817b1192099c0508299239222b42848e030286461c3c78eed051e3d9429e826523c2090415282a3003200541e682191642187477a48c981420a648e482370a1e1434042817d02f614f446248ada39202140bd8509115a31f2462cef30d4e47b2456c0a10532472411b845508ba143c286808502fa05ec29e853b23e6099451288ad1de608f48f680150cfe109a456c28b051e3d941208015084e19fc77a91d103de0fec46288c9044e172445651f385321a9c8f68ef31dea0fec20482e30d2147c64078488814308dc35380a0a13b1e244088488814302848e482370a1e1434042817d02f614f429d869123ce47b47798ef507f60b8a050c237010a14f4284867f23ce374c284850f08b2115422e808502fa05ec050853d046e19fc8f38c4f0a76050c013807d0f12204465f8473213a12228f6c84d13121d928f3c3fd0c8a1daa8e4c237010a14f429d86410eba1a3433f876b03de234c44780e911d1427621a84fe9e171684718c437082d2c7e3209178846f116422a845d0a1e02140be817b014214ec11b84b704fa3c5c3fc8e310482091429e853b02f6050c78b8b1f0a12310a58fc75d0a123c2c6e9850b0a1a14248138dcd163e439a813c59b1e4d3c2e3ae8f0b0b36142c2868caf204e2a4487350279e4e32b2785c0270c82142422e845901061e3c3c387891dda39144088daf04ce11cc04e80351e16122431b8435085d3c9e21b88749e2f1a8434d84fa9c6308dc25b827d010a05ec0be845d0ff2409a43ac02921391fe616e820919f112de8f391d2846f1174287850d010a05f40bd853d05b621347b289890ece0c3c14786410c8a33e41048e3081430a4481a8f17003208f467382db0ff2190413240858a1a143c22c80850522479c05091c91e4e1bc43ae900b10ea474a050c0851cfe142c28783f50dea095c10181fd0a9202f405081a123da1a3c25b839b01be00cc11b801ca3db1bd42a482570522479c8e9823723d947be2dc8432a3db142c28784b101be47ae019801ca3d31ec43c68082a3cf117422c869f0d3a18fa73fc2910a16143c22e8459047a08fc00c82dd041202c471c81e720161bd41d085490d1e33e473f869b0ec9479634782e8a3c709346c251e19b1e477e1238d9ca3bb13a43b551cb87ea1bd4174839a90eb1bb43458548813300dc04c4749878a0f0467346778d5e19dc36e882110e904162598cf8810b1424287808508ba1d242a486f10dea1bb480591cb23ba06fc1848313020a040467c91d3041209f400e824109f61d548e6820290633adc41851dd861e0f148e94749810a143c28484b30e9206fc18783c50782474a3a4c085096611641848313020e1d221f0c29f04160f828edc75d04c91d2667c85b91c6502163a48549096602128ebc4730911473e762848898771224015918a9447288c8e74b21843a2eea512c24b049230ea3aec45d08aa190430940858e9207f4287850d07ea26241fe83fb03f61154042864122f2096c2d491d305161904066845d08aa184c2a48459044e01243ae841b0ddd1d7602485af0b1e110c217474d80523ab420a45a988ba1164092c69f0d3a18e2042c74903fa0fd41fe83fb08ba1164092874d0b521d4431f8267051615240fe850f0a1a26241e681fb0a1211640428a25019a2c3c122875d054a1f4c7768e45102e32cc6d784730912027421a8035085d1d762848b2108ba1d72848c03700b92c3e22e8455012629de00a8240944b142422e8455212229dc63e8a25048a09041048b0719f128965128ddc94ef142422e8a77161e33e4104902784ca0902587cb21054a1f543c48e67150929de22e82450482082467c8a770492093461c4a77961e092c53b475d99f21d742cc4b2580a210ba55bc43d006e45ea042c1fd0a1e14344c481fb0a12117416e866f048209947c480850b56089c4228035156e10d4548917b167d2ade2e089e7967e10f452b45a983fa04943a6874908ba116431d8267051616a44f34a259eda399a4f6c025204d1dce205877293cf1d8434e81fd0a1e14341fa898907f611641728e33085610cc1f48435006a25a46cb91d7156d25a68bd8a908ebb12c420445a988ba116431d828b0e9a1d8434e85490a1e14341fa89890a12131c25884d107d210bc16e866f009209042d4824516b21d744b48b25148e277621c917e8ebb25a46cb474d88ba11643a6875d0c71049634f81fd07ea143c28689890e92474c2dc8cf905b215248e884e90c5a)))) (q (q (ReplayFast.packedGroup 6 0x379e732841e99ab14c480e882c98b7145426480dd09352f4e05c8bcb834e21ca58cc43f0d490fae1f582c693e31bcc30a49b3a366020249fc5090feb119c8954781804245223aec051215902fe232842080cf05d47cc4065a2fe1d7437b86870d0a1bb437d867d00ca019c05f8db10fea008c6f3893f18ca031c05d8e751ace3354087857107aa00dc0ec8781213124fe6f3802302ca01f43c48811091211bc23984711c063354704850909864744060804f0e3e43dc27d8d671632117c2b883d50a8624fa05fc0bf17ba26cc6fa40bf93e2031406480bf136633542398c651cea359c013913b00f927c65e987f5887e1872033c06522fe1d7437b86870df619f43fa806713e22f2c62d844908e611c45f58b8517e202ec0608287009e2dbc5d48e39031a06bc42d8b9698b700ac84e874716de031c5d4857107aa056c24388190f8a076408584fb09862faa5e5c9f1017e03240628deb02162f2c239910719d12f2e0158bcb186642743a34bcb8ae245ac1ea91cb03b127c60158bcb018a032405f89f080cf3a345ee806718b613da746cbdd1bd7110c27f47f58dee1fd46d84c5b898638523fac7f500ca1d7437b8c5b1a960f540ad810f0ae23cc2665c03708e6016c75f917c98b71fd4015806522fe1bdc343867d018e030462d8c0908e600dc63e848910263afc02d810b098613ea62dc02b22fe1bdc343867d0e8e1e2440891d719d21424244846f098613ec0f1855e8feb01943ae86f70df637ac7468d5f018e030462d8ccb08e600dc3fa84889d1b37ac02a802b021e15c48a48ccb017645ac77a848c80cb45fc3ae86f70d0e1a1437d867d086a187474680651d4210ec5e54ea18056031406480bf1bd627c66af857122d63a82032c67d0df61a1434386f70eba45fc21a861d1d1a10ec03283d5086e2f740648d7080cb19f437d86850d0e1bdc3ae917f086a1874746843b086e2f7406484ff220e35c403289f314460b0c4f849f38ae238524f8c9f3082227c2746c43509fe042c7468bd3087a37d2746cde7018a03246328df51cea359c1ea857103b23a3476c51d382ca05646af51d18a1211dc2ae51cd8062109a8a4c03708e6452402d477780761dda8e5cef9102a121a8e4c3bb03720c04201517f8dee45fa750cd9718b6332c03e84730f122044750517f8aee36fa761cec300f945ae0ac815b18b53bd640888190f121f1403e8c5b16de0f5408781d89d9720442464ea1886e121a73fc03708e63dec3c98a249ceb379c0ad8d669b8f051c8c34b23809e11ec2164b198662100a589c43f083d2a6621c8486949f0cc47508402946b11cc4d549b98b0a26324dac18f024d26ce23089b1805e109a4d6c789102226ae21b8488905711cc2434061886a01823aec6f70dda371a3a3c16500f91876230841e8b8311a40bd80908a730f2439344e1995a168465a44b788d205fc049423781aa009c8f4812c81f705f41ce40a1814226e44d883551369028605089b306be26b2050c35906ca26aa042c0fb0dea1bb425b80a10a7a1bc4042850d0a1e142422e82651cfe08dc27087f906260c3c0df81ff0236033225bc50f08ba116413e8645096e213431e44e19cea08f211bc6ed0dea1434287845d0eb226242d487f90481028607d86ed0dea1704286850f08ba11640508f65109a0c3c147863f0b7233e2050c0fb0dda17042708085096e0a2c050869f0c6e18b48b587688143021407d86ed096e0a4429e8b0f04ce13842fb86f1048a3e2429c80a10b82117411b810b08b21a8427b8435086600d43a3861d00be1e0c77682a316462c648bf8b128e8f28d48bd8a4e8c3b087457140fb89c20214286850f08aa11643a3853b1532135407d91e50c3a47b43ae81f5011a004400a8ce723a210ca3aec4e10e8e14ec07d850f0a1a2a648f2861d23da3bd425984b68c3b0fd441540fb8e8e02842e084e108ba03ec1fa876b0eca190434e862b096608de67c84090b3103ee54c874709c202842e080850a1a143c8f68ecb0c8218742d4868b23a61fe411b875d006603ea8b5c11507d13b2e270850f0a1a47b48f38ef323a2021422c874709aa13ac2154a99823a0212415c2570741028625880a10e8f15240bd8a98814313d42e0808508aa1bc437680a10062109c2d586630412163c07d87470a1e117422c91d3109a18fa07dc0ff01f600723a3c11d0eb9028637686f109ea1434287845d08aa11640508747084d028637686f10a1a143c22e8459002a028434f8e7523a608f4426882a9ceb09f414782651eca09023a3c5ab0412163c050c7470c7218ec42680a08e8f19143a382650c7e09041478f64953313d427080850a1a143c2a491e723da07b43b58ef50c823bca2e0c5c10cbe0b6c25b827d05ba117412084e108aa116421f84b121b613d4008803104ca10bc37891d08b83197c33785af0b81289621c802500b5279e014807e8b83197c16d84b704fa0c1c04285c1023639d2460c473013922b601b8ecb01391706042811b15ea1704445c437087a29222e0c5090a1e021427082dd08ba0b6c120865f096e09f430e829106120c140df811b111600d442288c104ca47340bd81ff0b8215243ac88ad11e9232654888c5806e29022e0c53909d647442e048c18cbe0bec16d817d2395222e04282db0cbe12dc30e829104ce042c57a88c1118a222c02d877d0ffa) (ReplayFast.packedGroup 6 0x1852022c0c900890f863978eb687bb09348d4431d863a0f82190c32107b911360a2844ca007052c8014e5988ba39623dec14b0f793efe03c8fbe8dbb218436e4e3788e638da8c2c469230908de0a68236a1ff11dc87f50f788ee43da2fac44f0be908be03a822ea3c7008c949474780561d1a870c02321c1477e12591e28b1b092c8ef40858b0e0212206c40d0b193f360158fcca5130964944528788d64a1a786c0b91e1947ee06391faa3df11e48f744f58b0e13d28d3c469234d28262408a08a15314448544597833e165a7dec1511f793e2e7c58416929311fc4a440bf806202fa8e6c465239916662f78598a3cb0cac8f252b988b61862923cec523ad1e86014840b05ae0b543b687710ff6050c3d08418812f00a41b9809704b2179c37e84670c36166c5798473086e28e651c8488a113119c9234fd781920fc41674f418a1e3ea251ccec5082d025e1b9846715ca025c0148af3155a10dc2879061161245b440887890e8d0dce94b8af8812f053451c9297081601dc16b82d30ee2461c01b87870f1239044088127012e4ae45a68b2908ce2cf47a083730ad2122a7a0c49d1e810dce8c38787252e2d3403b840b0ee200dc52a82d705a639040968501024e06343c787ed05a21514364837706e6422412383cd02163f5c58e52b9a52e4adc8838a50a56f11dc8634a39881601dc16b82d3029a1dc48c380370f0e3904093818f1472441c56b52b5848a166c30d52b38a1e05c42a5524b8e8e0594123924aa56306745074f4180520b5c1688f41230d4abe1dc8296a55b1bf402352ab8bce1bf430d52a988e64262953c437082e4a96762916ca547179c30c52a1886e45b28c6c345231a04e2898c24722614a7e1228f84a04305548c48ea720414a7613e90aca0430b5c16990208ee30b5c16a80290ee2461a749ce930c714a6e2c7883aa52f00a416b82d120da129494b508b8052422c83652998ad6122a94bc1671e833d043c54e8d9dea3a348c348638816218a733c24b1ccd4a5621c84888acb00c42b2529385ae0b44948c10f01d544c616982d102be44c2947c4d50ddd4a3628690e6a2630f441b7508985ae0b4401390889c8746c489841138a12434a023c50f02ee1532022c04500d6044c0364045808e0114721887900e14a2e128834104f208ea944c5e7068208fa943c263011d20b6416879120d94a167518fc0a507045c0375281a43e3b0491e4e9d808602f474e527f88ee117a93ec13b08b202ba93dd1cf20793e5601b8f94a1a3179c8684ee389863b8a93cc24b10ad49de21d9117843a445c71a5275806e10ec8a9527381762e82770c56d08720094252810f0f4f057477087850f4e43e2855c145215549c621e88e6a4df3bc475d852f089e17f2936c04f163143ae22f8f3d21d549ae267842ca4d3143c0b88efea4cf096c1d9526581822f2a931c5e704793e6e0178f9aa1b7118486d5261900a1e147c0406788d2019a805c1372015497e01884b1017d13e626184f8a4bb11cc8985117a22e201292dc16702ca2f1a36ec7270fc20ef41ce46b38d661b7292cc17d249d495e1e38726a4ab11cc8e1d1c31f693ade35783ab0fba3adc387462588ea1892929c6e30ec949462cd849d0831493e37a854aa49b0ca4741403d807a00fc3b7522b8776100a07bc0f724550b96196868305c9492e1bb87eb8fd61e32915c0f52456112404d52498c8e1bcc30c52478dfa1862844d08901d53c360cd816d1e1a023400b8453015d49161548e690101490e10a8296a48319fc356523f871a101288ec09f223a0a9291ec161010148ee151831d054948e612b84b6a46f05d40495235848e05ac0405233868a06bc09e4aa788e600dc10e8aa6a307143c8c152318df619ca507c50f02ee283a917c84d0ac148b62b591eca457035c07a81288eef00e43bb5229809e00728f8ce4523e1489e2399220a44b3cac8ba52239c8a203c910c43d0911487e2b6848a9c93057472442e386560b8a90ec48d2437204c75f810f00bd4866905848c9e3b11dc78e46258c4a027290bc4c323a13f8e0648fe286970d2c11d5215850e02ec386521388ae09027a5cf4b0a6148460fc84f103fd3b4e1298ed2a283450402d520f806e00842448811101e204c3c48e451d7e3ed404d805b0286063408581fca41b00dc8a9520ba19a2042312c79b109e1892904c019042610ba903c049085d481611d9203803604fa900c10b0ad208028ffc43d225f11cc01b8489225e0172553c43d091244bc55351fd8282006c11d4cc987e233228fdc17904ba022a7c3c46902ea3e1a8fcc32905c547de12b8179011547d60b18f289cf311f473c51f39cc202028f6d19520d907860f881e110e547a605a81e90161479e0d384c3016a10cc2b0826723b716d4385862684231224108848ca39711c4702515988aa45628d9c02f084946a636b85dd0e2145fe238917da07a3b148b2516b871e1c1289dc481009e16e4217512b828621d2889c471091542b61a2823e90ef21dc3875099886e473c7854ed3817609ec84c808f0022005476980b0a13309ec229845710a2444a80ec46b04c602427d8c3d105513e66282814b02513cd601684651f353cc601284390829378679a8de123513bd601484148c0b119c22e86050a993a86125807e9d1b050c7d84e7584963162704c8031da217ea6f5c65b0971)) (q (ReplayFast.packedGroup 6 0x3e0291bc5052389478e20784090c9a168447a518d8ada37628b0c64d11e944c601584a5166d448e38b857d0ed144560218f6892eb0a8414e89749ebf09247af50d1835e30c285ec02b2131424e0158416a0e3086485e50678086419405b802d108a4422832d10718853f460c68fd0a0ab0a547434de19bc22bce23d8af2a08b052c012810f01aa41127b9c2491ee53de623f81af1ef205027f2c1451fc93cfe2828f3ea043099c3864de19bc2405e21b8af48f7f07643df85349f4717748b04f4188d205fc12b90929e7f052c2974f2788d248da783c0790a0a487c762d1c5101d2c3e2bb84690a1205fc2a3409384ae0d140b99191161e3c1c0494e9b8a1e04f26f0c47b086e3784718c43b1769378621b8435187e010c05b802d1bc126f64df84cf137936061ec82a89ab711a47a04cfb820a151c37d8cf8820b152c0828548975b057c0eb4b4d8ade0f540eb4b29829a05640b38cfa964f012c88a4b1b82be2b5258ac3f107412c3622a845d0c312be6060804f10e606847d14af38d3e1a84027843295cb066c09e4ad788ce1854302861a95ab059c0b28d5a959714145ca4ac5a07a3cfc8064ac388e2388a556c56b17dd2a8e12f86fd0c292a76942903c951f00a451fd123091128b65d6856b174921a62f390648f6f154c2ad84fa8f4315ac6c047718d3e10ca36cc25f2111195623390708ca746ec5f1437788ce184c22e854486e7114c95c436f88e21212178c64708fe0a1c2f08f1485db141469542d38bce09ec11f42d18bce09ec856419585be0b6c09f41279a8e055467a40978ae23892020c097151e1edc5168041048a00a403f878f0fda049c57286c905a60b4496b412780820914014807f05ae1e1c720878f0fda0dcc233851d012e0bc432a82ed0ca60b4c16885f30ee2070451f8ae506ee0dbc1e986d910d21ed43d08aad032a049a3d0c1710f4128fe0b28ae4945b01041b9825515a91fae2f386128ee30104122802900fe1e3c3f687708f6f0964020c09700824a5c54e92b715451e8628790008ee32b948988ac4825b099c153404195e604b4020859b147e1e842cd8b0d15aa2c6c21b9292825b04b457943718a324152096c371025a119c37e817d1d8e2bfa096c12d06e3010451f802906e21fac2cd8a3f0ee21e8621b8029082e20143c8807f048e2b923b8c59b161a2b2c0af8f2686e30dc40208af30b3600a43d08771086e00a403e81430b361bf423384170ffe204c24685690a961424556814715ad1e862cd86fd08ce00a403a81770a1e011c3d0854b093a00d42b484190ffe204c24684350bce283c85680ab24d50dc60208af30b3600a41b887718f161ffc718437195f246ac5624041947e01043db8ad508ce00a458a8a2d048e01fc3c787ed0ee2091c16982d10d921bc41bb837102a60f4c5614a2d88ce28b42f3861b0dee1fe476d847f16511fe628687f9163b090480b823c962b28fc3db90d10a1e119c2f38edb0c3612048334ad5963a2aee23f90c68fd72c546cb87eb15991ede5a68041147e2b5494b81c1012e0bc416b865505da194c16982d10be600a4593824700fe1e3c3c387ed1c823a6c55d8153024e0ddc1b783d3032a1b6441087b69d3700a4205807505aa0b5c593824700fe1e1c3b680350f1e1fb416982d1033605941bb86c9258a349c05a8f4714a12d3651f804125a91ee621b848c80831ee40204b37882a2ad6762848c808301040968b372042463455a412da31a4a5c16b82d300522aec0a6807d0f0e1e247208811024e04b40c684490a02122c5a6856908fe3a6a8c6c16f03362d5e2f3918c96ab006c09c4ad5a52e2c6a020c0410f73119c95547718bce186a020d0d100824b42177c45508ba186a020d29705ae0b4c014840b00ea2b540208abb258201f43b887870f1200d45a68e41102204b42248489032f10d43524041947e2c6c091809705e20bbc1768029081601d40ac807d0ee21e2c3c687890f463be440891e300822d5c32092a116a901062b883d903ae065c02087b8a1a328fc30a86c925a6434494b924aa5ab4a5c96a524b85a60b440148b2724962c6a96bc16506ed4b560148b2716362b543f5c24722621fac03f52d3a52e185437e8af8a5a34a5c59b52cfa54220443c48746947f28fc04b8a8ea59b15a4965d19500f94b262608672a58f11fc0d380b2a58b114c22d861aa58715c490c52bf8cb2199c2d7502d9dae40b295dc4ab0a992c263508107062928fe7d68a3f0c8600a40608ac502b201f43c4881116124a845794a3f8bce09ec11e8207257628fc8d4c2c905960cbc1154a3f81822b1451f85e704f608f41048019047e0b4420792bf058e4b0c2d786590d0a1a3430c845308ce46a2961c2d10c2e185422984670d7a0b9c8d452bf818228fc2f3827b047a081c1048019047e4aec168840f00f608ac19492bf0b5e1a1430c846703164b0c49a52bf85a2185c30a845308ce1af48d4c0b52586261c49a4a3f8bce09ec11e8019147e46a40584a3f81822b14060827b0bce42b411f92bb257e166c51f52bf85a2185c30a846725824afa961c15f02c22c9a51fcaf3147e2b145568439028e21d2960c161028e2aea83bc5e720ee090295fc387070224d295ec4670dfa05f476351a988a646a295dc097151e42ee23d90baa52705ac43a51a98bce09ec30c823f06fa0b2a75bc59b0d92) (q (ReplayFast.packedGroup 6 0x3c647ae47dd9d823ed23bbc471147d0f3e0a981471abd04b6418812d1b110a862c48766825b2c8409680291d421e2c3ff883125ba0a8471a80291d421e3c768824b009e4b9414883d717bd0a8696e8831025a00a403d80d30542092c750878f1da20f3c1ebc5dd1cc50f3e096802910624b7403d80d305423a843c587ff1c6a013c7758bde85432f746b88b47168621cc0c68029021e056476c878b0f1a3afc3d18ef903a60f5c1e883cf1e8e0a8402c80070eee03b407587dd09520b827a3cf470e194bae0b8850f15c94ba60b386cf0e214b9e1c781fc81c7038c02d52e599762f6a971c0291a5e16840a690c4a5bf433c42387911d4138ee71d8e86a5bb20c494bd1071b5d44b61ec81d89cd715f48964d918a1e0502084c4c502112c866d88831886e2c82387c70f106215ca68bce6b1d41111e238844696432c8468b8d8f252e4b746c8812d164244c46c752dd890238d43ff8813091a15a496e8d8ca52f4a5c5908bae9a2f04b494b8b2100f6034c96f8ea510e64b8c2388d571bbe06bc68b8147213d4b8e0969297164201ec069913125bd4b862da8622a5bf3a946aa8f0d1bc52c86096927916414b7602792dc9b8b05f42a44b21825a4a5c96f92e3177637148b688110ffa3bd4014878900fa204c75f8b2125c14b8e0278291197636fa970c0e700bd4b760d384c325ba32ea96fc12d252e01ec0698ea51b8a3c346a55297a52e4a968838d8ca52f04b493c91e3a20e36fa898c02921313c36905916c9dc715c42464def85b60b7467349ad935a01fa693c47b1a4d21268f18f0c907315ec2848848864b3b44867412d825a20e405c8873025a069c1928dae997711fc0d380b4937305bc22e813c907330fc192c43706491f8e2ee87e2888f17743114325825a0c9441c91311dc602e4223801123c644fc2058dc11a1611c42ee916d00f2204440784510ffa434c2808f311b6e12744dc4447a2623b8c05c91f71e1a32ec94b916d09122f4c6f78d390dae055c2235297a36232ee9558cbb1b7549f681e8829210148de7789080a26302e48988011227e36fa8f1c011002602e40cd816d24f944c6771913117a646bc7155131997636e2840c505094a05442974b0f907e121241cc12d064a2c3c6c788390172478a7fdc5a1081223d241cc839175d2c3e05c8ee321023fec587847117a62fb288bc47117d942065dd8ffb805a110c74e4ee381723a92587cb0f002244fc5dc4b0f8172102c7868cbb23ee3fec7718bc917da2e545f18249161d3b8e05c808f08a647dc78681a70afe44fc00c8ee29ff7102c1228bb7177a2e345d88b0f80f214145874ee3811e115422b856304821b0c58e4de18d421a742b04b5184924a5a42fc0b91dd520e605c9080864b10dc1928c388fbf15ac24646d5834e1a4e1488e86864b3784012812d16a20c9401a9116864b04b46f08ee316a20094952846f08e20c9463f84c3246d0c962258ffb0efa204441c848d226215ac0128e350b4208744ee88031002176402e805f04923b443d28325000e17ec36a852b0a4e1a4c42f87df05c203c2898d13118e94a966f0812d25722d42640c6d702ae14c25a8c04f254a11bc2388c8116a231f2952cc7d08fe069c2bf80b50986158421989ab0c6e205c640884f23cd3b8e0968ee3188544c623f8b509bc3378409692a522622daa96ec4330c6e1582898d03d0ffe204c898916d16da15a42b58b71034e2dcc38b92db89861582960c19b00e54a960968de11dc62db28b0c3a104660e6a833d0830c99378662285a1081e102409680bd2106458225dc69b09f904b66f09067025a12ec6c452978dae1802949c5dd1d554a161e98d74a4c31b242a4524b9ff61df225dc4bb1a8943f60ad80ec89772ed49308db08947128c24f84ba9f470094087903d094a057487e4977a07a25dc8224b0f8dae3e8a31fc3bd0e4d04b68338de1258204b4587863f1b2311c46c8463f8c7e04b495c8baea44b11c47214b0f825a2c3c6c64ed590223b52587cb0f0c7e04b469f804f004a4b6c2d084170ffe204c76a8d8aa3eb1bb49124b0f825a2eba31fc12d1b1d071e2de8432825b2c3c09681c723ea351c31f91af1a9918fe240840f045210242d0821d10aa26642da85ed052219446a487170c7d47d658781c7025a00948fa92971a9947d6234804f21ee35220e3cd4b025b2c3c925812d009e11ec9428ed5252636da096c12d1daa36e2096c0251b7215b410e88131d7e205c776805f00ba001c8fa818d038e04b28fac8190f8a20443d691f51f3236740498d0ca4972c3c9259261821e498471a524b961e492c234916d009e4a9296dc46921ed4a966e290f71b7d3ec61248fb0a46f168410e8483886616d4241412d825a3a1a25fc4bf201d2c3e5878b9ca35f4a9481e50d380f248da587cbbb161e45b42468ed517722ef42b48571176e14248d78bbe961f00ac4088ebb0ffa105481e849d176e11a496d8bbd0bba2c3c5d882490bfe434c5dc52db88d212047888bb8961f2c3c5dc52d7809e4b5a96cc02b1d554b5e2618432a5ab092436b92d38bba17fa869c5090d92434a968c2490dae3f3e0b18fcea1ef43dc8ba40e381c61db2960cc4520ce2d8c96092ab188d4b0683380d31d494ae60129098a557009494bc47121314a4e2618433043a16d442a52859ff62042935c4712179492e4098ebf021e) (ReplayFast.packedGroup 6 0x46fc9958616a40340f44008e5f0f4a129456280d52102063490080eca683105c20a8ad78b36127456b533fa15219ca99ec26704324cda99dc18f013d48161a29204a67306345074f3981ce105207dc50f02fa0d1407d813f0dd21bec00d80dd1e720902995c5e726553e5e7cb8b1ca66f0b1c0fb82c8955b2ab45f1533584aa186264dc16102d6326a27cc57f09f127c612f89f0a66711742a6533188e233aa997c20704854cb63698534850b0494142532b868a186437c9076a653051c69a53278b3621a2992cd7902aa33fa991c18f1f314a2613c9288956b2ad420b53218ae22fa298fc1c5039a371298ec46710d14c6e37e84670c354c6619e839c97172e2c5d2531784ce086416353159c8a3bea989c6fd15ad4c469548caa850b0c5414082cd077a18f2140c28105094c0e9818856a61f11fc0d780aea60700a42d08417100a1e4476c805b26063512142c28506294c368258daca617497476091aaa30705dc8c15203868a42b411d845d24054c2613e8ce6a60f15f480753058e2e3ba2276c07f0f1220443c38e4508e613b47bd81c910553ba613e8ee8a6070934122805b005216846a08875254e35342f6929d029a33d27c2c27b1d0d1b0e3618f84a1430fcc16341c388e6204440788130f12391475f8fb51ef6070c85053018a2a15f47d352ff8b6a3c7297ec0fd024123be38588db0e6a1cdc47752fb8b0a12e297cc43b17c14bde0b781f88d870a1c673883504a21b0c1a852f585b60b7412152ed850e030438652c784f60b2a8aed2ed0c9144fe06092c7050615fc0d38de1227e013423f9143205a0fdc8ae52f3909e4bbe40b916c80b73ebc02d52ed980200647c24ea39f823a8c7e652e3833e3e9a8a0c6cf25a53fd62dc85989f3f09447c24325864a1e3a02dc05b086e10ec94b8bb49f1f012400a806a9f17397c2994f67809210c2762c6e90df633e433984ab09823e9424d801708590e061c082409d57161408d80c9199113363ae84cd086538c64a0873b12ad1dce2b5927c80bb17742fd405b80ba1dcc02d885681c305946cb405ba3ba093402d83f11b2d016e8ee824d1b2e016c8ee85a1048a21d407085ed029a4a7468340e18be6103c20485f30c9223d202dc02923ba168420b88050f0a1fec12682450be601d420580c910ea365c5da8167029a00dc8508dad1a0e038402d83450eda0ad47fa86489b8b00dc8a0405b8b0a016a3b9ccaf0be6103c2708dc50be6103c2708e310ee53a3611b8c949c6317cc20784e1048a00a420b87ff102621d48b6814d196e321c2f6929c9b8b1dcc66fc24d19552dfe762916c962b16146e24a9f8ad220aa54ec2d905b60e5a3b1c47323ae1e7404f45d9889e14b2295c6d111f514962ee86d102ca1c4228fc165010513b66348f7f21410dbe13382c480bb01742928437252d046634d869d0ed1017629280c9005201d4205805d0c8a04641b78245049a47742d08db31b2e105c2ee847510061fec3bc8ed10bf61b242768dad0a0a36bc7a28d0689db161c664817d09da13d21b7c3fd005247742d084171f16200c40285dd1da21e4430080830d92050c0b28d9704a20e741a292e2823301743228525019217cc0148075081e102c270841710061fec3ff8ed110260464122824d196e32bc65585dd0a3e0dbc2fd8cb10ad21b24664817d0a9213b68f28b14823300a42f9840f09c2105c3ff8813100a1e4402e86450a4a03241fe8f8b0106112c2ee814319be12142b48f9e80d311cc51f405d8a4a03241fe802900ba215c12282cf0596086413391dd0b42105c13e88031b663b4442787750bba11d47c785fb0bb21c2c36486a30ec5017629280c907fa17cc014840f09c2105c40187ff1da21dd4409805d048a0b3c1658caf043209f465b836f0ad24bb202ec0290be6103c2708417100a1e4429280c907fa020c02e80690b0e2a7466d40698286080c54e816519b6365c37a84ec80bb00a42f9840f09c2105c40287910106050c3ff881310063b44204852501920ff47558601140e112c36484850ad214ac10181ff00ba1d9c034811909da0f2454f82cc8a4b3a345bf8e310b424bbc3228bb50052105c402879110063b443fd8075081600dc6348875048a09346d98f670bba11d46d687790a4a17ea977cbb50052168420b88050f220ff4634824500b616046d74f45833e05bc1a28f1a80bb4bbc101405b8b4200a420b88050f0a1fec722803700b6427c02e810b028608640fe8f45058d13b62768548a5e31d743524b7f9d1a2dfc8258e8d16fe215c126824507fa427c6cb8cdb02861bd41ce83451e8d4bbe07e81fea5db17742ec85fb0d461b243b552e58bba3e325bfc43b16fd13b6276876a9d1b00a49548e8ca3bb00a495448bd86ca22f2746c5f30052103c21b84e1082e1ffc4098e8d0be6103c2708409086e0ff432292dd0b0e1dcc1268cab140e13d437a91dca5bb10dc8258cb0863b043418e451f8bba0dbc28f91c4a3170dc40a05007806a1a92802c49d1f67462c24443dd82d60f727b3c58707fa365c6d9817d0dea13d458a8475093a479420a900703f93d760c690049e8f05346464f45831a099c04c4e8da2da32da550c7890ffa3a3254fca9f15423eca78ccfa90c7a45d42868f449d3312cc74c4e6382c2357e3678f66968f1a5434b86209687143c0bb854a964312945f348318486))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc24380fb115610fc59a4195955e221c3bd84730cde0c1c1828309032a050c76c87870f12391440888c5126e13b449e8035148e06f4099890914a6130c35290ff0aee403c21a8ee314bd291e487921f14a524f616d82df275d13b6010843d09d9231652d9255031a231249bc24508e6093449e8177126e4dd4529493788e60b7416d8936927b0b7416d8a47126f3bec133823a921f0b6c16f8d90918b0b6c16f8ac11e022d62443d10716011dee536890b0ef611cc44388c51c8a0b7416d82df013602740c682671e0a0502443c88714da243c49b877b1c8a11cc16e82db146e00dc04e8267030a097411d4937832a2af451b89371dc22aca49bcabd158219ac32f82db05b239dc2b2825d05761c1c55886d702c624f449b835512851dee487877b101e4f144848a53279300dc9e3c43d22a54f164858a6c957f0ecc73b825d0309243e5368887060a0c249d981b527662afc486c5090aee3e9a443c887031e11cc06a8afb1f321ec440a921e921700b47f5490988e6487a482c473031e3dec722880f243d221e1828309024606d45368469278a063c48290d505f60c2409093c7110d24160a2818f05f60c240628121018a0b6c16c8905010e243c520810f121a24241ad890a921f031416e82db148e08ec08782b5121d241648293c7821e29029e2c2dd05b60b648d3817f04ba0e5c159823aa613203c8894a8385ba0b6c984486b8ad221ac54153c3a7822b8288dc18d05b60b7c53381410a2a2a0a0cac30506120b6c16f8139223606529d7c09b275e295a9e0c2dd05b609548cd53bb84ce339a8f5d1eb009e2c6458051eba77647ac57053bf8c2a1b2429851eba1760b7416f804f23d52cd633783070ad215c459a84c3201e43fa9dec46720c14eee7698ae0a77302ec43953b7850e12042f086430c754ed621e8a2e9d87009c7614feb85ba0b7c7f553b382ea4e927bcc5151ef14ec60219366a75f0634780493992860d7c49c53ad82ee4e929d5c04926cd226616d82d91132225c1aa889aa753098c76e53a781aa400a9d2c50f03294e86043818aa73f402c7435397886e2f42002c005001647129b4c439260548ce2cd849d08493f460b1936885570aac7434b67835e3e12329d23310e518765b3804f16323f449cb8b670c3a42ec5b1461d887e11c485d802726ea18743295233856a3a1a4e3c5152465187623d843f138e131c027842f0be6187c23084b12742187408590311cca163c2d5830b1d0e19fc34281b909fe143c2b4854d2226050c8934fd1809e2d9c58c8b67272e4e74087804f08f642ec21f842f0b6a4e849cf8fd12747057463a53a1809e11ec21f842f0b6a271c26385f30c3e1184258861d206239942c785ab05fe0c2c743867f0d0a04840dc84ff0a1e15a42a681431fa3444c40b88190f8a213c0ea8fd1088d4e7e2b68c748f571eac8065397809e2d9c58c8daea72b152c267854ca4d716542df4b67a1764e549cb926b16ce3b640278789102245b40cb8bd0a73b10f47865397a72e4e54238939d0bba11c421e916d1022204c75f915300160014228850110321f1440b884f009e11ec63184c3086616d4223862104ce1c2c743855d031a15a42bb8e4918c14e7676c939b8f124e664089220a72f4aac9cad0bb1b422ed461f939388764c0a9c8c27b04a248129a2c4c126894e3e7399036a71b15a4892538b80421dda869d0d3101d1d0e36983d50e854e260a38d1ea70f11642a652efa19e3b4497743f987f21daa9c2c49d017d4d1606e9344a707408c2105381835e02d29bfc159230d449628a81af22494dee323937aa6fb1b2429a43778b061bc4233837722a2184a5a1c46716854a36285928ca6f71bc430a4851883e109422b88509e6f11fc0d78f36a6f309ec128834504754dde2f3906a9dfb0d14856823b08b63bf29bac56d23d94dce19e81409e6f09ec12883451e6e02d2876c46b21d90b4612f82d0a6e314140a58d5ea68f1b449a3536f8d9e01729b6c25121594dae1a2818aa6d31b5c29a52058a1e05dc90246898d120baa74ec02f088a3a729b3c02f10890b4e12a82d2a6cb15c42455363902245b29b0cec122d94d7e017844526bd41d622d845320e94d7e08b806aa6bb19a4380535b849a36529acc83f219d14862908412964f11fc593535784f6416a9aac56d18614d4e2388c7ea49b49341cc4c1585c601c2607cc0f02b63052994c1612651049e0b08126a5ef066c97b535187fa161c101534f8dfa119c9a74ad780521e243fe807d082e10540a18ad6a69f011c2718b42912b060c44a534d9d060e62918c10708652d0e37e8b4285930b2416283f30c911ba63749230812f15b404b534b8ade3832663d19500fd326e64d8c9f02be331a5c5cb8b02c2051c5c94d1b82ca05345c743cf879e346c0af8cfea6934a845f8534787aa0dd2583d11b027d03ee9a380fb260636c4014806881f74c0c014934701f62c1c0ac93031a954d16255849a81f74d1c01480fb00fa1e244089303268903ee07d81652606367482593031d5636e29a3d30319692a7623a8dc481f74c0c65a80fb177600dc8268d4a81f74c0c07d8d9d153a1d1a07dd303005203ec583c07d153b1e24408934481f70fc4981824502862a74583904b029a36e407d8d0c869709e41a54e0b831e382c7cc5129805244a29a2d1d71b614d0e1bd8140a657) (ReplayFast.packedGroup 6 0x1c8a88ed1df23c1227e252889ea237092c6dc50cd9cf64334860c7352181433639689fca1831cec515432187560c8281dc5a118891aee15886ba9fd3014c9354fc9a19a1e5231ac635042a49aa7e3c2570ac93a9e013904f1d4e41ea797c4c10a353c162cd91cc9e030f540ec40e38046038a73ad0e713c939c6586854a9cc7142425890c09c6f16e47f64e0b809237be2c7842e8bdf00bc73784210d1617ba6c8cfc91e39303e2c7902296b304b40664b358b3618524b6c5e508b601247cd896d091e10b2597c01120752c7e0c58f1a960b145493f4b0184c612da57cc7ad1c8a382a56cc043261d2b1e014840b00ea14143bc8787121d2b062f385ef8bde16aa55ecb190022436a559c0210f12243a558c1af0ac52abe3218a8b88fa4c12540c08f002a2c7253ac5811f8d1bae288851308ba11f438b8641163e185c31c86eb222129a62b6921f10223bc475d92d094cf098c3798b1e94bf092c91e878f0f1a3b4472f8fe9089e398a52bcf231fda3e6a523c1551f6923ce010808281ff03f407f80ae8a9f23bc47944e989d2153a51dc3fd1b3d25b68738f22927311848ba493781620f14057493388ce1bc458f492788f62be2487c15500f923de2b7912c892f031c8d34103892e040c06f48d781462caa16fca910146072c02d82dd05b60b7c23991d71022203c3c48e4515da235c8bd809b04ce063497a823b08ba0914128814101022b9c0a98aae91af00d49b388c88ef7013c23d842e8397072c3bd8aec90cf11cc77d477b90ce2c145208439004a24dc5368927147e01a4238877b152123360bc901c8f3b10e48b6879d1fb5219e5828feb003e23345488867124e235603f8789102228d2468c5e108ce45d2466c0a3210a2c02444d0bb02590f8616d82d904ba0f820e5cb051112072c52093c1126e2b845538a6c8397072c7f548899522072c435c2dd05be48a2433c93714d9072e0e588af16090f861f883968397072c0188a6c83970f840e58b0515222b9c23981651f6a1e1c7228efb108b099c314c5e725e918461338dee87c300bc52043078ba201a2151c2db05be066c0b781388397004423d843f085e183433240a3860e028c5824129821e2222051c12905320c1c0e5812d01464ec457640a38252184412580a3026739c440840a3814604a414c80d30c220c1c0e5812d10d645b42468489042211bc225824b060a0c24027870d10e62114133801f00fe39d43c78ed11dda17f491d82a5054619e4585886707c210cc466862908be155c56c81b909be07440e78133110923362e288f687c30b6c16c862d0c6e235c46988fd06aa0f82433c04f10ce10ba435c0a302520a6406986110496072c21a804f0e1a11ec217884504ce16d400f807f0f1e213c223877b8c1a2c2a308c0a314d9183616e82db20dd072e54881cb04ce04a416e82db0ef5072e0948299127a091430681cb1516184443548999022203c3c48e451c6d21ae8bd800100d118460e58ad9220e10f451d41cb82520a6449e82450c1a2a4423986111c6e027c3c787891dda204415281cb091518463ca879b1c8a1e24776880f01020a940e7848a8c1b04a414c893d048a028c182830914d2298c2398611223a027c1e88e4514ea203c90f848b15021834435461194c6063c88d460da75a06d21f0c3e105c10c1e457830687ff3cbc0eb4307860e2b9a1aecf6d01010c1e0948ac707a21f4c16e85e705b6090c14c830505f60ffc051830706ba0294306861111320604487818a91330b6c16c89391265184616d82df0286057c0a4813914cd1836051812905320c1417d83ff0bce1f4c56383d1060e0d7416e82db0486029423d82df0c1a184422f896d027225040af8149181d0d7623d82db05b2233446888d510e618441ae845f113214f40998186860f1f4c16e85e705b6090c18282fb07fe0c1c16c80cf052e233446888d508f218441ae8ea9113225b629e818a924f09143e948b18ada00ac72184a50892465a457c2590fa70b7416d919a8147242c051477b84da339c58540a38ef6095c051477b8ef6028e0948299014624f23bdc1290ef6290414c830505f60ffc1838225048a2b9c10e82db05b222bc4588355124d1dee094829901a2028e49b81290532028c0968aec814704a414c87d30ef6095c0518043127b0c1c18282dd05b608ec12085ed052d233616d82d911a223541af88e08fa704a45638299060a0bec1ff87d315ce242c09485ed0532028c11a8b0b02520f4414c893d01a223341368a90927b013c3bd40a38ef60b7416d83b30476028c06847d3926e04a45638ae705ba0b6c12182670ef600d45828f5f0fa6391402788c1152124de16e82db2339249e16d82d912da249c04388b2921316ac4f248c5889e14ca094cae123d62b1c9e18128915710dc07d477b80622112094c129152113b62b69112832b008421e8a3e825311cc3bd8195031e051c09488ab09da3b62455c24505ba0b6c024823b26ce099c576809f1c8e461a443c8112326203a094c3050612065409181b50ef6051c0c7847301021e1c3c48e451c82204404d8007025214042768887090e03ec2b493ab1f4e2cba443c77b032a051c0408473031e1e1c722809b006a10d43528b0089db06540c7877b028e1e1c72084731c8a026c00381290a0200d43c4881124aa0c141848123036a01ec0658a57032e)) (q (ReplayFast.packedGroup 6 0x4a4a484c90b10ee072c3188a45121229cc2cd92ee94e740945364909839617cc337865f086a24249da4a45a8720b7a485d3ab121621dc0e585dd014618c45228aec94c7072c2ee80a3148b016c96c48778c1a2c2a192c32518d11ad613684751fe500f621c912e800b11c42ee883d10122d1c42387db1c8a09b448b8e53054a48ec1d58005007a1ad443b46318c1a2bd40e585f30c9918363188a4115ea183416e82db14e518c648586309133028c57a460d8c1a2a42318c60d15222bd45228a6d11320b7416d91d7086a339c3168631240d226616e82db27762262522c60d05ba0b6c5228a7d145e298c539d3bb156d29165228a730c2239b45264a738c1a29145208aa7152129163068b1115062c5c5498a73148a50ee2398194a87310f45204b11a8722d143068a83162e2a4c539847322624eac58854398be6190c0e58b16a86f072c57a5435897210a249ec60d12794b6653c843725b125a60bc8e76919323244b45433804228faa18c83f091549863c78ead1da212749308600a167169c859542f8872332a756c0291d5a10624cec94d133a255aa16cac1047d3ffe15f8fff080d2aae0a68159155550ae4cd9088a7134e246304e8f96523a3c60d8145185d4ca660b815118c1248e0a58922871705741c54dc588e610e46e24e8f82ba3a3a609c151182524b6252892ca64b4ca4992542981a62224067542788e642f2a12c0550241373e0968dcea237446c6205423805a12daa10c02d1db94e269c48d62a83f05440a68c7aa83b35dc63a81471a652a3e23184268e1f370c6e08db71b4a45fc6d746af88722a3a1dac6af076a1c3aa0dc0430159229645388a90e5a22924afc7390e5e257a9c3c01b04854cce2398a689eef143c2a24d3588a64e1a1e7c3cf1b3933fe69a8d9d02c6055c67f4d359b3a35e40a48d3499ef2e4c5b58153178d28866c2816b02ae304a2b1c45308aa158a4b0cf771b35254e3998960929f253c4a8872d12a5071e0298479038d267639c89588b9b057c0a98cf6879f0f3c2e6499b88ae4cca3e7c7cf1b2d265e7b3842d08f2084a2e9c69b0d3a1d82195c32b0241173660f81491865172e39689948b87172c2e185d10b9a26722e5c5d30b8e172c4cd45d3932e174c5104b07960e04e2a0cc43726150136026827f0159505e2ee822ea70b4e14123824d1bb94e16627824918f946de21a938490cb02dc43245eb8236012422191b6838700840e145558aaa18e210bc42b085a163c10b8673206214642f58fa8a82b11cca01c4a52805504e79e90faa37b01dc7228779013614048de4ed59daa46aa83fc02520fe31a27a1d14d02c23d0aa08c0151fed503e01680b7011d503613e8f588d7f1afc390540b88ce1424378893f0a9612740a18862965f11dc58c843f165e5026029926b1e39501e25291b49cb7120472d512d82a244b2a02c6f10a91500e21c91cf1e613e462bb850909861a947d391d100a206ea035c11b1fc6088c110806b0352068c58484bb10f101ae7f1811b019237841008f9107ca01ac0848878a803179c11f53ff8d8a2c729fecd8b043a2eda2d9c6590b65276e4ed835513ed39f633686670a350b3673e82cca7f7352c2d08d42a7f30c2c17e8224a7ef00dc93bc02524ed42ce88790b2a7eb443c8ac53f388e62be492e53f18ada3d2c92e53ef88ee3c42108c789102208429f6c5e108fa41aa9f5c56d1ab94fa62f68938a21302dc88453e788c63e6a9f2c00121314c268e29308a6b31e2483d52e382ce3b0a87ec57f0a2a4b8a866c47326e9430638288f09c974d648894e3988763e8a4e6c4b30225272600d8140852b0a5471c44918926124409f462f8abe1584289862e875f0ebc725474b8e9618ba1b6c36d06c22722418c10f21f90d8e1a7883086af0d5c1b38363139939ee8668e7b218227fa036c049088200bc808806d09aa4f6694d8f66a78711ac9e14cbb809e1c3465d80d2a76300bc220804900dd41662c49058a19b1c2c866507b804e41ea884c86b22112d5e12c8b568f4315b43d0492795e6249a58dc3531635245e23a8916a68b15ec9ec43e182f20f82533c46b14cd145e28b934490cb4ec443249f18c8e27c241cc1a9107146762f6919c959f028c5674b4583962d12007c151001d479e23b91e6845b01e411650f9804643e287dc45d21f54f8e35f845ea7c310ec07d53df806e27b29eec19b018221ca9edc03121b539e628a81af1cf14f66284898ca7af063c9eac473006e44d454c4a0985262824816505987f641629e9c15508ea063c7df8787229600040019002a38326cc3c78789093a3b4440891c085430ff41504fe79e4646cc2298fe69c8711cc21b8e4295f3204457c880ea4df487c93788109247063c49153d184b6186a76ac7891da91e9e011810f093a15b43d353cf8f12204491353cd88e64ae29e5c43920954f163c48811254148062409200a787096c2f3808f08be00548058240a75f3e5c30d5063887e418a9d6c66d0b553a4e31c8e931ee94c3e0a18534a60b133c591529d87b2367a93fc4ad084148a621a904aa4033bac2f682910032117c059900b19cd442e23a910a9ec33d843cc51eb821e3e0621d8f80a3c318b4732519d84a24a728cdc02f088a01aa290c5a10bba102c75d87fd08a2148402e519388e64264000917aa25b00ac9004ff980263fe2317c62f078e) (q (ReplayFast.packedGroup 6 0x33d45498d3da57a342a691c811048a2b5a549c159029a33d42c28d3d029a009c0ac8cf51e0a050c5498d231a1e34549548c889a47009c0a6824b1a4632445318f3101ce332a549c05500f63c14066807f0f122a4c645885719213c160968d0f1a46092c9c58d250daa348269ec159029a33d4013814304a23c1469e86f51e2a10f41f8858522ba03ec6458f2788e600dc66591d70216203c7ae81fc9e2b3c141f8843d1e2a03049634f1581f6322c01b917b262e44ba69ecf05087a34f497680fb1a0934f668293031a7a11c48028b149e0b119c12f86fd257a39c421e8d3922da204456b8d209ce3190c8bc460f86020bf40de46078c0e183c22f4e438dfa50aa6f6d10f27d937160128a389b23200472f88031da205a436b8533168b113c2fd4b29840e0a249314b1784b6179c240829124c608fc00c80b52016252a588c0b911992c2e06a8505094a40f43fd88011c821e9472f919e95f705cc12e856495db1ae46f6420d841a08f2574c3bb03792b9e06092c10336005c0564ac982de2d5a55fc50924b12a4e2398f9495231294205852f1046209c3bc87ff0bb640a47e64a4d9de211448b185309477098476e4a25949a36646cb8ae915ce289405d80c5018e32ac5d88d410ada3b846ca84650046043c1f091491a0610d46cd8515017e11dc8754a259b2e29346cc8a2508ca365451d8bb1217632ac5488e431a812a4651d85eb176128ee6cb8a2508ca365421c8a4d1b3228ec7d18d40947728942328d951b2e11ac6ce802515ce366c89f9310944b365c5268d9921aa2ec45498d41157e365421c8a91207a32ac3fd88050ffe00dc2398e450f0a204c04d8a251532063408585690ad628ec1004abf9526350481c843f13ca02fc3458d911b352a4e86a8bb11b2e29346cc8a931b2a1e9e21f843d0f4d2a4e6cb90d5176229347708d9895232b9c89f8d9a949b29347c98d40949b3b4c6558d97152203145d8825314992a467698cab1f2635045488d031f0e05d48828bb11cee004c00f810f15263652548cf931a8211a454890d517612a467698cab07c22a446ca4a4d949a365408780231522340c0ba8f270026365c549c709031a3712548d0df0872365a526c031149a3c9c65583e11a051e9e3d380be9507043c0118cca80d715fc0354a7d8496433c41e88471c8a1e4472980011d4129e612a90751db529b61488cba94c711cc21c91ce94933e5c30c494b8bce11ac22f4935929624d40748906921f08748ff49099cca1dea3e9c23d047e08241a39022824f092c6a58245024e24243e985e7121e41ac23b8d48921f2b248878d489213166c6a180291a8a409c21b92a7082e35343ff84791026475c64b8d49218e2422093c245048e29242f38d411a8e243c30d861508c635146a1802914c620443c4807d028646440934a639a92298c6a7856b0916123423984352376325a531c64125423532487c245048e29246a38d410fa6179c36486e70df2298c856890f19e9298e1228247149235046a387d30dce2b2437c86c90bce009c0b3890f19ea0d14120801b0412462c0c6826700fa1e1c7228d49035e325c04f84731a89243e0b380271592141448787870f1a390472f8d491f7a14cc19e849d0482006c104933e9493179c98d8d40948b15e4a054937926e06e2520c0530b7a10ba509c25b24c5280621b9278901311ac12d940e8f2700dc84887931ca50016136883d108e3b4400288090fb6205c48b82a50e6e444a4e3c59b25bd251e0628abe927b10e48f8490b8bc2190c36c490982862b544e38b2891af11f43208f14876b1cbc1da48c986663a7a33dc40324560edc09e42e18cf60d9417046838a261572196c683065a0ba244cc43d22d9222e238929890ef1274782480d84c605fc37e8e708f7b05fc80e466f88e611c460545b180c60b7c576406380c621dc57042dd81aa1ef216dc5dd08ea2032031caf515c2018c7698ae10146016c536406395c2028c02d8a6d00c62b8416e82db04a608ec1338a4108722322031cae105ba0b6c03182531211018e44c8ae127822d142d890bb05be0b64337865f0b4216bc46b8a7d0146298c21b8feb048a222c50380631fad235e80b80fa8b630b7c59581cb0be62b8446b80c905b219bc32f85b1128e23d244ccae115062c2a16fcae10ce20b7a43bd3c1168919c681f80a3220e2cfa335c5b5088d12e60f789fc85bf2b8425c82de8c6315f4500460d828e063c44842df85be291457a45c38fba488225ccae111320304027843f174219943bd42df85be2bd21f0d0df236e438216fca6d1fbe028a16cc60d048a1f4c16c860d048a24f432642d9a782183416c8af50cbe19bc2d58b45048a19ac33880a3018e0f8443b85c1128e2bb425c870715ce2bec36b84a514250b6632f866f0b562d14306824505ba0b6c16c888b15ea028c31883f10c8a0e64332875314da08ec158827b0b860b7a484d21321a9222e536824d15cd21de06383b28c630fc443b460d8c62183448482dd26ae2d1243bc66b0cbe0b6c16c8399072e05f437f460d8be618c448490bb10ee18343248a9112163b4c44585dd14924c0c7c68a2e949329e49c58a48921718c448490bb12162caa548c60d12121994539c43f0ef5293605d83b290e321c4634490992122bd2485c8770c62191c52692e51689242643b81cb121624244458aed0056) (ReplayFast.packedGroup 6 0x96498d547b82ee463a820c5e120814fbe23493ee86ef1bc42e98376a53b4a746c983d51b0951e639888fca8ef45442a24e2f8ae238ba4e6c6f7139951d637e8263160205fc00f9340a8e715c46e151fd84a20d148fe49c9868a42b412080a513913f3e36b856d243e20447788ebb1f9d51c665690bb1b0d51be4448cb28007204440c8ef10efe1f1429a800306ca0762a36c0931b3551ae57d817301a239da6e4c6d71b9151a67698b868b5311f42d48b4e9cab11f435c8e54a04f058c813537d8bce4df272bc46b0bce395a94ec3d12539519e148823c9cab11f40928e5508bd51960b1814b171d448603c9120a1431914850546388fa4392a30c437209526b601489aca8bf470404051798c8645e2a2ec255126545e612f86e722f1516e1a38240a8b315ac965545788fa3aa2a2ac6b90a3515462a885590ed145068a0883f1115514e7df8cf4a8a3166c92753438a2a4d0c66c4d7b8f4235ea8fcc4a51f6530568fc8c14a3334664209544f840a3fda80fcf970cb2199c80f4a8b8c8a2a2a869d0d322d95136136917aa89712940159449886e3eca88cc4a508163bc43fe84510a663f342ed91188947129429740d781ae128a002d2d504920012a23c02d030a423aa22c88b0da615ac7a55443a57e4b129ffd3ff048151062f38a48a85f50bc84d884ca16f42fc85b51558a124552a1fc3d3055150f60b28fb4a6fb096c8e6849d08d6159430d814326f93c4e0b58f12961f1b5c2ff8843161d13f627f8f5509f950e63c48811113150c61099356a85f11f4774541b82de0d145724fef8bce090a16bc0bd28350b5616a82d70ed90ba6347832905d1259e7ce8cd292cb3fbc7374963824e279a208c96312ce10444b24f558d163d52a15c50510b5502e40893eaa7db095c1d953dfa3da11248da497b886e1f7a079c2571b0903be6e6812d197d000e079800301dd1d568939224870b1d54199867d076e0e123a2c74512f53dd67ba93e30e494ef633f84b523653fce7f9876aa777012423c844308594ed6027870d08f6099c335843296ab0d140b78b5504854eae2ac8f74a74308746c6532983de4ca29c3c15f049a02029aec5dd000a17f227bc6a109ed4cfe012942ea65b44cc6855329871a4e8298bcb9717ca2ea49f98b84a61b4c3461f531182e64ea2977c12d18bd431601490c4a493361c680927d1b15457e0968df495d3083c95740fd81fa2ba2614cc2f0dae30a2418c0231061133622e915e86130c24266518f8bce463a687c17d1a1d2afe12f9248932f15e455f436d8092265a1b3c36706d9149601385249a1b00a420b43ad88f234321b0c36107590c6633e8318948311e452052e9802a411a78cc4791e31479e02791e6a577142c95d496d88ae25b2375c4550dd54b9601392e8899b0c04266411f888a047a87dc45721f522c60ae88b0a523008c948522588e24d9262ac437244918760e0861c8a4b09342924b4d82c62d323e8c1f7080d1eee3dd87d0982f053462a814f182d4b7e963858521c14b6633f88c8a58f33f49944393852e08f21c0c39307014b061e4897aa51b02c40f380b4a4f3055468c5259a10242ac0e4900c915b0084456524f805628e257cc56d15f12c2e0a78b0aa48b39842994b0b80562c2a859c46321653ad61808eb4a45730640a88c6a8bdf115c2f7521388c212c458951ff8a1e4ef28f8c65d26b9473e2f3834504b2272412051b782de066c5ab518f868a09648c74f1b833e3c6a8cfc5711569465e25293de95ab062c4514ab195aa056c558482d905a14ca8cad1991f99126e00880130982126c22c842c9bdb0c4c0de44f78d3613da68bcded08c6108a09fd387027d2b9e13d8ae68d6b092c35a826d0002345a8c8c445005e40a4231811f096a12b4737845921ce0d3c4e48362a2c7008c252843b232d315e5b193031775304e67e8c1318992b5656a8ab102d230ba383c6bd0e0d2ac6558815902ba315a558cad5185116b628a847f15610ee61dd83b901650c663aa88c885c30c6417045418a8216b21c2c40104aa0e128aed2410c2944162588548a13b1114377481fa13a020234cc75d08651a0634088c885f31a6417c881f0979306e0a68c1aa16f42dc05a50e1829a30ac0a28c16a0eb18e410a863c9e9f43947a7502988c6108257cc47315f2122a813c56f265940961e8815f248912ee35084baa02f15aca188ffc9f2346ec7c84f8784b218627aec50d0a9934f62cd89f0998f11cc6634d039436287439d89f4952712c458a414d952605346818b8c9a1f161c9274d039a063d72686c4430b72481a681cd0d02b2053467a8cfd02ca3aac6814d0d9a1e3e1c500814d1a7a34327c3ccfd029a3e1a7f9c62b0ec93e368ca8ea09a1f34f467e814d004e34547c68c8908e642646874f8d9112343a69ec165029a056467a8d3d19f93e1e7ce8d049a1f3e746874d3d9a7a340a549ca931ebb05346834cfb820a33ec25586e89e4f179c12c90889e2b1a8434f842a9e0b4a341774eff80b6367267ec167029a3422549c14d02ce34240a681651a0605640a68cf5152612c458a86fd0d92050c77f8509087a009c67e8f0504963432782c14d004e10f40a1815919ea2a4c77f850909622c5436486fd19fa3c146804cfd947e33f469b4f058b0a0fc479384b1162a1bf427a8245190e0fc4060915d258d2a4e21e8159029a)))) (q (q (ReplayFast.packedGroup 6 0x47e08f8809069a0a2c765834d023e010c98684351e66130c6d74ecb869a17cca1b8da1213a36ba1a6c11f1012047c1a68437254a53a446890831246352468581471b8e43143c494731d954a9608f834d086e419484190411daa49368838db6a083441c6a4434d869a17cc0e590411b4642746db5041a1064104883924d0ada36942318f9b093a4f7a926c5f3039630f484e8c42a08317cc0e58d43213a352249bd0bb2549104649b80ae851f15b4790428b91a236ba0dfd45d0651047e883811f1b5d06de4688cb2823f4ad492681bf051e47fc08f88d1036e00b45808473051643bc21b89ab101e3914996800114723ecc2cd849d20824a742028411288f063c685441188861042926c1bf051e23446a4428f851e0a2c9269107086e36dca0cd3f31a15493608f846b214a36dc145828f1fff10dc458428f851610dc23981bf135646c46a3428b823e06fc147828b1f3a32b2145c5f303960a2c656428f851e0d367ce949e851f06fc08f834d0be6072c145828f220e348457c8dfa851f047c23590a5037e17cc0e58da5051717842358fa908f20a3c1459446869b441c1a685f303963594145c47908823c54145434da88e17842358fa90be6072c23c8d43051f3c8c2208f1521d1047e0df811f051e0d347ff91ff192e45e66438437028e371c862878910223b8c65c428f823e2344147488788ce17848bc428f9ffe0d3408f91ff051e10dc2398d0b031e051c44390c528e620aa8bcc6fd224d3ffe08f892391a2310a1a6c11f11a20d346d2411fa20e32cc8838db7023e45e4a0c8c42823f17cc0e5811f1ffe53da08fd107023e368c1a6c04908863ccc26384791e2a0eb42f981cb037e118c7cd8f2320461a2c26a90112762033c157834d10f1047e8bc85f3039611e402481bf0ada110c7998f151b4a118c7cd811f099e062c0db89231a1545e6883828ea13b11e401784411e2a345a7ffc1bf08f2110c78a80491e66118c7cd917909aa033c808428f837e3522145ca6704b611ac2f08f35296e53bc3e990e7051e0a2ca2d86e7068e045c00c8619213a3ffc9264eb7894a3adc845517988c652dca77917921cd53ee0169310837f412488381bf1b5d20a67e6882909453a8e7518cdaa32b12948ca41bf837e4ad68838cb2a24f00a4239843711aa4ad451c41bfa9f647fc0df91071886009c6d2843723ae053489354fba0ca53ec88394611b6d53ee0df94f6a9f3091c4d654f7a20e3692a7accab048e32a2a79c16b2595235601488d4a9e3362c1238d988653190c12a940d0fc23ba20dfcf9d08820124352903f08c63e6c22080491e663c8c2d284791e2a29042f084d52762089c18082fb05fa0ca419784cf299a3d540df81fd03121b9c2f08fa90d8a09641cc4853888240447e18a4110a553be0178445095a40a2862d0411266166c12290c4a2cb15ac8b254ed8dfa2a4a375c5e108fa1bac22f49b188c60bac34785a7136145963698f4b22c9516e12c945aa9d71cd44ad54e988ce143c72d4a4988d6096c524816d012129262358a489d6f3adc29a4f418bc20a447a08b16a9cf05eca4754e584c64222a47c46704b6423c00a948e8a3f009c28f54e38ade1b342984e699cd250faa70c015211d537e1ec856f03ad53760b7918ea9b705b480f54d982f2423224cc4630bc2405430b861b0c821262943d22f01a24a1aa6bc3d90ade27d2790c161247a1e3c3c68eed1df20f6479054d5a57e5352973c39525cd535673e851b0cba16baa69ce7d08bd53466568fa316f13ffe1978ffea99b43a422f52859b2e4a749428d508e0753345da44998d721c0a06fc01d0932037aa67c0170271533610e8d88a33312948cc49ed894a27b2a65c4670bc224cc2408e931cb553262f28e98a98f118484d4f5b8da23d6a40fc24b103d53160b38ce2a98716145a154c1880a2372a5fc14d0b0a455a956c467255952f6255893ea977408c38e8682a083119c32090409903127461d43498a0a320209ec16f069204f2a43c5e5290d42b62f38259215952e6873841ea96f118c7915495a92a2eea3ddc1531b3509c613887bb032544e62c49138a80b160ca0254b58a0a3a9a8cdc3c905290456064811b2335042608a81a3021152ae12a94aaa96732cc85d8bb8a96305f467d54af9e8a0532a56c2d11bc952ae06082d326ae09ec00c82cb016202b41f883730336421a1a6c255069a50b2a54c14d2595529e0968cb48a5b1b24778852ca94b047408a8f82a94715b40b092ca918b1b5c462822e85af0a340d282d6a9431e245238d04a93f23446d248d78bc2235aa4ed023083d526e1258a3ea933004c86c5411a8224362a40d48119c5525e0b680c71ced525685d8cb4a92717a474c54918bd233ea6e7cdcf19813ec610e8fb0a91f179c8449440a91b185ca45c61b0de6193aa44c47d1d5217b49ff501fa1da005413085e7203e2a025bdced316f53f1e0bc8fc6a45f05e49d44f4984b6284c11f801525d2423c0f88179245d34ee01680b708d64a1c7a44c95992a44fc69d53af961644b41fe83f11b3d3dce12d85e725d24eba524c25b0bce4ba45244f1f82da3c7a2ecc6d70bb23dcaa43c51308bd4e0623f9380a90b119484d54838a2a4c1aa40c12d1bf93f465a288771fa137261a28f78968b1b5c5a28dc896fb0c4c18781b516f951fe2408ea8a8f7143ca3d547d8bce) (ReplayFast.packedGroup 6 0x12242398cb88c5f2b8c21e903c8aab11ac830850104c617cc0e594d9205639c41948a6b0aaa166c36490a500224ea40a18a711962351c86f8d088baf035c1458a670be6072c235811f009e2c442eb8bb714de2ee48528a6d171a2ecc0cb927c8baf035c1458b11242a299c08f843d0bae4ff46de8d470ae248722ebc5f301ae072c90a828b162210f45338af308d6418423c82630bc218ec246862f102e4294a318a6d0a221dd496b92490b6a16e410e85d70ce6166c37c861a8c5f035c1458a671622162c31d9215023e08a413185e11b1a08744b8946705220054a00897527520dec4bf428b8e9a035c2359061051617cc0e5899328c6429423c811f0bc218ba24cc03121ce126231dc56b0ada353a145c11f17720a2c31d874d1742008c57e4ba181ae159423c8031093211ac2f981cb0bc2190c81c8125299a061258bc49d087e02fa145c11f01ae0a2c3a68ae3004a2bf66c6890f19652b8e6c38cad155f008c487428b887a11ac8308501242a0984145902b1ce2050c2cd94d50d9205b46db8a7194e246646a14a71a7e253422aac46b0bc211f422f82630c8639c437c8e550b7215548f74a6f8ada28b2536c0d704c6047c0188a6b24da4a1a535c46b0bc211f422f85110c8640ac09290b29487043c6bb4a1595e617841488ee8865311e45338328932711ac2f0847d08be518c3218261024a264a443c25b0ff11bae027877b09ae10ca317c25b29122a0450a8015211e07c40ee8de10dd6221c261862f1e9128560688185012126560d4871f0ac1264e375888685e30bc44bf492384b60bba443c6171d222c323fcc3b30aca05b4068474d962e035a31dc25b01ad18e62b68ba6851711aca0840d781ae0a2c06b8af70be650dc31c863b1b4119061e486b68c77345c6d7463981ae047c5da843b2619156601a843286eb16e431c42f193261cc44ca41bf809e1c3482b80d2836f1b4c5a683d5031a4dcc1ba40d781ae248c06b8479023e06dc8638bb8836f035c0df81b705e2234482e42f188ce2bcc72d88d10a1a142c2f981cb0ab236920dbc0d7037e47fc23c85e105e206dc31d888722f2325c95e8cb28c770914233907f29ea091c8938ae30dee1fe476d42f1887a47fc2f981cb0bc2234417886410c761bf43a682452636242e2cd814d10e91d3621e8c690e9a1e2424e88111b860a442468ee30e1a3a1c2b48d4903ba152231dc8d10c76235e6c686cd848e366a31dcc690f1e3bb46c693a11b3650fc6e142f191a22bcc23c84670bc21b342cd8d0d100a1e444f382450c32532c2dc9050837f11e417882451216190c233940d285e06fa178c4790bc2190c09285f303960bc463487871c8a28544688cb310ce099c31d85b911ad2856a4f85f303960bc44858643087a47fc23c84670bc2103c50a82451ce240ac37b859b0b5e343443a858f0ff618ec722826710ce321c0a98caa942b17cc0e582f1036f0c1c0db48d788f2119c2f0906120a6169c67c47dd8a1a142c2ac47418dfa3c12366caf308f217847fa90528ab3439c90942f188f21784321812508ce013c9db82871cb62e842dc8e870a16195482890531e3219fc30c82bb0b063fca06bc11f01ae0bc45d98bb914863572178cb6328c22eda06bc0d71b6e035c1788cb1188215645538d8a8ab3035c57e85f30396156468b8da28ab3190c06b82f1196200dc2398c41004211e408f85e108720c1c911824510ce026c133818d0c7616f48d4912f1472032c10c859b266e45647d342f181ae047c6db8a6d01ae36dc21e8c410ab20a1c178911f1d0e36f46a381af1dc634242adc8110f12371a06bcaaf01ae156a32bc229043a10f484145cfa3622a622adcbfb14e217cc0e58c430ab6190c61c890f004a173a2adcc4317f629c42f981cb0ab6173e68b8c3c8ab700dc239847914d629bc01284392446230404d82670762235c87a8c490e1615ac4bd9149156a44bc59b881701ea168c2ce821f0436173c24f880b0fce1d04366865681af2abc08f8c4314da310c21e804f08f229ac5378643050e300417887dd1d0e43d46128c4908c606340d785530ab615b47718c3d1822285440880250a0a052c77887ad156a2cdca718f990b3a035a559cec1148d2abe08f93cb155e3804066822920ba394410e8aa7117219045594e51a0ba17cc0e58ae31ca13806557843d023e29b47004e519a2e361a700c47927420a443868e0101a52abe9e58aaf1d952ace21e85e1195a32e423187df1ca220445598c86955f2abc21e92a508f217843218125004217cc0e592b508e6453c23c85f30396345c2618d431b5615fc2b591a12596055468252b59a2e32b2765d3cb254a10f46d28cb308e63b2c6e1856b25c54a96836843d050e3a1c0c6804f18021e343c48ef910221f7c95282f10fba118c6d552a59a9215b4724507f99562a9c6c2505d9b1a2a9c6594e01809e3a1c82b818d254a342a183c0370872008483f830720b91f7632184792569156621e864308f21784027828718020bc474390f5035e15648358d631c024e243ee8ee2a56b0a1c72d8e870ab243d2952c155218b1414116509d88c6533428c949ca10710fc45a4ee984b2118c3e99263002a1082765c46308f217cc0e585e1157e118c2f08643024a3ba412a940d10d253344264d5d8be6072c68bcb19087e004468b43eb9d8235721a6c25f07d5)) (q (ReplayFast.packedGroup 6 0x37042388c431b6e00a42b592cb03ea05546cd8d0b062f09642f3932a83e707cc06388cc83e7310c6d7806103e6119c6d280291b824c9c95341f58ad653ca0f9c72b053216c40f98daf0d02369421b848d10221e2462191871b3605ac6db41f380c207cc43083f103ea047c31d81e903e2233c18b8b5711ed0c5e03081f310c20fc40fa811f0c7607c40f48b5700c2218418b84370e1d0c5e96388ce83eb0fc412f81f31d123a1474a8339059e07d418b84e503d207c45ab88f712690c5e0f9825f07e23a1419c8e89062e0e5c0fe83451d910c5e2f386e70df201841c39077048240bc00c8209042629ba0fac06104be0fc474a8fd71d0a0d3413382cf06720c5c744829910c20d4c0e085f30d0207d427281e903e22d5c193902f126a4b7c5388a6b091600d44078e45118232ca193c59b29aa181c2378a0d091620443c4843711dd07d64fa89bf143e0eac1ed87f70f96093a0f9c1f304c60dcc586894a83e701842d7863f064e0e4c33f8703070a22f40f981f703ce07d41b3873b296e111449585a5097643a409e84fc870b0e144644703819a08a438188b88cff018431f867f117a07dc39d86818ad636da33fc46311921a042d38b128b5f018419383930b5e29b43a680cd0d36118ca77838520fa3e1a2d7c0610bc239ec0668727005e0c2c17e822712e10e4e231825f25450c9e0308393064e178431f88bc8727018419382590c2a2c3495f94dd0e4239ec0f981f706ce24ac39d4327864e096403086150cfe16bc74f85930b220bfc17e8392864f018412f83f10c2a166c95f87211cf63a2433f9241074225d47eb814303e21dc41938c6c8ee31dc4414435b93d20d6c4ec411f823e284439f87371451284608f89ff0e6627ea506c48510221e243fe909311dd27be2b589ef19aa1124a2c49ef804200a45e28acb288a2f5239ac9ef141a1cd4508495792ae1ccc4ad48efa58e23ba3b8c56b15861dc45568dc51ddd29c62248ac3280e4d4a537c357259210ca467c95729d6250214fc8b911ba0a7c46747c18f8223ea536c7270e420bf432c8e9e94d71364277842c8f8323741b288d283e707bc0f987c0897f15f425f48f991da23e439988fc94cf0ef435b4a4995e638ea504c4811411285628e8a6e93db09247ad47438ade1d0a1bbc58306ed0d8e334836293d738bc6bf49318e5624c24f1c051203518c623b8630919b233452449e18d423d524edc45d27fd0c2623b83088dd711ec37549d58be2516a4e6c46713990e1622293bc83cb0de41c240fd83ca03f2156c2ad15d1036e28880da93a300ac92c47d3a5ea1f4a4e5cd17165d269e2bf91e6934b091c8124661886e464a1b1c66106c5264e2388f0692db018483442db80ee0b6a265c44112d9036e06d84ca9323161408d8e9909fd00f6012803c92ff033c47649759192490416749718092110c74048db91b624c49a58d6e92bf334c6b2818f1a41257623c804906ae110c520928292a701241ab84430eb91cee50d873b1439253e23c8a4112673c543ae4901934a1cbc39c89a691df2f447da8c6291b7025c70c454f91b623bc2a7873f120124c62b887a11aed24ae46888f7829a48aa468c8d10ad63a2c60d48d1a83e053461148cb9bb215ac6e948bfa31a354a3e0c7c111d922f647c88fd0e5a23ea414ca1f143a1cc44fa47c191fa1cbc47d4327864e37ca3b8c43d272d1d763ae910d06291d3646e947911f51cee3968a1e8c7718ec46e46439eae365a31dc8f90e6a23f2317c8bf117a232a2f0c8fb11f21cec46e40d79482035a145c28b1b2d040e081801c8baf067406b45cb928224ac14f8930824b049497c8df8893326942e58990873f0f247ba4367929e257c4a9895c852b06b414a43578d421dc2194c32913b627aa194c32906ca0d7c4f0432993960d644e8432790ea422c21d8bd8851710f421b8bc4823f287c50d873513e9028608f80a106ce27541ad89e2824b10f421b8bd6823f0f341ab80a081af2c243ae8f32812f025c6bd406181ae018409285e108f2047c317828a85bb0e7c1ce83271d050a2e08f80d700c204942f08d5b08d641842eb80d71e820182092c2990b620492030c11f05162ed414580d7023e0b7438184991b5a36240308caf250e00dc018832880c30a2c06b8a671b6a36b42f9943708d641842808b111a8a05742b7810f22c623dc6d087c100c228522aac43b207912661458dad15ee17cca1b8d9701ae11ac83084790aaa341c12d8daf28c6144424c8da108762c2a2aac28b05ba36246d680d7023e1d34657803704b61fe4194c9ed1b410b7614580d708d648546d68caf0aaa299c19494d91b6a42946a2810f1a0e15bc16e455581ae0a642d8828b132636ba145c11f01ae17cc0e5828b024a178423c85550c5f098c25b94e50f7a1bf400880151e820344509862d085e10cc2688b148aab178406b85f303960a2c0928555023e11ac8308d5b0baf1434235825b27fe2a0400a80d102f6423a2aac0d71e820a2a092c46b20c211e446885e10c8609847388125126641442dc8e928517035c1458a670be6072c08f85d70aaa2edc5bc8bbf08e615ac31792870062512c5d9462f976e11ac830850104c65364815832914d62e742cd8bb302ba20a22aac5d701ae0a2c533811f087a1554943801f006218bc9fe8cb1007a368a317c43d0c5e2b8c3ff881312f6) (q (ReplayFast.packedGroup 6 0x1e40308c311afe354c6b2812708e226b203ccdaf03ea01e41308467053216c40f9872b00c2181c36c82cf0a1e05d40488edf0e1202ec8a2860f07824c740de8e8306261c0c6cd867b07aa25044db836b13a50b3e2b890ef0e563c9c6cd83d502b60b3c2b8922510321f140ec81d7031a043c5ca818f27722e0a167c26121de0e5c05d90ed00220b3a36cc6070ae207d403c90ef053216c45998bd10e06043c6cd83d502b6076477c88151ad5181e0f98d4883eb07d46d745af88ea43720fac07903ea181c2d78d9b02b61b621d5c02507551b66303806100f207d42d78d9b0db237044068c428db3318c702815f004e1d522d7c2990b621bf412f86d915464ab42d783730bca178c4f0869f269e10aa303c1f500f207cc0308c311afe359456d85af259e366a2d7c2990b62097c3b841f580f20a642d881f300c207d42b885af1b360f5430387bb0f7e057c0a48c1c87ff15c40c783ff24491efe4068c1d1b360f54395818112821efc8e490bb124a063c603480d80521d523dfcd9b07aa2504395802b149e1d54483810f16d91eee63f8d391b8e1e3477c8bad031a063c7c28cea8c0f0f542b88c631c0a17343aa9225004220645e887c52176257c5d645af9e4e01e21d5c439147107d66188d7f1aca2b6c67a847103ea15a41ad8d9b02a60e1e9e2918686b7119c37e825f0db22c34a3b41f580520eac3dd92ca80f307cc395806111b6162c0fa90ef070e01e46f98e0d17b60d6c0ae84a5021e25340b98d9b07aa1b4c3df435ba1de2f6c1768d2b0296128c861904480f30984877846b0e5601e42d786071b360f544fa8a4f12320d6c50e86d314862f8a1adc9bf05ce0d6c35e8e9110d1181e8778173203a253405d815d17c63384521933e8b5f472c6fd8bd102ba043c245894d103205cc3e28f011b350e5e69c8bed27ae33aa03cc26121de11ac03c838b110216bc0ae83968b5f34cc5f193d70c0e33821cbc47108160e5c7708aca8717388c7708bec80f3472c7028dfb1a420e2c03c850511060e5e526881124490e1e0f980611afe35bc6bb8d65070e2e9a0fac1f30e56236c0fa83971be6383463691ab0f1a397c2d78d9b094a409a2d7c25f02c246ac7308eb6872f01840fa880d08e20ce41cb8c5518e90e5e0fa8061101a11c419c80290b5d0ce663193751bf507d619c81f30e56162c46d8061186235fc6b78d771aca00a423888ed111607d41cb8d9a9117110c21b8a02872f0b44065433983e61cac2c588db067225840c3894c867301840f983970e56162c46d825f111637cc7068c6d05da058401483390e56018431f825f129a0e4430a92d90e750ce6030825f067205844fa873119a9222e40684711116232463a8c1d0296141457c8c0721762db40128439153228e4408859b1de24efa464c0290eaa0584a0e488b98c637ec690816115f21d54669802121762f42406ce0518fe388c014914b0f1220444bd43978e56236c6188d7f1ade35dc6b28cf5005211c41cb47f784b61f2e0ba850f08ce50840488edf01a21c24053894a8ee3119c37e92ad02ee422430a92bb0d1641f2155c2ab10e50ce63958339143e0f3443092571a06457416346e78dce1a023a6c6bf0e421b0422f470f8a7e1862167d0bb08f61c34439841104fe4724180822b059d1c0ea72817f04c6454472146e788ce2032340c405253a27d2303c0bb11d90d8e8c5801b06c516be0ac87548757097c014848b259620440a187fd07550f6e0ac92ca87572a8c9288e4286cf1e248c3434d943e18fc430831794da340a0f9cdaf062e119c0f98061069a21241b3935318c60f6c2c28c8122ad0d9e0f98317069a0184975872b0786530c6cd817108ce05944ad858522ae2534259873712ae23244a0434d862e0d34a738c42869b07cc030834d1b360d9c1e982471b4a279c3c787891dda20441528267254234e40a9804f08f64a3481a894086cf366c2d783670756181c33fd0bb1b19181ea558bc2875710e48b688110cfe1e240a98fb4869b3c9c18bcdaf03e60d344248061062e0eac63a8c7f22fe0f6e0cd88490872349c5b643ab80c207cc1a6831703360eac6cd83db158652ac6ec82470d5e349c5f143db805215ac369816b03ea112466a43ab83e646dc1a643179092318c6fd83171b364f746e692351d82181a1a6cdaf03e601841ed83ab0d020d3463a4681875637041a68d9b12c2307428294448b5f52ac6e643ab9b361cac03d89610b5e0f4c12380810f1e1e247768811054a099c303802907561ddc8898439155a02f43864607a3964a646fd45af9b3616bc1b386072956376233fd4ab1a25181e238802903e916be03d89611b3637346fd90bb0da627ba1edc1f300c22c441ed8c7518c631fc5888c1d0ad6222c91b881087b736941ed84710b5e15ac69989ab26b220422d7c471005252a21edc0611c4634e42b58505280d0eae4bd8e22872f05549654393a96636321b3d4ab1bbd0d3605c88cc83e707cc6d74327848e0d320f9c1f300c20c9c1b38f891b8236346598da50f3a2ee21b3ccb3072601841938dc11b4a41242388367253245b421c8be286cf204440787fd1c8a3f6c1b38be2872707cc6c6407383d201ca1c3c43922fd0d9e72b859b1f990c9e62181f3064e01846e08d8d196609b46d28f271b36235c1e9834d9eda279a19cca1f0c7e27d2193c0611b4a) (ReplayFast.packedGroup 6 0x24bc776873d12820a9415481e706f209ac19189251276044419f46418e56092c0a6894d12b224bc1c792e71282190439b895a8d6f37cc6cb83d31cce1494193814d0f1e385c13387ed1de60cf44f644b984ce04fa1bec5a1110507960b8872b129a07944ac873d0e5e25044ad81e70fc23a6a0f2c1710e5607946cb92b10d6e256c39b894103ce0df474d41e582e21cac1e98249128224bc0f38a671d3607944ab43ed897225621d7cc931616333218dc0351ca503c628280d5201a3ef429980ed01e20ebc18d81118fd21ea408843e387da0f8c18a476b940233423b0c473214d040e216920902051b7e2d09194807f441c01f46158f721e3a2b9c5dd158d150e3f7917503be150c53a44b3897e3caa01fc0fd007e030c4664413a56605321bbc473266100fe07e803f1b860184222811b0b1212ec0179029296e169c2d294ef1d3a4ec4024929b0862481c26384d308b64d9c33986df0ed61d8415683e920664cba01fcdc301fa00fc2f98daf0396046c2c484b306ee242424e8c6300c24d4c2cd843708261ffc40989aa896736bc0308c6326a6512c63a403f81fa00fc2c480610c2a37346c28daf00c24b3c6ef403f81fa1624030861501fa36bc2f981cb0886046c2c484bb00c2070447a851d08ce1bc41bb92b30fd6166c484849d095612cc83e8619048a3ab460b80810f1e1e1c3c48eed1c8a2044702911312ce2cc45968d210ae609b4729910b032220cc152923b007e0ea43b749098de2119c22184bb0a8a13fc22c850b0d4e481c2c7865491eb36bc07e88f51b4923de47b8de502a6347a47bc16b24f123d603088f511df11c447748f5a8c2388a3f5c443017a1c343bd8e650fd518561fa86f30ed61d9c353903304b241dc30a48efa9f2366a473c4a519b5235e73e8f2c919f02e443990591dad232622984591a1d22e634f8430911710e47ca4883a4c2279a43bc88326111ee642785368b9b051c2e68d188cc309b4330476981ca26ba389c78901ce461a278c267156d136e27884db16451c3e3ca809e8dcf110c20491d88bb3168475145c7a3da36e211aca031432171c50d423184924d7206fc04f08f600c423280b910920ecc3868873046a068411880df08bd124e5a888770bb10db621e8b80803b0124249848f06da007235ac16b0d69171606185c48d6b47cc789465d8cba4eb2311c4f1021e244a2e2c4651f363c8c429806c8b2718d421942e9843a08a445c41cf91b623b2037d1e505d201ba0e2c4a51b2240f207ecd8d1b5e03f42c981c51c06073c5f541c58b2603f43dc81c484eb00e401d83a704e9164e6d780fd04521ee421f870f131503f607e85eb0b2603f46d785c51c5a31f4701812d086e33a48eb847310221b9c3c4906d1c4117166d785930812110c4648a07086e36922c9c0fd0bd603f46df802f1d3a046c2228cb312e208640248feb1886370c58186b50b12370423c8a411e660eb44a282270d560fec21487130ed103f607e8dbe839f04b401281cd921e33a207ec5931a9203f4445812d17a208740e2c409045223244cc40fd8b8a164c6d788810812232447a88d7119e188c4e1808712aa07140e681cf12d6246c07e89f8919f232446748d79192285c46785831b85233e2218a07086e334c6fd933319a637eca368af91a4123262d08da4910300b488445939b5e17142c988811117034411487b9117122062e28869887e1efe4f280bf0ef61eee2c78fec846708e4119939f08bd1ee69d08bb88b2735242c9856d0c0f3e746db459390ca11144f2859b1f3a3cd42328a570bde0eb42c785930c0e3d9c72584d5048a425c9d84771899e135448c45c58b8a36fa33dc47323d917166d785c50ee2034c3dc8c630cf64f345b647b9849628045e88aa71cda408466947718b8a36bc3b88c63086e50a422188e68ee336bc2e28a011b491cce48492128b8b36bc2e280d3087e239c387c43d17710fae1f58f4c8e07009c7c645c59b5e00bc7ce8d49188636dc125856d0b891b9e63e8029147e3ecc9c2849d09ea367236ccfc71b3519ee631812d180d188e12282492846366a307c26d088d181e6758e2308e62be4534946d1a7117160b0923d25021e3c3c4844908963b4440891c7136514de2ee826d08ea29f435a85c50c450e2e23c80851d510e1621f8b2286331ccc4c08319133d0dae2319018862f53bc87394b6859f1cac18b82cf0e160e1439d434d89ca13bc05f43399cf607dc45e43178e560d32167c72b062e20a203ccdaf03ea01e40f982cf0fee1cac0f981f500f20b3c303857106721b9a167c6070ae207d403c81f30e5601842c5868101260dac2b8846b0e561a04131888108e20b3c1ec89f50bce18641c8837d14ee4ea2167cd131b9a37640a882ce86d715c4235872b1c0a388c34082630716503ca7d8ceb15f234e219cc46b0bce096c387948e859f141454841f59b5e01e40f9872b03ea0b3c19c850f06d6101494e88dd216a033a19cc07903ea0b3c2b881f30e56018419c836b1b36101494e868111ba033c6d28397183a052423d89410a6e3b6a1cbc15f10190dae79382ce867315c47028c7f1a72371c3c488110f710b3e0f980790e56162c0fa857100c20b3c23886810672489440887890ffa15c4476836b1db24e8a1b5c571101a25346278c7529ae3f34994839116690b3e7028c7f1c4610dc76a41f583e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb65d9838f07d90fd665688991022203c3c48e45148e219c682826721590fb61f68da907ea4674a50881087eb489c65643ed87323ebc6a143ad9c8a203c44c433f887a0cfa1d4c16b07350e8636b8c58873750e47da4399a29a1e24a05438fa87241b210fc10f0ada226421e8811102620643bf8ebf0f8a43e48a9805f1c9207642538007007600e410f83a91c9a4a421bfc46b04b2179c72b83798c361bcc11a42fd95b214544e44297915e09642f390ad068a090400d820704120a5c957830f05fa0f148e7918b08aa1be49a6861a839f08d42c581ce86cf4b5413688470fb63d7a088c50505b5030e30085ff0b36113c7818424807f00fc11a811101861934379807108c60fd4017804908824f9c0378f230c1616942c4910712e20e6441d90331e4a3d9a061c03f046a030c08842d7865a0e82088c1111d3a01c2156c7071de5089e23b90e4834305ac12380810f1e1e347688e5f03410836117844f0d6906860b58b51246623120cec6151ccd04460388445023600bc01f82d9046a162425d8971220e067403094b72052132c4d8860b0c124a6c7b384d31b361624088419d80e2111408d803f046a162425d82d90c9a29049dd8479098e25141f4862d08f225142228a411f3a17ac01789710b12046c13282270d5613fc7f984b50e0e3d62088c11107f60ab410641118eca40cc0504071833a02f443981a1007e0b6411a847b0e1a2bcc0888061023601c422185891ed63b6c591877b0d56416429d8428822304440cec19d1b0e0b5c0ce83671f1230e21b3c37920920d9c0ce82d7086e0de4030866f24f631321bcc367033a0b5c2f58bfd284e31421b3c19d05ae17ac62542d785ae06746c3406980d228fc1aec47119850b5e16b803f046a067416c835d06f20e3c1b34379886e32a40148069223a179c1d6436786f219321aec19d05ae0d74014803f046a0d9c32686f30bce096421b8ca923ae11cc4088a390f12166c03e861b1b1605548df8d0086cf00fc061823486bb0b5c0ce8d85005210dc654806923ae53c4408816b06cd0b5e6c4819d833a00fc16c835d017a010c8428eeb05ae2bcc386847b051208d43268edb205a161c378850d07f61ca47a8435d807e06741bf835d0c9a4adc6d2435d833a0dfc1cd835d256e3e24621439b833a0e6c2f3929706fe00fc16c8235071e00a421b83ad196e53d43bb43ad805211cc0348a39048a166c4b6439b86fe0d721c7c11b0b0e110c25d84670de205f4a3e88c91c1604121bfc061033a00fc11a83799f12030c1328587009211e41ab85ed05b24eec22183ad098e290490383e90c5618b411e801512e2089c19b89910dc21d920cec5eb033a02f401f870d06f2018403843798c9a18b4221877a833b53dc1bf8c41252e0dfc01f83790c9a32c42398443135a26aca788811033a1e2483d8d0886f30dfc94b806106f211cc88d89ac86ff0dfc94b838f00c219bca25438f86fe4a5c1c78c09217a441c173438f88e6512a1c4c24b0c2a01fa1bfd461252d0df6723910a81870b6423c8443240e18ac31680c286f31daca40435d8c9a00fa1a1c2470eed067656494dd215a067422c9243240d08d632880610c9d0446833803e80e302f408d803f08861c34591877b00e21aec8c084c10c9e1aac32d85892869030e02484431e661a842638a4107d216242608479085e0eb408d86e31fe61a9c355867312a6089c1a1807107960cb40ee839a807f04447ce92970222030c2318f230b4e018401f872b08824f9c74e85c5005e441c4b883770d5a4a6c7b384cf06ba31d42b5823486bb48b46db41f3848e0d72088c0c3007e441c0f940c381863e7401f8379018604442e2910706fa3a746228cb508e6171a1bec56b1c410de60888db0867f2c3c421844f1e961212088c0c30b8a030c7ce80c31d3a00fc19f8111220e232c6278d8b0cf632a219fcd890223044483242e788e6301a088c0c31f3a111401f91071b6e092c0888fc1093a1e3c8d98ed10b363ff2152c5a11569030e8f194f70dce030c6c441e58b4238247e6411182ce1b3c7e092e50f1a113c7c540c3822200b406191f702223e240f28e0f007e1cac6cb86d31f121c1415241e58222030c0f2802d23ed0a9606188fa83cb0444061803f1f121cac6cb87050a55044608881e522be33720f2c111054a079417383790496333c0be858506f90b9e08882a503ca092c01f82e7067e0de609690851be50cfe6678cdb191a3d1c47386cf0a0a49147e042e7823600fc0b782e7025a02f46f8838925ed0b9e2ec8cce854b4bbc60141119b62441c01f82a518da441c08d805506fe14742c2817d05ce1904088837885cf110c08d858502fa012428782e70d922c549598457067e0d145079183027e079c009806f22c10b9e287817d0b0a092c08d8e67004e0b9c3c3827318b207f472285db031a0d1425c809e86ff441c1bf86cf1b590dfe1258e670f1e3b4430085a11be50a968838c6d03cb00fc6cb86d107a6441c395837f0b0a1adc368824907a61cac0b281e505490e2636782e686ff1c1432183ed11f50de60a688a302fa383219fc16f0496223c46388a301ce039447488d30d1e0dfc1c4849125f6080a173c33f071e0b9c48a8769125d0cfe49089c512b203941c489de854b059446e88c711f6228c0b8916a82231b2c368824b1cce05343c78907129a) (ReplayFast.packedGroup 6 0x1c1c21f877b0ca63a1c13f867a843f16c4223843f16461304936847b15e6147410f856b0ada025c6be86ad13e1087e2d88399088e10fc59184c124da0d4c23d8af308e24d542968c3315122a1c10f452d88c6097c356841f093a41cc245906b0c362044280852c888f10fc3bd85b524da187c28e80c10e1a099c37c8447018221cc0c693dd1a6e52d463e46f981821c349ee847b141618d437c46638cc64a240dc476f8cc610423b4c4631bcd1b9e238851d0dce177430e843f24da1dec3b58faf15621da488993551b3600841ee47699022203c3c487688ed716d47438267088f111c427881711311da60c68fb51f7e434467a46e78a3a3ebc9368ab11f0a1b9c44c88110f123ed463e470783720c2c2df926b0df339f483546e788f612b2356c4630b4e1ab233dc463206249ac30b46638622041c21985bf24d6534a256c2d320164dda115c2d3026f04dc9bb40038456000c21f89e50c3e13c4659400f907e17ea001c5b10456000c256800e89e310fc33d8b18895b097421f89e5017e12d42f98ac10b56198c27887d2801f16c411580031fbe10fc05f849d13ca166c01b803108ca11c428e90d902860614007856d243e20444078ef11d7639145a291030136366c3738d9e801f10fc05f84b513ca11945608b051a91000e0018fdf28d63f7c256843f04ba119428e84f90bce2afc3d0858b001e10f4a0c400f806e11c467a8023001e10f443f40039fbe000c256c43d0959000e018846521b2050c21f80bf093a13e46a4856d1b3622640878002895b11c48b78d4a875300c42f3901508ca11dc83590e50a22276c00c820906ae19ca115c22b075212b2373c18d260112b6065843f0a3a2ac40c584ac875316c41d4861f0d96310a371c43f24fd0ea611585b10c3e1b2c1d48d9a84571b8c1c7822b17f229941a98a61043d08ae2388037184a487c4098ebf278d083e107822a8dc7187c2d886cb071e310a365c43f08ee2c64261857f1e3a3c540088053206216fc211866708aa3e9c2ae81a90e464bc48a187d889f3118c21f84f88d7753147da46b7818e25a235ac43d15051ab683e94cc8d4f2acc44c439988e247b2075c08b01d60e649368dc08733022c0758faf0732013c939926d18850e661cc926d1a91194600c8f9e8c83030413d82511df9150613d9357003202b210dc4650d7215043f891cc81d7022c07586510436197462344f988ee3c544e5421b8d4e19040e0821a84e311f427c843f1e29086e010803708e610f49138ab71022203c665912f0f12391410d8a4701360ec407a82708d4f03ac62186410b6211cc01b843d0912203c722809b031a15fc6f084f88ca3022c3208cb70b6210fc23c8f15196613e621f8a4108f215fc2618f1d132a16e48a194bb09f1190607586410ca219769e7906c8ca312e4612464181d619045fd8651148d19063208c0b07323292320c64117ee0e6467a46418a3a19041a98bfb19361972320c51d0d4e19048ce8c9a8d4f190432ecfb50ca31e2440893eb192d19068ce8bfe895b10f444e40eb9fbe03aa086c47908ca10fc4f280bf1e2a19743458fed074a235a075c5b1021a03ac23284ad0c82018456e83a51af903ae08685b101d624143288d7f0d1f10fc58c89e50cf73c7402990308ca3241423c843f1e2a0e946a440eb81d63294256c56d0046043c21f80bf093a3cfc86190aa81d716c40758a8d19420e9621f80bf13ca119478e9463181d0b864f28c0f017d03ae087856d01aa0544011850527d6204440c8ef10efe1eb43e293710a6203ac7de81d905c21fcc1d2410d8b6204342568cf5097217166498061192112b623285c5097212b4320cd8315be272c6bf44ad88ca018456e843f13ca02fc34584ad216235f22f5cca300c232922e2c4650b8a33bc55489cb19d517162328061154a10fc4f280bf0d1612b48588ce8821b04343d38cf4894f11942e2410d88ca129c08685ea826b094ca069411026a3aa2086c03708e6008c21e8ab70912332c897820b101e0434722809b076209c22f5cca50b8b094c2f6940d282204d47d444a78b620c7457d8465087e02fc6cd83ed8a2a11dc78a90ea863b15b49f5813b90223bc475d8fd081172ecc25383ed0b8a3b4c09d831d018e022c6d3846b203d0c7609d808b0c82022c6568077018e07045128d0515d62bbc2828023288a36ac1fe843d156e2dfc8978ccb063a21f209dc08b018e53648fd825d02f2004400a917708a6115c6d385dd08e2194409d8037047a099c2f588c08ca31774238887b0ca200dc6829121047a1e547f846519916334c0cb90d28c830544682413b82a2322a045c16d018e094c8bb808b08aa004c09d819f1b4917ae8bd879b086a213c970842e8bb311ec02784c7098610422e2c3ed094e3b4c2e245c78a2a252a2e2cd4308e2487c4098ebf279232b210fc15d043d129e2538bb286df08641b7453ba9b214ae23594db211914362f38b04894f0fb476984a7195a350c25cc43d22e1129e6d28ed31b5243f46568473094e34146ca850502ae3fdc54580191b56065c8b244a782f217da1f6c3ed18791216a1892d687db0fb45d943fb84aa50021f6c3fb07da0ea46ca43fb87da0fec24244918afe3e9a242cda9195a01842398da726b606521fdc3ed004236a46ca8061050e4bb40b58da71d0e350c36b856d19aa369428281af1a09)) (q (ReplayFast.packedGroup 6 0x169c2d286e50e120d2c6f68672854336640af8d4683c331f412a85e7188212c486d8517087e484c008801520b609043b4834f08621a84873408d811a49a45618c4101e7488406fc8110f1250f2046d2691b31000e0018baf011a000c6c3408d8006147404680f300c210fc936877b01be1efc03080d30e1a18b415040df81e610fc520913b16461dec93684ad01be16c45798ed7033613042638061094e07841f183a103d2077424680fd0ad62532246c2350c561aac92943a180c21c34316863701fa15ac31d84d911d907866c281e11022313c6ee938500420e84910400f801e1232256c69301e5129e28e8c1283c328843c48fb5189d03ce07981e107db11ec027843f1646176406980310205078693680f30a3a22fc0f083ed0c9a03f4395858b087e1dec59189e5017e280c94d877100ae263a223c6ad13c90fb62d88af308f607841c9c031211e096c2f3894b202a39620f0c0f308f6147406981bf0672118c0f0843f0ef60e3e12c821a86731934150c0fd0e56073a0f0c47b037e03cc069851d117e10fc3bd8b2303162ac43b484cf114103ce06f80f3054249b42f9864d08f6013c579851d0b6203f4395856b0d9e078419c9257087e1dec5918a0b042a131c32d866707c61bfc50e8a6b1cf50ce623d804f206a47a4609894c83c314745108705143a07844ac42a181e649b423d804f20ae17cc326851d01fa1cac2b586cf24ae0a84382847b009e415ca0d85190dfe29cc32d8a0a854311ec0278a1d14d60ce2079c0f3054231446f186a71a290a8693682a08693118c2f3825926ee4fd4887948a867f096410d8598863b118c2f2907329710a8623d851d087e1dec5919209098208e69bb8e7d0a36282c3628fee81e703cc628838f1bc503ce8db80f2843718d4732948c81e711ec027905715e616c421f877b1646282c7328769042a131c26984d50452196c51182eb0c9e0fa419d8f6a811b000c1a4821b00c20234660823901a232641d9831d01e508e604685b1054102361a48393047203441a4946b1b0a1194018808d02860ecc122806107da426c36b851d117e0cfa1f6c4b91aa90e4e030851d0b62043211cc5b104e2363210dc003069208e406883b308ca00c4046821b04ae14740c2421b87da0d24068946b07660e4c3268d8f08ee36142328031011a147436b821b11f50fb61a480d124cd08e600185b104720a821aec64d01f908e6001834906ba08e42d882710c9a01dc689839301fa37746ef8505076615942b581f110ed08e6001835d06921fe411c8393848a19341c9423982da119458282391e350e4e6ee8ddf228203f21aec349006216c4917835d1b1a096c1d4435d910e0d2661c865d19510a861388cbe814311cc1ae408b8c8e0a82001c08b0006028493680a1012a0e4a170cb6f0c3a2d82117c47b095a3e120b4d26d17d902862d88169045e0284030851d094e043209dc465026902865c38473014204ec5e686b728d62eac57c8b9882773f7c5d5856d0276487a050cb8708e62fc481c8bab15f2487c5cc881128d63bc423285e7160a0282117c5b102d208bc170834901960fb42238b7908e6467413e8f9f04a2081c8d48645142a122c4088ef1171a2e749b88bbe888f467429643ed87da2e1c8668baa87db08bc5b88b5d16c22be41f643498b620d221f6d19d16bd08be170834917622d8c1f68447045e09342259281041a2e9c5458a14888f2e14239867a87db2e1c5f88bab08e609347e74349977209c613886ca85c301845c38b7108e60b849ba8baa85c30184130c6cb17d905a622381690d6e0974a35856502860982159c0351631098613085b108ee119421f8f1d13ca02fc78a858f21ca408a130cacb0c7211c424588111de22c5c2974169888e11c42d8826102d20acc7ef82e10a5a0d2429842e18ada0fb451e843f1e3a144c1704349891620447788ebb069114c65bd8b9f15f22e3a296c52d17090d267e883488a5b2ea457c8b968567111c2d88261056605a21f6c4770ad228545a78631087e3c7438a82e0856711942d8843f07da02fa0b4c1691fbe18e4238851d0916204477882b328ca33fc5cf8349869233d2159c639159614742978531093a02fc21a93170dae366a0b4d4970c7211c424588111de210fc05f849d179205a429a86d717d5098627c8031147640e428e8185207218e4238848b10223bc4050d0390c7200c451d814304c243b4232937d0b4e0bac21f86e3017e127429a8d9b0d92028452c834f1ce90286a0082b30141111e2d8852d088d1be621f86f88a5b14b41cc856d17391c1e3c3803523791be62f3834529ba090422c82092139111e5ae85b10c3e2db42238b5f15f21b2c5b044478b62111c5b684770c3e09441a2843f16323c74904805324d60902373c18f2855111e223852d8c3e1b2c5dc444781961474558818b088e11c4296867b282e4dd45cf467ba6ea2ea2296c8a30c8e28548f644478a3a2ac4065818b16c215b445088a316ca28c428e844716de1b5c45387570e09111e23186471396162a10fc5e7266903ae78a86ac8007022c07580031da6087a13fc87308f6013c3b7421f811603ac00186e7043e18742ee8447087e1dec93684710c3e1dac0c68c3102ce41b43c3945304264de210fc44724da187c28e821f04fe31f41cc856d1af909fe21f8b23098e1dec936847b04be) (q (ReplayFast.packedGroup 6 0x76c065806108f210fc90990db0b66004400a842f0b723f2c2d590c90cea1a3430f827d1d523e7c673850f20be06044268989029a0e8c44d8897114e22a445283650ced0a160ed84ad1961076e16192690b0a018423c843f2426436c5208f150b6600442178f330b723f2c26390c909fa12bc882811d2286468c0f6845d0a02076c0f58281050a3fcc162862b048a153c1e5833d28763a32161c2711b6d0236001808d187907ee86d8015050e51fc7cf8ce70e92417a046cc41157a310a023c0030b62011c04681fb05860b1c7028faf1ad224340c681af1a4a3b64753878908924e62163caf3058e0bfc201839b06b635942cc8d21269e2d0c98292ac8b3300840a387551c0d14c623d804f1f0a4d5c16892890a5f084c91881b886b7191c2c1835a8737119c238847b15e600846a1839b0a1e145c22f85e30bca41f474c86f713363ddc0a192cc873717341cd44d988f63e14169900b1db5100e233847b0a12273448680f3290e117c83e81b3297a1c8a17fc40309b211c491088110f124e4417f44d988e2136430e8e0289b3359c6ac824d0329100e238804f032e243424481af10221e2417fd0e11f690b1e060892727ba161408e8cc9182e0e6a161cdff08e2488440887891f6a3ebc6b193890c3a057ca568dfc83f731846338faf1856187463281fb18c508be3788647043d07ee233847b14f61424a43845f0bc615dc2618e99127e1332046c047000630f404681fb04564e7464e422b87e6350a0fdcdff19ae35a40fd815924a907ee0c6890d1c0903ce2bb921681bf0634486408d8006011c61e8da3011a335c239843d0b0a037c6f483f1241d037e66b847301e5023600180471b4630f42c2808d01be226440887891f6a05340b28b431989037e233858501be097c37e817d0a962c3421e803708e200848b68ccb241e203c08582c31c8a42bc0fd40df9b2a037c44c408d887a32b48b6880f1c8a00842388a3f048a44bc10c886704ce02341f8920f058e161c324408d9b4e4d6c3bb4047811a000c2d8822b080649b426c822f0042118428d8faf087e484c258836d0ef62c8c7e5858f1d0e40c426390c905fe0c2c97e81b909fe011c2b491d32595146e2388e2a89b316c49368c7d045f2bcc23d8edb045e09543a044038456136420144f7964610d497993b489b349b46e08faf0c3a10f49c5916d049a20446a08789272241ec67a4403a4da3ebc2f9846104f63e1486d843f242612c400a877b1646166c2d9858f1f964324818810722ce0bfc1858121037213fc28793910ad2160c9ca89870806192411d8e7b048a392c642436d887e1cca115c36d24da08ac71044b98c8e4e3a115c46308f6013c7c28faf045e08ac331436d9b7618747d78d46811b0234001836c895b351c1f9c43d079f070c8eb436d879e16c41f98abd19ca09c464f836d1e190fce55e83f28837005c8c143f3879e16c46dd8271087a45b40e18d46879f0f3c55e8c04879f16c455e82710d6a30ba1b7d2b71811023600185b1011a16c41b78c4319660f166e092130b36436c00985dd1c7e09341e28d491b3605648c1944724a90f1686d8011087e484c25884610542366a1ced219192d0dbe658839d18ea17cc1bb836f078a10fc1e7824507e217cc324843d006e0084897917b267a483a1e7c3f1004231a4663878f0f0e3b44722886704ce388c5a98e25219e4b4c397859b0e7a094442889bb0d7e1f4a1b7c39d18ea00841bb83f3079e091420d80cb087a2adc1b7912e88370fcc2c4843d241d0f3e1bb8194878b032c46d858b0c9223b21cecc7506ee10f41ce43a1849a36621cec021147e09346cd41018962436c21f92130b0a126c08043718d4222e2150c17d0b0a13dc67d8fa51bdd06f621f8463083e186c9628f1520e5054e81986dd0de60e72045c6f3011504062d285a70962118c27b917321cd0236046810102a631f40de80cb1c4211841d085690962436c21f92130022005494585b30e520a84324927085431bd41f9876521723f2c22c842e837b38840be83a10ad22a4c25890db087e484c27b8fa5002237bc762415384a20ddc23185e7157e054c01081bd054251f437e83710ad20f140a18fb50f1220442448435096213dc7828544878b118c2a5854908b23c1420d8f1486e3118c9658143096215345558f048543236c74792ca837b118c2f38abf29da0ddc1d088d10b85054e620947d0962436c21f80150936275454290e6820309440a9802105420dc47108a0f230648141e2810103790dc6934825102de480c133837719c6488c77d42a1868a09441bb846328f6179c9448abf0482006c00a8209202a0a8446d92cb0286463c583831306e10a861a285e70482006437c94dd08b20d5a0a9c15318ee07868c1801321b5054ea3d8c40811b0ddc04682a1095a054c1e785c282a7118c12a85e703c2054a256cc7d08c609542f38c4103c312c486d8181002a0782150c08d05420ddc9cd814d1f69054e1bb939b02a63ed21d0c02106ee52a20a9cd9902a63422150cc7d08c609542f38c410962436c2c280151f2e276c2a241e1963a3e5c7ae408d86ee023406581e105420e848e985c287430e842878a79094f51cc6a443a19262025c558864715a90a8601083772596474c1bb848b10221e24634824500424b2c0a184630542143c25890db0a2e484c2a68013002a) (ReplayFast.packedGroup 6 0x1943548c8f06561a421bacc4506cb3e140d7818d004a10e49b4861d188e2a2c81d84170ff61ffc72088131dc6308c75790988597037c00185b1227e352c9b48c2481bf0b2c65982cb01be0104001837506ca451c6a443758596037c020800306ea10e4012810f241a437c8a4877d0ad21ff420a849d00ce342a1bac0df04a6000c02080df06de4f346a5436f88d205ec8bb4365821e4cfa165c04101be16c4284846928ae3e4c115419388d205ec76393450d0e15ec284847d22ea2d3c2598aec81bf0104001843901be0b2c07d806106ee0d940c9806106ee10e46508ceb2542204435783078f1209148c38ad702be1bf46cd419380c2009421c8307048a491c20a84170b364dec1b789eb03261e021b7d2a110221c4c99f4365887203ec030837708ce00942448fb3102212743c494bf230d0b2e62180df8082000c21c80df256e03ea06fc2cb00820dbc020800308e624f406f8f7a85ef018462342e79072243426187b7038e450a165c00326d20bdc5fd4047899219cc7958374808301047698046854b22c46bf420f8c8a44dc82c820f0595011e02380610c3e01040018439054a0b9c1b28ee1207a17ac3ff80c7102625ec6748cf1275e165c2e2436585ce0a94023804100060d941cd80c700c2009421c840f09c2105c3ff88130fbe3fec3228cec86cb16c40018041008e0a941738365018e01840128439081e138420b87ff102643f43ef83a30c8a3fea1d1d3af19290e6e7708ca086cb000c21c8025081e018427084170ffe204c3ef93eb1516329a173c2e705490bde9e68002854b011c0018cb100c24f346dc416b88e6009421c87ff0ffa204c54f888a808f011c020800302d60a940828cea854b10e408282a519de0bdc4588ca485ef4234a6c816d075d0a96012843905ee32942b682a485ef031c81e87ff10261f7c67993af07fa160464982f382da44f2173d415000505ae0019415008f36dc001804105ce011c0b58db9196211ac6a3893d21ba179c5828d0885cf031c207816b0a7636e20b5d2b9008f11cc2388ce48083000c2d88041008e4f2c03093691c424da4030843901f64bb46bc82871d0e2bcc24081af03624b5c99285bd230e42fc3c4881109863b8c71486450afa403c73986ab0aa1011e0018041008e01840b58c7525da4d5463e826f804a10e4152416b80c210e488f826f02d609bc88f8481050e009421c92d70b6a38d484c85a113ba2154401844b156a091410c8ed10ada15ac2fd8c37214230a2137d11f09020184012843918ee30bc96b92b91c6a16842da844b10062ad476887750ad215c42fd85d518f61b243518ee6808f0104030800305ce0bcc001804100c210e4023816b04de000a179c04100c2000c17982e798fa0b9c95c42f38082000c0238061087209bc604847321fa130c49e8c1f1ef606347358773190509be030802508722a2c81d84170ffe204c3ef92a91819011e02080610006009460292a918ed01060208047000610e42d8826f20960bca17ac4c30acd0bce1798dbb1f5e0094161847b009e11c45798f8505a64d5c298825516520f0410992090866131c26e84d70972236c55892ca85e7389c7d78d7905c34a84408878926fd09be0208047000631041378c43058711ec242426f88723ebc0b5c8b118650106001804102d6093e9e58dba8327039c761416b8082000c63c866f2805010623880470006009421c840b058601d407d804125424a9c2ce85a31022205c3578fb30f12213c8c382e1229e46240b5849f0a52148c22885df049e1f243e387e50f6a1f3434a869705e60bd417b81930c4e4f5413742e188724a844088789230e11c40128fb31962039c99f42c380063104082c471280502360c6810b1cfd011e001804726d210e4623840b0c3a310461290d327ba3042023c00326d219bc95c4003808e000c5d7408588ee432c0bd822a8007011c6c3800300c20214434808c800702149ed8085011a011c001847b009e00c423285b10202376c21f86e313ca03ae0758102820317cc4344085808e0234161810108c2013c2f682911dd651fc7b480d3010a08d478c4101858602340238af308f611842d8921306da10fc0df870d1d0e1dec1f681e903ba163c08090c90209023604693db0585023602382c3011a32a461c93e9087a00849d0912e811b011c65482e10586011c04683650b62363c08083f31a7d0d9662785b107890b8655e82c3808e000c6c5422b858608aa023c04705c22eca1adcfaf09b24adc29842ff849a147a170c04700062edc55e8bb8858f2af45f6428596ba0b845b841fb88d245d4a3185770bd23a6403340478006011c0fd82851b4611a42f691751b490a162d893db08ca11e40308135021907ee0238ed3008e000c2d881fb1b4632b46d482851b4a0b0e0ba850f0a2e11a423b84c30aee2c148c28b4f220243ea142cf9308e608ac4af83ad1ef508ae2348477098614245be890d01e6117c75c83c90d3206d4188926a83f710fc01890db13ca13c46db41db82ea52643844047808e02340fd800303b636941438e8725da013c0d781971b4643dc87082111f6907ee001804703b60a1c743822b08c207ea115d26d1b6d076e0468047000616c40ed8cad045632b46d1843d1b4a161423984790a1224342618839169e068c0e3831507ee483a0edc08d008e000c2d8828508c2)))) (q (q (ReplayFast.packedGroup 6 0x1a207acd1b029e2d7a034c04700d2289400d8bb9008e01a406380f502da067c66c80131fc103d600d8003008e01a45db8ed3086e46bc07a847322fa2c2c5cc8a8b173503d65858b7481df3bfc5b240698006006c023806901bd03a65b5805b17c9037e21b8c5680d3011c03480c70006103c29540db84aa0b4c9ab85410032023684383512886393a034c01b000601a421b90fd16da018492d80da80d3006c001843700c20284034808d01b7218c1c38b2081432d7c5cc814d070d02365b58b0b16c901a667b815502ae2d92023cbaf0037000c207801b03ea05ac00d800303ea03d42848069008e11a4a2b812d01b5011e07a85770006006c0fa812d008e364c034808d046a25fc2b88c9923ba309a046c439081e31446e78d5508e6070c2b88a9880d303d428485b10af601a423e8b4f011a11a49a294632926117a046c0f50af6142400d800303ea04b40128439011a127479887fb1c823ecc87e8fa7089211cc0c68bfd209e3222046c00303ea006c5ac80f50a1215ec034847d169e20e402385b1098603cc11a81c705ce23a48a18e89111e03a4469406981ea15ec284801b008e000c0fa812d004a10e40508fb30912127440893450f120cac8c381430a923e9c96080f2808f006c00181f5004a103c02380ef21323772023c0f50036000c0fa812d008e01a423485b10a1215e404680df08fa1fbc8aa871722ea2d3c083848f09a617a48fa876521f60eec46f40df800603d400d81f5025a011c03480db8b6208aa046c0f50a1201a423485790a8a1bb400d800303ea04b402385b108ee036c5a78f4e80d3006c00181f5025a011c068872b01ea009421c840f00d203bc07e8c4f1f6612241d586af093a20443c49187028602341a986f50a921d6c3a7875f1bba17e44708903064223fa034c0f506b6011c00d800303ea04b4012843901420cac034849d1e62218c3ff881315320d9498f8d5725563552046cd8523be057c6aa406981ea15e4001801b03ea0cac0968047004a10e420780df0a921bd40468069079e477c6aa40db88ee14242648c5b01b647440dd855e81bf000c00d81f5065604b405080de811b0c8c17040478036000c0fa80f5081e011c046816b81de0eac2d08d8e811b11a40968025087216c49a28997093a064c17c404781ea161c395801b000607d409680250872103c5ac804701de03f47d98489093a204427a878906ea1d640b5808d17fa0c8c35743758a9205ae0a19187189d011e00181f500362d6407a8047093a0d6c79887ff102604b421c832b10c6050c0b58365a2da330a023c0f5003607d4023864d06b7130c8aa4047803603d400181f50b0e16c41ad86ed0dc20d9423e91550e2e16a402343658006006c07a81f509ea14242c3812d004a10e420780a106561224034880f1f4e3f14191435b8a12161c09684390a9215140a184570a860284894832b98a64aac628432397fa477c6e742e197fa4e2c66142d59dbe00547cb807380e6455a0fac1f505aa018400d8003081e364c327807883eb000c00d806105aa0b8407a81f50756166c21c80251f66127437889230fe907d600d806105aa0b8407a8003081e0c8c62781f50de2018401284390912348c03440df8286037a191c01b00c20b5417080f50006009421c832301a60cac80285830de21c34027847b08ce01847bb9405082217640c0838f1c650c8e00d806105aa0b8407a8003081e0c8c629858506b607d60fa8d9286b7119c378841301bd0c8e00d806105aa0b8407a8003004a10e48b68fb307562044627849d0b361e244f391870e8e09140a193131b090be60508fb285ab4adc07a41b195424d8a07ac0f50036000c0d8812d05aa376c9e68cbc85ab04b4012843905f211cc84c88b11aa906c600d8d8b01ea006c00181b1117e10e403082e10b9d06c60d884770b8e0b5217cc8b119310b560d880f500360b54068846b08ee521c03084c308d6096c2f3904725d2498c540824100220d04921843285ab11ac16a81af160a11fc02784c30b263a1a16ac061009e11fc2618433042611aca43825b0bce2c74137c25b165211fc030804f098610cc818837e841702e4588820a81eb03d400d8d8a81eb03d400d8003004a10e4207826f01de47e2137c0f50036000c21c806105c249ea105c47b03474f0c43940f58036000c1ad83650afe009421c840b0b62130c0e38995034601dc239803704de364c11a856b0b522a648a493d51022203c40980f50ffa391416a8ebf082a2304848849d04160ec419180e905f2450c27d8e8913ad09be2398e6b031a24f47bd41a38afe130c4ca81c7025a009420785b11b9e2a5413790991c6a16842b5844b1006364c76887171cd617ec0d186c9062a0fa47a84365825a0284a01435b80360184001843903622f4c050802523f10cae1958d9281df11cc077432b881e01840fac64f03e90b862388dde859711fc0308cbb1f4e4b5c22a838e8363006c61c8d8b2796000a06fd1870f12204494a408d83fe0234101401b81be3b4c00d40418c8e1bc49bd85830c322c342e985450b22532200dc0df0082006c032c06106b5006e001801b1b7e4da4621401b80060b2c06f80410b622bcc0e0847f087209ec7d68f85036606bc0d8836506ea05644318875093a166c170885d25ae16e42de857701e6130c85b871d0c561b0c00d90a90ce6) (ReplayFast.packedGroup 6 0x3102074c0e90872018465b8a63207903a60308dba81cf006c3ce81051961037e23d80b9034502868b68817109e11c44d3403d803610e403080a101be039c0748247007a3334a3d890b28f903a603092b706ee1aba073c299004a10e48b6879d0eee20441228ad70dfa53d206fc0a10be6072c0308af301be100c6e040df8142006c012843922da1ddc4088245048e2b5c37e80dba56e366a01ec43908e6475c01e880f05364c52050c0a100c2093a050c439003645b440887891f6a204c75f802508e23ecc0738f80801f0104023801b0006003c05080df16da1bf412f843700c22b5c408916d17d902860078069008e006c00180df16c610dc03080a101de2e92050cbe323563b040e1400f80d20104023801b000616c40078509098624340c680a101b64c1c084843701f603a45b08b5d16e6000423991351dc504262618509260e013c1738197005604245b78b730b42467a084d30325862fca06dc0a101e61c2c2bb84c30816036c0848b6f16e20a1433785dd254211dc40b880f109e46f41958620821303ec21a8f9108361a9206dc4c3012a013c8928285032e4c0c5d48bf1172e156c8b640a18aee1424030825f0292119c37e80a11f2215140158435093a036c3378fb281b7018456b8a4510224a845d58ee317e902860308364801f01a402080470036000c21b84c3081e0284236816b01b6055c07d810916c22dbc2d09483160a15b45b985db0d9e003a0abcfff05cd042607d8b5d16c24fcc5af40db82d6036c5b08b6f16e20a14238807705f2497206dc02926062ea41708bf08143130c03080a101de2e945b58be708e20564761938d01b5028603080a1174a2dac5c98be7028e0422050c06102ea0282077d04b02ad028605080ef1716036a0bac061058505be0d7887282d72dac9818be482af22c45b04109901a21d469e8be8811711cc5c140698082011c00d80030b6201a421b91fb04ba05e424b94d907e2024c008917708a60d5c00f80c7081e022c0b5815725da083c2d08409082e23943ff921110260424556882b170504262bf84c3021206a410181c71edd05ae8d78bb682af2e648968be681172e5c8968be480d30104023801b000601a41ba808b21fa05aa045c43704be05bc04586fd257a055c40887fd00564d02045c08b02a743f45b6408b84be05bc1f890fd02a6022c556815710221ff477a8b2107322eda034c003086e000c00d8047008201a41ad843718ae1bf495e825f086e055c4088ad716d9055e9508bec80d30104023801b0006103c128806900c23e7c23c940d08da0064754834718ae10d40cb8f2f1e6503a607d8b5d25522dba034c0471f5e006c001806901d210dc20580fb01422dc48698b6e80d3011c020801b000610dc034807f96e2412c5f34069814200ac95092a71022166c3c489f120f62dac8bf8b7280830c8c03f8469008e01040ba94110b62000c00d804700d20c8c020807f1da611a40ba825321b2024400f801502ae08ac1bb90991775055e287840f256e29e482d82b500f22efa03fc07f008e006c1ba800280ff01fc6cd8003003601fc0348ba716da2fb40af838680ff01041918069008e006c001807f00362ec203fc07f16ce4adc0d884730056056c486818d02ae03ec3b08435200d06c64558b5c8293119c58285e308ee03cc28b89cd0d3a195203fc47708162d845d58b9f005211c45b38b77256e2ea407d85dd049a10d403f857709861c1c3524041864601a4023801b000607d402081b11b362e547698469081e0d440a48b7908e6063c23c827d0bda094c754823f0a020cf409587b1102a4e5c244435180c22ddca138ba88363010419193ef03e901062d880030036011c034832303ea0d446cd8b951da611a41298ba7036201041bb90bd17d506c65f68b8317de05240d843518b62011c034832303ea3b4c11541f5808e006c00181f506a20e3c5b6806111550e3e1a881f5064601a4023801b00062d8c030839686a301a40fa8323008e006c00185b1071e0d445b680fb081e4e5a1a8c5b10006006c0238069064607d41c7839716be2d845b8828516de19bc0c7835122da204440787fd1c8a026c0008f0a872f0d4407d438fa56e366c12a8b6d174e119c5f6839700822fba0fac0470036000c0fa837580c2037a1adc06118ad07d61918069008e006c1ad84d9174e07d45f6435b864601a4023801b0b620d6c5cf8bcd0c3a36741b2caf308050d6e04a832300d2011c00d800315760a140b291870f122044023801b012a01a4142832300064d249818351886a3e42191c01b06462eda195c5b50ab10c8e034801b00063ffc5ce4321886a50240cb42f98a422042173c06116c22ea407a930285c311c48b4428b96ea2e144c98b8683eb18745f541c38c72445c24341bba0b60ad4a2041b187aa0ffa07ac435237503be5ae93f316c1036e1c38be7170e4c2c5d5406980d2036c28780470036000c2078f9301ea03bc5b2806108ce2f341458585036103d6001801b008e01a406d843701e905ae5b6805b17d5055e85e8b6e81eb2b9c5b181650375036e03480471f26055c6cd80470036000c0b580470036000c21b8b6301ea103c0dd80950182036ca4a41bb81f601841c38bbc82af01a40238f930006011c0ab801b02d7016c5b1415780d2011c7c980470036000c2d8815716de44fc4554157a56e)) (q (ReplayFast.packedGroup 6 0x3792020c6cd286500ce662834319ad006e0008c3c801f23dc7da4001800211cc85e801b01f500060198001053204b400d8b788003006c023800f000248545bc4001801e011c00d800128d1006e012801b121e00cc00d8041053204b46594073994215c467640698ada3382020c01b08ee010421c8025098649dc2d0821d006a120a020c03300e6006a000c001008200cc14c812d00ea2de201ec6a51e3a00d42da8e5321c6183a000c0410cc200cc03a8beb00d201d40198041053204b452d803d0c3e08ac01e806908d201d40198041053204b423b850908be2e1430f9345093a0c84238944d00023eca034c03300ea03bc5f24041820a11c4020803d008e097403484b7003e4262034c041007a024c034407f802e00d48578cd880d310dc034807f021201dc082807508e245b44078e4502922e945c993e522650526082916d102211c4290410980ea187c019840b16ee0a2c5c0410580fe04140198075007a01a42d8861f04562faa082c041007a024c019807517ca01a4296807f80fe00f207ac63917c501d600d80330f3a4aac039c299294d00f60398b630066003c14c812d00e600f4238840b00ea00a407a85dd29363a847c684350f1e1e1c42791c50a0218542388b770ae22e245c186311f723c7207ac0290066003c14c812d00e600f42388ba9170a528c1368be501d22e5c21b80f481f30f4419340f5947e1d8c99c858c81d3371c0c7837c80e700f423880330872006c3ce916d05322044096878900e64ae460440739db2258a01ec03300d20a6401e807301d204b407c40e98a3a0704238802901d203d407dc033177503e65b7866116b903d612585dd1d423e34139878f0f0e213c7228917076a442a074c033053204b42389131170901ce14c812d08721e748b688110ffa01cc3ce802508720a640968471293632d2039ce35181100f60198069007a01cc0a98073006601a414c803d025a00a407480f5071200cc7a28bea81eb00cc14c812d01d203ec3c7884f0a6e00cc87e8bea81d343f45c1407380d200cc2388299025a00f4039826d00ee102c01580e916de2dac5af90d30a0a10d43f192ff16d903a623884370066526c7d984a517c901ce5ae8b85170215cc5ba403d853204b421c80250f3a45b4408878908e200f4a018c04807b3a8435d4033806600f40308bbc806700cc23880f500e62c0400a801f002205fc37e846b28fa3c9c509859b23c228e421a842f086211649ca407381ea00cc0398041053203a4068840f0bce096c0ab92e90f964afc58e40e988f601cc020829901ea11c4019806104b603a476d87cb0b36276c9048435249d01ce01980f502f611c423585e704b6423c2e08edf003e00541208a13077e417c07c8073093a512207ccf97200103d601e8bb701df10dc8d740e784b605aa06dc213163901fe7698046806700f4030807f17da4adc030803d00fe2dc40198bab001e0a6406985f317ce46ac0b0856d0f1a3be472f80db1e52537c0ea8bcd17ea1bcc5f684c30afa23c447580f9097a206c410908b094619e428186da81b7003c14c803300c200f403f8b7117562f9c8d587891022034c0c68873146a2e1a03fc03d00fe036c5b6407f80fe03bc37e843701cd03be00788ef01b74adc03fc0db007a01fc5b640db807a00cc03f8b61001e11c45b5921f101e391406d843501ea1a9418d8b5c81b700f4019807f01de2daa03fc471006600f4014807f001e00cc14c810501b610d403091bb02e9036e0148471007a1ddc09394a3176d02865168a15264101fe5f194a3174d00ce01e8061006601fc05092bd17d90286030803d00662dc40078bcd048e02840308033007a01fc55d8bec814323545c3407f886e018401e807f006700f405080db257a2db405080db0dfa01840738435021210d4050817d0dfa119c007829900c2103c12c947b02d616142a5803308b2040a084c77b04b251f4594903081cf00a48b68d230eed036e01e8b630142003c21b80e701b5028621b803d014246bc5b540a1820a003c0508109029210d414c806102eb0964352816b8bce00640298241212a498a0a4d16d10221e2401e8f45171a46245db40a1886e0284084c03d1771041621b803d08e245b44088789187603ec2528b6a81f7496c8c340e780520d0a06fc46b1ee500f600d82990872018406f846701f600f407387bd02fe51d437e80d10ffe3b1c40983770911039e01e80fb01ce037c00d8299004a10e4082810901a2052420b859b02af119c2f3825b25d2055c3e58f9682af179c9e8414980c2298c675410980c203ec0828377007a037c012843909123ecc408849d0ffa05ec23385e704b6423c2e082d52681041695b80de81f7039c06f80611576370201ec03d05ee039e073801b01f6037a073c0e700361e7401e8bfa81cf006c06f80e701f70a6423883ab0b3603a62f3825b12d9039e06f803d1576310a06fc0df01ce03a206fc06101f636ec07d80df0036041458882990872018413782a4820b009400d80fb01be00f414c843900c23b842528c35166e30ec9a98569034e0b2a07dc0df00360a6423883ab0b360dfc07d40df80c204146dd8105021210e403080df11623532084c03d00c204247708c34821300f4030843918ba2c2c61084a5187643f49a941058036041407d80df087245b44098ebf23d6351a07dc105007a) (q (ReplayFast.packedGroup 6 0x3fb4114810d0b7205b410b8b2509aa134c1f481fd0676175a002c01b001e00040018299087e27942cd810101de00145f38a5104622f1a002c01b0002000c0078a5517da00146cd40478036022c0008003053203bc5f180471b3503be7e380ee8203006c5c140e5957a00e400d80e516ba11cc51780010006003c5b58105091620444078ef11d763914080843f0d4a09c400c803516c2230457c92d104ce2d7c5b2834519cd0406072801b16d60404082c01b01ca28bc2b6827116c1040601c80e500362dc45ae8001000603ac4078e450566394a072c68f08ca11dc788868f001e17cc07284650d1e426c00785f301460432072c43f1e3a09c44f285b90cbe16aa01dc03d146500e6080803396c6006e07280010006003c00d824b00423d343c587891d7e2044019821d087a3dc45538e6d1dca226402f831f15362a5c13a4033801e0004001801b1e9a1e2c75f87871c821e3c768802104960394019829908f6087421e8f71032a0fac7368ee500be0c7c224844b18b2099c1d38007007200ec2fe873d1d0e32ec0df859f031a2cb45988d21045a04bc3f391b906d221bc359401b8066006c072c0330002000c14c821d087a0394066906281cb10f40008003043a00cc00782990be649b421f8b230ef6131c0728a4122762c8c26084c70ef62bcc14c8229020a22d416c82350c5a034c2c483e91d0e25cc4be81a516120a74246826512dd0396326866501fa262c39593f91c7a1c9c19783370e6901a628884be806700cc0008aaf000500ce0198069000232b2034c03121b6042421e800100060874034800f0be6052414c822908f210fc4f280bf020a41e47f682d912f2163c086842b02da135449480e5122105260008003053208a421e821d0066034484141099f8e00040018299006603be06893ec806703bc2348101009e01a487b803281df04040278109000201a4077885f1a8503be0008003001e03bc40b8eed1f623652084c00100062bcc0348299021202e40bc829301f60b644678234821304040008d43020210f40008003043a486c077c00127d6368a034c00f0be6000400182990c9a04240348149001e000400182990be608a410e8409133203bc270414980d200046d44069a7b601a2084c101001e17cc000800305321934114821d01f610246d480b9133210f49fd921b22d90406080800e80d301a4084800f0be6000400182990c9a08a410e84091b52266427080370066513421a803c80d304240188465087e108c27880688213003c2f9800100060a64434804f0c9a08a410e80fb081202e44cc93fb1b4615b44c780330c461a92082c29916b501a60348dc10002000c0078cb315fe36dc00286d880d30ddc05f849d13ca166c00080030532003c06883b31cee09140a18105219e392c41e8e451fb601a46504105801e388c6bf856d24dd011e00780010006122c4088ef11d76124a007c047001e2eea023c1cb001e2ee427c804681d7122c88980db88e62e1a023c0011765010621f8b230982118c027847b01d6108a007c0db00820004001800f00460732007c00f008e00c42328041087e3c744f287bb0841036e020800f10d2011a03ac47b0465011e0008da70083003c0e580410002000c10e829904b6018403a80310ff24a1c1d48cb3087a011c6e0407580023694000800300c20a6412d80e708d6179c23b8227160a130c21982131426086c58e4041801e2bcc105847b00c2072c0008003053201041c983ec8083010421e800100c2472c001821d041612244098ebf00be043c6a1404188f611ac12d85e700c20004001829925ae089c582826f01b5003e00080030532003c0668075008103ee14c82e8801f003c6df926d0083003c0008da6801f00040018299001e025406686570002000c030804118ce03be21e821d008f008c3c9404180022a9c001400f8002000c0e58299001e010402380cd0cad011e2f38af308f641ac3ee847b15e60004001806108c6179c14c80470002000c14c847b04520874579806109f24d4c21e80ef048a2ca4244843f10261dec591898b116a482475f85bf2062131c32780d324c6017c32d81bd07d23dac08582eb0ea60cea077c00100060a6402785e708f641ac1148af300c2118c21f877b1646262c45a896f24121254263864f01a6182c11c841f037e12d427484d505123dac17583e90675010600080030532010406680758002000c14c86568083179c579847b20d61f742f3847b15e6118c030800100060a64020804784b20d2402380d3039e09fc37994cd0c35011e12c8b290bce11ec8358061236e39f42df8a7280830184023804108e23702023c5e708f641ac579846300c2000400182991976089c582910f0a22099c1468f651cda09149fa82410c36193c1049042808310f400080410005003e00d800f006700046d2400f80c2000400192b708ee011c0078cd71bfe013c5e5816f015e10f410e8d691a4a06340b090c4801f4adc01080610002003c01983f519a100ce23880010006013c5e5816f032e45b43bb8811024e1e248b4938900f9003e01080010006003c21e8032801f0004027816f032e4d84007404788ee4adc01080010006018414c80cd01a6013c96b8cbb032e085481882671416011c6ff8e6d048e37a48368211067d011e8b687771022091c3c4807d008e3d1467e404782ce) (ReplayFast.packedGroup 6 0x4dd46a0403b807a011c00f803b00020934106856b00de441c04b401f803e000485d8f9d1961007e0008f9d1b32000400780611f3a011c1d084730ce2007c6a393870f1220449b2806f220e3892037c001001e09f42f6844100920dc479984790ce200bc322863d0e320116263806e803f3e74220804906e200bc064804520223f0c1f28c15003e1f0415c862e80df21e44ae406d84a20d04a0640478002435c020d065000100f681f8000803f1fc400f403b9f3a0002007c0011f3a003a019c24b0005007621a806a801f00146db803b0066028c000802f008e01ec007836b0082033a007c03d0066028c000802f003a15b40238033000a003c28d91ec808f011c01980051a91011e01980a3000200bc036801d8082000422084631cde169c2d28033014601241b8802f27ce0dac01d80cf003a19cc002804708b20ddc045849d099615b424588111de23cfc84781430a6a0284364864f00de342c988834f1b360ca43a886c6814314d44a686c9010e0dca045c0010882118c73793e70092139c26793d90ddd01b60028033001e0004036886518f901b60028033001e146c2b6803b0002110419c848b019e204405f864d1de2127407e8f3f0e56162c340815d129a05cc69b4047888202fc4f28049128a10b494d928e8077000401980a3008e00ec0028033001e388201dc0010066028c01d80478882118c73785a70b4a0dac9f3804906e2132c0178255003a00e43398f6709aa1bbc15782c107f61af410f403b807600f60028033001e35f201dc03b000242ec002837726e900ee000803b007a001463f403d800a000401d803318620014000803b006642ec0078c7d06d6301c000844108c639bc2d393e7093a4d54051804906e20c5c2768af910223bc460e815d0a6a1b2410f8255069e0ad4a1640338002006e0248115007d003e00d800506ee003c2f98033117e122c4088ebb0672033c6ec8ddf0be6000422089e50c9a166c9b780fc806700cc0028db6806700146e0801b000a0ddc01993751a9100ee22080c513ca01b405f4033800a028c2f98001088217bc01d803d048a094c9aa8032807b1104024837104ee08f413c935f022e0abc377403b88820824904845314ad00e61098277206100ce00080490882392c2cd8e6f2366007c229849d0dde404421682b7058226f200fc04908823f9a001d23d0f1220442b6848b0892112c001401b801e001433f8000801f17cc14c8005001e007c14c800f003600141bb85f3000211044f2864d0b3603f439589310b16122c4088ebb00ba1b24167401b801e001414c85f30036007e0678338803700140078377053217cc000844113ca02fc2cd849d0c9a03f44988e23202e1b3c94c824510221594778930e801f001414c85f30002012423d88650c9a03f4007847126a62b0c6bf824b051d003e00285f30532193407e8931091620443c48e67000a00044328c42800b441c0004003800200bc91e816123810006001800100362eca001c01b1772000c230801f08de3c4401c4003803e006c001803b007a011c04540038036000c5dc926d008d000e21f801f08de00e40008003000a003c125807b00360a642f980d30066022c5f18ba7009e1dec3868f210c5a03f2019c01f08e6001400d926d16322e045bb801102c2007c22584490002000c002800f0496517a00fc0390002000c002800f049601ec14c85f3087e11e478a803308c2436c2589213157a004400f849b1e6610bc7c684c70b723f2c2b490c90b5613fc8828f770cbe1a3405082a103da07ac132862f1b350286069812103020cc424685e101f900ce019803b007a011c00d8bb8808f00e40008003000a003c125801b04e22c6487e8a3314a6184451b80351182391c7ec403d8ad200e423c843f1e2a006c05180a101ea1c5c58c84c31e3a18c400886830b7211549c1403b8ad200e423c843f1e2a29040008003000a003c03d801b053217cc027926d16461dec89d80f5155a131c260872b01fa0b64316862b07d202c474381e31dae1aac246876509fe1a1c15640398036011c01c847101b500e6023800100060014007824b01ca00e401d80eb21b6484c00f89c6807710fc00d80010006003c01d82708073039421f80470072001400d800f0002000c01e92130b3629f45bc403d8002000c007824b003603d401e8b7725022e02072c01b14ba03941308baa81cb0004001800f000a092c00d9281058e2f9a023c0e508e2011a072c0390ad2003c2f9843f0ef603940a180ef242644142c790c881df49b4075c0010006003c01c801b053217cc556872b06b9039621f877b0b6a49b423d804f01d6003c02385dd007215a40008003000a092c00d82990be6020442c80e50f1e166c1338ed1109e484c94685ff0c422ab4364870b0c9a1d9a075c00500f60004001829901a6011c01c8569003603ac386836d01e903ae23f80a3000a01ec00080030532034c00d800f15e61c3443984f702de099c2ab84c901ca050c5c5846128262812072c0010006003c125881f010210d43c7877b109e19aa023c01b02d100e600d8039006611c40b440398002000c002800f0496006c09980ea80670004001800f0e06001601c80e5006600c486d800508f21194018801b001e000400182990be6011c2b480f5155a1cac21f86e301fa279405f8a411e2a0b6434580ef05d6))))) (q (q (q (ReplayFast.packedGroup 6 0x477a0c9c03727ee10ec8268368804b025c1a180250986071c0e290fd08764fdc0c980eb0a0a054456286df031a1b3c7358d928327018c28e819303f62b149d7818d018e39ac11941fb8afe265423e8239050a03d406391430c8a1c5c1fe91390d0605e43e141938b4240f44018ed10a3a1b3c18b86010bea064c14e41c5898610ec87893f70266071467a850502a22b1436f818d0d9e39ac09741c58b42071417c41938b4240f44018ed10d9e0c5c30085f5028617da012c025081600dc03b81fb21fa064c0fe80f927ee38d406a83470415064e2bf847d0a122d3c9fb8063032600f20fdc1fb08760db20fdc095087607ec1b2824083f711f42bb8509169e130c19481fb05c10db61b2811686d72c2c89683f104f10da69c9813286cb492c90640f181e249f20c9c57f08d205ec0c9949106510a0638b864508fa18f483a82811ce61aac891435b8d5613fa1abc18b156210144a04351a74e04121a4c0d5028a26d21a3c7fb289e1db21a1c0710683441c04b433fa88e070a19cc24901150cae3fd9012865311a48ba43278da21b5c0f143238dae093415787110f1a113c72f8f12864300fc051431b807e06fa18bc6cf0bf50b86284847d169e47442af871f0c660b840da43118a1e117a184d45508bd0c1e3d190aa8577270415d89f685f3467413c414b8296058411c42f784da049c43842ed84ce063415c42eb849a09e2174d1210f2a44ca173c5e704b64ba458e40f182a203c207dc05501f506ee12a81ba856b4f0415a41fba76607ea13bc20704ed0b861868308836f058c0db42d58c524642167c46329990b2e25289d0858f1ae437f42c390c21c84360854485830f7413c413d8a3204f215cd36d08ba47f215bc08b1fb601c215ac5e704aa498c13b8fd48563050c901814c855f093404142ad8a2a3972153c3110b7e2c92000c0010c850a96000928485430004176429d800248aa14dc0010f9d038600080e0851f0004525428b8002386a142c001157109fe0008b4884fb000459d42798002365a13ac00118e109ce0008c6e84df000459f426580022cf2130c0011ae5097e0008acc84bb0004568424f80022da2120c001185908e60008c1884670004639423180022d2a117c001168108b60008ad2844f00042ba422180022f7210fc0011b61086e0008e14842f000470e4215800235c2108c0011ba9083e0008dca841b00046eb420b800237420fec00118d507d60008e0e83d7000459c41e38002384a0eac0011c1907360008c6c8397000470c41c3800235ba0dfc00117b506f60008bce836300046fa41a3800237c20cbc0011be506560008df882eb00046b0417380022caa0b7c0011bed05ae0008e1682d300045ef4157800238420a9c0011c3d05260008dd2826700046a8412f800235d208bc0011ad904560008d1c821b00046964109800234ba082c0011a0d04060008d2a81f3000469440f5800234c2077c001172103ae0008d1081cb00045ec40db80022f82058c0011745028e0008bc0814300046d04097800236ba045c0011b1101ce0008db480e300045da406d80023512020c0011b5900f60008c3e807700046d9403980022bd2014c00115ed007e0008c5e801f000453f4005800232ba001c4770a12117a000c0030002441c0364003808211c40008005217600fc001800f135a4a8490581268007000400184370082001485d803f003e362c76a8d3e803f00048838003000a42ec01f804108e2022c69f40038002001485d8003220e3732002c04100f611c40028001003e0a6401f80cf00e200a421b89ad25424a9c7d98245024e20442cd849d1daa00ec658401f803e010400292dd0079007e020803d0072025c0009107086e007c2338005045e01cc1ce403d800a00f2020c01f0002028440480408143000488380051965025e0028ca880e3000c0028cac80df095482d82b1288100ee3c491870286070400f8ad712da4c4c3788605253a5302002c005007601b600f80611b8100ee0368473000201c401d9107004e528c6db403b80e201b4239801f00020104016803b04da012488384431b6e15b457c921f1a16205c40c93111dda1f146cd83d102c60a9c83881d8807701bc01d407180e2003c037806d003e000401d826d01d203e48838d0b28f6366a038c09700e2010204bc095003e17cc0e58061000630f457880851b49022e014801f086e4a8451f8307102101c621b806f08e6007c2f3825b28a225b2037c06f001e01b4239800100e200a4a51924c80e3000400f90ef20c901be007806f0002441c014801f08ce01b40e08473045e129c1ed406f803e000487792b7188501b60028d490073000c00080710192046c2218fe31f1e000411082230092110c1b8801f0be6072c03085e704aa416c15882790eba21e481784c700723d9a00fc01f23c60002023c18f214d00f60019471000100ce0b881990e11007e002800f284e51bc000400f800a3694001c00f00c200146df801f0002000c01f8005007a011c0198d48808f00040028606808b1b247f9403d800600ee0028d8c803f000400f88650081007e007800108f225142dc8441000600fc030802f10a6259423280ce80070004007806123c6003c0018f9f003201b40008671005e110479983710089000e01d801f008e000485d8cdf007a000c64b403b807600f40238473003e) (ReplayFast.packedGroup 6 0x7642b4856f11b6378407a810d204501be037821e819b00941458fdb0103478c110406f804a00ec0378027058201bc066834120da1e2c75f87871c8a177423a808127a6038c09b8267022104de77d809d026b0acc0df411188ea0ae40c68f7b00e1038e00d807b012a032c012802701de094401b8efb021e099c02c82190591020604a801b00f641b43c38e450f22032c23a81670a3a02040c18cf510f60442066c19d0115020605891c305da3bea037c21f00de09e402082ff0f1e3b4412680250076433c2cd921280df010400d806d1f3a01c476c87871c82391401b844d03c2041200dc025003600ea024c463021a1b8c339401b810209b400d85b104e2025a00dc0a101020124019884504da099c205801b006e01dc21d904b0082022c01484670b0a416c1028209296209e40b2874700de218a024c081004a006c01b8049051605bc02d92770419012600d809504da012406693e10361033602d80a0809311d400d8055004e01ec04a8211019a083c0248e350b4210ec2c287fd22563e52040c01b006611d404080e30141020600d803308ea3bec3ca878920da009c03e8081029904ae030803a82373c743528fe90005043632c8667069e0d8a083c40b05b5012623a80270876412c0248ddb04ce4a4c84f82450562477a037c78700de1e2a071c43b009103261a289b916a901be75f80e28093009c77d88ad0f2a1e243fe8f39230d00760b3882c80370074038801b014100ce012803a803b01c401f801d08863f8a00ec0490066016c14c85b1081e041410f804100de0ff41f882bf00e609e403c801d161501be0208105053216c4064912d086a01ac04b404980b6087c08d82990b62032422180491fc63e3c7fc8371044606644f182b48067110c75585850236032402d8fe31f1e3fe425d8033043e119c0374033853216c401940f79e7a33ea075c24104e6187413a40d788f60b4c09b8f84819f2bcc23d82d326ae3e141e081b90602041c1098698811b030412a82d326ae150400c819b0119030e1c18f79030502ee12d818529c2276a034c0bb234d00960128069012e028e01c82708133228c1ca88fa810349a40204069810201a404b802500c20d040518099042a097412f813319ea02c4093803700423d343c787870f161e347688e451c823afc72f843f16322af40088117043a05547368f710186068402c826904d60c7c36780f707bd0266051808100c2025c0128099021a063c55e942b03e902660518095012e00940678099026a2c642618011003206d204cc081019e028c1a08097004a0dd41b6837f031e46b401083730f0e11247228e4102560262067c081014601a404b802501d6063c0a3837681470d04040807b00d202540678097014604cc0c380b081470d04040807b00d202540678061012e00940518211044204ec58c84c3004207d400b94832296058410b82350f1a15bc1ec88a31df223b446e81d71d6606349a140a3812e0d040348081004a035c05181350986520a09ac0810a3a0d0403d8069012a033c09a828481470584051914d087e2c64261878f0f1a0044a418ed11cbe364c881923305f1035e1a08081012e00941bf80d71e9a092c3c78eed09862af4a41821d1b02078a09dc13b012d035e03480970276082a040c06d00c2025c0128081087e3c7405f8e3713c9020606b80950682020428e8097004a08e40a58b19031e014414041878986520c09ac23501f5035e01e8097290a0092040c097004a02041168acf026902060408341068d020604b80250bda426c49c846503f901a6036806900f6009404b806105320b7c04a81b706ca09e414d80810a3a061c88380cb038a09fc086860d087e2c6475c80d700321d220e2c07b0a3a061c14d80cb04f2018436b81c481030094030837d004a093404087871c8a39048838375031e0dfc8e18099089204ae133812b067a3c2458c437f957a03921b2c02506ca025a1becabd03e90dde013885b08920dca1bacabd01f10db60a1814701f2118473141b780d2009404b80610a2a0db48ce827906820dd4110914d1632130c3c7878d002e0064a4187ed1df2085c94f81b686eb01a41b68097233a09e436b834102c2147403d80950316032c03081c486e70acc853436d80d2009404b919d04f201841a0813b03ea093403d80e518d21e2c75f87871c8a008401b818b209a043c02c8b1900fe17442258e3e8277531c0124069804a025c14c82df00d208b409ac3a5048101a6034802505320b7c04b8025087e11f40128f15074901a6034813b012e04d411c41c5838a229a1b2c65116310a06065824f0306043c44288911d72048209ac18f00c209cc8068e4110462a2c9b8823280d3025c034802508ca11f409a406986820254065824f001e0184139813b0a3a009414c82df012e0574087919d031609e444286d7114e1c14a4180690502137c26a8f2b08ae1a1420f42818502520a09dc02502760d941a3c025068e07f407c83e101c90d967ce894703f904ee012809708fa0d1c09d81fc868f025c55e80248673043c1ec8f4286533e7402041b5836a39aa18bc8e31b3d057e0af934685f3357c227831685c346ac4b14281898a0a02142c0b101ca297c06d41fb867209e20dac749201206d20e2ca8b0e09064e71a8272804b0184050821f0686009404b819300b610ec42b909f295e)) (q (ReplayFast.packedGroup 6 0x94106800b08d2009404a85b102d615dc28484770456000c26180f30236031c02e801b099901760bd935109d62632005c00b0081014e024802500760adc75e92d2801b1b240064037801200dc035405186260c0c0908f168093025c0058009012a009401e8039043e00a40428040808f043c0764035899a006c2ae40338be60a640e0851d0e0a101494e8f7d062d006e28993e2801b00344208e34801701fc04b8047004a0144005801b0d1e05d200dc03300a2002c02485dd003633d4282847500ee102c3bc832a8017014401980350016012201ac053006a0142029c01b00a603bc879811480a7441c028c01b067e0a84019847500a633d480687b10f661e640288f7b0161014600d8051006614748778947042a041c0ba405380360cfc150805100661474080900d0f621ecc3cc85af037e43bc4a3821b020e065a00dc097003600d6012868e8037024c13c806d00a2006c01a90ef043d00d6049827900da006c024806d006a065a00dc01b012d00d671c81be8037014488385150dae00cc0298023021e017401a8435241a2a743c1818d1016006c980870b0e86065202ec03321e210d401a40538bba07940de400d8b420172005c053001611d400680538a0a177423a82e905b6001c3d9932280a301442f98049012d0146028827900a6022c040883d1c8a0244066803306ce4102048c033010220f47228fdb04420d9c058408180664b54024821a80a3014404080910092070a048c0510122011c10d409182f2024c045846b04c6159402382a1006611d403b831b0202065c7ed815122321e52040c09300a201240e0803301160cfc88587950f5a014402481c1067e0a847f2810080a30144029c047012d014602880930209014601985dd011609b423a806d00a20202006c00d2005014600593a6806b027c03f82530092024413c83670b62177423a8515004a1a9478e8053003200d4028834b062a032c0c680a30135032e28a9301106e006a051c7991df21e6c4278f1d0b6a06345a68fb7098611dc88386310aba036c2b48e48813f1a7c78e4091812601fa024c21f009201fc019809f0a3a0254065818504b611ac76e94210122005405140cb80fe11ac286409f80fe11d404980d101ca0094065803501c614140c78fe50f621e6404f82671426082410390fe8197024c06540e5809201b2068c04900da01fc0498037019711d41a840a383760342040c18f22421c3a035d107049d0126004803d008f028c045857f004a011c024810480c71c1432488fa8093020405180630afe1294015804904f22c2c21a806b07ee0f9423b8f1525e101ae040857f094a00ac024827902a2035428280c7038201ac100810b01da1e7c3d18e41104e3ef480690810a6606441ac835f0da6089c419881d098612f417189ce80d7020405180630afe1294015804904f22c2c21a806b02a2035428280cb081e102c0c681a9201a1ebc72087b30f46208c16d80ed0a66042c36486d3097610ec092822125e2191c77b404982a20354063817907e207fc101818d02161eaa023c0c7033e05b40248f1b008e0f0c2b140cb804a028c106808121fa04248838169018e10ec1b540a38102465c87e8299007e02042058025012a05a40718475019644842ee822101ce1a9421a80a28197009414c803f02d209b423a84c308ee15fc3ca884b1ca6442c01a818d0866476c2b040a3a07a200472f87a50ff6390401584a5161603c2040c0a3014101fe004803c8093031c1fe82f2808f05b48d28f1e803711dc17a4009806611d400482990092009400d8027012a028403680e90712041410f829700fd0026012803b003601b423a8009008e020403fc0971db21e1c72280cb003601ec8838477218e062c08680e500fe032c37380e281033b643c38e45001211d4065808b0102027c0c6818f01ea038a086d1070d4a48a407240f5a39e145404b40e381de0276883810081033b643c38e4104ce0fec040833d069102068568104808f012405040098092028410f85a101963b643c78ed10f161ffc0238009043e102c3c882db0bba11d43c38e451c82213c013908b0832128425483d700ba2d1c07186b10102201c04e933b0a0d038e2db840c813b1ac440387e50a0e1fa41b0834881030a3c8838264808f032c04084751db21e1c722809d04ce009c0ac90a7031a011c3c78ed1003603d41eb85a1213e0934845843504f2038c7c880f881c7099c07140f5820205241eb82b905d5038e15c808a819701240508037003610ec826806c80df3e74038404980de01241a0813480df00cc23a804900de006c013806d00e200a40ac80471f3a0414020914b214e1e1c0c68e45013a099c16a404782b2009c0234049804a00ec024808b00360124065810f006e009c72987971d7e3d4a065c02504c204cc23a82f68093006c0368fc9004a00ec00d807b012a0154065806f08ea3bec7bd8267031a038c23a8f7b053216c402a85e704aa416c13b8015041246a480a806d0b5e063407a810d04fa012407c410d88c612c40898609151d03d60c6822f00920cfa071c2990b62006c03d809500aa032c037802702ce41b43c3878b0f1a390475f8ef90bce095482d83fb04ee0054104833d235240547de864701c608b40248cf481c7416c104801504aa147414c85b1006e043c9068059086a086481482c5079a) (q (ReplayFast.packedGroup 6 0x66c1fe8589009a046410080db2285034607380d100ee03a610f80370009034601482990b620344002846308f610fc1c284c1099e1ab420f40d1800a037c014846301ce0a642d8847b087e0e143bd84c709820c74356861720d6107c1558519204606b42dd80d081cf49b400240df800a49b4002864500ee037c071803681cb001408b861d02ad038e9ee800481bf191c10f40db800a42ec14183e7059903560e8889a81a30c5473986ab206d020e0d780b3050e020a066c1630197008419140c78da61b3c6ce404b800a012c0d580ae818b247c48985c9123902ee00280391ef24dac41740b1835e11fc7e940ab84960c92054d39300e1028e21f85bd1266450c1ad409f8d0a109a04ec005007249b48dd80a1086a0274005904b048102768dd843524da02848838fa300e1026e476872f11f900e601c80048077177420e4039807600e436a81a7009e25243918513092100ee0d3857f25b500e601c84c3034e160436a847f1d9e157c2b0926508aa144c38d809b009e3a1c93684331cca00ec05084fb025a1d143a5861280771b540d385811d0e456c027847f0866282c936803a8137069c2c085610e3611fc6f094a4812b08d471889588123053414e408fa30e3dfc7c0404980921cf439b89a8810b2bcc2d28e65054e16fc3328e8706160b3c0dc40839ef20f0c2d640738e4606cc0394081801600f2034c47b0009014e18d8053037d003623f80048017002c00681c1012e179c02e8353000a11ac23f90c70176117a006c0050016003402e835300da02e406f92bf05cd002e235800d000a21240058069008101de769800480d30014769800510921fda006c031000a11ac03086e308f62bcc21f886b088e003202ec00500ba00c413c931100c2003202ec00500ba09e413184b70f7a0054034845b015208f2034c05d04f2098c25b801500220014034817f04f251f413c8f270c0608f48f0823508661dec268940480e70f1c059406b9346267c39689a080bb017413c406786f2185a02ec46b000a2c44020800b801601b2029d0bb000901264c2872f1305010e34382c6807719b46f5402b8d560fe200fd3a50a1e0d145078f3b027e02ac188400b800a028400580530085002e04b80a10016007c015803a808701c401fce39014100ee096802f8c3a087a015c47f0559007e01d80a100c20014444801e8017002c082401f9c7201c2005c51d001602840178071000a222469d906500e2007c24e802b0a0a461c42d91b50f160724183402f814210ec4bb401f809201ac0408005217600fc0c580810092010c002806b217600fc0c0802f003e222455d850f0fea01da021c05d0102012400290bb007e01ac0c082790286019c0178043048e009c041878f1dda01cc55d9381111206c41338f5e80e701ac0408049000a42ec01f81810a1e00bc05088890fea0214039405d8102012400290bb007e01ac0c0850f005e05d44448abb0fea017409740858e560172040c02f000a0204050888900ff01fc0024081805e0284002806b0092222400290bb007e060c2f3825905fa025a035c04900d600f203bc05d046501ae033807704f201ac00290bb007e2224040807f0081020603689a521161744825407f9576025a03bc02f014201fc020816700ee0014444809d215a2d5c052889e80ff001444490bb1e4e501411a407780ce012400290bb007e048c004806b111201dc02084670dfa15342a4850100fe371c3c38e410dfa3eec19e825905ba51f203fc6fd000a42ec01f812704b23c9c11b82350ebe4c6203bc077024e0964496407785c21e1c3c5878d1c821e8c72f82ca80d700bc0504067926e001202ec23500f1014e404888880932204002402f9e6a001401790bb007e0ca40298ecd088a166c814803d0116087c125804880a700f40028329222a014c08281af012d014e00290bb007e01b40c6942a809301b410f803b02c22162004c009029a0902004c14d028a08e2002c0090009011e85d8061008e4d5c038847b01ae482421a8fa30141011e0e093570412081c00c82d300c211ec7c290ff078214ba01bc1c30c3a05aa016c01920dd00960118046801b013c23d843f0205002e0ae814501f100260058053009200b40068025001209d401b85dd04da189438580f280a700b400481cc805b025c234800d009200b47c4817b1d8e1b24029824900ba09e2029c00d0532014a02ec097005a11a40bd85090aee00a401c847701ed00b604b8025012a00e4115400d805a00340a4402d80160174258849d001a01fc234806b0092065c2d0802b0832200c76883d7048a0dbc0e18077037e00b4062808e80bb002c03f846921aa0034005807f08d201ac23a805d0b0a070c0df80671ef606340ed944680cf003403f800b00921e543fe8e3527b6065a02ec00d00fe01ac0058067010214040df810100ba031c0e1833f0b5e1e543d68fe480bb003403f800b234e366c7c9805c810301fc0058067001a11a42a3898d02fe366c02ec00d00d6070c0df8101029e035408785af00ba1e543bf87ad25220d541a4405d831e3d842d7400d80ba003201ac03508bd017600585090aee01fc2348025012a11dc26180f30006006c26685b10456031c02e811a801b002c03f846900d60124012809515c208ac55e832102f6083c0068ec680ef012471a8fab24e901ae012800904ea) (ReplayFast.packedGroup 6 0x44c86491cc800b01fc09f807f0006017c395805b0aee142401c800d00de1184045805501f600d400284dd11f1000e03f80f50142118406a805f0e5617b400180d102bd017e02f80a3028a04ba051c07f01de00e409a8136811b028c0468122826b04d4230838b01df058c09a806f00aa03ba0b1d3db026b01fc09f405f82d201bc0b1808b038201fc0508055006248e413c821d026a043c02f416982c60284077c07f01de039c21f921301fa4784081416380fe03d20b0c24b1ee1057e071815b873e1f8406f406f80fe03d403780a082af23cc0a38e6882ab051c449415380d2117a024c21d009105461098074828b00e40e541098212031205fc109028901d62f392630486096403a405f80460f4415487d50fae1dfc75f805f00b210d400380bf093a20c20a7c2fb060a0312083c1df01d9034e02a8342817300e40068885020e226a02ac05501a502de02a80b88167015405b4071816601c2032c06500e1028e06a80a2803f05dc00f40c38186062a047c08f011500d60068034829b39b40454005800a1d32093c1270115032605280c8829701a4274414980d2482200dc00d0035014e01c8052827b029409e4147843a022a0a2c32f018903ee02a925f01a603ea002c01b0009041e0848106824f049c1204135826a087a09fc0f5014101ce08483310189012602482f0800b01cc00240959b920012015c02b012900b60168004803f007c00240678056019a09dc385000904de015835c8187030c0024135805607ea099c02b1d2d04b6015835682573a94002407580ea0012092c02b039d03f601580fc824741540024121a336001208dca090009046601582a4822b00ac3e841119f060012086c02b1d69042e594800482130ee4002410780563c3a082d201000903fe07f800482071dec00241018546001207cd057000903de593800481eb0014015812c81e73bac00240f195ca0012077c70d000903b6015923e81d747a400240e990e60012072c2930009038e41a800481c320bc00240df90da001206dc02b1d61035e0158eb281a700ac06940ad815a001205ac0b500090356240800481a300ac11a40cf85120012066c2910009032e0158404818b00ac20340c18056100205ec28d000902e60158224816f00ac114408b8056022a059c0bd000902c605c8004815f02cc00240a7815e0012052c19b000902360d28004810b02940024083814e0012032c0b70009013e027800480af223446c80571165016e015864a80a33dac00240379ec60012017c76506760e04344402b800a3ebc036802b025600bc02d8096805f0014028802b217601c414580d1000a0144015828b00f649b401b402b8c3e01940178005087e1dec01583850bb21304936847b00520a642d88463063a41ac04292130612184c15e82ee805f0014028807b005d0196002805100f6187410f861f053216c403280050056033a03bc8a101aa2212032c00508fe014405091bb25ae10d4981821f000a50c402dc00500a242ec03880db272649b4050405180ee00f2026c4db0009011e002870d087e1bac0728768805701dc01e8005010642ec038802b00c2028402381af0189011e002802b050e3a1a015c005217601c40108083018209e4015804700722b9c026821b00b602c4292816e809b00140608083011a011e00280830142030407090bb00e2008403b8279008e0134078810f07aa38e403e939300a21e3477c81d303b2063448689f2808f011c03280048107038c04140b183c60f740a94083800a020c230850f00ee09eca3f804f01ae4e040744083800a035c00280c100ee00ac041856911b616b40d78b1f07863da400b818b19b1020e0028077018209e401590bb00e2087c065808303c6033411940838056030403b8083043e1c1401e8005018209e485d8071005601dc06583d5064e03ac010824d055e1e3c3c687ed1df2057c0eb833d031a2c7c2c582ba81070304015870504f201dc04180b1042e07d436980de81070014015856911b611fc04140b1800a00ac07680b10b1503b601580c104f20c9c86040cb81d60904065811681d72c6c0ad824081bf0014000818b105e162c46d89508183467403b800501be030416880ea8183467406040e5800a138c98240df8c820012060c0051e6e0014320807b01d20b44002404d800a00ac097804d02a502a668180a90e7a1ce44fd40a993fa1cfc513405181ca07d2026c61d042d00ae002804d0b0601dc01580c1033605c47ee402b800a01342c190bb015202842588051000a02a4050804d00561bb437082990b6210fc28b921322221dea054c005009a00ac37686e101da0a642d880a9001e03ac32285170ce63cac2dc8fa0815303b4054402b800a03b4026850f01de0284015864501be03ac00290bb00e203b4062d393043500ae002804d0a1e03bc050858301da0a642d890bb00e200ac02780f101e603ac0c98287052a043c402843b1d0e29244a7878525fa16f40e384dd00be086406240f381da013428780ef014202a610f8005217602a2078c005217601c414c824106d20852077c4b108c242e2076c04d0a1e29e2026c00527ba013206fc005035e194a026c04d043e011e0028041008e01b2068d393014101360268077000a42ec03880a1272600f2026c00501be01340688e79012d036e030821e809b001414c85b10182)))) (q (q (ReplayFast.packedGroup 6 0x29409e80171cf607dc10e8012802f1f8439087250272005c0904023800a006c39580d10032008c0f881f70055008e00d8019000a02a40f7899c80370d0c0a3801b000a1cac02a802301a22602011c0030016022c39583d9022e085436780d11341006e001802306861cac0658019000a022c0198055001604fc2b2846506f6037c02d801b0b16236c31f873a80370064395800d043a01ac1de801a8047001401180650095008e39580d10032008c013814700d5009e001872b0aa6162a011c1470e560eec00c8013275604cc19880050106032c1a9810d029e028c011805d012604fc0dc87b708ca43aa011c05500090066002872b0032008c0f3802c8047000c0028019010a022c395802301620774052809101a2172a011c0030046001400c808301161cac09f803d0096162c0328465004e0122011c06100460064002872b007207a429c803a80331cac00c80370fc2037c395803714da0062025c0d30009006600c8037806e00f6073813e806f00e4011c0050016034a00cc72b003203440714019800a1cac1a18019004600dc0f8803b81a2026a01bc003000a02c401b808b007609e41e989430da6010201dc005016200dc045872b0076172c02d825905ad00ee3958e8922c100de001814300020244064832d22c1008e0018343000a1cac02a858b0016016c04d401980d2000c199869b000a1cac00c8023018202c40f78037012204041a2811101b204e201bc3330e56008c060800503de045401b85e704b2034403c84630c3100de395805b129a2564397895a8033000c34d80050e560c34182830b017a0edc05a80170032090c7f7823b08ba016c9948141006602c41f1809104f20b948ea4033800a1cac02a8257019500b61998132804f056c3a6401b9eea006c391402386660312009c9010931004607f8335284900160028039012d001600180130022002c045872b000a049c1a183d902ba0494001800d0176060c44d80bf02a90016008800b000a1cac00180150176024444a40158006162c46d88c28023000c01181f5011600440fe824b000a1cac463801500b5008e008808b004609cc0138343005a0852013c0230072086a011c6cf0022001401180370066049c120802702ce1c442ee801504c100ce367808b0e5605742b78a5f06860f640878033104a141404a8238806f022c0e68a5f0385008e00880390d9e0014045801500a6008c0e6803b02d5005601b801901e5004600283b3027d00160028011001639dc09f401180220014451872b01a100460018015000a0004048803d02ba09040528345299e004201ec167002900b62b78338802b000c002808b0e560054005825904f200041e9889b005a00e406540158006001439580f5034639dc00a805b1146024407081d4802b000c395800503ea03d40d18e7703fa005413c827d03d60354072803d01220564025811707c6046c052811d03f100f600180d506860014045872b005a00e408b83d9021e226c0398884805b000c0ea401580060d4c0b283270e0a229a002c013000a00540a1808b04b209e41e9802d04ce07cc01e402d800600540028259031606240528069015d00160018015000a035401681890316029401ac0cd015d00b6002801f8706002601680f2800b1cac1a1813f0286016c00f80c7071a0024002401f8e56016c0a1809900061cac03140158006022c395800b0112095c08282790e0a016c1e98013018e27f408380e88027000c020401181e2029422c80a680130024364809880134fb42f080110012228a008c00301161cac2c584ef09ca13cc008829f00ae0334395925728f20262008c3372482109420f801108a602dc06780ea8013000c01c80c2800b237404c873d11d9000e03f800308c204fa001c08b0006017c395806f00fe00d42c2813f00b60014004856504ae02cc10e80cb02322602004c07f0006017c395803500b6161403780550012032c08c88dc8013001403f80350b0a04fc258800300be1cac02d806f00aa228c004850f0a9a022c8c186fb00260374213801f0b3609fc11880ab001d0016002807f006a161409f84b10006017c395805b00de14fc043805511fa23ec45e87310d3613bc46e842101ae03b4199810d029e00541bd80510475021e01a853f000a01fc001805f0e56016c09f817f069a035c73d400580fe00d42c2813f09620014001805f0e5601bc35f874d206614e443092571a6a08fc1218019015a021c02a4035800a000c02f872b00fe00d416184b1027d00d601a810300fe10fc09f40a386060c3c062409b81f620a439e8737145500d602f872b00fe1a7c01a86690cda142c25580a30a8e026c8f84035800a01fc01a80db01ea065c045805f00de4414059821d1346263c39b831881b7000c02f872b00fe016a01ac0350116000c02f872b00fe016c04d827907a603bc07d80db019503ee41489ff0e5e27f206dc05f0e56036c0ef80e881df14f40a9409b80fe000c02f872b00b601bc0bf817d00aa026c47e88ed11f61cdc1c888dc806b1a7c002845d0b2a17c4051803504de1ba201ac69f08ba16542f880a308b6000c02f872b00fe2bb438080350cfa016c27d811f03da032a051c07f0a8a12c474c80f502e500d62f8845b0006017c395807f15da1c0433e805b023e032c0f68428800b1424006807f000a11a479e813f0962) (ReplayFast.packedGroup 4 0x16c00f88a080130004004800d01aa04da004c001000a022c1e88279027e4fb400d8137000600140e0808b07a209e409f93ed0022060c01a813100110046002808b07a209e409f93ed0046004400e4023800600140ac815d03f9007600290a30685004600283430382004200dc003000a0d0c0e083cd0afa0064048818300ee004600881548033000c05d4017828e0162002c06d000a02040008039026e005c058812a800b01b4002800300720752002c06d000a00040458053079a00e403080fd01a2006416c80d50436092c0a68267009e006c07c82a0803716240278029087e040c046849d0296011400e401980c204fa002c00300da0014020805320da1e2c3ff855501410016000806d00a600e409b8463000a10fc00d814c8027179c231843f0276052408184c7016601d433287691416014405e84d309aa199c394802e800b179c231808b048a091c085827900ce10fc81881028003000c009807b00320014395808b04f2000406883d3048e04b40ab80708027000c009872b00321c14002800b002e034a00cc3430032025a00dc26702a2040a00cc353000600e40068013000a1cac02a805d027e119401882c70086027a009c01301660d0a00bc0390399004e39580d10046000c002801b00e2022c058803900321cac0a180010122)) (q (ReplayFast.packedGroup 3 0x1ec02a80bb03060244003810f013a045a003c0051136025c07b8039017222141f79424800b025c00283430382001c02a8009801600f2003c00900160044003800d0035001e001801100120184005800506860f3400381fd001e004c01f4007800600141a18007021e09f400880090016008c03083cd011e0284009c0470025001e0028343229a1e2c3d18ebf004200240058023021e00540128007002d0056002834301160f4413c800900221bcc10e80b3117604a4293804d116d004600081cb000600040f1809d001304fc07380010006022c00283d104f2070409f93ed001208cc10b824b004603f42c588db002a) (q (ReplayFast.packedGroup 2 0x2404b400d8016043c1a1400b812e00e403640058686001404b80390116002c006816104290036087800c800f00640c18006801b00140108097007201ec02a815900fa1e3477c81d3031a03a2005c003000a000404b803900f6015400680bb0122060c44d800b025e042408783311109002e00180970072) (ReplayFast.packedGroup 0 0x8003012e00e4002800b0686003400481fd0466034c0ae80068013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33842 : (runProg 6 (evenMask 217) (s33842,get4 s33842 0) p33842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h47 h52 h56 h74 h82 h85 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s33842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z828,(R Z5757 u56 56),Z828,Z828⟩,⟨Z1654,Z6891,Z1654,Z1654⟩,⟨(R (R Z2779 u38 38) u56 56),Z7758,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4657 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1181,Z6078,Z1181,Z1181⟩,⟨(R u101 Z2000 101),Z7034,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z550 91),(R Z4902 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R (R (R Z6382 u18 18) u47 47) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,(R (R Z7308 u18 18) u82 82),Z2276,Z2276⟩,Z3206⟩,⟨⟨(R Z718 u74 74),(R Z5369 u56 56),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1533,Z6742,Z1533,Z1533⟩,⟨Z2471,(R Z7482 u47 47),Z2471,Z2471⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1021,Z5854,Z1021,Z1021⟩,⟨(R Z1760 u97 97),Z6930,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2827 u56 56),(R Z7834 u47 47),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z331,(R Z4761 u8 8),Z331,Z331⟩,⟨Z1212,Z6148,Z1212,Z1212⟩,⟨(R u10 Z2126 10),(R Z7077 u47 47),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z612 u74 74),(R Z5052 u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1401 27),(R Z6476 u47 47),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2335,(R Z7357 u47 47),Z2335,Z2335⟩,Z3258⟩,⟨⟨Z755,(R Z5413 u56 56),Z755,Z755⟩,⟨Z1552,Z6783,Z1552,Z1552⟩,⟨(R u52 Z2553 52),(R (R (R Z7523 u18 18) u82 82) u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3413⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3813,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5974 u18 18) u82 82),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u99 Z1848 99),(R (R Z6953 u18 18) u82 82),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2887⟩,⟨⟨Z387,(R Z4804 u8 8),Z387,Z387⟩,⟨Z1246,Z6282,Z1246,Z1246⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7115,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z670 u69 69),(R Z5144 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1475 85),(R (R Z6612 u47 47) u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2374,(R (R Z7400 u18 18) u82 82),Z2374,Z2374⟩,(R Z3285 u56 56)⟩,⟨⟨Z777,Z5492,Z777,Z777⟩,⟨(R u91 Z1591 91),(R Z6821 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2649 52),(R (R (R Z7559 u18 18) u47 47) u82 82),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3471⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3860,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1137,Z6029,Z1137,Z1137⟩,⟨(R u101 Z1936 101),Z6995,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u10 Z460 10),(R Z4857 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1329 u18 18),(R (R Z6354 u18 18) u82 82),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2259 108),(R Z7158 u47 47),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3187⟩,⟨⟨Z686,Z5192,Z686,Z686⟩,⟨Z1509,Z6716,Z1509,Z1509⟩,⟨Z2431,(R Z7445 u104 104),Z2431,Z2431⟩,Z3311⟩,⟨⟨Z807,Z5656,Z807,Z807⟩,⟨Z1631,(R Z6862 u104 104),Z1631,Z1631⟩,⟨(R u101 Z2729 101),(R Z7681 u47 47),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3663,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5776,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1658,Z6898,Z1658,Z1658⟩,⟨Z2790,Z7766,Z2790,Z2790⟩⟩,⟨⟨Z293,(R Z4735 u8 8),Z293,Z293⟩,⟨(R u85 Z1186 85),Z6091,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7056,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨Z560,Z4922,Z560,Z560⟩,⟨(R u91 Z1385 91),(R (R Z6393 u18 18) u82 82),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),(R (R Z7314 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3210⟩,⟨⟨(R Z722 u74 74),Z5377,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1537,Z6747,Z1537,Z1537⟩,⟨(R u108 Z2480 108),(R (R (R Z7504 u18 18) u82 82) u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z5870 u56 56),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u99 Z1799 99),Z6935,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2836,Z7841,Z2836,Z2836⟩⟩,⟨⟨Z336,(R Z4767 u8 8),Z336,Z336⟩,⟨(R (R Z1227 u8 8) u56 56),Z6164,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u10 Z2137 10),(R (R Z7083 u18 18) u82 82),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u108 Z3094 108)⟩,⟨⟨Z640,Z5078,Z640,Z640⟩,⟨(R u91 Z1422 91),(R Z6513 u47 47),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,(R Z7371 u104 104),Z2342,Z2342⟩,Z3263⟩,⟨⟨Z760,Z5417,Z760,Z760⟩,⟨(R u27 Z1559 27),Z6790,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2588 u116 116),(R (R Z7529 u18 18) u82 82),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3434⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3818,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1110,Z5990,Z1110,Z1110⟩,⟨(R u37 Z1879 37),(R (R Z6958 u18 18) u82 82),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨Z396,(R Z4810 u8 8),Z396,Z396⟩,⟨Z1250,(R (R Z6296 u18 18) u82 82),Z1250,Z1250⟩,⟨(R u99 Z2207 99),(R Z7123 u47 47),(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3158⟩,⟨⟨Z674,Z5156,Z674,Z674⟩,⟨Z1483,(R Z6620 u104 104),Z1483,Z1483⟩,⟨Z2378,(R (R (R Z7406 u18 18) u47 47) u82 82),Z2378,Z2378⟩,Z3294⟩,⟨⟨Z784,Z5587,Z784,Z784⟩,⟨(R u91 Z1598 91),(R Z6834 u47 47),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2656 52),(R Z7638 u47 47),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3530⟩⟩,⟨⟨⟨Z187,Z3873,Z187,Z187⟩,⟨Z1154,Z6042,Z1154,Z1154⟩,⟨(R u101 Z1940 101),Z7000,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 Z475 10),(R (R Z4872 u8 8) u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1357 u74 74) u82 82),(R (R Z6360 u18 18) u82 82),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2263 108),(R Z7164 u47 47),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3194⟩,⟨⟨(R u10 Z690 10),(R Z5273 u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1516,(R Z6723 u104 104),Z1516,Z1516⟩,⟨Z2435,Z7451,Z2435,Z2435⟩,Z3315⟩,⟨⟨Z812,(R Z5689 u56 56),Z812,Z812⟩,⟨Z1642,Z6873,Z1642,Z1642⟩,⟨(R u101 Z2738 101),Z7695,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R Z5785 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1726,(R (R Z6918 u18 18) u82 82),Z1726,Z1726⟩,⟨Z2799,(R Z7806 u104 104),Z2799,Z2799⟩⟩,⟨⟨(R Z297 u69 69),(R Z4751 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1190 85),(R (R Z6114 u18 18) u82 82),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2096 121),Z7065,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2998⟩,⟨⟨(R Z590 u44 44),Z4942,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1390 91),Z6454,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R Z7335 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3236 u47 47)⟩,⟨⟨Z735,Z5400,Z735,Z735⟩,⟨Z1542,(R Z6771 u104 104),Z1542,Z1542⟩,⟨(R u121 Z2519 121),(R (R Z7510 u18 18) u82 82),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1069 85),Z5956,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6941 u47 47),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2842⟩,⟨⟨(R Z349 u69 69),(R Z4787 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1234,Z6250,Z1234,Z1234⟩,⟨(R u108 Z2154 108),(R (R Z7089 u18 18) u82 82),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z3111 57)⟩,⟨⟨Z647,(R Z5111 u56 56),Z647,Z647⟩,⟨(R u91 Z1426 91),(R Z6551 u47 47),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R Z7376 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3268⟩,⟨⟨Z768,Z5441,Z768,Z768⟩,⟨(R u27 Z1570 27),(R (R Z6795 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2592 u82 82),(R (R (R Z7543 u18 18) u82 82) u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3446⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3830,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 Z1123 85),Z6005,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6979,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R Z404 u104 104),(R Z4827 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6319 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2251 108),Z7131,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3173⟩,⟨⟨(R u10 Z678 10),Z5176,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1496,(R Z6655 u47 47),Z1496,Z1496⟩,⟨Z2412,(R Z7426 u104 104),Z2412,Z2412⟩,Z3299⟩,⟨⟨Z796,Z5601,Z796,Z796⟩,⟨Z1620,(R Z6843 u47 47),Z1620,Z1620⟩,⟨(R u52 Z2663 52),(R Z7661 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3542⟩⟩,⟨⟨⟨Z192,Z3880,Z192,Z192⟩,⟨(R Z1170 u21 21),(R (R Z6048 u18 18) u82 82),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1961 37),(R Z7014 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 Z484 10),(R Z4887 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1369 27),(R (R Z6364 u18 18) u82 82),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2267 108),Z7171,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3198⟩,⟨⟨Z701,Z5320,Z701,Z701⟩,⟨Z1522,Z6729,Z1522,Z1522⟩,⟨Z2455,(R Z7465 u104 104),Z2455,Z2455⟩,Z3321⟩,⟨⟨Z818,Z5718,Z818,Z818⟩,⟨Z1646,Z6881,Z1646,Z1646⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7742 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R Z5843 u56 56),Z989,Z989⟩,⟨(R Z1737 u38 38),(R Z6924 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2803,(R (R Z7811 u47 47) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R Z321 u8 8),(R Z4756 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1201,Z6130,Z1201,Z1201⟩,⟨(R u121 Z2109 121),Z7070,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z608,(R Z5038 u56 56),Z608,Z608⟩,⟨(R u27 Z1395 27),(R Z6464 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z7343,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3246⟩,⟨⟨Z751,(R Z5404 u56 56),Z751,Z751⟩,⟨Z1548,Z6777,Z1548,Z1548⟩,⟨(R Z2537 u97 97),(R (R Z7516 u18 18) u82 82),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1077 85),Z5969,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1831,(R (R Z6947 u18 18) u82 82),Z1831,Z1831⟩,Z2853⟩,⟨⟨Z381,(R (R Z4795 u8 8) u56 56),Z381,Z381⟩,⟨Z1240,(R Z6264 u104 104),Z1240,Z1240⟩,⟨(R Z2168 u74 74),(R (R Z7094 u18 18) u82 82),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z665 u69 69),Z5127,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),(R Z6606 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2361,(R Z7390 u47 47),Z2361,Z2361⟩,Z3276⟩,⟨⟨Z773,Z5462,Z773,Z773⟩,⟨(R u91 Z1584 91),(R (R (R Z6801 u18 18) u47 47) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u99 Z2632 99),(R (R Z7554 u18 18) u82 82),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3464⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3841,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1130 85),(R Z6012 u47 47),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1895 101),(R Z6987 u47 47),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z443 65),(R Z4849 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6330 u47 47),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2255 108),Z7136,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3179⟩,⟨⟨(R u10 Z682 10),(R Z5188 u56 56),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1504,(R Z6678 u47 47),Z1504,Z1504⟩,⟨Z2424,Z7434,Z2424,Z2424⟩,Z3305⟩,⟨⟨(R Z803 u8 8),(R Z5634 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1626,(R Z6857 u104 104),Z1626,Z1626⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7673 u47 47),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3550⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3891,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1176 85),Z6062,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z7025,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u27 Z522 27),(R (R Z4898 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),(R (R Z6377 u18 18) u82 82),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2271 108),(R Z7299 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3202⟩,⟨⟨Z711,Z5342,Z711,Z711⟩,⟨Z1528,(R (R Z6734 u18 18) u82 82),Z1528,Z1528⟩,⟨Z2464,Z7476,Z2464,Z2464⟩,Z3345⟩,⟨⟨Z824,(R Z5739 u56 56),Z824,Z824⟩,⟨Z1650,Z6886,Z1650,Z1650⟩,⟨Z2771,(R Z7747 u104 104),Z2771,Z2771⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z829,(R Z5770 u56 56),Z829,Z829⟩,⟨Z1655,(R Z6893 u104 104),Z1655,Z1655⟩,⟨Z2780,(R Z7760 u47 47),Z2780,Z2780⟩⟩,⟨⟨(R Z272 u38 38),(R Z4659 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1182,(R Z6082 u47 47),Z1182,Z1182⟩,⟨Z2016,Z7035,Z2016,Z2016⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z554 91),(R Z4903 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),(R (R (R Z6384 u18 18) u47 47) u82 82),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2284 37),(R (R Z7309 u18 18) u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3207⟩,⟨⟨(R Z719 u74 74),Z5371,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1534,(R Z6743 u47 47),Z1534,Z1534⟩,⟨(R u108 Z2473 108),Z7486,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3742,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1032,(R Z5857 u56 56),Z1032,Z1032⟩,⟨(R Z1761 u97 97),Z6931,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2829 u56 56),(R Z7835 u47 47),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z332,(R (R Z4764 u8 8) u56 56),Z332,Z332⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6149 u47 47),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2134,Z7079,Z2134,Z2134⟩,Z3052⟩,⟨⟨Z618,Z5066,Z618,Z618⟩,⟨(R u27 Z1402 27),Z6484,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2336,Z7359,Z2336,Z2336⟩,Z3259⟩,⟨⟨Z757,(R Z5414 u56 56),Z757,Z757⟩,⟨Z1553,(R Z6785 u104 104),Z1553,Z1553⟩,⟨(R u52 Z2555 52),(R (R Z7525 u18 18) u82 82),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z5976 u18 18) u82 82),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R (R Z6954 u18 18) u47 47) u82 82),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,Z2889⟩,⟨⟨Z390,(R Z4806 u8 8),Z390,Z390⟩,⟨Z1247,Z6289,Z1247,Z1247⟩,⟨(R u108 (R u99 Z2201 99) 108),Z7116,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z671,Z5146,Z671,Z671⟩,⟨Z1477,(R Z6617 u104 104),Z1477,Z1477⟩,⟨Z2375,(R (R Z7401 u18 18) u82 82),Z2375,Z2375⟩,(R Z3288 u56 56)⟩,⟨⟨Z778,(R Z5495 u56 56),Z778,Z778⟩,⟨(R u91 Z1592 91),(R Z6824 u47 47),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2650 52),(R (R (R Z7560 u18 18) u47 47) u82 82),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3472⟩⟩,⟨⟨⟨Z183,Z3861,Z183,Z183⟩,⟨Z1141,Z6030,Z1141,Z1141⟩,⟨(R u101 Z1937 101),(R Z6996 u47 47),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u10 Z463 10),(R Z4858 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R Z6356 u18 18) u82 82),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u108 Z2260 108),Z7160,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3188⟩,⟨⟨Z687,Z5258,Z687,Z687⟩,⟨Z1511,(R (R Z6717 u18 18) u82 82),Z1511,Z1511⟩,⟨Z2432,Z7447,Z2432,Z2432⟩,Z3312⟩,⟨⟨Z808,Z5661,Z808,Z808⟩,⟨Z1635,(R Z6869 u47 47),Z1635,Z1635⟩,⟨(R u101 Z2732 101),Z7685,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3668,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z941 27),Z5780,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6899,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2792,Z7768,Z2792,Z2792⟩⟩,⟨⟨(R Z294 u69 69),(R Z4736 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1187 85),Z6110,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7058,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2980 121)⟩,⟨⟨Z565,Z4924,Z565,Z565⟩,⟨(R u91 Z1387 91),(R (R Z6394 u18 18) u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z7315 u18 18) u47 47) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3211⟩,⟨⟨(R Z723 u74 74),(R Z5378 u56 56),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1539,Z6764,Z1539,Z1539⟩,⟨(R Z2485 u104 104),(R (R Z7506 u18 18) u82 82),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3375⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3747,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z5871 u56 56),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6936,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2837,(R Z7846 u47 47),Z2837,Z2837⟩⟩,⟨⟨Z346,(R Z4774 u8 8),Z346,Z346⟩,⟨Z1230,Z6236,Z1230,Z1230⟩,⟨(R u108 Z2144 108),(R (R Z7084 u18 18) u82 82),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z642,(R Z5084 u56 56),Z642,Z642⟩,⟨(R u91 Z1423 91),(R Z6538 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,(R (R Z7372 u47 47) u104 104),Z2345,Z2345⟩,Z3264⟩,⟨⟨Z761,Z5431,Z761,Z761⟩,⟨(R u27 Z1560 27),Z6791,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z7530 u18 18) u82 82),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,(R Z5997 u104 104),Z1111,Z1111⟩,⟨(R u37 Z1880 37),(R Z6974 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2907 u116 116)⟩,⟨⟨(R Z401 u104 104),(R Z4811 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1251,Z6301,Z1251,Z1251⟩,⟨Z2209,Z7125,Z2209,Z2209⟩,Z3160⟩,⟨⟨Z675,(R Z5161 u56 56),Z675,Z675⟩,⟨(R u85 Z1487 85),(R Z6624 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2379,(R (R Z7408 u18 18) u82 82),Z2379,Z2379⟩,Z3295⟩,⟨⟨Z787,Z5591,Z787,Z787⟩,⟨Z1603,Z6836,Z1603,Z1603⟩,⟨(R u52 Z2657 52),(R Z7644 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3531⟩⟩,⟨⟨⟨Z189,Z3874,Z189,Z189⟩,⟨Z1156,(R (R Z6045 u18 18) u82 82),Z1156,Z1156⟩,⟨(R u101 Z1941 101),(R Z7010 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z480 10),(R Z4876 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R (R Z1358 u74 74) u82 82),(R (R Z6361 u18 18) u82 82),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2264 108),(R Z7165 u47 47),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3195⟩,⟨⟨Z691,(R Z5299 u56 56),Z691,Z691⟩,⟨Z1517,Z6725,Z1517,Z1517⟩,⟨Z2449,Z7452,Z2449,Z2449⟩,Z3316⟩,⟨⟨Z814,Z5691,Z814,Z814⟩,⟨Z1643,(R Z6875 u47 47),Z1643,Z1643⟩,⟨(R u101 Z2740 101),(R Z7709 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),Z5805,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1733 u38 38),Z6920,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2800,(R Z7807 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R Z298 u69 69),(R Z4752 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1193,Z6122,Z1193,Z1193⟩,⟨(R u121 Z2100 121),Z7066,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z596,(R Z4948 u56 56),Z596,Z596⟩,⟨(R u91 Z1392 91),Z6456,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R Z7338 u47 47),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3239⟩,⟨⟨(R Z747 u47 47),Z5401,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1544,Z6773,Z1544,Z1544⟩,⟨(R u121 Z2523 121),(R (R Z7511 u18 18) u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3760,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u85 Z1070 85),Z5958,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6943,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2843⟩,⟨⟨(R Z350 u69 69),(R Z4788 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1235,Z6254,Z1235,Z1235⟩,⟨(R u108 Z2155 108),(R (R (R Z7090 u18 18) u47 47) u82 82),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z648,Z5116,Z648,Z648⟩,⟨(R u91 Z1427 91),(R Z6552 u47 47),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R Z7383 u47 47),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3270⟩,⟨⟨Z770,Z5443,Z770,Z770⟩,⟨(R u27 Z1571 27),(R (R Z6796 u18 18) u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z7544 u18 18) u82 82) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3449⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3835,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 Z1124 85),Z6006,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1889 101),Z6980,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z405 u104 104),(R (R Z4834 u8 8) u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6320 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2252 108),(R Z7132 u47 47),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3174⟩,⟨⟨Z679,Z5177,Z679,Z679⟩,⟨Z1500,(R Z6656 u47 47),Z1500,Z1500⟩,⟨Z2418,(R Z7429 u47 47),Z2418,Z2418⟩,Z3301⟩,⟨⟨(R Z798 u8 8),(R Z5604 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1621,Z6845,Z1621,Z1621⟩,⟨(R u52 Z2667 52),(R (R Z7662 u47 47) u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3545⟩⟩,⟨⟨⟨Z193,Z3881,Z193,Z193⟩,⟨Z1173,Z6054,Z1173,Z1173⟩,⟨(R u37 Z1962 37),(R Z7015 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u10 Z485 10),(R Z4888 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1373 27),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u108 Z2268 108),Z7172,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3199⟩,⟨⟨Z705,Z5330,Z705,Z705⟩,⟨Z1523,Z6730,Z1523,Z1523⟩,⟨(R (R Z2458 u44 44) u47 47),(R Z7466 u104 104),(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,Z3322⟩,⟨⟨Z819,Z5732,Z819,Z819⟩,⟨Z1647,Z6882,Z1647,Z1647⟩,⟨Z2753,(R (R Z7743 u47 47) u104 104),Z2753,Z2753⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z999 52),(R Z5847 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1752,Z6926,Z1752,Z1752⟩,⟨Z2804,(R Z7815 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R Z322 u8 8),(R Z4757 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1202,Z6131,Z1202,Z1202⟩,⟨(R Z2112 u97 97),Z7071,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u108 Z609 108),(R Z5043 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1397 27),Z6469,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,Z7350,Z2325,Z2325⟩,Z3247⟩,⟨⟨Z752,Z5405,Z752,Z752⟩,⟨Z1549,Z6778,Z1549,Z1549⟩,⟨Z2541,(R (R (R Z7517 u18 18) u47 47) u82 82),Z2541,Z2541⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5970,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u52 Z1834 52),(R (R Z6948 u18 18) u82 82),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2855⟩,⟨⟨Z382,(R Z4797 u8 8),Z382,Z382⟩,⟨Z1241,Z6269,Z1241,Z1241⟩,⟨(R (R Z2193 u44 44) u47 47),Z7108,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z666 u69 69),(R Z5134 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1446,(R Z6608 u104 104),Z1446,Z1446⟩,⟨Z2362,(R Z7391 u47 47),Z2362,Z2362⟩,Z3277⟩,⟨⟨Z774,Z5463,Z774,Z774⟩,⟨(R u91 Z1585 91),(R (R Z6803 u18 18) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u99 Z2636 99),(R (R Z7555 u18 18) u82 82),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3465⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3854,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1131 85),Z6018,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1896 101),Z6989,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z447 65),(R Z4852 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6332 u47 47),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2256 108),(R Z7146 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3180⟩,⟨⟨(R u10 Z683 10),(R Z5189 u56 56),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1505,(R Z6682 u47 47),Z1505,Z1505⟩,⟨Z2427,Z7438,Z2427,Z2427⟩,Z3307⟩,⟨⟨Z804,Z5636,Z804,Z804⟩,⟨Z1627,(R (R Z6858 u47 47) u104 104),Z1627,Z1627⟩,⟨Z2700,Z7675,Z2700,Z2700⟩,Z3551⟩⟩,⟨⟨⟨Z247,(R Z3979 u8 8),Z247,Z247⟩,⟨(R u85 Z1177 85),Z6064,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7026,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z541 91),(R (R Z4899 u8 8) u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),(R (R Z6378 u18 18) u82 82),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2272 108),Z7301,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3203⟩,⟨⟨Z712,Z5352,Z712,Z712⟩,⟨Z1529,Z6737,Z1529,Z1529⟩,⟨Z2465,Z7478,Z2465,Z2465⟩,Z3351⟩,⟨⟨Z825,(R Z5747 u56 56),Z825,Z825⟩,⟨Z1651,(R (R Z6887 u18 18) u82 82),Z1651,Z1651⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7754 u47 47),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z830,Z5774,Z830,Z830⟩,⟨Z1656,Z6895,Z1656,Z1656⟩,⟨Z2781,(R Z7761 u47 47),Z2781,Z2781⟩⟩,⟨⟨Z285,(R Z4733 u8 8),Z285,Z285⟩,⟨Z1183,(R Z6084 u47 47),Z1183,Z1183⟩,⟨(R (R Z2032 u38 38) u56 56),Z7036,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z555 91),Z4904,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),(R (R Z6390 u18 18) u82 82),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),(R (R Z7310 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3208⟩,⟨⟨(R Z720 u74 74),Z5372,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1535,Z6745,Z1535,Z1535⟩,⟨(R u108 Z2474 108),(R (R Z7501 u18 18) u82 82),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1036 u82 82),(R Z5858 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1762 u97 97),(R (R Z6932 u18 18) u82 82),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2830 u56 56),(R Z7836 u47 47),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z334,(R Z4765 u8 8),Z334,Z334⟩,⟨(R (R Z1225 u8 8) u56 56),Z6160,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u10 Z2135 10),Z7080,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R Z3075 u44 44)⟩,⟨⟨Z621,(R Z5069 u56 56),Z621,Z621⟩,⟨(R u27 Z1404 27),Z6494,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2339,Z7360,Z2339,Z2339⟩,Z3260⟩,⟨⟨Z758,Z5415,Z758,Z758⟩,⟨(R u27 Z1554 27),Z6787,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2573,(R (R (R Z7526 u18 18) u47 47) u82 82),Z2573,Z2573⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z5982,Z1095,Z1095⟩,⟨(R u108 Z1859 108),(R (R Z6956 u18 18) u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2894⟩,⟨⟨Z391,(R Z4808 u8 8),Z391,Z391⟩,⟨Z1248,(R (R Z6293 u18 18) u82 82),Z1248,Z1248⟩,⟨(R u108 Z2203 108),Z7118,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 Z672 10),Z5148,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u85 Z1481 85),(R Z6618 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2376,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2376,Z2376⟩,Z3291⟩,⟨⟨Z781,(R Z5504 u56 56),Z781,Z781⟩,⟨(R u91 Z1596 91),Z6829,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2651 52),(R (R Z7564 u18 18) u82 82),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3475⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,⟨(R Z1147 u82 82),Z6031,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1938 101),Z6998,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u10 Z471 10),(R Z4862 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1355 u82 82),(R (R Z6357 u18 18) u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2261 108),Z7161,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3192⟩,⟨⟨(R u10 Z688 10),Z5259,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1513,Z6720,Z1513,Z1513⟩,⟨Z2433,(R Z7448 u47 47),Z2433,Z2433⟩,Z3313⟩,⟨⟨Z809,Z5662,Z809,Z809⟩,⟨Z1640,Z6871,Z1640,Z1640⟩,⟨(R u101 Z2734 101),Z7691,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),(R Z5783 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6900,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2794,(R (R Z7803 u47 47) u104 104),Z2794,Z2794⟩⟩,⟨⟨(R Z295 u69 69),(R Z4740 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1188 85),Z6112,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7060 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z567 10),Z4925,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1388 91),Z6449,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R (R Z7317 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3233⟩,⟨⟨Z724,Z5379,Z724,Z724⟩,⟨Z1540,(R (R Z6765 u18 18) u82 82),Z1540,Z1540⟩,⟨Z2511,(R (R (R Z7507 u18 18) u47 47) u82 82),Z2511,Z2511⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u116 116),Z5910,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6938 u104 104),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2839,(R Z7847 u47 47),Z2839,Z2839⟩⟩,⟨⟨(R Z347 u69 69),(R Z4784 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1232,(R (R Z6237 u18 18) u82 82),Z1232,Z1232⟩,⟨(R u108 Z2145 108),(R (R Z7085 u18 18) u82 82),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z643,Z5093,Z643,Z643⟩,⟨(R u91 Z1424 91),(R Z6549 u47 47),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R Z7374 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3265⟩,⟨⟨Z764,Z5432,Z764,Z764⟩,⟨(R u27 Z1564 27),Z6792,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R (R Z7540 u18 18) u82 82) u104 104),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,(R Z5998 u104 104),Z1115,Z1115⟩,⟨(R u37 Z1881 37),Z6976,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R Z402 u104 104),(R Z4815 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1252,(R Z6317 u104 104),Z1252,Z1252⟩,⟨(R u99 Z2214 99),Z7126,(R u99 Z2214 99),(R u99 Z2214 99)⟩,Z3161⟩,⟨⟨(R u10 Z676 10),(R Z5174 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1488 85),(R Z6653 u47 47),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2380,(R (R Z7409 u18 18) u82 82),Z2380,Z2380⟩,Z3297⟩,⟨⟨Z790,Z5596,Z790,Z790⟩,⟨Z1606,Z6837,Z1606,Z1606⟩,⟨(R u52 Z2661 52),(R Z7647 u47 47),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3536⟩⟩,⟨⟨⟨Z190,Z3875,Z190,Z190⟩,⟨Z1158,(R (R Z6046 u18 18) u82 82),Z1158,Z1158⟩,⟨(R Z1957 u104 104),(R (R Z7011 u47 47) u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z481 10),(R (R Z4885 u8 8) u56 56),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1367 27),(R (R Z6362 u18 18) u82 82),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2265 108),(R Z7166 u47 47),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3196⟩,⟨⟨Z699,Z5316,Z699,Z699⟩,⟨Z1518,(R Z6726 u47 47),Z1518,Z1518⟩,⟨Z2450,(R Z7462 u104 104),Z2450,Z2450⟩,Z3317⟩,⟨⟨Z815,(R Z5694 u56 56),Z815,Z815⟩,⟨Z1644,(R Z6876 u47 47),Z1644,Z1644⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7718 u47 47),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),(R Z5819 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1734 u38 38),Z6921,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2801,(R (R Z7809 u47 47) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z300,(R Z4753 u8 8),Z300,Z300⟩,⟨Z1194,Z6124,Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z7067,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u108 Z598 108),(R Z4962 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1393 91),(R Z6461 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z7340,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3240⟩,⟨⟨(R Z749 u47 47),Z5402,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1546,(R Z6774 u47 47),Z1546,Z1546⟩,⟨(R u121 Z2525 121),(R (R Z7512 u18 18) u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3384⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u85 Z1072 85),Z5960,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1818,Z6944,Z1818,Z1818⟩,Z2845⟩,⟨⟨(R Z352 u69 69),(R Z4789 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1237,(R Z6261 u104 104),Z1237,Z1237⟩,⟨(R u108 Z2157 108),(R (R Z7092 u18 18) u82 82),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z654,(R Z5123 u56 56),Z654,Z654⟩,⟨(R u91 Z1428 91),Z6566,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),Z7385,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3271⟩,⟨⟨Z771,Z5452,Z771,Z771⟩,⟨(R u27 Z1572 27),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,(R (R (R Z7545 u18 18) u82 82) u104 104),Z2594,Z2594⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,⟨(R u85 Z1125 85),(R Z6009 u47 47),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1891 101),Z6982,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4838 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6325,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2253 108),Z7134,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3175⟩,⟨⟨Z680,(R Z5179 u56 56),Z680,Z680⟩,⟨Z1501,Z6665,Z1501,Z1501⟩,⟨Z2420,Z7431,Z2420,Z2420⟩,Z3303⟩,⟨⟨(R Z799 u8 8),Z5606,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1622,Z6846,Z1622,Z1622⟩,⟨(R (R u52 Z2668 52) u56 56),(R Z7664 u104 104),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3546⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3882,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1174 u21 21),Z6058,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1974 37),(R Z7022 u47 47),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2946⟩,⟨⟨(R u27 Z518 27),(R (R Z4890 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1375 27),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2269 108),(R (R Z7293 u18 18) u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3200⟩,⟨⟨Z706,Z5333,Z706,Z706⟩,⟨Z1524,Z6732,Z1524,Z1524⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z7467 u104 104),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,Z3326⟩,⟨⟨Z820,(R Z5734 u56 56),Z820,Z820⟩,⟨Z1648,Z6883,Z1648,Z1648⟩,⟨Z2760,(R Z7745 u104 104),Z2760,Z2760⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3719,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u52 Z1008 52),(R Z5848 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1756,(R Z6927 u47 47),Z1756,Z1756⟩,⟨Z2805,(R Z7816 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z323 u8 8),(R Z4758 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1203,Z6145,Z1203,Z1203⟩,⟨Z2117,Z7072,Z2117,Z2117⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 Z610 108),(R Z5047 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1399 27),(R Z6473 u47 47),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,(R Z7354 u104 104),Z2329,Z2329⟩,Z3251⟩,⟨⟨Z753,Z5409,Z753,Z753⟩,⟨Z1550,(R (R Z6779 u18 18) u82 82),Z1550,Z1550⟩,⟨(R u52 Z2544 52),(R (R Z7519 u18 18) u82 82),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5972,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u52 Z1837 52),(R (R Z6949 u18 18) u82 82),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2856⟩,⟨⟨Z384,(R Z4800 u8 8),Z384,Z384⟩,⟨Z1243,Z6270,Z1243,Z1243⟩,⟨(R (R (R Z2195 u35 35) u44 44) u47 47),Z7112,(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z668 u69 69),Z5136,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1447,(R (R Z6609 u47 47) u104 104),Z1447,Z1447⟩,⟨Z2365,Z7395,Z2365,Z2365⟩,Z3280⟩,⟨⟨Z775,(R Z5477 u56 56),Z775,Z775⟩,⟨(R u91 Z1586 91),(R (R Z6804 u18 18) u82 82),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u99 Z2639 99),(R (R Z7556 u18 18) u82 82),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3469⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3858,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1135,Z6022,Z1135,Z1135⟩,⟨(R u101 Z1901 101),Z6990,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4855 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6340,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2257 108),(R Z7149 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3181⟩,⟨⟨(R u10 Z684 10),Z5190,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1506,Z6713,Z1506,Z1506⟩,⟨Z2429,(R Z7439 u47 47),Z2429,Z2429⟩,Z3308⟩,⟨⟨Z805,(R Z5639 u56 56),Z805,Z805⟩,⟨Z1628,(R Z6860 u104 104),Z1628,Z1628⟩,⟨(R u37 Z2703 37),(R Z7679 u47 47),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4007 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),(R Z6070 u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1998 101),(R Z7028 u47 47),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4900 u8 8) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),(R (R Z6380 u18 18) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2274 108),(R Z7302 u47 47),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3204⟩,⟨⟨Z713,Z5363,Z713,Z713⟩,⟨Z1530,Z6738,Z1530,Z1530⟩,⟨(R u108 Z2467 108),(R Z7480 u47 47),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3352⟩,⟨⟨Z826,(R Z5748 u56 56),Z826,Z826⟩,⟨Z1652,Z6889,Z1652,Z1652⟩,⟨(R (R Z2776 u38 38) u56 56),Z7756,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5775 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1657,(R Z6896 u47 47),Z1657,Z1657⟩,⟨Z2784,(R Z7762 u47 47),Z2784,Z2784⟩⟩,⟨⟨Z287,(R Z4734 u8 8),Z287,Z287⟩,⟨Z1184,Z6089,Z1184,Z1184⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7054 u18 18) u82 82),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z557 91),(R Z4917 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),(R (R Z6392 u18 18) u82 82),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2299 u47 47),(R (R (R Z7312 u18 18) u82 82) u104 104),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3209⟩,⟨⟨Z721,Z5376,Z721,Z721⟩,⟨Z1536,Z6746,Z1536,Z1536⟩,⟨Z2477,(R (R Z7502 u18 18) u82 82),Z2477,Z2477⟩,Z3372⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3745,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z5869 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1763 u97 97),Z6934,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2831 u56 56),Z7840,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z335,(R Z4766 u8 8),Z335,Z335⟩,⟨(R (R Z1226 u8 8) u56 56),Z6162,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u10 Z2136 10),Z7081,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u108 Z3090 108)⟩,⟨⟨Z639,Z5077,Z639,Z639⟩,⟨(R u91 Z1421 91),Z6509,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,Z7361,Z2341,Z2341⟩,Z3262⟩,⟨⟨Z759,Z5416,Z759,Z759⟩,⟨(R u27 Z1558 27),(R Z6788 u47 47),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2584,(R (R Z7528 u18 18) u82 82),Z2584,Z2584⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1109,Z5986,Z1109,Z1109⟩,⟨(R u37 Z1878 37),(R (R Z6957 u18 18) u82 82),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2900⟩,⟨⟨Z393,(R (R Z4809 u8 8) u56 56),Z393,Z393⟩,⟨Z1249,(R (R Z6294 u18 18) u82 82),Z1249,Z1249⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7122,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3155⟩,⟨⟨Z673,(R Z5153 u56 56),Z673,Z673⟩,⟨(R u85 Z1482 85),(R Z6619 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2377,(R (R Z7405 u18 18) u82 82),Z2377,Z2377⟩,Z3292⟩,⟨⟨Z783,(R Z5547 u56 56),Z783,Z783⟩,⟨(R u91 Z1597 91),Z6833,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2655 52),(R (R Z7565 u18 18) u82 82),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3527⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z1148,Z6038,Z1148,Z1148⟩,⟨(R u101 Z1939 101),Z6999,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 Z472 10),(R (R Z4864 u8 8) u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1356 u74 74),(R (R Z6358 u18 18) u82 82),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2262 108),Z7162,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3193⟩,⟨⟨(R u10 Z689 10),Z5262,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1515,Z6721,Z1515,Z1515⟩,⟨Z2434,Z7450,Z2434,Z2434⟩,Z3314⟩,⟨⟨Z811,(R Z5668 u56 56),Z811,Z811⟩,⟨Z1641,Z6872,Z1641,Z1641⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7694,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z967 91),(R Z5784 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,Z6917,Z1712,Z1712⟩,⟨Z2796,(R Z7805 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4747 u8 8) u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1189 85),(R (R Z6113 u18 18) u82 82),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2093 121),Z7062,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z576 10),(R Z4933 u56 56),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1389 91),Z6452,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),Z7333,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3234 u47 47)⟩,⟨⟨Z726,(R Z5399 u56 56),Z726,Z726⟩,⟨Z1541,Z6768,Z1541,Z1541⟩,⟨(R u121 Z2516 121),(R (R Z7509 u18 18) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5954,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6940,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2841,(R Z7848 u47 47),Z2841,Z2841⟩⟩,⟨⟨(R Z348 u69 69),(R Z4786 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1233,(R (R Z6238 u18 18) u82 82),Z1233,Z1233⟩,⟨Z2148,(R (R (R Z7087 u18 18) u82 82) u104 104),Z2148,Z2148⟩,(R u57 Z3106 57)⟩,⟨⟨Z644,(R Z5098 u56 56),Z644,Z644⟩,⟨(R u91 Z1425 91),(R Z6550 u47 47),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R Z7375 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3267⟩,⟨⟨Z765,(R Z5439 u56 56),Z765,Z765⟩,⟨(R u27 Z1565 27),(R (R Z6794 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R (R (R Z7541 u18 18) u47 47) u82 82) u104 104),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3445⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3824,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z6000 u104 104),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u37 Z1885 37),(R Z6977 u47 47),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R Z403 u104 104),(R (R Z4822 u8 8) u56 56),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1253,(R Z6318 u104 104),Z1253,Z1253⟩,⟨(R u108 Z2250 108),(R Z7129 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3172⟩,⟨⟨(R u10 Z677 10),Z5175,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u85 Z1493 85),(R Z6654 u47 47),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2381,(R (R Z7410 u18 18) u82 82),Z2381,Z2381⟩,Z3298⟩,⟨⟨Z793,Z5600,Z793,Z793⟩,⟨Z1614,(R Z6840 u104 104),Z1614,Z1614⟩,⟨(R u52 Z2662 52),Z7649,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3539⟩⟩,⟨⟨⟨Z191,Z3879,Z191,Z191⟩,⟨(R Z1169 u21 21),(R (R Z6047 u18 18) u82 82),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1958,(R Z7013 u104 104),Z1958,Z1958⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z482 10),(R Z4886 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u27 Z1368 27),(R (R Z6363 u18 18) u82 82),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2266 108),Z7170,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3197⟩,⟨⟨Z700,Z5317,Z700,Z700⟩,⟨Z1521,Z6728,Z1521,Z1521⟩,⟨Z2451,(R (R Z7463 u47 47) u104 104),Z2451,Z2451⟩,Z3319⟩,⟨⟨Z817,(R Z5713 u56 56),Z817,Z817⟩,⟨Z1645,(R Z6877 u47 47),Z1645,Z1645⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7725 u47 47),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),(R Z5839 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1735 u38 38),Z6922,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2802,(R (R Z7810 u47 47) u104 104),Z2802,Z2802⟩⟩,⟨⟨Z318,(R Z4755 u8 8),Z318,Z318⟩,⟨Z1199,Z6129,Z1199,Z1199⟩,⟨(R u121 Z2106 121),(R (R Z7068 u18 18) u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 Z600 108),(R Z5017 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1394,(R Z6462 u104 104),Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z7341,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3245⟩,⟨⟨(R Z750 u47 47),Z5403,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1547,Z6776,Z1547,Z1547⟩,⟨(R u121 Z2529 121),(R (R (R Z7514 u18 18) u82 82) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1073 85),Z5966,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u52 Z1830 52),Z6945,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2850⟩,⟨⟨Z380,(R Z4792 u8 8),Z380,Z380⟩,⟨Z1239,(R Z6262 u104 104),Z1239,Z1239⟩,⟨Z2160,(R (R Z7093 u18 18) u82 82),Z2160,Z2160⟩,(R u121 Z3132 121)⟩,⟨⟨Z660,Z5125,Z660,Z660⟩,⟨(R u91 Z1429 91),(R Z6605 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2359,(R Z7389 u47 47),Z2359,Z2359⟩,Z3274⟩,⟨⟨Z772,(R Z5460 u56 56),Z772,Z772⟩,⟨(R u91 Z1580 91),(R (R Z6800 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2595 52),(R (R (R Z7552 u18 18) u47 47) u82 82),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3462⟩⟩,⟨⟨⟨Z161,Z3840,Z161,Z161⟩,⟨(R u85 Z1129 85),(R Z6010 u47 47),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1892 101),Z6986,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z417 1),(R (R Z4845 u8 8) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6329 u47 47),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2254 108),Z7135,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3178⟩,⟨⟨Z681,(R Z5187 u56 56),Z681,Z681⟩,⟨Z1502,Z6669,Z1502,Z1502⟩,⟨Z2421,Z7432,Z2421,Z2421⟩,Z3304⟩,⟨⟨(R Z801 u8 8),Z5625,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1623,Z6847,Z1623,Z1623⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7665 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3547⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3883,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1175 85),Z6060,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7024,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u27 Z520 27),(R (R Z4894 u8 8) u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1376 27),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2270 108),Z7297,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3201⟩,⟨⟨Z707,Z5341,Z707,Z707⟩,⟨Z1525,Z6733,Z1525,Z1525⟩,⟨(R u108 Z2462 108),(R Z7474 u47 47),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3341⟩,⟨⟨Z823,Z5736,Z823,Z823⟩,⟨Z1649,Z6885,Z1649,Z1649⟩,⟨Z2762,(R Z7746 u104 104),Z2762,Z2762⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨(R u52 Z1009 52),(R Z5849 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1759 u97 97),Z6929,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2806,(R Z7817 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z324 u8 8),(R Z4759 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1206,Z6146,Z1206,Z1206⟩,⟨Z2122,Z7076,Z2122,Z2122⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z611 108),(R Z5051 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),(R Z6474 u47 47),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2332,Z7356,Z2332,Z2332⟩,Z3257⟩,⟨⟨Z754,(R Z5412 u56 56),Z754,Z754⟩,⟨Z1551,Z6782,Z1551,Z1551⟩,⟨(R u52 Z2552 52),(R (R Z7521 u18 18) u82 82),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5973 u18 18) u82 82),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,Z2858⟩,⟨⟨Z385,(R Z4802 u8 8),Z385,Z385⟩,⟨Z1245,(R Z6274 u47 47),Z1245,Z1245⟩,⟨(R u108 Z2197 108),(R Z7113 u47 47),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z669 u69 69),Z5141,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),(R (R Z6610 u47 47) u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2371,(R (R Z7399 u18 18) u82 82),Z2371,Z2371⟩,Z3283⟩,⟨⟨Z776,(R Z5490 u56 56),Z776,Z776⟩,⟨(R u91 Z1590 91),(R (R Z6805 u18 18) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2642 u116 116),(R (R (R Z7558 u18 18) u47 47) u82 82),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3470⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3859,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1136,Z6026,Z1136,Z1136⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6993 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z455 u74 74),(R Z4856 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6344,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2258 108),(R Z7150 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3186⟩,⟨⟨Z685,Z5191,Z685,Z685⟩,⟨Z1507,Z6715,Z1507,Z1507⟩,⟨Z2430,Z7441,Z2430,Z2430⟩,Z3310⟩,⟨⟨Z806,(R Z5648 u56 56),Z806,Z806⟩,⟨Z1629,(R Z6861 u104 104),Z1629,Z1629⟩,⟨(R u37 Z2714 37),(R Z7680 u47 47),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4563,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1180,(R Z6072 u104 104),Z1180,Z1180⟩,⟨(R u101 Z1999 101),(R Z7029 u47 47),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z546 91),(R Z4901 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),(R (R (R Z6381 u18 18) u47 47) u82 82),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2275 108),Z7304,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3205⟩,⟨⟨Z717,Z5366,Z717,Z717⟩,⟨Z1531,(R Z6740 u104 104),Z1531,Z1531⟩,⟨(R u108 Z2468 108),(R Z7481 u47 47),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3353⟩,⟨⟨Z827,(R Z5749 u56 56),Z827,Z827⟩,⟨Z1653,Z6890,Z1653,Z1653⟩,⟨(R (R Z2777 u38 38) u56 56),Z7757,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33842 ok33842)
