import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 738675006653104154) (lf 57349)) (node (lf 95119098552483) (lf 107214867365946) (lf 95119098552483) (lf 95119098552483)) (node (lf 963883583311200390) (lf 123156846329886) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255299691) (lf 1466416) (lf 8255299691) (lf 8255299691))) (node (node (lf 1269899) (lf 3408183) (lf 130852622024736) (lf 1269899)) (node (lf 26941189349391) (lf 1026926277485690944) (lf 26941189349391) (lf 26941189349391)) (node (lf 7852499029) (lf 9150666016837537234984) (lf 7852499029) (lf 7852499029)) (node (lf 62129856913489) (lf 78074720927756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671562903) (lf 3424627) (lf 15838576688) (lf 10671562903)) (node (lf 2023591) (lf 1135039060579942512) (lf 2023591) (lf 2023591)) (node (lf 139103053717709) (lf 8855274923874838855732) (lf 139103053717709) (lf 139103053717709)) (node (lf 9298276040562678857908) (lf 130851279847436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52229017165847) (lf 117660831105052) (lf 1071978764487606352) (lf 52229017165847)) (node (lf 864795044787683500) (lf 15033794588) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 134706081079461) (lf 806234502648332300) (lf 134706081079461) (lf 134706081079461)) (node (lf 9445872513899808129212) (lf 1071934784022380558) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597573) (lf 3195157) (lf 108861986488346) (lf 1597573)) (node (lf 8412490009117514285188) (lf 878300895061114926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679555) (lf 1135030262003892254) (lf 1679555) (lf 1679555)) (node (lf 139104127639725) (lf 16577511494) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745353871) (lf 3440961) (lf 8560289137286418513952) (lf 11745353871)) (node (lf 62126769446953) (lf 1080980466318344203) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631447) (lf 1080969475228827712) (lf 122609976631447) (lf 122609976631447)) (node (lf 111225898279995991730552880) (lf 693631311650439180) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10805780631) (lf 3473789) (lf 140750105870396) (lf 10805780631)) (node (lf 12416622745) (lf 1008898685708599320) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 1117015865373425722) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153058410315284664) (lf 8781641047976964751372) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076311) (lf 783713205909569566) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575611) (lf 864790088797028380) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 1153019920293822476) (lf 131407143526599) (lf 131407143526599)) (node (lf 140203773386943) (lf 720657309608706068) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1155205) (lf 3359007) (lf 1071941381092147226) (lf 1155205)) (node (lf 15503515783) (lf 837768496066019380) (lf 15503515783) (lf 15503515783)) (node (lf 15906480269) (lf 1008901985317273640) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 15973376110) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403111059) (lf 3195229) (lf 120952453464106) (lf 10403111059)) (node (lf 33538661720085) (lf 125359359090788) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120868889) (lf 1035953270164340836) (lf 8120868889) (lf 8120868889)) (node (lf 2007251) (lf 720652911562194956) (lf 2007251) (lf 2007251))) (node (node (lf 981886983952621706) (lf 878294296514854936) (lf 14898937936) (lf 981886983952621706)) (node (lf 138001528627387) (lf 1026943870544150552) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918370892693662) (lf 9372081002112122585152) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846250171) (lf 738668409583337486) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625612834976808796184) (lf 1134993976845107230) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862567457) (lf 954868679756480540) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500754985) (lf 12013699092) (lf 66527500754985) (lf 66527500754985)) (node (lf 70926621089857) (lf 7305757411287486660628) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 10737811488) (lf 13355835527)) (node (lf 10994520702000933650442) (lf 954870335869190202) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040845519) (lf 1008911880922071080) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 129754385449040) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108257235091) (lf 3539303) (lf 122052099571754) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 1080989264223535204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 1008911881324724270) (lf 16846151899) (lf 16846151899)) (node (lf 8389566565) (lf 76971183046668) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477261) (lf 1116999920173121560) (lf 140753327095916) (lf 33537319477261)) (node (lf 68723839311925) (lf 810740295393411100) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 1144052858850623612) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224768221) (lf 122055320911886) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008911880453079192) (lf 1026927928699289640) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 869299194305118368) (lf 138553498501148) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789404841) (lf 891811143516471332) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304224751809) (lf 1071938082557263892) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 84667764391962) (lf 90119)) (node (lf 125905692565667) (lf 15033983148) (lf 125905692565667) (lf 125905692565667)) (node (lf 663623) (lf 9297942726354516951070) (lf 663623) (lf 663623)) (node (lf 16040960235) (lf 120952453488688) (lf 16040960235) (lf 16040960235))) (node (node (lf 147336437276682) (lf 3522871) (lf 8191246169420499304480) (lf 147336437276682)) (node (lf 61026049810447) (lf 1080971125838446656) (lf 61026049810447) (lf 61026049810447)) (node (lf 134705007206549) (lf 810743601981456430) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856716849) (lf 5682263784414951669772) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429642899) (lf 3375481) (lf 122052099571760) (lf 14429642899)) (node (lf 4362543157) (lf 1144050654123114616) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520908) (lf 8855301945472603127860) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 974935) (lf 8191246158425383026700) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 125357412614172) (lf 1153052355081388112) (lf 52228882915343)) (node (lf 1135011022429913260) (lf 138550008840220) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1099005867797004452) (lf 98415686320140) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70927023726687) (lf 5903651739295679725588) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597575) (lf 3375385) (lf 127553684439066) (lf 1597575)) (node (lf 1368103) (lf 963877534318641198) (lf 1368103) (lf 1368103)) (node (lf 1695939) (lf 9372080983420424912926) (lf 1695939) (lf 1695939)) (node (lf 139104396091597) (lf 2023504) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10805698701) (lf 3162443) (lf 11006246948) (lf 10805698701)) (node (lf 1369155863667154990) (lf 1117009268907638868) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108007568553951382) (lf 123159530799188) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419347177) (lf 693631313797922828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 828750302635278484) (lf 3408255) (lf 8781541995173441486908) (lf 828750302635278484)) (node (lf 16711688377) (lf 1008905282778464280) (lf 16711688377) (lf 16711688377)) (node (lf 123710025097375) (lf 1008922877649125440) (lf 123710025097375) (lf 123710025097375)) (node (lf 8523849851) (lf 81373390077966) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218043535) (lf 837756401438113822) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 1035926877187244060) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 12013649934) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9445881518900173848766) (lf 738671708118220820) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074117765) (lf 3211553) (lf 9445723842328297963546) (lf 11074117765)) (node (lf 31339370061861) (lf 954870335466537012) (lf 31339370061861) (lf 31339370061861)) (node (lf 6376005711) (lf 7084360464600666636328) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897071) (lf 108863664291910) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 3162463) (lf 13288128554) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 131956428636227) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376104027) (lf 1144046258291196016) (lf 6376104027) (lf 6376104027)) (node (lf 2023635) (lf 8781370831999322030092) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 837753102903230488) (lf 17180917840) (lf 18143888236557)) (node (lf 1126004373065261234) (lf 1135030261601239064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345490593) (lf 1117015867118256212) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889607277) (lf 846754799298150414) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1297071879269629976) (lf 94569275416616) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 96718788228421268288241712) (lf 1135012667535654940) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454227497) (lf 846775146571595802) (lf 62129454227497) (lf 62129454227497)) (node (lf 141304359002361) (lf 9932767252) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1384583) (lf 3178801) (lf 103364830920736) (lf 1384583)) (node (lf 103915460010125) (lf 1026922978950807610) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470322766) (lf 1008922876038512680) (lf 184725470322766) (lf 184725470322766)) (node (lf 9372026984762366017742) (lf 140746078945331) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136316053) (lf 3309933) (lf 140746078945322) (lf 117110136316053)) (node (lf 1515699) (lf 1117018065000661092) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 1035951071275302958) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564533) (lf 1071933684510490636) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237020685) (lf 107213658325020) (lf 1062958370958999622) (lf 51129237020685)) (node (lf 11658900736126696767516) (lf 1026913080728420380) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 59930162520101) (lf 9150666050922397696102) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304224719085) (lf 140747018862606) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6644129827) (lf 1116985074618007563) (lf 6644129827) (lf 6644129827)) (node (lf 1153027620096901280) (lf 1117018059967332380) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 136904835899561) (lf 1112510065246175268) (lf 136904835899561) (lf 136904835899561)) (node (lf 141303956250849) (lf 720660605593452570) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 990876586591256602) (lf 286739)) (node (lf 125905692598437) (lf 131952938975243) (lf 125905692598437) (lf 125905692598437)) (node (lf 745551) (lf 9150422816960100646942) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 12617932860) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 3506491) (lf 990879885126402080) (lf 918828891447050372)) (node (lf 104465350049934) (lf 1135014321366990912) (lf 104465350049934) (lf 104465350049934)) (node (lf 134154714497172) (lf 837768498280611892) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084186193) (lf 81373255860236) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 1071984262045827120) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 711652306021744664) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451415) (lf 1135030263480287284) (lf 69825364451415) (lf 69825364451415)) (node (lf 2023639) (lf 9445624755439914237964) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615255) (lf 136348770959388) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592303) (lf 963865983540641820) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 12013633548) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358985967) (lf 84672327663636) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335443) (lf 3244315) (lf 891797393983979546) (lf 1335443)) (node (lf 11342766243) (lf 1026927929101942830) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 954857690277511208) (lf 1794243) (lf 1794243)) (node (lf 139104127590573) (lf 14898937907) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3342667) (lf 120957285662756) (lf 1204243)) (node (lf 483379) (lf 123159665205334) (lf 483379) (lf 483379)) (node (lf 712789) (lf 1135023665873649748) (lf 712789) (lf 712789)) (node (lf 140753663541480) (lf 8707556834106585333772) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 85231410240267290920763402) (lf 3211649) (lf 13288210502) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1008908581313396760) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 1117015865776078912) (lf 140202699612319) (lf 140202699612319)) (node (lf 8255266875) (lf 84671925010446) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140627843104918) (lf 123155906650142) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 864793387331960860) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243941) (lf 98415820800014) (lf 62129454243941) (lf 62129454243941)) (node (lf 70927023841393) (lf 81369229508628) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 738678305187987488) (lf 2617368583)) (node (lf 11342766245) (lf 1035935128759353396) (lf 11342766245) (lf 11342766245)) (node (lf 7449731143) (lf 7084387486198430908456) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567834702) (lf 999907980940656710) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46732801187861) (lf 3342687) (lf 15570108458) (lf 46732801187861)) (node (lf 101716973625493) (lf 138553498501131) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255168603) (lf 7084360467899201519662) (lf 8255168603) (lf 8255168603)) (node (lf 1859795) (lf 846753699786473484) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025429) (lf 963877532842246168) (lf 130856648556636) (lf 33537051025429)) (node (lf 1548349) (lf 94568603435036) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 1135032465456332900) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889361469) (lf 103363622961166) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123705863954585) (lf 878304193193394216) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228420168508112928) (lf 1080980466318344220) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8121098345) (lf 98416626106394) (lf 8121098345) (lf 8121098345)) (node (lf 141304358969585) (lf 130851816718356) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1384601) (lf 3326257) (lf 8707709967489032486944) (lf 1384601)) (node (lf 103365704188044) (lf 1116999922454822970) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698602707) (lf 1135030262674980904) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762097385646) (lf 1044956071842349148) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 12616958000) (lf 7822230218758660702340)) (node (lf 2023609) (lf 1144039662764933220) (lf 2023609) (lf 2023609)) (node (lf 1567320846287716436) (lf 1144037462332391470) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16712114389) (lf 8560136003903971360780) (lf 16712114389) (lf 16712114389))) (node (node (lf 85837127663781805736280084) (lf 98965375057948) (lf 8781650087062056714310) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 1134999473395925020) (lf 139101174472891) (lf 139101174472891)) (node (lf 13134568226422340206628) (lf 9372081028500401651824) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 141304224522429) (lf 8560181040999756775438) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1017911383462019235) (lf 1134999473396146216) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630403) (lf 1144040757645852700) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 974890) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 9482770506747171700960) (lf 7305631313796454940698) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 8560136011600552755226) (lf 1106053)) (node (lf 125906229502117) (lf 136352529481848) (lf 125906229502117) (lf 125906229502117)) (node (lf 876611) (lf 1026943870946803742) (lf 876611) (lf 876611)) (node (lf 1639378441600868458) (lf 1071960077420576828) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9961593105863866925062) (lf 3309885) (lf 1071944679627030560) (lf 9961593105863866925062)) (node (lf 1071961176664227982) (lf 123159530528852) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376054855) (lf 954865387127341114) (lf 6376054855) (lf 6376054855)) (node (lf 70926084153393) (lf 8559955859918876213260) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3825475609) (lf 3375485) (lf 122058407919676) (lf 3825475609)) (node (lf 8120639529) (lf 954846689523630104) (lf 8120639529) (lf 8120639529)) (node (lf 12913148743045081579550) (lf 8855301948771138011194) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141303956283625) (lf 1071933684510752780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606352326807) (lf 139651063988252) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 1080959575597105180) (lf 8523341883) (lf 8523341883)) (node (lf 128108608643271) (lf 98415686582284) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358887615) (lf 9445426601454356086804) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1089541) (lf 3375389) (lf 990876586591518746) (lf 1089541)) (node (lf 11745419427) (lf 1080971124630487086) (lf 11745419427) (lf 11745419427)) (node (lf 1925259) (lf 1144008874627416104) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167084) (lf 15570231400) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5570256915) (lf 3293521) (lf 130852890460196) (lf 5570256915)) (node (lf 1466531) (lf 1080981571400237142) (lf 1466531) (lf 1466531)) (node (lf 712729) (lf 131956429127792) (lf 712729) (lf 712729)) (node (lf 111830139851395718072385586) (lf 720652909414711308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897410068490) (lf 107215269134347) (lf 129755660517446) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665770) (lf 8855301930079440338968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918371161194702) (lf 9298239982621621616704) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980598971) (lf 87970459942926) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 1080950779504255006) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1080966172666970140) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642343) (lf 693635714461679636) (lf 66528037642343) (lf 66528037642343)) (node (lf 70927023743041) (lf 990873288056373268) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1368199) (lf 3457321) (lf 87966299275296) (lf 1368199)) (node (lf 128105521160357) (lf 1135014320561684532) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731087) (lf 8486340035802906968104) (lf 7449731087) (lf 7449731087)) (node (lf 132507192090855) (lf 122057803939920) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 83418980840614172431630340) (lf 3539301) (lf 108857020432426) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 139653010251902) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 7084387489496965791790) (lf 14832853203) (lf 14832853203)) (node (lf 2007157) (lf 990868890009813004) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569883) (lf 1026927927625547800) (lf 129757942218856) (lf 51131384569883)) (node (lf 33539064504349) (lf 1080950779503951900) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504023779) (lf 1135039062526099568) (lf 15504023779) (lf 15504023779)) (node (lf 114852675792889672658288700) (lf 9445579720543152078862) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12953329817) (lf 954870334661230632) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171361) (lf 125359358771228) (lf 106115557171361) (lf 106115557171361)) (node (lf 132506789404901) (lf 98417028759584) (lf 132506789404901) (lf 132506789404901)) (node (lf 141304358904001) (lf 990873288056635412) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 221195) (lf 3473717) (lf 120957017227296) (lf 221195)) (node (lf 1062952877763625100) (lf 954870336271843392) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 9150611973642008690728) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 1044957171353976926) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080579607) (lf 3482023) (lf 655408) (lf 2080579607)) (node (lf 1564839) (lf 1144040762276560998) (lf 1564839) (lf 1564839)) (node (lf 1567320846287667228) (lf 9150666020136072118318) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16980549813) (lf 120955675049996) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454295) (lf 105562444922908) (lf 1071977664975962192) (lf 18144022454295)) (node (lf 106115557138605) (lf 102266124582940) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497681061) (lf 806225706555179020) (lf 130307497681061) (lf 130307497681061)) (node (lf 139104127525053) (lf 990869989521752078) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10773348927599102173218) (lf 107214062059566) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6912925767) (lf 1144050653250650140) (lf 6912925767) (lf 6912925767)) (node (lf 1925227) (lf 16576544810) (lf 1925227) (lf 1925227)) (node (lf 9482770504547611443392) (lf 8707583863400931000346) (lf 9482770504547611443392) (lf 9482770504547611443392)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 846761396367867930) (lf 155653)) (node (lf 99517145063587) (lf 105564660129856) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035941177349128326) (lf 1080958479173025822) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960491) (lf 2023472) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 3424567) (lf 140748226822176) (lf 1155085)) (node (lf 61026184060971) (lf 1026927930309902400) (lf 61026184060971) (lf 61026184060971)) (node (lf 6241820693) (lf 9298275998224501112872) (lf 6241820693) (lf 6241820693)) (node (lf 62129856913457) (lf 7305550241306580729868) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893319) (lf 3473779) (lf 15972810800) (lf 10268893319)) (node (lf 2023575) (lf 1144046259834699888) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 9150422829054728552500) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 991351) (lf 140746884644876) (lf 991351) (lf 991351))) (node (node (lf 34636831121423) (lf 15033524252) (lf 1153043558988234832) (lf 34636831121423)) (node (lf 9298023808194401697964) (lf 125355869110300) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611234) (lf 98415686270988) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9335178535360133824700) (lf 1152999578523009038) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1138823) (lf 3227925) (lf 10335420442) (lf 1138823)) (node (lf 8412526037914533249156) (lf 878304193596047406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794253) (lf 1144037461258649630) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 655411) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892837519) (lf 3522881) (lf 9445777888822361391136) (lf 13892837519)) (node (lf 1369129474381430824) (lf 1080980468130512980) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 118211661586583) (lf 1116998272247857216) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107241) (lf 6936669403027247153164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805780629) (lf 3539325) (lf 8117459208518689669180) (lf 10805780629)) (node (lf 16711622837) (lf 123156846280728) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 1135030263882940474) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521933496) (lf 9445723834631716569100) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014032031887) (lf 878297595452440606) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 963869282075574300) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 806234502782550030) (lf 131407143297191) (lf 131407143297191)) (node (lf 9445881521099734106334) (lf 8117288049742616723476) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1220741) (lf 3440927) (lf 1153006175592775706) (lf 1220741)) (node (lf 8486285992611741450374) (lf 878304193998700596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137707148) (lf 9297942731852075089960) (lf 129757137707148) (lf 129757137707148)) (node (lf 1957999) (lf 16577839214) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3277149) (lf 12616957994) (lf 14161207443)) (node (lf 64324987297813) (lf 125359359549540) (lf 64324987297813) (lf 64324987297813)) (node (lf 991257) (lf 1080989266438127716) (lf 991257) (lf 991257)) (node (lf 2007219) (lf 8117288045344570212364) (lf 2007219) (lf 2007219))) (node (node (lf 981886983751221386) (lf 94568201674776) (lf 15570108496) (lf 981886983751221386)) (node (lf 138001394393243) (lf 1035951069798907928) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371950412022486253726) (lf 1008923978502946900) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16846119099) (lf 9529802766) (lf 16846119099) (lf 16846119099))) (node (node (lf 1297054836638056472) (lf 1135014319085289502) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 35737953509409) (lf 963875879145439260) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047274537) (lf 16577101844) (lf 7047274537) (lf 7047274537)) (node (lf 14167680482238421401664) (lf 8117414150532183326740) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 87966299324448) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 963877535123947578) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972559) (lf 9150449844055423057960) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 129750358917200) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 3178861) (lf 127550328799274) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 1080989262411497539) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070875) (lf 8412580084404233699374) (lf 14967070875) (lf 14967070875)) (node (lf 8389566549) (lf 990868890009862156) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521677) (lf 1135014318682636312) (lf 140753461313646) (lf 51129505521677)) (node (lf 68723839311901) (lf 837761893560287260) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 8855473108646722584676) (lf 1876069) (lf 1876069)) (node (lf 139105067180253) (lf 127552879132686) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1335331) (lf 1035920282600914984) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 139653010145308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915945) (lf 98417297195044) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304224686305) (lf 8560280123490093989908) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 846761396367917082) (lf 155655)) (node (lf 125906229436579) (lf 125355869429860) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094343) (lf 1008905283181117470) (lf 7047094343) (lf 7047094343)) (node (lf 15906726115) (lf 120958292295728) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206980094170578948) (lf 3359035) (lf 8707755003485306273824) (lf 1206980094170578948)) (node (lf 91277957943849737030778894) (lf 1116998270033264704) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134155184283858) (lf 864786797510000686) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084186217) (lf 5903624713299868942348) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671546503) (lf 3408249) (lf 130849266335792) (lf 10671546503)) (node (lf 3825639465) (lf 1144050657881211000) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616763703500) (lf 1008922876843819060) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 2040055) (lf 8560181039900245147660) (lf 2040055) (lf 2040055))) (node (node (lf 86440483642843358226989070) (lf 131950724382748) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1135012671898681516) (lf 139649520484380) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1099008066820260004) (lf 76973800292364) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 69827243663455) (lf 693635709294297108) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1204363) (lf 3490073) (lf 129752707727386) (lf 1204363)) (node (lf 3154452519) (lf 123156980391982) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 783720904437121064) (lf 1794255) (lf 1794255)) (node (lf 139104396091565) (lf 14764703795) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1319055) (lf 3195211) (lf 103365099356196) (lf 1319055)) (node (lf 1369155863667154984) (lf 1135023667417153620) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1108003719927611542) (lf 1035944474071318612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153054011731837160) (lf 8117261023746805940236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1269787) (lf 3441023) (lf 9445624781828193304636) (lf 1269787)) (node (lf 16711622825) (lf 8412526029114077249560) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 8855392024062220468288) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615675) (lf 7305577264003856629774) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592719) (lf 864777999202385950) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 1080962874132037660) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266164902) (lf 16577052686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9408965512754617893054) (lf 81367082024980) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3277089) (lf 8560289133987883630618) (lf 11074183301)) (node (lf 57727649128485) (lf 963877534721294388) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 1008905283852206120) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 108859637760070) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 3211615) (lf 655402) (lf 29139004497941)) (node (lf 93091568025196665124454420) (lf 131956429316208) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8255152219) (lf 1135043457082949752) (lf 8255152219) (lf 8255152219)) (node (lf 2056419) (lf 90169349013516) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477275) (lf 878304192119652376) (lf 122060555403356) (lf 33537319477275)) (node (lf 9224227824150620029082) (lf 8486529178191163850776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474209) (lf 1135030265627770964) (lf 141302345474209) (lf 141302345474209)) (node (lf 68727732019293) (lf 9529851918) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1297071879269613592) (lf 107213927809064) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 96718788228421268288241696) (lf 963886874261880860) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032805) (lf 846761400327438362) (lf 8121032805) (lf 8121032805)) (node (lf 141304359002353) (lf 120956211920916) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11342651527) (lf 3211569) (lf 7305757417884556427296) (lf 11342651527)) (node (lf 130304812884133) (lf 1035935129162006586) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 1008923975550156840) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 140749501890640) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 810731505810817156) (lf 3342701) (lf 999920069864292394) (lf 810731505810817156)) (node (lf 1564857) (lf 1135032459752079460) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 1080987067549089838) (lf 1810525) (lf 1810525)) (node (lf 7852433461) (lf 103363488743436) (lf 7852433461) (lf 7852433461))) (node (node (lf 51131384569877) (lf 11543863324) (lf 1071965570347958342) (lf 51131384569877)) (node (lf 11658900736126696718364) (lf 1035920280117379100) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 59930430971941) (lf 9298276032309361573990) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224719069) (lf 891790796914212878) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11208532131) (lf 1116985074618228776) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1135032458745249820) (lf 1597507) (lf 1597507)) (node (lf 136905372803241) (lf 12012879914) (lf 136905372803241) (lf 136905372803241)) (node (lf 141303956250817) (lf 720660605996105754) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 103364428267546) (lf 548883)) (node (lf 125906229469349) (lf 131952939196528) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 1008911880250982430) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 16577429564) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3522875) (lf 999887084515360800) (lf 1171471)) (node (lf 130854635823270) (lf 1144019867797536832) (lf 130854635823270) (lf 130854635823270)) (node (lf 1098999269653364884) (lf 864790096044884020) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084186161) (lf 7305577262904345001996) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1253401) (lf 3539321) (lf 108864268189756) (lf 1253401)) (node (lf 4362543129) (lf 94568200765464) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451359) (lf 9150620987438333214772) (lf 69825364451359) (lf 69825364451359)) (node (lf 2039929) (lf 990868890010124300) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615247) (lf 136352529055772) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 123156979630108) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 9396215820) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358985951) (lf 7305604288900155785236) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597587) (lf 3277083) (lf 8191246166121964421146) (lf 1597587)) (node (lf 11745435815) (lf 1035935128356700206) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 123156846411816) (lf 1925315) (lf 1925315)) (node (lf 130307497500845) (lf 14899634270) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 3178833) (lf 122056797306916) (lf 1543675923)) (node (lf 417827) (lf 1026938372113596502) (lf 417827) (lf 417827)) (node (lf 8120885333) (lf 1144030865128407124) (lf 8120885333) (lf 8120885333)) (node (lf 140753663525096) (lf 8781343810401557757964) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 85232590831888008332066826) (lf 3277185) (lf 120959567364166) (lf 85232590831888008332066826)) (node (lf 33539064422427) (lf 9150422813661565763608) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579599) (lf 1135030264285593664) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114833147) (lf 7305604285601620901902) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104910) (lf 123158389833758) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 954865381221548060) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 135799216144398) (lf 66527500755045) (lf 66527500755045)) (node (lf 70927023841345) (lf 846758097833033748) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 846764694902751264) (lf 4764852231)) (node (lf 128104447402149) (lf 1080962875944468532) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302181903) (lf 7822257249148155150376) (lf 5302181903) (lf 5302181903)) (node (lf 110620845065368920025317422) (lf 1062958375723958342) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 15838576682) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 138553498624124) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376087579) (lf 1008905284254859310) (lf 6376087579) (lf 6376087579)) (node (lf 1859763) (lf 9395585036) (lf 1859763) (lf 1859763))) (node (node (lf 51129237069845) (lf 123155503996952) (lf 127558247841886) (lf 51129237069845)) (node (lf 35738222026805) (lf 783713199668314140) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589668512) (lf 1080990369439416422) (lf 140752589668512) (lf 140752589668512)) (node (lf 68726792364093) (lf 7305757407988951777294) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329823) (lf 864783491727163403) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421857) (lf 1135023662652096540) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642281) (lf 806234503990509600) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358969569) (lf 140747421515796) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 92369178378372) (lf 3375413) (lf 8781496943784004911136) (lf 92369178378372)) (node (lf 129754989961380) (lf 1135009370007896122) (lf 129754989961380) (lf 129754989961380)) (node (lf 14430134419) (lf 1144037461929738280) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 1112516666074136668) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087049461892) (lf 3309935) (lf 990895278289027120) (lf 954862087049461892)) (node (lf 1564851) (lf 1080990367493259366) (lf 1564851) (lf 1564851)) (node (lf 1567303803656110108) (lf 8486529190285791756334) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16712114357) (lf 8781496932788888633356) (lf 16712114357) (lf 16712114357))) (node (node (lf 85837127663781805736280076) (lf 107214463729692) (lf 999920069864292432) (lf 85837127663781805736280076)) (node (lf 103916399665325) (lf 1144006672784883740) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604257418583777316) (lf 9372081032898448162936) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 139104664527069) (lf 8707754993589701623822) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 1135014319756378152) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 1117024657037197340) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425576) (lf 2023466) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 9482770506747171700928) (lf 720660608143589402) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 8707709964190497603610) (lf 1138821)) (node (lf 125906229436549) (lf 138550008963196) (lf 125906229436549) (lf 125906229436549)) (node (lf 876635) (lf 1035951070201561118) (lf 876635) (lf 876635)) (node (lf 1639378441600868452) (lf 13288128563) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9961593105864873598986) (lf 3350935) (lf 1153009474127659040) (lf 9961593105864873598986)) (node (lf 35737416622121) (lf 123159530987604) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641470535) (lf 1080966176693944378) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129454063665) (lf 9445399575458545303564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 127555966140476) (lf 10330428900450345598996)) (node (lf 8120639513) (lf 123155503087640) (lf 8120639513) (lf 8120639513)) (node (lf 12913288357382577569822) (lf 8412670162993851039802) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141303956185273) (lf 1152998479011381260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606352326799) (lf 756691608145297438) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228243487) (lf 1116988373152940060) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777095) (lf 76973800554508) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358756543) (lf 6936696429023057936404) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 999883785980477466) (lf 1409392645)) (node (lf 15503515811) (lf 1116999921649516590) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226382986) (lf 6641611585233067819048) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8855504637150434525356) (lf 16577790056) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 3342673) (lf 140748495257636) (lf 10134659219)) (node (lf 1466515) (lf 1117010368419266646) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 136354475638904) (lf 8120885273) (lf 8120885273)) (node (lf 2023669) (lf 6936696424625011425292) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 83572212072472) (lf 130855172161606) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 1008922874964770840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 9372026958916594040896) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816747) (lf 7305631307199385174030) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022470681) (lf 1080971123556745246) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862583857) (lf 1116994970222805020) (lf 70922862583857) (lf 70922862583857)) (node (lf 7584161895) (lf 1112477078823108628) (lf 7584161895) (lf 7584161895)) (node (lf 70926889590897) (lf 1044916484390125588) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1630343) (lf 3522857) (lf 1071944679626719264) (lf 1630343)) (node (lf 15637749925) (lf 1144021519816441908) (lf 15637749925) (lf 15637749925)) (node (lf 14966972615) (lf 9150422822457658785832) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735787) (lf 135804584968272) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840616371454885892) (lf 3359079) (lf 990900775847247914) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 139653010710654) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846135515) (lf 1008908582789791790) (lf 16846135515) (lf 16846135515)) (node (lf 8389599349) (lf 1152998479011069964) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888187405) (lf 1035935126880305176) (lf 130857453863016) (lf 18143888187405)) (node (lf 68723570860085) (lf 1116979577059786780) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789603) (lf 1144046261780856944) (lf 15369789603) (lf 15369789603)) (node (lf 114852565098911132447113276) (lf 108861181181966) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15100813465) (lf 963877533915988008) (lf 15100813465) (lf 15100813465)) (node (lf 141300197728441) (lf 126458870415388) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835916005) (lf 98417296932900) (lf 136904835916005) (lf 136904835916005)) (node (lf 141304358772929) (lf 999880487445594132) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 352267) (lf 3506485) (lf 122056528871456) (lf 352267)) (node (lf 1433647) (lf 963877535526600768) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 8855473075661373751336) (lf 6241820755) (lf 6241820755)) (node (lf 62129856946257) (lf 1112516666208354398) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838675991) (lf 3539313) (lf 14764703792) (lf 5838675991)) (node (lf 1564823) (lf 1117024658312331376) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 9298239972726016966702) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443547861) (lf 122055186694156) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022454287) (lf 107215269134364) (lf 1153042459476590672) (lf 18144022454287)) (node (lf 139101174472885) (lf 105564659515420) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081112293) (lf 806229005090111500) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445872513900345131228) (lf 999877188910710798) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773348921001831055364) (lf 98967590363188) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821735768159698950) (lf 6862945487022662680606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 127555362160682) (lf 7449976939) (lf 7449976939)) (node (lf 9482761497348356702400) (lf 8781370839695903424538) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 10335109146) (lf 286725)) (node (lf 125905424130211) (lf 107215270019136) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575395639430) (lf 1008901984646184990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181459499) (lf 108863664209968) (lf 7181459499) (lf 7181459499))) (node (node (lf 1206980094170578948) (lf 3473719) (lf 891800692518862880) (lf 1206980094170578948)) (node (lf 61026184060943) (lf 1035935129564659776) (lf 61026184060943) (lf 61026184060943)) (node (lf 7852433429) (lf 9372062974519473537064) (lf 7852433429) (lf 7852433429)) (node (lf 70926084202577) (lf 639588118269378572) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14429659287) (lf 3539315) (lf 17180917808) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 1135043454868357240) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008927827197329612) (lf 7822284277342989189172) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 1040503) (lf 891789697402585100) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165839) (lf 15033983004) (lf 1153049056546455632) (lf 52229017165839)) (node (lf 1135012671898730676) (lf 131952938975260) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9003074085041039229092) (lf 135799081615372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9445872510601273245884) (lf 8560289127390813863950) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1204359) (lf 3277077) (lf 120956614574106) (lf 1204359)) (node (lf 8412526040113556504708) (lf 878307492130979886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925325) (lf 9298194927933650157598) (lf 1925325) (lf 1925325)) (node (lf 132507057823949) (lf 1466448) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7600842271574514024582) (lf 3547567) (lf 11006197796) (lf 7600842271574514024582)) (node (lf 11216124835161333678120) (lf 1080980466318344259) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 122609976533143) (lf 1135012670757371968) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363565) (lf 84671790792716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12416393365) (lf 3359103) (lf 8191246184813662093372) (lf 12416393365)) (node (lf 12953526441) (lf 7084360455804573614104) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 9298239979323086733370) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315186360) (lf 9445732841830971326476) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218076303) (lf 810734803673841694) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 123157382332444) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394310) (lf 98415820488718) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9445881521099734106302) (lf 9445453623052120358932) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1351813) (lf 3490079) (lf 8191345245313766752282) (lf 1351813)) (node (lf 1384489) (lf 864790093830291508) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 9371729708147047514152) (lf 1695823) (lf 1695823)) (node (lf 62129856929839) (lf 17181335680) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161240211) (lf 3293533) (lf 891816085010481194) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 126458871177318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248285167640) (lf 1117018063457157220) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2056439) (lf 8560009903114404757516) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539877081226) (lf 107213927677976) (lf 15838576720) (lf 8043618172539877081226)) (node (lf 138001528610971) (lf 1080987066072694808) (lf 138001528610971) (lf 138001528610971)) (node (lf 141302345490653) (lf 1026943874570682452) (lf 141302345490653) (lf 141302345490653)) (node (lf 9372081034554964132026) (lf 891790796242894862) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625612834976808796184) (lf 1144001176099864606) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862469153) (lf 123158187737116) (lf 70922862469153) (lf 70922862469153)) (node (lf 66528037642341) (lf 990873289868673044) (lf 66528037642341) (lf 66528037642341)) (node (lf 14167680482238152966208) (lf 8560136008302017871892) (lf 14167680482238152966208) (lf 14167680482238152966208)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 990879885126139936) (lf 13356032135)) (node (lf 10994736881380318601226) (lf 123157785698362) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16040714383) (lf 9298023796645367906344) (lf 16040714383) (lf 16040714383)) (node (lf 131407411994799) (lf 135805524607056) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516071190661) (lf 3195245) (lf 129749620490282) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 1080989267981631588) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569883) (lf 8855301942174068244526) (lf 14698569883) (lf 14698569883)) (node (lf 8389566517) (lf 999876089398820876) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384602653) (lf 1144021517937393688) (lf 990900775847329862) (lf 51131384602653)) (node (lf 68723570810909) (lf 864783491727163420) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930430972003) (lf 9150621013826612281444) (lf 59930430972003) (lf 59930430972003)) (node (lf 139105067180221) (lf 129751902421006) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2885984291) (lf 1035935127954047016) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231151776) (lf 1035953265466703900) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803301) (lf 135800692539428) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304224686273) (lf 8781641052375011262484) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 10335158298) (lf 286727)) (node (lf 99517413531813) (lf 125357413204068) (lf 99517413531813) (lf 99517413531813)) (node (lf 860231) (lf 1008908581716049950) (lf 860231) (lf 860231)) (node (lf 16846266603) (lf 120954265763888) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988677) (lf 3391803) (lf 8781541979780278698016) (lf 11610988677)) (node (lf 131403384938639) (lf 1116999922857476160) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960574963860) (lf 123156980662318) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129722695761) (lf 666609713886167052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429708439) (lf 3424633) (lf 999920069864292400) (lf 14429708439)) (node (lf 3825639449) (lf 1144052853146370172) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471756) (lf 1035951071677956148) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2089207) (lf 8707754992490189996044) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 131948912074780) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 864786790262095900) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611172) (lf 135799081664524) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 115457138711704186634747966) (lf 693635709696950292) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335435) (lf 3162395) (lf 130852219371546) (lf 1335435)) (node (lf 6912548903) (lf 123158389964846) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 837764099965665320) (lf 1925327) (lf 1925327)) (node (lf 132507057627309) (lf 14764925020) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1319053) (lf 3260747) (lf 108862657576996) (lf 1319053)) (node (lf 1466419) (lf 1144030866671910996) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 1080980470345105492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507124990184) (lf 8191048000041778364428) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 32437673631771) (lf 3473791) (lf 8560280145480326545468) (lf 32437673631771)) (node (lf 16711622809) (lf 8486313005409049673752) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 1008923977160769600) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833435) (lf 666610815545278478) (lf 8523833435) (lf 8523833435))) (node (node (lf 7010483411371519295630) (lf 878307491057238046) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 1116991671687872540) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 891811142040076302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 2105473) (lf 9932455956) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3293473) (lf 9445777885523826507802) (lf 1105927)) (node (lf 10920940896786378440740) (lf 123158390014004) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5436465167) (lf 9150395800859894513704) (lf 5436465167) (lf 5436465167)) (node (lf 69826438324271) (lf 135802974240838) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190542357) (lf 3277151) (lf 14764703786) (lf 46731190542357)) (node (lf 103916265447589) (lf 136354475368568) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869851) (lf 1144050656337707128) (lf 6241869851) (lf 6241869851)) (node (lf 2056403) (lf 738667310071709708) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521691) (lf 878307490654584856) (lf 127558113624156) (lf 51129505521691)) (node (lf 1126003273486450842) (lf 9150620972045170425880) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589668572) (lf 9150666041026793046100) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889492573) (lf 78070694674446) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10805829785) (lf 878297596123529256) (lf 10805829785) (lf 10805829785)) (node (lf 96718788228421268288176160) (lf 123159530078236) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66527500738601) (lf 12013748250) (lf 66527500738601) (lf 66527500738601)) (node (lf 141304359002337) (lf 127553281785876) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1253509) (lf 3260721) (lf 8117414157129253093408) (lf 1253509)) (node (lf 130303739076749) (lf 1080971125435793466) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1035951070872649768) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 140746079264848) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954846693886673028) (lf 3162479) (lf 1071978764487606314) (lf 954846693886673028)) (node (lf 1515687) (lf 1135032463510175844) (lf 1515687) (lf 1515687)) (node (lf 68725718605853) (lf 1117015864568119342) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980582645) (lf 7305757406889440149516) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569869) (lf 13087637532) (lf 1153030364848586822) (lf 51131384569869)) (node (lf 106115557187765) (lf 1080956277062172700) (lf 106115557187765) (lf 106115557187765)) (node (lf 64328745918501) (lf 9298276037806919712880) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304224653533) (lf 8117459183229922230286) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15235063971) (lf 1116999921246863400) (lf 15235063971) (lf 15235063971)) (node (lf 581699) (lf 1117019159478976540) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 417834) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 141303956119745) (lf 6936696432321592819738) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 7305757414586021543962) (lf 548899)) (node (lf 125905424130181) (lf 131952938975299) (lf 125905424130181) (lf 125905424130181)) (node (lf 647179) (lf 1008922875367424030) (lf 647179) (lf 647179)) (node (lf 68727060930661) (lf 990895284127760444) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961448981879698046982) (lf 3178813) (lf 1044923081460154400) (lf 9961448981879698046982)) (node (lf 130853629116558) (lf 1144021520621748288) (lf 130853629116558) (lf 130853629116558)) (node (lf 134155184283796) (lf 1135006073687605300) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129722499121) (lf 666609716033650700) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2214797335) (lf 3187075) (lf 12617121852) (lf 2214797335)) (node (lf 8120705081) (lf 783709901133414424) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 9298239976024551850036) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658034793) (lf 999876089399083020) (lf 8658034793) (lf 8658034793))) (node (node (lf 105014166282395) (lf 138547794247708) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341807) (lf 1026916379263352860) (lf 4228341807) (lf 4228341807)) (node (lf 108203214755541699262988326) (lf 16577036300) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358985919) (lf 8117261028144852451348) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1597603) (lf 3293467) (lf 8560181047596826542106) (lf 1597603)) (node (lf 11342766215) (lf 1080959577409585198) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 1026915284315570216) (lf 1925339) (lf 1925339)) (node (lf 139104127393965) (lf 15570108467) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1812111379) (lf 3211601) (lf 127554355527716) (lf 1812111379)) (node (lf 1482931) (lf 1026938375871692886) (lf 1482931) (lf 1482931)) (node (lf 5839167513) (lf 123159665016918) (lf 5839167513) (lf 5839167513)) (node (lf 1007733) (lf 9445426597056309575692) (lf 1007733) (lf 1007733))) (node (node (lf 85232590957989897477251082) (lf 3309953) (lf 122059079008326) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 7822284261949826400280) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699579551) (lf 1144037463540351040) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599019) (lf 693632413309550606) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843072142) (lf 1026907585788018718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371810785588751483038) (lf 123157785034780) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047274597) (lf 1044933529370951694) (lf 7047274597) (lf 7047274597)) (node (lf 70927023808625) (lf 9932505108) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1171591) (lf 3309861) (lf 10737762336) (lf 1171591)) (node (lf 15637749927) (lf 1080971125033140276) (lf 15637749927) (lf 15637749927)) (node (lf 7449862223) (lf 7896044225443127574568) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 1112519963132674118) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 15972810794) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 138553498501187) (lf 103915996881045) (lf 103915996881045)) (node (lf 8255135771) (lf 8486313017503677579310) (lf 8255135771) (lf 8255135771)) (node (lf 1728691) (lf 891789696731267084) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 123158389784600) (lf 129757271130206) (lf 33537051025421)) (node (lf 35738222026781) (lf 954849988058529820) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752589652128) (lf 1117019166458445926) (lf 140752589652128) (lf 140752589652128)) (node (lf 114852675792889672658419804) (lf 846754800640425998) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15100813471) (lf 864783491928686632) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744829) (lf 123159664312348) (lf 141300197744829) (lf 141300197744829)) (node (lf 7584161833) (lf 12013797408) (lf 7584161833) (lf 7584161833)) (node (lf 141304358969537) (lf 891794095449096212) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 106507) (lf 3391797) (lf 108862389141536) (lf 106507)) (node (lf 129753983254668) (lf 1135014320964337722) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698569875) (lf 8486529186987256873000) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 1112518865097424988) (lf 1974385) (lf 1974385))) (node (node (lf 954862087250813060) (lf 3342703) (lf 999902477677985840) (lf 954862087250813060)) (node (lf 1466535) (lf 1117019164512288870) (lf 1466535) (lf 1466535)) (node (lf 1567320846287716380) (lf 9150620984139798331438) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980549861) (lf 108861046964236) (lf 16980549861) (lf 16980549861))) (node (node (lf 85837127663781805736230924) (lf 102263909990428) (lf 1044956066809086032) (lf 85837127663781805736230924)) (node (lf 139100906021045) (lf 95669054717980) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132963) (lf 108863664611398) (lf 130307766132963) (lf 130307766132963)) (node (lf 139104664527037) (lf 8781541969884674048014) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894308389) (lf 1144021519011135528) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 1144046255204073500) (lf 1859779) (lf 1859779)) (node (lf 1117024664621465768) (lf 108863664209962) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 9482770506747171569856) (lf 8117288053041151606810) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 8781496940485470027802) (lf 1204357)) (node (lf 6641602578041397330052) (lf 138551552737404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12175328519692063621130) (lf 1080987066475347998) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091627) (lf 13289021510) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81605370723245044522893318) (lf 3375425) (lf 8191345248612301635616) (lf 81605370723245044522893318)) (node (lf 62125695688745) (lf 1026937276360065108) (lf 62125695688745) (lf 62125695688745)) (node (lf 47834326425623) (lf 1135009372222488634) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926083956785) (lf 5903651734897633214476) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88520954929301) (lf 3416479) (lf 129754989428796) (lf 88520954929301)) (node (lf 12953526453) (lf 1080947480969052184) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357382309134366) (lf 1008923976758116410) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 1153058410315284712) (lf 8191345237617185357836) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122608365609119) (lf 878294296917508126) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341871) (lf 1144009971319816220) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 990890333708189708) (lf 131407277777063) (lf 131407277777063)) (node (lf 140204578824415) (lf 87970862596116) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 1044919782925271066) (lf 2483134469)) (node (lf 11745419399) (lf 1135014320159031342) (lf 11745419399) (lf 11745419399)) (node (lf 15906611405) (lf 6862972514117985091624) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 15839158380) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10403094675) (lf 3227993) (lf 393258) (lf 10403094675)) (node (lf 1482805) (lf 1135024766928781398) (lf 1482805) (lf 1482805)) (node (lf 991317) (lf 138553498894460) (lf 991317) (lf 991317)) (node (lf 2056437) (lf 87970325725196) (lf 2056437) (lf 2056437))) (node (node (lf 837756402512576650) (lf 107212584484888) (lf 140750776959046) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 8855392002071987912728) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9371954918371161194654) (lf 9298276011418640646208) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816731) (lf 720654011073822734) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749213) (lf 1116979578335592478) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221944865) (lf 1135009369000722460) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454243881) (lf 806234503185203220) (lf 62129454243881) (lf 62129454243881)) (node (lf 70926889590849) (lf 1071938082557001748) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134610055) (lf 3162411) (lf 1153009474127347744) (lf 10134610055)) (node (lf 15637881001) (lf 864793392365174842) (lf 15637881001) (lf 15637881001)) (node (lf 16040714439) (lf 9297996775047603634216) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 127555362160720) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840616371656237060) (lf 3408231) (lf 999907975236206634) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 1035953267949748324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853147) (lf 8412553062806469427246) (lf 14832853147) (lf 14832853147)) (node (lf 8121131093) (lf 846753699786522636) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477269) (lf 1080947482781679640) (lf 140753058660456) (lf 33537319477269)) (node (lf 68723570860061) (lf 94569274605596) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772475619) (lf 1135043460572610680) (lf 15772475619) (lf 15772475619)) (node (lf 114852675792886373586534460) (lf 9530114062) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 123708011454617) (lf 123158389915688) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728417) (lf 131956428636188) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608659625) (lf 12013830180) (lf 128108608659625) (lf 128108608659625)) (node (lf 141304224751857) (lf 1044916484390387732) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1155211) (lf 3522869) (lf 127554087092256) (lf 1155211)) (node (lf 26941189349415) (lf 123158188351552) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704933397) (lf 9150620980841263448104) (lf 5704933397) (lf 5704933397)) (node (lf 62129856946225) (lf 1153049059969204328) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838725143) (lf 3359091) (lf 14898937904) (lf 5838725143)) (node (lf 2023615) (lf 1117024662070427760) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 9298276001523035996206) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547829) (lf 127552744914956) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636831121435) (lf 116557561364508) (lf 1044957166320730192) (lf 34636831121435)) (node (lf 139101174472877) (lf 116559775957020) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132901) (lf 1112473779751305228) (lf 130307766132901) (lf 130307766132901)) (node (lf 9445872513900345131196) (lf 1044913185855504398) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773348927598900822020) (lf 107214464712756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044231) (lf 1008898686111252510) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 130853897093162) (lf 7315742763) (lf 7315742763)) (node (lf 3195139) (lf 9445453626350655242266) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 891797393312661530) (lf 548869)) (node (lf 99517413499043) (lf 15033794699) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 8855220868584682405918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266859) (lf 12013142064) (lf 8255266859) (lf 8255266859))) (node (node (lf 147335430619140) (lf 3506487) (lf 8117459193125526880288) (lf 147335430619140)) (node (lf 25841409253391) (lf 1080969473014235200) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 9372080988917983051816) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084202545) (lf 9445372553860781031436) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546515) (lf 3252619) (lf 120952453726256) (lf 10671546515)) (node (lf 1515577) (lf 1135043458626453624) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 1008911881727377460) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974951) (lf 8117459182130410602508) (lf 974951) (lf 974951))) (node (node (lf 52228882915351) (lf 125353654517788) (lf 1071986461069115472) (lf 52228882915351)) (node (lf 1135012671898730668) (lf 136350985551900) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1062977070778040484) (lf 76969236889612) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 2089087) (lf 8781650056275731136526) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3326229) (lf 122056126218266) (lf 1335431)) (node (lf 8412526040113757855876) (lf 954870335063883822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679499) (lf 9298239963929923944478) (lf 1679499) (lf 1679499)) (node (lf 132507057823917) (lf 974928) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171597) (lf 3162439) (lf 90165322530852) (lf 1171597)) (node (lf 1369155862660497448) (lf 1080980471888609364) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1108007568553951430) (lf 1144019870012129344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419363561) (lf 7305604284502109274124) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416458905) (lf 3383707) (lf 8707755018878469062716) (lf 12416458905)) (node (lf 12953526425) (lf 7896017195049270280216) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 9298276008120105762874) (lf 140202833862863) (lf 140202833862863)) (node (lf 2056315) (lf 5682263785514463297550) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592731) (lf 878300893987373086) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 1026919677798285340) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394278) (lf 98415820537870) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9445881521099733975230) (lf 90169885884436) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3178785) (lf 8560280126788628873242) (lf 10000375941)) (node (lf 26940786663461) (lf 878307492533633076) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 6862999535715749363752) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 108857020432435) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 3342685) (lf 1071960072789655594) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 131956428857456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 1135039059036438640) (lf 1794139) (lf 1794139)) (node (lf 2023651) (lf 8707583855704349605900) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 878297595049787416) (lf 15972810832) (lf 18143888236565)) (node (lf 855787295844221082) (lf 1117015863091724312) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025212065) (lf 1080987070099226708) (lf 123710025212065) (lf 123710025212065)) (node (lf 2072701) (lf 78070694625294) (lf 2072701) (lf 2072701))) (node (node (lf 1297071879269629980) (lf 1144021518340046878) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 96716463925156082222497824) (lf 1080969471201902620) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7584161893) (lf 806234503587856410) (lf 7584161893) (lf 7584161893)) (node (lf 14167680481138641338432) (lf 108861583835156) (lf 14167680481138641338432) (lf 14167680481138641338432)))) (node (node (node (lf 1253511) (lf 3440943) (lf 999887084515098656) (lf 1253511)) (node (lf 10994736881380117200906) (lf 123158390063162) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 9371810772940340330536) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140203773452463) (lf 130853897093200) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235077) (lf 3260781) (lf 130849266335786) (lf 117108257235077)) (node (lf 93696104730989123072213014) (lf 1117018061242564708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 8855401021365870575662) (lf 16846119067) (lf 16846119067)) (node (lf 7852564565) (lf 1044912086343614476) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537050976269) (lf 107212987154460) (lf 999907975236288582) (lf 33537050976269)) (node (lf 11658900736126696767540) (lf 123156576927772) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 57731139264549) (lf 9150666049822886068324) (lf 57731139264549) (lf 57731139264549)) (node (lf 139105067049149) (lf 130851414065166) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2886000675) (lf 1080971124227833896) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231119008) (lf 1080989262411497500) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789388457) (lf 990890335318802468) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304224555201) (lf 9445723839029763080212) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 548871) (lf 3260685) (lf 84667764441114) (lf 548871)) (node (lf 95119098552453) (lf 126456924831846) (lf 95119098552453) (lf 95119098552453)) (node (lf 860241) (lf 8486340030305348829214) (lf 860241) (lf 860241)) (node (lf 16040943843) (lf 130853897093168) (lf 16040943843) (lf 16040943843))) (node (node (lf 13758734477) (lf 3440955) (lf 9445624766435030515744) (lf 13758734477)) (node (lf 131404458745999) (lf 1135012668542779456) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364884) (lf 1080959579624177710) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722695729) (lf 6936642381429482881036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429642887) (lf 3449251) (lf 1071977664975962160) (lf 14429642887)) (node (lf 8120639541) (lf 1144052856904466556) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 1117015864970772532) (lf 1826911) (lf 1826911)) (node (lf 2023655) (lf 8781541968785162420236) (lf 2023655) (lf 2023655))) (node (node (lf 86441664369572614550765582) (lf 131954482479132) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592315) (lf 954858784151683100) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 9395658764) (lf 1892455) (lf 1892455)) (node (lf 115457138711704186634616894) (lf 6936669407425293664276) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597579) (lf 3195163) (lf 140747824168986) (lf 1597579)) (node (lf 6912598055) (lf 1026916381881040942) (lf 6912598055) (lf 6912598055)) (node (lf 1695883) (lf 864785697729937448) (lf 1695883) (lf 1695883)) (node (lf 139104127590605) (lf 16577691740) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10738581644) (lf 3293515) (lf 11006509092) (lf 10738581644)) (node (lf 434227) (lf 123159664746582) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 1117009267364134996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753663541484) (lf 8559982881516640485388) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 50031738724379) (lf 3539327) (lf 8781695117560772362300) (lf 50031738724379)) (node (lf 9150449853405299277976) (lf 8855247886883911794712) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 122610245099679) (lf 1080987068757049408) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523833403) (lf 8117234003248553295886) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 954870333990141982) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 1135006070465789980) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 1112497969141694478) (lf 1908841) (lf 1908841)) (node (lf 70927023841401) (lf 891794094777778196) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1543626759) (lf 3326241) (lf 90170691190816) (lf 1543626759)) (node (lf 10920940896786848227366) (lf 1026919680415924276) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 6375989319) (lf 9297969753449839362088) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 990900781685899334) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 3318163) (lf 14898937898) (lf 46732801155093)) (node (lf 103916265447573) (lf 136354475827320) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087635) (lf 1144052855360962684) (lf 6376087635) (lf 6376087635)) (node (lf 2056371) (lf 76969035513868) (lf 2056371) (lf 2056371))) (node (node (lf 15944730714125) (lf 954870333587488792) (lf 129757136912476) (lf 15944730714125)) (node (lf 1126004372998078618) (lf 9298194924635115274264) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709958095008) (lf 1117015867252473942) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926889492541) (lf 990869989521489934) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677910169) (lf 878300894658461736) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268019740704) (lf 1026937269984591900) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258153) (lf 16577151002) (lf 7047258153) (lf 7047258153)) (node (lf 141304359002305) (lf 129752305074196) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11342651525) (lf 3309873) (lf 8560136014899087638560) (lf 11342651525)) (node (lf 130304812884109) (lf 1116994971498381370) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 1117015864165466152) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762365821102) (lf 140754065293392) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087250813074) (lf 3211631) (lf 1153049056546455594) (lf 954862087250813074)) (node (lf 1515671) (lf 1144039659006836836) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 1135030263077634094) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114405) (lf 8117414146134136815628) (lf 16712114405) (lf 16712114405))) (node (node (lf 85835946946058649289785356) (lf 107214061027356) (lf 8707863110767084290118) (lf 85835946946058649289785356)) (node (lf 106115557187757) (lf 1116985074618007580) (lf 106115557187757) (lf 106115557187757)) (node (lf 13134604257418583777378) (lf 9372063014101892137072) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304224653501) (lf 8191246159524894654478) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15235080355) (lf 1134999473395925003) (lf 15235080355) (lf 15235080355)) (node (lf 680003) (lf 1135033558256893980) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 1466410) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141303419248833) (lf 87971265249306) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 8117414153830718210074) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 131954482970736) (lf 99517413499013) (lf 99517413499013)) (node (lf 745539) (lf 1008923974879068190) (lf 745539) (lf 745539)) (node (lf 1639371844329750628) (lf 1112510066856788028) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9961593097067773902854) (lf 3277117) (lf 1062937480238071840) (lf 9961593097067773902854)) (node (lf 130854635823246) (lf 963886881576763476) (lf 130854635823246) (lf 130854635823246)) (node (lf 1761367) (lf 864793394579767354) (lf 1761367) (lf 1761367)) (node (lf 70926084153425) (lf 8117234002149041668108) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 2214797333) (lf 3219847) (lf 120958896275516) (lf 2214797333)) (node (lf 3825541145) (lf 864774695634042904) (lf 3825541145) (lf 3825541145)) (node (lf 12913288357382577635406) (lf 1008911882130030650) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 113643749955258445950943288) (lf 1062926485121794060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606352326811) (lf 138551552344092) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 1035923578652311580) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 891811141905858572) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358887647) (lf 8707556838504631844884) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7158066364012550996100) (lf 3326235) (lf 8707755000186771390490) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 1080959575597277230) (lf 15503532199) (lf 15503532199)) (node (lf 1794187) (lf 1080958479844114472) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167116) (lf 15570722920) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1812127763) (lf 3260753) (lf 129753378816036) (lf 1812127763)) (node (lf 1532083) (lf 1035945575126450262) (lf 1532083) (lf 1532083)) (node (lf 991319) (lf 1080981569856733270) (lf 991319) (lf 991319)) (node (lf 958563) (lf 720652909012058124) (lf 958563) (lf 958563))) (node (node (lf 85232590957988797898440714) (lf 3342721) (lf 127556637229126) (lf 85232590957988797898440714)) (node (lf 67623924883483) (lf 1008911879848329240) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202699514015) (lf 9150666030031676768320) (lf 140202699514015) (lf 140202699514015)) (node (lf 16980599003) (lf 720654008926339086) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140077751713934) (lf 1080950781316562974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1026922976333217820) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 1153019920428040206) (lf 57731273498665) (lf 57731273498665)) (node (lf 70927023808577) (lf 81369229557780) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1237127) (lf 3375401) (lf 891800691847544864) (lf 1237127)) (node (lf 12416524453) (lf 1116999922052169780) (lf 12416524453) (lf 12416524453)) (node (lf 6375989263) (lf 1008908582387138600) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332299202606) (lf 1153030368271532102) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83418980840616371656237074) (lf 3457381) (lf 17180917802) (lf 83418980840616371656237074)) (node (lf 134702859460773) (lf 138553499082876) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 8855247898978539700270) (lf 14967087323) (lf 14967087323)) (node (lf 9224480056518695862450) (lf 76971182997516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 1026904287253135384) (lf 130856782774366) (lf 51129237069837)) (node (lf 68723839311931) (lf 123155905757212) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 1117024664016584816) (lf 6913040483) (lf 6913040483)) (node (lf 114852675792889672658419772) (lf 8560136005003482988558) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123708011454623) (lf 878307491728326696) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 1117010363385823260) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032745) (lf 16577200160) (lf 8121032745) (lf 8121032745)) (node (lf 141304358904033) (lf 8117459186528457113620) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 122891) (lf 3424565) (lf 10738073632) (lf 122891)) (node (lf 129754989961356) (lf 1144021520219095098) (lf 129754989961356) (lf 129754989961356)) (node (lf 8043744303020015894674) (lf 8855464068462118993960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946281) (lf 1153042462899437660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 3457393) (lf 13288128560) (lf 1237015)) (node (lf 1466519) (lf 1135033563021803622) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 9298194936729743179822) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549845) (lf 9395896332) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 107214866432028) (lf 1062970465587003472) (lf 1302559)) (node (lf 139100906021037) (lf 98967589650460) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474425509) (lf 806222408020246540) (lf 128108474425509) (lf 128108474425509)) (node (lf 139104664395965) (lf 9445624756539425865742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10773132748219717271556) (lf 95669055479854) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 1135043453861691420) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449384) (lf 12013142058) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 9482770506746634698944) (lf 8560009910810986151962) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 9445579727140221845530) (lf 1335429)) (node (lf 8412526040113757855906) (lf 139651064365182) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695949) (lf 1117015863494377502) (lf 1695949) (lf 1695949)) (node (lf 132507057873069) (lf 13288529990) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480967) (lf 3408193) (lf 8560280130087163756576) (lf 10671480967)) (node (lf 62126769446959) (lf 1035944475614822484) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976631495) (lf 123158188621888) (lf 122609976631495) (lf 122609976631495)) (node (lf 111225898279995991999184944) (lf 693631311247785996) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10268893333) (lf 3441021) (lf 130854501072956) (lf 10268893333)) (node (lf 12416622761) (lf 1008893188150378520) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 1035951072080609338) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445854497302812360888) (lf 8560280119092047478796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87421577519247) (lf 94568604327966) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 837768490630152220) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 1044933529236733964) (lf 128108608413863) (lf 128108608413863)) (node (lf 140204578824383) (lf 7305631310497920057364) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 1062934181703188506) (lf 2483200005)) (node (lf 15503581351) (lf 1144021519413788718) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 7084333443002902364200) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 16577822828) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 3178845) (lf 5369102378) (lf 14161191059)) (node (lf 31339638464533) (lf 1144031966183538774) (lf 31339638464533) (lf 31339638464533)) (node (lf 696345) (lf 139653010522238) (lf 696345) (lf 696345)) (node (lf 2007267) (lf 7305631306099873546252) (lf 2007267) (lf 2007267))) (node (node (lf 981871590588432522) (lf 711652313336627224) (lf 14764703824) (lf 981871590588432522)) (node (lf 105016045559963) (lf 1008923974476415000) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161129118) (lf 9372062987713613070400) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816699) (lf 90169483231246) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342732825) (lf 1116999920575774750) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567473) (lf 1144016568389681180) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121032807) (lf 98416223191060) (lf 8121032807) (lf 8121032807)) (node (lf 70926889525313) (lf 103364025614356) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208351879) (lf 3195179) (lf 846764694902800416) (lf 11208351879)) (node (lf 1044936279962468516) (lf 878307492936286266) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893165199) (lf 9371783751342576058408) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058031) (lf 129749620490291) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190675) (lf 3457383) (lf 120952453726250) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 1035953271707844708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 8486340039101441851438) (lf 14967070931) (lf 14967070931)) (node (lf 8121131061) (lf 9395634188) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521685) (lf 1080971123154092056) (lf 130857722298476) (lf 51129505521685)) (node (lf 35738221977629) (lf 783718697226534940) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504007331) (lf 1144050659827368056) (lf 15504007331) (lf 15504007331)) (node (lf 141304224768237) (lf 120955809267726) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15101075617) (lf 1026913083346157608) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695649) (lf 136354475212828) (lf 141300197695649) (lf 141300197695649)) (node (lf 136905372803303) (lf 16577232932) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751841) (lf 1062930883168305172) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1171595) (lf 3359031) (lf 129753110380576) (lf 1171595)) (node (lf 34637904994347) (lf 123158390112320) (lf 34637904994347) (lf 34637904994347)) (node (lf 51132995624981) (lf 9298194933431208296488) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926084202601) (lf 639588116121894924) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268893331) (lf 3391859) (lf 15570108464) (lf 10268893331)) (node (lf 1368215) (lf 1135039056821846128) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 1008908583192444980) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443416757) (lf 129751768203276) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165851) (lf 116561319460892) (lf 1062971565098647632) (lf 52229017165851)) (node (lf 139100905971885) (lf 117659287601180) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644005) (lf 1112477078286237708) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445872513900345000124) (lf 1062927584633421838) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348927599102173188) (lf 102266125246522) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1035945575865442498) (lf 783720903766032414) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960547) (lf 135802302988336) (lf 7449960547) (lf 7449960547)) (node (lf 3227907) (lf 90170288537626) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p39963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c4e04dff884e10dc28481db03aa152c88285470a16402c00d802b00fe3d246ff90f51f6606240758489135627043de89bd06461c82805c437084e01f495381df0a12493c965900b1dbb43cc0ac81571db943ce771815521e5402e040807d20154b2e95381df1305493e95381df249e260a964c70b0e41493e92792a7084e077c21b850903a60764040807d003600ac4d88a65025a3a8480881691f1a03ac1bc8a06a49f4a9c1ee910507a60f640ef8081056e21f41a7924f0d8a1af43908acca4bb053c0a88edc927f497449f52c7852a2682392c70b0e49402e8058ea102da4042962c96b06ba27fa961c291047e19a295cc437085e14fc95c8538a4b3496449252c1902e4afe48b88e4a37b1c2c8de528f810201fc94752bda44a0b1a95dc32d23794ae6040807f074a04340d652b78bd64a8a95ac3a70fb20f9a959c08120190cee158812d06754ac6158833aa55f01f4057499b810201fc17782eb0359243695687ad00fa21f43eb87d3135226dc4de872b06ae1c0c18a86db07922284451890f114a243449187170eae174c2e28613133626d44cf821104e94ab61c78393135221f44e252ab924e2492954c1b9254f01f4952c07f015d4a8e385832b0e3d4a86269818902654a7e17d83e6a53b1c84924529b816a04ca94cc085000604ca94bc133252b46a44045293821a4a4623584aaa51f0ebc14882ff03594a361098072a517232448a88b2a513228c4528922a50f243c43b5285819e0b1a445c92711154a0e119829105d6097a940c3af052149fe0ab8f90a4fb178493dc2370b5149e67ce8e9102923e4293bc5750dad49d60678fcca4e748ec16352218e160cac91052718e1617a438f526f8e1648828f8c2b1072e04b4381831b01f247c2936c3a507cd49ae385832b0dda17ac38f52698d9a1dfa563c3b10cd929f65668a7d0f822b1a91ec6f52479499e1929265874e0f8a924d249159947c60c682e723e2210a924d24915b1498e0b68fc4a4af05ac755487d875a495a402c80510f90b1e15782c6a4c31c3439987a2931725e43e0898aa4bf054c7f7525d8196269292dc2b506f60c7437c82e0a4b3249c4844aff95fe1ef43dd8a8695ff2bfc3e08a8e90b323e442c525781020adc39f834ea4ab01f413b807d005a006c313822304e1494e4509251921e2432927cad90f5e2b4a923c07f248d493637a877ea4972b1c3da8ad885cb0ad417252498f6e29f2923c66305294916040922b856e48aa921c85911f22442920c2710c62088a91fc2b5063a0b8291ec6230ef948ee43a890a83672b4c3de8a7c835f06bc17d81b2a473054c74e52378386202c91ac91710913e3e7c781571f8548ce37c877ea4632014451522fa08e3c7c0a4909ea45b15642c1522b87420d1a46fc8f911bd48a638586ef244e0bb438f48fd8e161bcc191871e900f201c47e86b8a44f15642d45225913e21d648e8874a4471cfc3d3487f900e21fc17348db924e236a910c6ed0e3d23de47c88f69f13058c7c4521f8d9e0c1290ec6fd05c5486e08883049057055c0a48fa29007200c415519b856e466a90cc2b70e1a1cfc36b5217856a0b7a171c2b505c5485603e802d0036088c110837f04ed484e16a8222a42344043a690fa96132c1458487b31515483e395833985620ce28cdc73f233548362fe8618852f1ccc3d24295852a0be414b520b83d6090a412c8f1104948262358490a40f137409f4785832a06440a182b706921b1418242dd856a0b723c0c7850d7a1e02902cb6518920d646285203856e1ce41a65201862a0c3c62451ff8e22041423584a8965f2ce4597835f163947f638586ef23cd47ee15b8346a3631c2c8fd43cf87220f3c17391b1113931ae3858c6a8b1b1c3c11d855f0b4d161e35e86cd091d0fa62c386bf0b190f961f482eb07c947ee19586f10e4535be69a8d5b0f82357a6b6cd371ada1ecc6b751f9817a04fa8fbc6fb0b0547d617c83e2a3e70ca4392486790ce47c6487888288070fc420151ef8e160cac39251e9a3d20bec3d444958e22196c21d84710a5a1cf425482fb0f4d123624686c1092947b635e86cd091547ae15d8107233947a638684a90d9a1e8a8f3c32b0e4547868f08b46a3cb03a424851e3865a1c92635c32d0e4531a66378c6b096631a28f0cb3f09662cea4f1c5bf0bae278a8efc6ef0e3947760868535076612a436687a6a3b700f48ecc08723af0a9c8eac80b122e21aa131c07b04c5474e48a885ca3a3203c8e7c8f11185218e11d82390cd920064008862a39b182421d51cb824603aa42ac8cf10a9472626f86d6a38f1dcc36b485f922e217a8e2c2850131470e04c91a7a34e217a8e0c4e30875468e01e91a3010f01d404351bf8c060a0c13151bd8dda1c8204cc077013146ee19383e6a373247447f48a7922a229a8dbc67d0c2d46d62fe8616a3670b9c43991b1924e21fa8d7c85d122a20228d6c0530131467e1d98733233d205648a8814a357048418251a9922a20b28d3c917102d469647488cf1021468e0fd880d10a7241c42951a18ad6185a8cfc70d0a561f343d3519d8e1e08dc182519b875a0d3a8ccc3ad0e7e0d2a8cbc465014908561028215006d46563868667232708fc2d65191a32235a42e48c7ca32316c42db8c80a31f08dc2d3518d820a12a28c5c30906a60f222c9c5570b25083e100820f006d) (ReplayFast.packedGroup 6 0x138c799912982b213d2886c41122dd3f062258f2b08921114209807f221a449489591272252186495688e7224623c44618fc1015641aa7e0c449224a104427a814d02be40548798fc0a21b02ac88652d38e2212aa886cf2b014e4432968c8e7239e13d2967c33304c9443603f8445258e0ef4886891710d60aa413d92cd80aa0292886c41311ca186488652ad89ae1e5c95652c78892112c22284150826423c844908d1c121e5c84392b389ae4ab62a2853e9e573cac94e52998a8e4a6294ec44d1eb54a6621f84d70a7e1414284879d0dee1df2795c0a71e5545be0b284f49e57104c89c861911d2233c408844d082a45bc7418f531dd20224537815500763db47998f2b249f0204911516f882644e430c88e5122e21ac22280ab22dd488e05e9206a2df01fc02a80a504f60aa41df83c520d544367868415101602240b080ab211543d60b08088a1e702f4271813ea183104c30c916ea0cf104c30c908a9e9f14fc69788770d5d3cde4cf88b89dd3104c5454ee58e221c342a14edd8846107c767c7110e1a14e273fc25700e5383615e82229c13422c5378ebe9bff066c0d28ff09b1b052404280b5252d20ce47888329b173bd40448809122a20b409a83332191361e1999054961b1e5c29f4b0980b6100a582c2910ce52bfe12591da9527109420f86a70b3619a2547c8e311d22454467882d10224a62545c9b7010d29be3a9816d14cb18648d28088938b0f5c1ef83049383108421389bd85760ae401b49b7a34a18624d5c8cf11d218624d4c59b080526963a38618933f233c437493f84ba0494039408580ea00ec0ad8084924b08b42c9490d8076022c8d286168a83233c474453d8a8210ac29e48a3885a10d429d48778cc2196c21d47a7821212a23aec70d075a488a390c70d0f4d0d1e1bb87390ef90b7e15b837305c20b7c1a3804b040e02f401b47138e521c143d8864b0f190f4615b8edc823b006c0158dff127e04741e6c2cf024a03aa08ecdff06a2402c954807f023a1c843d683d10eba26ac4e092ad137a0f3444e8927124a1c4c3f4890d136e271438287290f1a190c32592c68e27402c08e92a9127e4acc21b842700fa1c4a3aec721023a24fc959900b255210dc213807d13521c4e28490f3024607821e8c721023a4acc805871310ee0f444d5812d13521d7452e48778e420474959900b138204b44d48a730ebb21f43fa43d18e421eb46ff835125520c541e888a3114a248c450890f10ee1c4c08e893f01924acc80586db058e1d7443e87f5135226941b9899e93534aa403e807f13523cdc87981890a8a419a4d4c07f0a92152c4d481571e9e062488649a980fa01fc73f81891dc91d7639087ad023a24fc9598dff06a2402c954807d00fe0e1c1c282d504ea184c3ae875709d6055c39590f31cfe29944d481890a923b92390c11d2566402c882872121ea04b44a1887d14ba29cc3de8a6e92872c2457f8a8f0f5e2a4a390c93f1bfe006c015870b0e420b6437880f2823b24fc9598dff20164aa403e8d8d21e64b3496782d9023a0bf44a18b0515164412582c94300fa4aa49598d8d21e604741d98d86928737fc49f900b00fa4aa49598d8d21e64b3496782d5023a0eac1c3827507660bf416c89430d521c8c80581d50fe9250e8058dff023a24fc03e92a92566363487992cd259e0ecc17e82d902ee250a57fc7b70f7a2c3208ecdff127e402c03e92a92566363487992cd259e0b640bb811d220a4b249654a8b8e420f3e57f8a8b160a1efc57d411d9bfe24fc805807d25524acc6c690f3259a4b3c16a83cf070e09d403f8081036e0bfc14882d90872109c2178d8b1c1218dc08e866d0ab216242ed81d50ff5047649f807d25524acc6c690f3259a01fc04081b7023a362c015801b01da0c0c8f687aa9c131f5c3528ee89b1737fc49f900b00fa4aa49598d8d21e64b3496782d5079e0e1c13a807f010206dc17f82911c12361e80581d50fed0f3e8058dff127e01f495492b31b1a43cc96692cf010221f403f81b706060b640bb83cf12874414964924f25390f3e8058dff127e01f495492b31b1a43cc96692cf01020dcc03f81b7023a0bfc14880f70f5a250c6c58d871cfe0f3c7674e098d4a01f495490f303aa3ba24a1d2a900fe055c7a78e0d218238241e7ca03128627dc1898287079d4b3e040801b005601fc1c280eb075604740db52cd80fa4aa49598d8d21e624fc6ff900b0102067496686c30d7a0b641a78384a59b01f495492b31b1a43cc0cc819d201607340ea92cd036644143fd87f5248e1e5c774c07d00fe4b440ab8e7f1d9e4b3c77452d180fe3d3c860910f259f0a2451552cd803600ac49f80eb056a1c2c182870b0e46006c011825500e54b2e92781b383662b32879ceb902ae41926c6c437084e01f403f85091b1a151c0574d8d884e10dc284808100fe07540d7493fa566402c9548437084e01f403f90f31d72363473f8e8d02a63b8c284850b0a8e152c7729105031224fc927525d85de0bac0db493f810201fc378872105de0bac19181b7065a24fa927c1d521eb26ac4e087bd137943ce959814f1f69417e2a385089f67091403948b1916210726ffc0811bfe40327a4c813113622ea6ffd2a900fa37fc75c815520bd3b761d583469bff01f476e8427086e14242a3925d201601fc0ea8dff02aa39fc77281891356)) (q (ReplayFast.packedGroup 6 0x1fc209909721363b043a7861911d2233c4088a8f02aa059c7f98f9f1f412a3e20a808890cf362c2288453089e111c2228a8f1cbe39948bf8e631efe461c84b92ad077a05dc0d281a9207e052c18b8f17087e415c7bb8fdf0e8e3fc4416891521ca225494d431782960ef420a84111e562044404880b119e245448b886f105a212415482ab026604d40e0822b072a02dc199831705170b9c433828a951f362c2288453089e111c22284131d7e186447188e7122a23c44168897151e01f421f80a71b6636c47bd8f811e7a135c3cb92ad077a14e40bb810d20ae3cb40ae8ff106d23cd419881430a1200cc062876b1f8145b61de807d055209ec0528025240e4384199903a951f104c75f861911d2233c4088d8b08a6111c8458a8f1d0a3cac79e508b889e111c78a8f2b21252a3e6c584131d7e186447488cf1022422c4718915105a111c222841508224ab40bb81a5151e3cac754814b026a0ccc76b4a8f9d823fcc0aa8a8ea117114422390991e563c6275fcd8b08a2114c2278447088a1d1c845843f1d7e422c3a38d8b22da459a949c5630c2d4a460a5850909ba40ea8b6c43f088a3ddc2288447228d3afe6d98f7b1f02135c75f508ba116362a8b3c44f088e4502845c453088e3d743a3844f088e45042238ef708a2111c2229167255a422c0bb81a50d4e111c20990772046450c1de8f2b25aa204430b88cf10de173c155508b8f2e422a8b3c445082a104484c83bd02c23cac4088809119e2454437882d055209ec79d8177034a410409a833321cd423e014843aa11b239448b88b4a1171fdc3f8832907c206ac147853f086a19ba844c27b05513dde95681a91eed362e6c591129043245c410508785f60f82835c80f1096072a82fc11703813dce38892929edf045c06a4f118fee1fc419483e09047241c4114f0d84660a4a1a4c2b70691362e6c591309dab20b448a88469b5f0cb41824d8b9daa11346c5905f1e19362e6c58daf089211340538f6e909f226c4274daf9b1610fc225844d1daa1d1c22284d720be3dcc6d78f750e9e3c4282fc0a71b153f06704843a9eef135c2a287970a0614e476ec71125213826308860f0dad362e76a8d8b1dba113470480ab1e193db60cd8b0c9dbb45a43a991649c133b546c58edd088a113470483bd02c23cac408880b119e245c4378849055209ec7868f3b02ee37fa79dc07f25993c367b987531ed93b7678687531e0d382620a84131c12421a6ffc3bd038d362e76a8d8b1bfe3b743a38f3389ae417a6ffcdff1dbb3b748984f09938a0c1438d87fa9dbb112489a4dff9b1644c489c844b089a151c76e84231daa1d1c222874f1bfe3dd47bb8b0d0f2e066429c92910a0d37fe222819b1daa1d3c6ff92ad227937fe225913a9b17362c6ff90851e0a459c22b8f6b00fe4b826ffc44921123c240b0844d1ede01fc9754d8b9b163b543a384d71bfe45a43a78f3322d93c3e02180729bff37fc84583bd1e1a3cac40888cf10de0aa413d880b122e21242268f7300fe3c3c222805525bd3c467bb85451d7f4ab43cb8503252614e26ffced50e9e362c3a380af00aa37fc75f84d71e223cce2a285089d7f0ef403f844d1e1e11149714dff8896135c22292c71d7e423c8468dff20d615143cb88090a7224547e04f0f9e663cec0b08e829b17109c0578d8b1e1e3c1484292e182c24baa787c44921123c240b092e89b1744c40578f3300aa109c22284151b16422c9708f0c9b17112c0578f331daa1d3c7878d8b1e66111496392ad077a0f94976c27716f54bae0578055088a10549748f0525c24212974c055088a1054224908925c23c22973d17122d611548b35171889611248b852e1877a4b840444d8b82ee069481084150822362a972c66304ee3282787c0af00aa109c222908d1e1e0ef4971cf2b25c3204440588cf122e21bc42482a904f64b7e81980a4a5bb00cc21d52db822603b2586c54916194b663d0853e9dab3b5489852d78f2e19ba967c73906914a761fa86d6a5370ccc1b451f9864e0f82895c32507c52a3e20a8411151d449e20a8413259d44968e988e2a1eb04941824ff1882a104494d4f9f834a488a799c07f1f3e06947998ff102aa3afa7cfcf9f1d7e3ccc0ae84e323f23a4a7cfc16102da05540b390871fe2488c7cf48139136204a76aced52539430609180eca0d710540aa808886cf0d9c0e482bd022603aa819c177038d3cae20a90f49dab3cac0bb8449082a104476a819b032644948609033015244ac7844ed59e5605dc22484131daa4494893906b034a186480a92d5014e3bb296ac41508220524547516f878a071a82bc79709ae10fc2a2850520ae14e276ac449082a3b5484490c111d2233c40880a721ea3c22833c6a70f2219ba425c8f110953b5679581a520ce029c76a503790d60aa242ec85d122a21a276ac3bd1e5605dc76a8f3382c2052c7534ed5882a104c76a8ea714ca40da76ac41508263b5430c8f0d01123ccc4054ed5882a10444718a8f122a20b409a83331da9419e7958177082a10448338dff014e3afc895c155151d443648b88c09f8320b438884d7035205dc20a84111bfe3f0409c80b51f3e141482bc48709553f0619990569e67245c42481c69e5711342258449088a104c2088f2b1f823dd47b98f6f1eee3d4c95687970c323db447388f11186443479d85490a7e) (q (ReplayFast.packedGroup 6 0x12b27efc7dd24d53f6e2f491fc919b23c44664fc180ea053c05a929701153e7e22e843a9d7f136c75f4f77883e10ac28248f3919e23ca7aac0750bfa24327a7c7890ca93cae02b805906093c6e2fd86549e2f1d4c27a493f808624fa78ac2e70d7246e4440422784b20c1210fc227003e087a760c19f06093afe26c86d69d5b4b9c227845123013a7612e83049cdb200441a488985ce2294444482f922e20ba734ce6902b205947f94e69a122052c81c4e63864a0f82460d2351181397e38c87fa9cb7011412d82269c2f385c75d8ea3029a3bba70bce170292058c80b4e17a0da055c7f6480b922e202a70ace151c2e0c126d9c3f30875366e88b874d2241362e1e29120978702048794a8f856e4662532ca651e3a05647564a6582aa05b482249318e7a1c8247fc7530c31239e8ea82aa91cb475415448c38f320a3c3374897912e05840a581651d55225e44b816d02b23a7244bcec302aa3fd2433c9cb140a0a6c4fc482d8826104443344ab8e221b04255434b856e0d2a27ec6d71c120fd421d441585da0a4a1b5c3bd055102de6c5836b016e111c22980ab1ea90dae05b8d8b08a2114c2278447088a13f46d98f7b1f023dfc1b5819703323cd420a815502a205647428f2d1ef2415c21f854709ae141428486f7090e1df4255879d0a7110562238453089e3dec0cb8f3502ee10542098411105a3de43a986191186238a416c44708a6113c7bd84511f0223940cb8f35033205dc6d98445082610fc2a38f330e8e186447188e7122a23c441688971fe23cb482b8f8303a60efc73148e5832e3cd40bb8e85082a10440448809118724544168e5b02690dae6c5845108a6111c27e8f81089e3dec05b844506d6230c742807d10de3de40ac816b1e6a43cc79648c382aa059c0b68f351e5a493c7bc436b9b16114c22384fd1efe11447c0844f1ef602dc1b58871815a3a12437d2ad25310dae20a841306d629bc7bc436b888a105420992ad06d63e0a27ec0ab016d13de44d887086d71d3c532428b8d4e1c6c3f940b79b16111c05b9114838b23fc35c40b79b16113c22391411b16397c0e280b71b16114c223841308220a2c1de84fd02ee029c7bc875302ca186447288e7122e23c4424889711860dac1b484f7057a11e443788e91e5a033c0e048e9808e02f4079486f88a6111c47444fd80fa114c2238413082213f40538f7910cf1d4c968861889fb052c0ae8165207243cc7ec4367a0860ccc8744317804e0872145c3171b15071605b8d8b089e111c20a8413038a45cc78a8a6f22fd071605b8d8b08a6111c20a8413038a3a147bc8a6f1efd07166c5844708a602dc0e283bd08a211141458d8b088e02dc0e28367077a09dc27e886707ca1e04652874f0ea645ea433cb7b0fde2e12422c8d3108913f622381c504ee2e041b3c16102ca3c4a0e2c4150826425c8488a6f1d8102de05b88670aa6362c72f8d8b016e13f443383e5062e0ef426b807d08a6111c209886f1f061d3c30c88e511ce245c47888491262225c3e38a8f02ee14940e2814b02ba3cd479680bd008e050c1988366838b2a3c0bb81c509762f0a547c07d151e052c0ae8f3524463cb2547c07d1b360da2474ce5b1e6921be6c580b7014e13f2433cd8b016e15148b344fd815e219c2a28447088a2a3c1de886f1e2e058427e8f2a90df111c22888670a8a2a3c1de8453082621bc0bb81a51cd21d3c30c88e511d2245c467884910223cac6ff814b1d5121be03f83e525da05840a5815d1d52488c74a486788a6113c22384451e2a3dec8498161077a422c27ec8111016233c48b886f10920aa40e3827b02ee3cea05bcd8b08a6113c223841310ce0f9405b807d087e13f47bd8f7f1e7a3e0c26b83bd0e9e186447388f1112e398c0a5815d0a12141479a8f2d0dee02f43be87390285398e227844708a63dec26b84511f0236c46d9843f00fa11141b483311cc639b479a4e63888e114c72dc3331e8d366e1988f470666050479a44fd816e10fc03e83e5089e111c22284131b36460c8bf90930e9e0efc30c88e311ca239c48a891711e220b443588971cc605dc27e814b02ba4a4481d8fdb09ba011c05e85050122050c37b834689fb113c22884472302111420a841106d20dac15e8e5b09ba40ec7f881331fb602c402380f309fa2f2272dc3311cb6396421f807d21c20ccc81d8e6d979225ec0a185050876031437b8e089cc701f4154827b014a0094731814b240e40ea731d16d06d1366e6cd8e5f888e45126cdc4d7016e10fc1f28447088a104c18b83bd1b361864472891710d6397c0d28e630296408a731c3bd087e01f42228bc70d5e2f244bd850508761bdc308877c9cbf422403e80a500523d3a6cdc4470e9e452218bc44720ed02de229844708260c5c05b8e851efe3cf47c1874f136e3caa18bc44f088e104c8c1917f0e9e26dc84540b788a2114c223844509ae2a3c1de80b70517397c7318f171e562044467886f055209ec79d8177034a0c5c81f40b7877a1144229844708263afc0bb81a51cd21d3c30c88e311ca239c4748915122e23c4467882d10d6225c4088f2b05560aa46cd8ea9029608ac2288453082a10441b4836b05620c2c1ca8133066602dc1454e699e3639b4734831720853afe1de8451088e11142098f3b0a7e09ec75f874f0c32239448b90369d7f0f949729188951f) (ReplayFast.packedGroup 6 0x14629cdc8f10ead4e66975934d103e231a9cbc23b0abe07c29cac2bd03ed4e4e08684aca36f17ec8db5391825201ca74ec2551d394e3e22a8884a71b0c841704827904e231a9c5c0310162088c15e80d2a7130a341478304a70f121c9975385896a070a9c1c1a903560c129c0c47325a54dfe14d8c32a6fb02f40a1537b88c610ea9bcc43b02861d041a4537782ee02929bac0bf26e7127c23b4893841600da35cc8930d714dc60bf936f89a604ca9b6c60304c5017602e936b80be0c12760c1a31d814da6266817b02663b540e15367804e088a9b2c56b17054d8e33785d90ce54d862fe826726bf46bc044535d89063dba9add1a701354d662518476a67f0fc499f5357830a4d340e193559096206a9a9c093015d4d4608f8304a69f0194182534d88ae4d3206ac0b501a94d360c28096a6970eac1a45349887a1dcc244850aa68f18248e0c08123814d16285814326870eac47c4335866a0cdc78a5341888209b40248090a67f18247cf4825904a203a99ec59f08094cee2fa86230be54c7e379931ea673115c0c4809aa66f020405e80eb266b080c01b533381d61bfc07653318a961422997c60d265b182c36b532b81d603b437f9216a4f7180c0f2927aa653204c45851c7887a10ec284860d238d4c9e75f86d70c1a10ea98ec07f08ca1a8c304857d26394c962e58b6ea64722a446553218da212a298ac45726294c7e19192c881eb00c411040ef81ea0074077531d8aee4c6298dc4e50dad4c6621e86371b671dcc3b18ebf1b661b5a98bc3a911f14c560c48096a627202440a92fea6231da436b530f887a4c363b68636935320444048801102a26a2985c00d01314c2601e81e5011646bc4815307a5fe205c4058088a60b20240455303875a1cfc3d552778af649da980c5590b4d4bfe1409196a5fb104c13152fb8f921dfa97cc41f085a18ea97bc8df11054bd623584a8a5e71824351863aa5e3118c29f52ef899a04da8d5c12723554bb62528110a5d7132427952e99026022a973c80b01154b9637b877ea5c7003404a4a938f2e2a4a970c00504c54b7e3cb8538a5b3041c0858036a5ab20cc40d8096a5a302d409952cf832a050c1a488f90d9a1af4248850aa59b02748d38262a58f1bec24952bb83ca098a8e0c46123814ab602d8036a5431d343498618a537158c0fd529985024a5c40b8098a52f217c03b85fd050222a400a8262a5230a048e191ac90df1184437527d84c62194458457783da15da93dc28904c549c6404808887f719cc29e858f092e0fea935c45f00c209ec052526783d600da91ac4cd026948a6449892ea44f05a401d808aa447186420d84f4a40f138c48e52018f2e1fda8fec48309e547ce4798652a3e346a42668133002622128f4c0b5026d479e05e813ea3cb11742cd866ca3c7134c49951df88ba10022bbc5770b2e15828eec45f00c202928dfc0bd01d946e60438001013146b62fe9199850209928c5c73f075a0d228b8c285232d24560c4891520cf002c04b4fc1806203aa7b6c5fb050a1952756c54709ae118429f4d8d80c222b2586c58f080526a604c800d04c51e160408784892b198424a493580f23632486c075121924ce01d8fc0924f06ec8f848c388ca230a492c61120cd24762308b0c923711947b6491788c24b6248ac0792541243e38389249057053c41549078dfe4792482c70d23d1098603d826084cf01ec13345938e0e164a2cac7070b29099603d8264920701ec8df433d85620cf238bc7030e2d1e3e382878e8f1b1c143c643fb87da0fea09cc079027104c603c8130826f01e409b413580f204d2099c0790265026e03b809a85970abc16542c5855e0b12164c2af0591025603b8094813b01dc04e409780ee025a480c38f2315022603a8088811701d404548f9856e4b3a469cead088e45c2456c45d1351229623092ac91272294449485b914a216a44dc90f11592206487888090cb226c4324837913620da413c89b104d207e44d881e9153245c4544017922e005a428c91710a120fe469883e91af23e446b41c5923a0712478c91d1235223648e888c9077247441d4841924e2102467c8cf12692266467889891db23c449947ff920e1ffa45ec9071179221648a88849193245447648af922a232235cc9050d7122b648086b89157240c35c441d915a1072454c8ab0839221e457841c910b22a420e42e7910e0b9a441c88505cd220644182e68ffb220417340178ffa005a3ffc7ff002d465e22980772359464e38592ba8e270e74389518f8e1e49ea8c6c70f24f91e9e23987a6852f1c3414b5189865649c28c0c5db245145fe3879226a2e71f64933516d8102481a8b3c319240143ce38691dca1371c2c8f150978e16477a845c70b23e5422638591e6828302040a0413d810204f20a1c081028505160408144880f0fc420343ff87e20ffa82bc07f232d029603f80a48f471c343d1434f856e0d3a1a6c2b706991eae38687aa8f4b1c343d2413f810204fa23bc3f308ed024603e80908e471c2c391471f8e161c7a38ec70b0e391ea638687a8818f0aec06342e1856a0b822d4c70f0b513fce38791928b5b1c3c2d645a58e1e16927f8c70f231d169e38785a68b571c3c2d5440587e21012200c3f1080115861fa856083e30ae40f84fed8e224632253c711094d12be38884ae89531c4425444ad8e22)))) (q (q (ReplayFast.packedGroup 6 0x122c07654e3903a23cc32a4027804e163420154e18c06434aa6fc65329bb219447a54db8ab21692a6cc8d1103e025aa6bc40f22b1535614291d7a3ae02225d1c75106d120d640b880b244d106624c8ba2882f105c009841929a60ccc41a880104cd534e1998159026d02560bd81c71092211c417881501360254208800b026553460608191027d533e18f82dca99b05946ff54cb85aa0872a64c3dd0715531e12881eb0439531605d811f01e1530e0ab8132a983474404454bf85020262a5ec5810af21b5aa5dd437244d52e622f88b9116623cc457851b0a2e05dc24b80a5080e09ec2c78656a96f163c3c38656a96b112423454b387ba1ac2a58c44b0892455aa02c4232809222615883971111165611685570b2952be1be8780a95b112c33d8468a5bb0204273834325b924ae495878e910f15f4220826d25e520ce110821f03da0b5c36b441d80f217f4199841d110e20cc4008137002250c2a55c4cd029a04caa54c16509923c5aa53c6950bfa11a4a52d08d0c2d4ed626488af102a4d340c2804d2769187621e84350c3a142aa51c3c5039552862098616a93f0434254549d8afa18e2974c4f525d2231aa4dc6f7091d52663b78638a7d3135c2a293e8a87f50fc044533d80ca4cf29a7c063269d525e48a8808a92b06940a254939a5212f4698549182aa24527cfcbb5178a0d4c5d24d058062007c0784bc1997613046544b258692050a58bcbc1162e03340658d04962f2c9458b4b3587e23e7a592cb2501a22cd2a47c06108be1002a46c10525a54b7696e8142803300649b3548b809603c4a44c03104452f0658b8ba1019e2f02a43c52b07661ea2a42cf3f1eca15ac7b1547d815e15549eac43f01210c6e96993d50951039e381831b01f22202070c0e701c200da649c4a91a8532466488c9316ee0d4c5bd4c9399220d541ac8c92a8d7166c336829100c212a42034c9196f232441af8c969cbf0adc15a947c993b1dac72f4c95a8d6329464a8353193951aea358c9706b6324aa35c35706c232429e0c07b278140d6074946a9ee33dc40c490348207040c07f8036a907113404c54818cbe100aa3fc7710a0d51f61ee8771070951ee4598468a8f315ac77e4915a352205422b89149e2b1a94a0a4247848e3c52a3bc5751d7d51d60848036a8e7168420354718d1e1a6c8a2546f9066203c045546d886a10ac387870d0ce551ae37f82e2a8d31dac37d8506a8cf1ca4a10875928cb23c44944d4fa8ca2cfc2618d4ea8cb12dc25c8b46a8c70234022827897d7113404d4bb780a6114c04e4ba797d62e9c1ad8bb6a8c32e945da835b17c1517e21a84230d4a18da9d2c6df274951764028922a8b7222c48c54598b7617442ea8c7ca8af10d421594558e1e1c34334545382aa02228f0c04b01d5350e8f08d431a9e12d46a44d43898212ec6a15451a8a2514c2ea85c718f1514ea288c810b9e359aa28c5d10bae172c63b544f9e5601caa26c4832881512e2fd844b1109512634a8468a88f05dc24b851ca88b19f430c5443a0ce04caa20c169244e50fe8e884f2a73b134c0bf939d101150f602d8400a773132422488a88a1b01ec9dc45078a0e108c28652e385020aa4435886910be205497193aca8770524044543390162054a19808a936f26dc045543989064baaa1bcf4908d14b3e967813ea86b204440e80872867000404b54318bfa099a320c21d0442179447e46398c721094320542f89c60502a16c037137a08e418247358e6a1cdc21d542b839a02840da5429873a1e32a13c019004e0892a12c28304c922b602d88aca1131fe43fb86ed2111469601e856b23491f3639987cd0ef5508e39792b086970e841a554218e521e32a0fc7cb0762198c14b541d87260f2aa0dc65d0f51506643b87a4a82f210441454158c1218f2a09c7330e414f2603b818909a64f2404b541189ae118421d540f807a021aa06c0010115468e2b591a28f570ecc3d5540b86620992a04c477265d501e44288e30c31228e21688a30a720ecc3d2487990b221e29cfd39f23cd501621a863aa80713742825401886a14129ffc54525bd4ff60238090a7f7058c04553f9866213740a152df88c24b7a9d5c85f101601d42fe88a9010e131c00293ab02854fde42f880b00ea17f44548089010e04bc0028266a7eb10748e784f0a7e7065c8f353f18e1617ba996c6410c761cd499653ef8eda152c28484350c6d38360bb88a481b3383406c53ed903e22ea9f5c17b012d4fa63b6850283f707940fd53e79e92022a8d2c617234a021a9f2c4cd11514bc60cd92f0a7c700ec04353e1837a0aa29efc2a701364f7640a88689cff049473f53db850220548e991c527b300349d653d78b3e0c129eac45b08054f4e1908128a7a320549de53cf804a01ca9e6c4e303694a462299290a797182433753c9903e22c29e3c1a51785028e21580a323cd4eee37e93baa6ef09ec9bb53c586921d0421d53c3822603c29d3c0790bfa22c441b8865274e04ca9e0c5fd0c2e4efe2a08886a77b014c2298096a777086490b53b98bfa22a29dbc7970cd14ed628c849708014ece14a8b8ea7630a1404d53af85024eb62fe8262a7570cc4133534382864d0c09f53a984b6088a9d3c01104c5471622c91c4a74b0c3c38b53a385fe0a4a9d0c0b526e10eb639f83ad0f494e7e1d58142a387470c93d539d915e) (q (ReplayFast.packedGroup 6 0x9d414d87791f723e340ab8e8c95830c4ca9f955900fa006c011807f015e01cc0ed8ac0aa7f0c4c98f8439084e01f4016801b0c6e09d4111825b2a7954c698f8439084e01f4016801b04ee09c4111953d065617ac8de8636aa572b040ef92a6a5130c4c1a892891502557c1f2528986a20c4ca988a4f263e54ac573928913bd54c61a9954ea51301f41a882770d6a2b843158aeb06ae1ef453491052a4e0a6c51746b585421f0488243138f5a1ad41898a69141648c643e8aef14e62bac03e827704ea0d441b7837303e62a04527839306121b941628875113e2b7695483ca95670ea4148431386262a0435a807d00fe282c13b83dd015d0c4e505838f0d6a1eb403e831315c209dc13a83511566228495483cb06120c449444ab380fa1ad413a81f304ee0d443d6807f250e49445598ae7062a555c527837f041a2bac4ef953f0db60a6c38b8a2f0b820a5432f8adc956701f435a827503e609dc1a887dd15d648c44ef820d156548c603e86b504ea09dc016801b00fe0914a9f822305360b5c51795310d4e0a52189c6b500fa09dc35a83132aba556c4509287066248c2ab0c6db0ba61c5a918c07d246209d2aaec355130d556e1c7833100fa09dc13a811d00fa1eb413b837f254e293c0dc8309079548c60f9811d06fe1f245278ae70612555a559ca4f06121b94162411d876e261c08e8385054208344ef431380fa01fc18980ae925f1b9416343138f5a2bbcaa4892f246224a4446898703720e3c1aa83128d6b1eb421c842701022acc57086370ede480c3b68a690d6a2b9caa887c915022bbc1c7955b0372261c1aa9549125224bc44692310627508c1e5812d062626d40e68956aa931cbc1c7807f2a921e34517864305294a264ef820d149d1ad60408439084e2acc31b876f240629a43b6863b15c21eb49448a81130e556c0dc838f062a020403e83550796228444e928724a2222caae90171d464ac40b486b5058e1c5c52785d32a56277aaaec12d136a0754560555b810201f44c383551c2d4a2621c8427156618dc3f38ac095671eb403e807f0d4a02bc14a81b9145e556c573955d156629a49448a812abf077c5605289872a184c9228aeb0c56282a922c3150db60d5c39583cb25121d5a559cae7010221f492291fb069a480c3fa82fb0d9a076c2a48957095212ec559555d80fe1a9414a8a2f03721aa430987ad06a21dbca598aeb15021b6c18a83910796227c47887570e561ca4534887d15dd556e3f48ac0aab317ac8f755578dbe0b12aaac31d2aa71be490b55518fc20ca48de48fba46223eaaa7c36114d229cc575554d8dda1c72aa5d2ab2841552632587b90e5e50a2a93c0812a4d551e39592b0aa8b0ec43d455438f661e3e394878ea44b1b7c1629225079555061d4866eaa7f01f413a9215023a261aa9ec02d00364c7c8f7822294e702041bb92029483290452e49a183122682520ca4106c229caa9dd1d323520994130841b002204da9adc45926b649eaa71c45929c554e69f69338a987151c0f05295899a530c94a8088aa6f1dc428455358e5e1e3a925d24b159954ce18f86fd04260b8a440c6f32a610146027805111010c8e19182e0aa630c8c391552f86461bcc90b552d86fe142a4c5c98b132154ae03e820d04e154a656984ef1531549e1d491faaa4b1de431e5523801e0262a90c3f107e65232a8fc3290faa49928eac2a923aa022aa8ec2ab23aa0222a8dc6f118d5544e11f8298a9b31e6c0ce853ea9a7536428c5481899a0ccca698e6d28492dfe24c8b7e8bc345142f09513081e5202a89d1450bc2544c35955198136545e9ee82a8aa2722b4a77551182c60222a70c4831f9d52de02282cd04ae08722f0d145220219d48af86af0896543c02d85e11eca0a14a5b914f2a2222d445c88b311e62054a89915508b6100c2c794e10ca5545615383110551544e88091c5001e01dca7093b8aa2319d423454b7a20217847b28285089619d4a5b907f08d202b477f85e11eca22d4459880b102a46e2a5bd1010bc23d94142805b089619d423488b9116623cc40a809b02ee06148aa845b256652dc201550fa9de4512a86c16d0111542e0f28902aa13094c2cf920aaa0f1ddc36b550589be14e2a81cd8d22b15406284850508761ddc3b38487253953fe1668259043953ce9ee82a680930124a7954fd8a920782a7dc4330ce553ce1348090a9031a9c8ac4ba3877e2e8aa12c603284947ce3b086d685bb0c8416e45e180c2117c05380ab1dfe41fc2f094fb23e652048a2867522be112c2348f4929e553ee2f082fb05fe0a4c2f0806108be52028f9c5e11c7a38fc86993890bc209ec8a2806108be19d48af844b0c0611a420188b90b1e47ca2f0d145015641fc0538eff00c2117c33a8e3d1c7e02942f094fb29fa0c140d181ab205645540a4844929f353e423454fd80c2117c201859f0b461ab2a7dc06108be043420054f9916a53d6405882f0116000c9b845e180c2117c052817701561784053907f1dfe53cc407884b29ea53e403980431f9d53e683f8eff02b653de08b81c2a9eb044c0928fcf02b6070aa79d40f010a42dc7e78e7f808a39fa2f0d14500c2117c20185e129ad53c60f88036a973018445c94b911e6106c32854e3a9c60262a77c409227153b608981caa9d710cc01b54e987560c12a73c0bd23ce13948b694e5a666) (ReplayFast.packedGroup 6 0x581634e955cac07049416780eeac03095c128830484fb09f413f87fcabff122436b55fd89325732afdc101060957e616891e0abef047c05d8110abeb03cc0389488abe705fcaf355f182ba37faaf7c5fd257557b6760924e883b13340ac841ca7af24fc9eb8402abd70ea414955c18c065702ae8c04504ae5742935c17724d557a6018821cabcf052c6ff55e58356578e14791dc9f47117c7d155df84d24452968c14725a154b626695dea80f17ec33e9406a47723a421f84dd2ade54b491d55e18022036aaefc14d09e5482e760859d2415577608080c122d9576e14781ab20ad482e76080a12415576613494ca844f094c11355d781820512aeac15d0395574e2ce920aaba30b4410e55cf82960ccca128e6d2b4d57360bf84d30a31572e95f886aab930ef40a58333055254ec43455c7817a4782ae2c4dd028156ae03c95aaab13138cac455c385aa04a2ae0c2830ca556fe1e282aaa94b5294a5a55bd808a09d2addc161038d3fd626e937c9f4305840b38fa09f1301fc02a8045137920ae4158f8902b605a47fa4f8990563e247ca48938436224a07ac01d01e956e615a82b9044942460b0816d212156de266815709e956d60d29057004b00940a2506d884610d431e4fa38e1e1c4403084068c3b10f431c861d0c7d3e6e7d1816d02d23e6a7d1d06d02ce3e8aad9c46b091556c63878406a6db07949b65327887a4c9aad7c16325d514760bb851caacf107cab355ad889256ae2698884a71f1324301938eab531334264903aab4f134c0bf8134ab4b0ad415b8388ab470aec15b8142ab43041c08091e0ab3f19bc3c3851aab3b02f402582d501e5566e273931aab33202cac955978846565621a863eab2722d4a5a5591a86e022aac7c021006a0872ac6c4630149562e166821eab1302f40a25587883e10b431f55858dfa485aac1c06108be100aac0c711021a0c12abfc6bd0d961622abec76f28254fc638793f0aaf710f43bc8f32aaf323244594f4f88aa3d3aabbc6f50b1155d60808128aac30b5410f464588261912a72c10929c94f2622b93c8a6d305349b451f180f247c2527d261149d46e622691b8a6b70a249ad529582ae4a52922c7bd24894fbe21e93eea523014c9484f6d8cfa3db2537c07514dd2b761878adcaa7b425ca9e54d98a925362a15c7bb2ac1105e00a8416879b010c1e652ed875e50aa031c06325d9531602194c4a98f0114a6355438726550aa9ac3992a6916562db8594a8e71174a3955738a9651faa11c3992845481e0cb9206921f16dc487557188c606ac1d880a4aadf10fc9fe556d887e0122aaac37b2aa955ae3ef9192a06b0c8481a5569820a3b722bbc60f0aed1e9e38887a6a3131bbc8c45567885a18f2ab2c60304cd549621e9524aac704040da555f89ba1422aaec3c50551556e36092c8aaaf1de4a98528b8cfa194a326c4c90a31191626486450c9a52d4945851a90331ffc40c554f88f254faa72c10509465392aa4d33309154cde02180bd024601cc075831f266e097aa9fc043024646fa563cac70cd1532e02594caaa631374285552b867e065409e54d3832e5196271813ea80712642278518a7e715f411053a1865a4b229a2c4691e92544298bd4d106094bf60828400a587116c21d52a99166205445a885f05024f64a5f529d90a62182947c0df006d4a260848406a507133c933c80712321d62923c3f3253948ee21f9231817a13749a291e6a453051c9d05225900e246290ac26d0c7d03560a380d4a03f1bc438e4f5987da132422788849d1b138c9f94e1788ae4ed2577c43f28052bae0c284570992534a573c28125fa52fa570c377262d19c61cc872f067248a43c6466b8ce210b43354addaaae48ec9d24ac188820242540c0bd027929ce1f8806524cd29a60828128949f1ea43ae83a7070d28be395875894171b8439586150ead278e37482c6912f225c70b49df8dfe03a49c64987886e10bc95c81cf0a7d255e18c87168d6b10e4217807f25860a52189c10d036d06f64458872823b282c944952b1502255c5738315037a2bac3de86b5246229a41c7811d11422b7208ec07f251254ac540895715ce06f457587bd0626441403e86b504ee09d49188a69071e261c517829503e61b6c18a928724a20474aab871715c2293c32f820d13c5261e0f983150536277c10692a9244a293a35ac31312ae2b9ca958a81037a2bac3de91050db64a2421c842700fa01fc30986370d6a28bc1c8898715de21f45349245136b06e405749878db61ca43ab89192556508414190d68d6b01fc14a92470c862bbc1c98729284251943ab41bdaa562a044ab8ae7062a0c4c03e807f14e629a435a81bd04ea09c4315837f15c2293c3e086df220a0a7c517823325060a442d783b10e2e2bbc48492ab2a9106f6189952b1502255c57386b514e629a41c783152512020403f81f3041a293caab8875113e06f4135862b15c21f048828f59203e0f2c14f81b902f626d20ded28912ae2b9ca958a81062a07cc18986b5041a293caab8875113e29cc534838f130e2b0457087c1220a0f2c14f81b9037a26d6517928f13692b06189952b1502255c57386b504b61aca35ac07d13be1ad4570862b242a09d24abd52b15020c4c040807d005a006c015807f263e293ca988ac1237a464c17682eb0656255c4c380eb0522277c11180cb145e))) (q (ReplayFast.packedGroup 6 0x36a434a83bd05022f24a8c4e539ca636b466cc695089a4aa42344cd180821b4c36182b9056a09a4112821d04b6160a5ffce012e765cb417a82f305ee375470e80a71b520a441408bc9232e20744cf8cd1279a09bc0d68bfe99a3375417982e9056a0f8470883bd054633440fa8cd8ae775cb47008dd51c7a38742fe84472e765cf60538da8ae7707941408bc900a64b32b9cc35f188d5cde17982e9056e0ad41c083890ede0f9ab10c3bd2c415cd68d395ee99c7051ca7b4c8b8502322a66cc2b7056a322c66c8ce319a218c41ac8bb09a030d841ab8d00ae5b01f4b965433916a50cc45957339c3a22b471b573182c20222b97c1e52aef00fcabb572d80824ab2b95c8b32959365e2048d96a79b0bcc17b82b7057604f49e695a2ae53102470e53d1a7a22022b93c4091c9d37862048de0ae4b103c6da4bc9856e0aec0bb817b030a37345e48e32ae471de4ad25721887a4cfa95ec07f05720aeca478061092e00dc326803925ce232a956c2b905760fc4956490186a64af44804bc989c605125d8cbc906b62ec2517c6e5145d5c7e1378ac0ae3b1374ad1567781da0c8407954f180c2117c1f8807f2cee100c3d3859f29e15c6e2bd932680130024007944a8027004c9b85719817a0d0c0a157178666432ab8ac7fb0fee1c6c3cd83048abb15742d35713838619344578846ae23057c77c570f83ea59fab86c57f24115c2e8e884f8a8ef15eca3b570982924092b83c42b0a153f067e094caac8b0c84b225705834a0292012c1e52bde50c413d8331004a0292b81c7a722d95c063428468adff0cc4b7ec1a52b115bee05e93aa91a3234491456f98812451a6bec169244e35f440756f782aa00f404556f58c063b4ab79c40922815bc60bb91e2addf15b42b49266a9bf5b9c8a148d1ab9a20dc46851f1a3e222fa9b6c60329be4db2b76c40d22855bae2e385d503f55ba620796e7881244da61ac56b18695b964fe81f514195b8e08284acadc35b7477b56df881244d2b6ec4091de955960f29564aaef0b040fe4d85807a00ec7d34d83a11a59fa098ce6d026135f68e794389af735f46bd8304998b36146c1830499830fd421084330c7a55dc31d4c35998230d42e08cc4adb7053c80b532b82024caa934c6c124d13e3e7c7815502da3e52b6cc60d0f49541e8d7936c8ecf1d9ca8356998e161c3c35d86c72d31487e5e28be10f662f8a362c6c5243d5b5e1b08b88a0e30c9c094501b85aa0e026f3c487017e03b26e9cdd302c6379a09ac131026a004420d82669ff341c480d81611ff10da61e08368ad234f340a154ab843e03d4b48506782f6419ca55512fa25e1a1489056d585fe0bb409456d39a921eec6a3534ba69645b2b68c0c509215b3ea16823d06095b36018813ead97055c48a56c98dda1dfa3c2c785027d04de09b801104cd5b1e021960701e60aec18256c5827e050c0ca834911f2183431b56c3886a142a7c3c44b1f0d5b0613d92baad7f13045c356bd8ea213e2b5dc0bd01d55ae626f8542ad6f0dd407956b58ebe1b5ab59c779087a18fab58c6c9091518763bc861cad5f0cb409456ada63e4b243778222ad570e9c3374fa19f424452b54c2b505720872b53c1432d4b031436b56a3a37a4b24378850aacab0ad4b2a55d3a706477202fc05f2ba55a861999431002204c281cc16d02aa40e2b4fc2f90b595a7622b8884ad371504b4056998b1617cab4bc6fd27195a5602d8404a4c7059c8964fe3a4c63f8ab49c70d0cd55a461ba8142803f00c400f80f2ad1f059c0b68fe6ad1b167433549b78e9e059c4db568b90be098ab44c70b0e1a1fe2b43ca7306095a163a396838f0e1fdab40c5fb0cf61862b3fc5fb0cf6185a4d4c9a9010d59f6acd8144acf71294182530b810e20444048801102a4c2c9d6567986664c160aa953b260959de0308400aceb058c3a684f4a78759740bf93c28e0b1c143838650ab8f0b54ae35673857a0872b38c5470a0d036600881e301b159be13d91daacdb0ccca9d55b589c656d2b35c257233941c60aa814920e158ae05d962a86e30e841b888f8acd33f748be91e32079599e2678884accb3b048ee566391e65702a37c14928de5972b30c3f503da00daaaec6932ab9597e6f18de51d39180630084d111092f9e2e68be6acbb05249b8565ba86e021ab2cd2590f195936225964cacaf0d5c1545655863a0c12b29c0bf091559462a384d7122d593e33186670bdd59362fd8652ac974b4c2a1527d8506180c0f2927ca2531d4c894564985760ad407556478dfa0b82b22c9df05c21be4283564387460f8ab20c3a3052558fe2358fed01d5569e0a595a71daa57cab1ec90310ba586296dc0b125b558ee37d848aabb30b54aec963980624782b1bc5fb08a22212b1ac7ef07c9575608b95d4ac67212c4365631874e1ea23a0c741069958be2d18406ac5b052cad3c3332b4d58ae05e81b0934b2694b0d562983da15829c7c07b271d589e58695c0ac4b0ef4b0c55c985065722b11c24504455886199814b1761587e0a581caa4471d4c0b29222ac3b1e743a2561b887e142ab0cc2830551585e03c95acac2b071446e890ea787070c05893c2a64701e499155f9824a57e2991c4d3264657329d1c2fb2745584e47180052c23474c9d6560f818200dab06c2b50572088ab05c0032955582679b82a6ac0f010c08f80bb01d9) (q (ReplayFast.packedGroup 6 0xa046f094beae6f097c0395399ab5e058c9cc88c70002204c9fd571989ce5c62671c17f19c63b54914533182b648dc04248bf8eda4cc245bc185099213cc45f88c7239e205442788b70136071c14f94b4ae671184339866d0f2e1aca985c28126155c9e2358400a587138c04083f125855ade13793d4ad63579c42488472ceb20bc40a9066ac2b0a0ca8883c511c9568e4cf82a8ab1b04dc458546b8bf619f447f53f7834a14fa900c5492401488e34a8469116a443495f9222a7d309bc9dbc76f1e294a86a888811101e15048e792a1083659d2369c6890da54ea621e93e8a6cf0154ac652df8476157c2d452bd82f64ef2954c0bd2d6e3fd28f2c7eb0bca1c7a534c1dd064e29a243cc2c510f209328e5c5df0e3a1c9435f82ed0b4d44be2f29096a11f1c1c2ab9614964b123405e95f9010240cc36191ed008a3cac59280e9023e0c14b0081eb044600dc37d9246964b123405e91ed2666571c245846d164940ce35d96b08d871b54361848a9ee7120c88b4f3796362cc41ac8b289d473a8c69887b91abd3a8e3e087b51a6939f602582d5044939e67778e8f02a63a8a2b0c60b0ac139de8908697225d39c626b92df1ee6229272dc04526ce01ca72bc72f0671149e2938521087539460228221063e5804795960e9c9f10f43b68f149c7b055c045486588e6042406348378de24b2209bc83710ca04da719c4f11c49374e2128423074e371e1d087449b7b202c043800727ed36d602182b50576472a6bace3d1c0237bc6d68db51aea37726dbc58f2b8135d60228d75081e38da6dacd9109e20794a0788111012200440a89031c8202ac6d4828125fe394cb994dad815a13c26d0c07f08ca423c82b4d9f8d861b5415a82bb091603ca6c6c005120535e6304843d282135d615c82b50afa4ea2668d3e3239636f25e4c9030506217415344f189e238f47008bc905720ad434a8cd11bba3e2402283f11c3a35d440885411bea096c1118563236a37ba6bacbc919a237747c484311baa396ca1d95a31b9933467008e5b0d2a33446f785fd234a38dc456972899a3396c7008bc91baa1a54a07880b116a52d47198cd100aa118c05281a51b9a052472093091bdd334672d940f1022200413d95ef1bdd322e2048dac8f8b22d4459880b102a46e2369c44b08d1166e135838289e313c472d8c8b1baa0224a078cd102925c74b9b826b1b8d13c627886d3101622d4234844b1c8113c636984f10c12166c3528bc91af63634b8e81a519a2202c45a94b51c65166e2cd82f305d20f9c15b82b519161de41c2459b8b361a8c2078d788b3735d46ea86d319a2202c45a8469089a111430484f11c021b3c179866f0cda1e1c390859b1af21f146db8d7b00c2233e29a84008f8b2044467899f078a1f142eb82aa9aeb375472d86d319a2202c45a8469088e1134407884b09e2380472b8e4f1aea36b26bccdd51cb61b4c668880b116a11a4226880f109613c47008e7d1ce236d46bac3c502c640cc6bd46d39c021a747228e0109e219d46458d752e3a35e43048d8d09d61a6c34e8e5b1baa1b4c8f28def1b9a38746d48149260d363617982f708ca35ec3378797036135e670086891c8135d670086891c82380434d867509e218246ba84450892111c33787971cf247947284d758c12380434d86751cb613c46bc8d75179211946bd866f02ee1e5cb9483f11b1a4af473c4bc9979202ba6cec0af1af7015482b4d758c12380434d867509e235d26bcc6091c021a6c33a8e5b09e237540b18d759ce24794b934cd19cb636846454cc59e6e5812278cc8b1baa2f2470082f505e60ba417b827b1aea33443a387791b3e5814435899f221a217c45c8dd3198a36742348411082613d427892bb02be053423c8d811af256746bd4dd39c02375413d8d9f2c0a21ac4058c8b19a21de46d0c089281e374c13597369b3f322c66887790ede1d1c6ba8dd51792368473b81632a22203c40591cf116a13d4208846899a3334464582b7056a0bcc17482f505261a946cf4cd199a2396e5e48d9099a3322c6ea82b7056a3344044940f02920e241358dd32e3a371a668ccd11aea322c700827b056e0ad4408899f05520a9c1db838304d638dc1258ddc9beb102c71b4cd185ea0bcc1498609052211946688c8b05e60ba415b82b51b3f0f9c1c24d7599160bd470082f30526182433a869d0d3635d436982f51c020bcc14986090cea1a74722829108ca334666897288da71b4c3618e7d1ce21dbc21e95250c6e09ac2c44cd185ea0bcc36a82f719a135d66ea8e010d360bd4179829305222f246cf95111aea20426cfcd9f1b1a365a6bace010d3638dc17a82f305260a445e48d8d1b2e322c6ba82b517fe37726bacdd51c020bd464582f305220a4c6c688010d3a09ec1a884092a22203c8e781630c260ab46fa8d752576106c303860509e613d43718757123e11ec44d4e538d362bfa6f0d3dd0545322e17982e907c22f2464582711c222f240578e011baa0ef415c82b7056a01147c48a4714be0d6c54886310c56088c544825b0d3638da645cc8b1c2133462cd93b728d5322e17982e907c20adc15a8c9097ff09ac2be8e5a979337bc6ea8041179211045ff826f01212ffe5e48e0105e62ffc05382e907c20bd417982911bba38446d4826d077a322a5e4ce0117fe029cb968de119a2394c2238e3d1c22) (ReplayFast.packedGroup 6 0x4d0416e4d459a8a13bc6a857c980ce5f1e16d80df01ca0ad411a9661086210cca9096909cf339e4be490790296409273cd117202605348344d6980fa5ecc4ef83212aa635a4ab78e79040e019c11a4d6980e25f041d281d92f664f1454083e50fc21f94190955300fa037c07297c7012210846b4806711255f260b281591fdd5f1e0ec83e50fca1f8419093c52f820e94bd98a81277635a6a2885f71ad15f16878816d02b23a82be1c41f084614fa532ca6522315f0619086beaf7f0c841d186bf83b20f8216ec32105ba485c11a86bf03e15ef611a8037008a0b720e7c1cf2f770e940d8423d874608f4b2a4c798642037c63c57b997be2f843d78be2ac5f019422e962eadb71eec5f04ef1af42495a757ceaf1de2056478f4ff982c205547f74f8f83d6088273cc421086214126b1cff91ac531f663e8e791f1e05a4b6d4e7998fa39e2bdbc0df02515ed63f588fca08f05540b690469f8b3f14778816922595b0e21296c2af670c84bd8c1d902515ebeb4a840108ba1632bd6d2c928b355443f68506a13f40a488d81551df941be385870d0fe13fde2be85f69b373fdc6cd911c9fef1d443a7914e87fb0ff4b484d699ad241bc80c814d225935a66b48ff702b2427a6b4c1650296411a63dcd6928b216fc2eb8c7aaf5729cc2d354098c7a41b4a0457a9874a412abd3c53d2f364462962d2c514352dae2df85d716d55e9620f842b0a161552b48c4770e8a1b5a92bc70d074e59528c8c3a30e1e08fcb2a4d69a8b235a42e18c80a0975a440d64ec796de170c5f64d678ac646448254d639d62052c7634c7d98fa358c74481591d2d358e0a8925698fb059c7c74c738f5e31ca63cc2e10d82031a63acc750b6a173c2e58c7c98eb31d42df85c318f131d663a85d71ac916eebd285bb1ac617446b245bb8b7e16ec6b357a58b6a171c2e58d68ad235a4409e57a184765e828c8c5cd0b8a279a825c9ed15fa172457445b98b7246446b3904b1ac95e8e2778a9aaf43090411a53c586420e849e283e0af3f26044bf84b313255e66714840f1c754f160e7979907424f148f391faa78b10ac21893c4af3b0e841a4579b96ae2f5428a8be2af330c841d082e10d7a0d22bcbd795220619ec87c57958d2a19f48a3528f9126561211ac0e5251d08c611a8230a8531cbc44592ab1cae0a0ca14573b82465ceabc9c6210f015e463318292af1f184421d41c3918e213c0e1578d9d3a513abc5c65f23b94f1621193c4a74f115c9d35789958e504abc3c71d212e1bb431b578590be14341419783802a4eb2bc0c1852761102e88a911b0816444abbfc20d20b908c61188036aefb0d6406589e2979f2f3c25e8be8aef71cec3d157798d5207fa8e6c07f08ca4732bbbc79b075e14faa00c4252801041e3ae83b3035e06d4498810702855dd619496a2ad6b1b7c9d2939ba736242a0ffc1ff265e1da42bd863883ff18ec31e857b0aea5ad20fcc1ff000a07e25dbcbb7234e0982bb9d0d1066640a2bb8d0ab1ffe0ccc852576f8ab607c2bb6cd1106a634cabb5c3290e45361e6c38fee98531af4365858a9813309c604864b18515da636886bf0915412e2de8c7898ef06140bd904a8b7316e4bb48c770b6631eabb4c5cd0b82358a2dcc5d30b72171463a57678bc6463abb2c6431fe5240618a86df120124b63d3803707fa043c25648f78c961a863c686a111ee24b2bb1d121209a0ccc877572b83ea42d29e2d1fb069202f427393789cdb06241408e6c834f138c8f3937d034e01249e2544ba8965caa9abc05326ad360e6c194acaec30a3c82b575f88de11b40a153fd888209bc9fe4e6da46a39b4130575d9c7a055ca4b575b851a3b02bacc72b0eae516c958505d863e554a7fed05d06663ff2babc2b5063e0c12baac397241d49ce0ef83e0a4a71b7c93993a49ae30f246b6d25327492abe56c8aaf0a2a26c265aca1313920a744fb4c01996a300428a8cbe9a7734f46b68d711a755cfe02d80729f87058c0ad8fc29a7b1e1c69e4a2f8f6e5cfa45fc43d117d094e1ad8a2e80bf094c02f5245871e49127b6c4591ed915862bc8560a3cb0ca48f2539f817a4e7a72bc3991cad4fa622093e8a6eb137c9ba5651833a5942afbc0572bed5d4e37895b2a8570c64a1552ed82024bb26a6c10d1a994e0608493809bb313c46ec4e619aea39821fdc46107f54de60409378866b0ac419a54b988aa52e2419d60d106551f60ef947ca71700749c5540d8e7610ea9dac0bd273e2c929d3d3b515d62024a06409d8502115c0c49297274e205c007809caea3115c03b8815110a003c9a6564d8cf659329ebc05b27ad4a2e2fd8455251558de1f69636ae9f10248894ae7800200145734db79b6e560ab3ac8b52cea22cab8dc409222916862ba971a8ac307b42d08560ae9b210c0c64bc98d062f22a22c5fb28895d2e2168636ab7f1a64adf53b188b24ec26a6c52525e92cf659e84c31a991a2e345915922c21a64880468bae9643fc3459104ae971a4c347915ca3ef47dc37d86d109155d2680690fd03123d2aba3c66307621e92ba2d4791d951b0e81986c32c015d0e77c84831d215d066b88d6d1ae735c46b94d3d9a7a35b46b897409a7b1ed43dc87b11a7935ce3df8d729ae31f043db8d70ae831ed43d78d389ae31ef46b8573f8f5e34ca36ac2f70daa12a2a79d4f301315cee02194e69bc3))))) (q (q (q (ReplayFast.packedGroup 6 0xbf4387833d02520b5412f85b91c7501ae5a981dd00d60e9c19087db07cd01ae0378b5303ba0c845cd806a972f01049ea406d80da4f545cb4b9b85b204a22afd07d02b63f32118c3e70d660be412f945080d701bc1bd8b5303ba2e4435d8e9f2d8618741bc836d0642044c15a8b9b07ea01ac17180e51fea55bcbd6823103de0e941d183d5173a135c03383f5006e02942af84070ce61aac2dc8efd20fa454c89b90291ec605249ab4b9d8a86154a0f7c3f5056a595479581ef006d08c6118825e8d77109c5ce406b8d960fd4368804510661aec0358b9d886e142a5cdcebf2d212e561288f8e96a70764037837b1722141a35dc421084e01ae022806b26691876037837903b21aec5c8861c8d7701bc1bc8ac10d762e52560c04115811aee190806f06f60db41bc8b532b2e4df40a18141074a595435d82e300e203d25cacb9b00de0dec1bc8b5324ae2e5415a83212b0e565c0ec8b9d0eaa18e40388067172e0e8c8c8965507ce100c38886c70e161aa4bcd8eb71cf52e6e15a832100de0dec1bc95872b2e2d4c92b81d9172a2e7431c8b9b2f6a277c0388c7523222e5a5cec3a52b0214e40d84b9bab0e18e419086a907ce0e941d18b97815e019c0524b9580de0dec1bc81d90c721fbc2aa4b91864203a40944b73ae1241e25a9c07100de0de40368f8f206a0c840ec8129064201bc0ec837b06f218e417c83e700da1874560807106020ad479586a90fd64ad4acb88250f060db41a880df2f424df4a168c7513be3ae487f49dfa45e40a40a681571d89261e4c3815702a63a6a4c3cf23029e3f9a412c427087218fa3c7d09d1e3a05248224783884210cc31f4755ab0e5f0caca853e8d7f05a4913882501b90ff614191da867b07743f783e68677109c210823080df0c8403782f90d7d0b761cb833a830f192c3248bf080df061c2d78881030e35a463c8d632f820bf492b93c513be0c8416e806f067a109c2108423084a16bc15a8ed116d61bf4947917f0ab20ff2037c5af0642097c037806b0426080c3aa85cb1326264401b47559312047401b433d830e358c19e8ed0871b10a4a7d433d86421bf417093bb05ba061c2d78d6316d648b49808f1502460f920c3c321030e1be419e87e125910cf60c382dd85ba358cbe0838d2f7e495c9e28ec70f5a1f944ef807106791b9e2be85ee867b2ed43c18be285bb07743f383e4830f1b9c19e8d6324ae5ee437393c524ae5efcbe0838d074a358c6b482dd06422f5c19e8b932f661d54091921704f20f9436c87f10d52097c5da8be116ae2f7c5b3818717c51d564ef82fd040e260cbe3812300b60f943f88207074a1d543c7853d22a61aa413b478f85fa277cb7189872f911d5628796e32f351b9e1908bd705ba5f0417e9257278a277c15a86f32a5e0b8410392c9138a019c95297c6867b0c845eb93bb1ad20b746b197c1074a0e34bdf9257278a277c0ee8eb307ca1eb43f68bd3067a2e3c5a98b9d17362e545cc86e700e22d7c4ab890925561e3ca10850f0a2a190c3238b91172e3fb436885f70b4d0cf619089df27762f3c4ef838d17a61b843aa8bf317722d645fa818700e22db20c3c72b05621c0c115831912ae242444592ab10fe1e3ca108181030e3fac141833c8eab277c5e98b73177e1ca43aa4b738dc21cac3aa8bf900e22dcc115831912ae0a744888859049d1d5630a86e10e2624a4478875509d6153c9b380ae97a72f4c25e8bf69d732e245be8b8b16f22dd45c38b5d0dc61ebca14890912ad2f5e6b18bd703ba2e025ebcd6307ca3fec4ef8d631fd12f2e18c822b04990b760ec82dd13be0f945eb945917952f5e3f28eb30a0d2f2e19082dd2f7e358c6b48c79087e0f943d693d32ade4eec4ef807d2f820e941c69257278a3bcc2a287e72d863a7c285807100ce51442fb866f09b2029c21897bd1f0a3fb401383e513be3ae47b88499179612f45eb4f8587ca3ae48508c771f093bce2838bb517c65dfc3c1c72f1de50b766b197c1071a5efc92b89df06420b7437c955326821e043c187ad0fce1f843f2872700e23bce5f18b93179a2f7c5ee8b670dba192cb2c85d312ad0b7616e8ec783b20f9275cc9df16aa12f45ad87ed16ad0b7692b8d631ad25f0417e8eb91d8e4f1463c89df00fa019c77997bd05ba081c7f48ffb8fda2e027f4cb7d097a2e1a779c0e500fa277c01a84212f8e09cc0484ec793be4d04a9780672f965484bcf4b6b96d63b1a768ced10b9e4c92768cbe90bae2da275cc321056a5f0417e89c502513ade2d785a918e93ace0ee96349d434964a9a45cd97be2f642e68b669ad34f14be083a506422a04bd84d63af820e949e283211ad207746b18a81025139e622086369ac70c844ef92572f7e35a40ee83e50fde1f9c6b18ea11cf255bc0944ea19ad207741f287ef0fda0c849dd80710bee514483e90290296446a6b1c8972d863a7c3378d63261e4eec21e863c9d3f107cb834d69af820e94bdf9257278a277c0ec83e52f662a046b488970a0e50047bb876d0fca19bc6b1c2771ac63b447508e9f0296055475b4e9f9d3e05847f44ea19d723acc8018ea102c23faa759ceb302c23fea75cc14b02aa3ae48018ec89da343c47689003203a41cc0a48ef2a00719f41418c8e9da33b44801814920a5358e6b1911c9ad34f14be083a52f662a040ec89df1ad2141c73c57cb80fa) (q (ReplayFast.packedGroup 6 0x37c0c380e5039e0f9c1d292b507aa14f495c952100ce00da1eac2b5064201bc1b6806b243a037c0c380e506f60de40e7903507ce0bf412083a5256a176428386fd07aa019c5a98b970e8a491c01b842f00fa54a4201878f2dc62fda1eac2b51306019c5a98b97006e0cee3a29246830f0c84035921d01be039481a80710dfa01bc1bc837b056a0f9c1d18bbf00ce0be417e81872ede00da0e7cb9d01ca01bc1bc832106f607745c881cf03de0cea1ccc4210c7a162a19dc1dd07ce0e9403397a5014a51f2120d26d150108f6b61952484774ff41f441ef87460f9a0e7c1dd172203a4037837906da1eb43ed858504821b740e784ef00e207bc3878c31196632bc64c8cab28560e64323954b121107be03885850482073c27786dd0fb601bc1ea87ad03ba2e44074837906da0d44b2a8229186232cc6578c9928560c642e987290db60e64484891112164aac42c88f10f1a093c33e8756839f01bc1bd81dd1722073c1bc8cb0839f01bc1bd836d039e03a425e8d26839f1f6c0e7806f06f60de466741cf8dba09042c287db0fde01bc1ea87ad03ba01ac1bc835107321cbc0e789090d761e34494888d284605340ab8153047608f4b2a81ef2a6608cc07280df0cd60cec0488ec8847b1bf43638dbb1afe0b545fc41ef80de0dec1bc87ef0fb60f545e981dd06420c04094806f05aa037c07287db0fde0f540ee8b9100d61bf41bc837b06420ad40f7818717f208f43358ec884771f6c3f7806f07aa077419082b50e1e467411d46bb81d201bc1bd864b0c8e1f5435d8cfd232235aa3eac06f06f60c843ea807118fd1f5615a9191233a310a0e7c88b2556073a36ec2410b0a1fbc03781dd17220de41bd8cad09de331a120c06f06f203a40ee8b911fd108eeb2a8241047604a20e7c06f06f60d441cc872f05ba508ca9a878d0256143c0e78c09184e46443238c248d771b742eb89568b0b077419081290faa01bc16a87db0fde0f540ee8b9100d61bf41bc837b2d861514a9285850d8e162a2c2c06f06f61aec74f96c305aa037c072806b0dfa0c8415a81ef1d7e2e6c2c247d580de0b5406f80e50fb61fbc1ea80e900d61bf41bc837b064201c40338bd3047617d463d8e7303de16220c3d521172903a607487ed263d03a603797b305aa037c07480e500d61bf48f2870b06f20db41bd8321056a141c440931f1fb6048c2ed83d50faa2f4c0f78bf117f22fd465a8cb918ea09ec3358c33053a4194808910f0292061a65acee31db231d413d82830cd63c8263acc8d141208f261ac6fd0b152fe69fe858a96e72dcc77c4bf78a1e30045e7c3a70e4108f61d1823d28592e561fa84212812162a4efc3a70faa0f9a415cbd71d7a5c4474846c9905630d47558e97028e3b0a247c73d239108c67528ef902a63a42035c06f06f208c481a80e90dfe01ac19082b50c3a04a41e991ab0d92123a30ec04517290cf619e925f1f390cf60a6815f1f2108c6035806f06f20dec19082b518ea07641188bf513be32d41f3423180de0de463a837b17ea0c840ec806f00d65ecc11889df07ce1fb430e8bf9067a0b5403880a728a2521487f9143179e456219ec23100de076463a806b0c3a0dec1908bf713be01c40538555067a1fb42fb945121fe450c8ac8ca99ec62f3e66c90d093bf0f542aa423198ea5ecc03782d513be01ac30e837b06420ad40388cbd17ee32a45fb81d907aa1fb41188bcf1df932f619097b300de0b5463a89df00d618741bc837b056a3b2c77f947917ea32a41ea8cb58fda2f3a654c1d90aa931d64ef806b0c3a3be48a7913f014e3d7c87d8cd9219930d661a92391d1530d60af814d1d112fe63f786b293bf0c840ec89df02512f5e5eb8fcb02b641e25ebc16302d23e724efc07101ca01bc16a80df03b22fe4035861d06f20db41bd8321056a3fa461a8bd713be5a6416c808306da0ad4057807f18ea2dca4efc06f05b2037c072808306da0c8415a8e7313be020463aca8117e20e940f74bd7856a0c84037837b06da0de430e8bf905aa03940ec8fe9186a037c03585af28a22f5c16c808306da0ad405786b300fe0f545b981ef17e130d60ec8bf5186a08c62d794510fde08c261ac15702c6076483e8fef179e0e9454046bf80761afa5e7c33d179d2fe60ec86f300de0c8444092c902520f543f587d500e2019c11d85f097ef35145ec4bf5970232f42778ca897e34df4b8c931a97af1c3c73a8c351bd12f4e80586b5196908ee03782d901be03941bc836d06f60ad438791912caa08ec5a98b970e8a491cbd08bbf996a402a5cbc43929d52d4e21b8431006d01ae0378321056a2d4c0ee8b9100d62efc16c97ad172e1fbc1ea8bcf8bee46742f64b9796a607745cb84d70aa52efe5a98b9d83ba4f4a5cbc06f06f62d4c0ee8b910a16108435d8e9f06422e742a2812901ca037c9368ee5172e01545df80a4972f01bc5a98379172e07740574bbf874650b25cec06f06f62d4c0ee8b9100d61aec74f96c3064204a42a987db0fde0f543f68b9b0e1e17b25cdc06f05b2037c072836d06f60c8415a81ef27ae5b8cb48406b96a6077419097b700d501b626e84d9018d01ae190806f06f62d4c0ee8b910d7601ac388952114d203941b68ff506f23a7c5cd81cf2dc6154c02d83d5285a01b25cdc1dd0a8a14941f383a300d901ae190806f16a60774035870b0602) (ReplayFast.packedGroup 6 0x40c09448ff8bfa23fa33bc67723492dc66c6808696c71d9436b4b618c12153c2aa8b5388c21a9496b4aaf80ee5a724f8c3290e3d27be19487ed106d27ae1d3893093d310f46bc96d90a4d27561d795fa93a71b941b082c492af1bc49d0492b89c214e23e7c7cf06f60f8a191c6f30645043e087947492271bc4904431b88d60c6a485d77b24c218f2478c44b2e0122c627f848a914301ec30184511161216605a93688fd70a2401e89a88fbb132497442bb8576132472c47cb9a7a5d046a0478f8f5e2a52396c6db17961ebc42d891312ad0ce6142845929e50ae63d78cec84a7094c71242ad8c561ebc548425384a60ae433a8d750c261abc356825b1c821eb427880ab015a36446ba82ad1c021e3c40888090a82267c47996810fca36a2129c2b90cea094c70083391c4a35d430986af0f5a390427880ab1aea0bd417982ad05321f2c6d48009889617ec47188c90e0a23ac27b8815050a3db48e2809b055254541c980090a260144396892a8f9735d4156967f2d02158c3e58dad0fba4f8c4088809133e23cc40087e51b46542c6d247e5889617ec3828815050a3db48e2809b0552545439483930012144c028892a8fbb35d430982b51aee0a146c0970f04ea32223e5c0452c190ce619c8e248d9f048c05743399b8236d4278425385720adc15a86cf04a6383c70384f11aea0ce48788e5f07ba382c1c283810e8e5a0447188eb23a6204c3e582691bd6376c93d80a91b4d1f2e70384f11b12489c6da8dbe86730ce436742538d9e0ae47128d750c26094c35643cb9c820a0c6f742539aea0ae419c82530bfa17ec6fe4339856e0ad4557920510b20ce41ad835d16c10ce615b82b5188e0d945b14253856e094c19c8c510fde315a19cc2530b5e35d419c88a107961eb433a87470fca1f2c3ee861913aa274c6338c6311c6508c9d295ad1d410f2e12984f1067222842d78d750c261eb415b82b50fd60f2c18793a515ba2424485887511e230bc6328385172923c63d682b90cea0f743ec8e1911e2321c5ca8c3891e3395ca14950b10bb217415248a18b5e1eb44479251274a0f2c3f5c7eb0fd231821e5cc630fde31ba19cc2b518921fbc625425389e206e43d682b9056e0ad41db8253188e0e3c4508c4f070a1cac70c88f10672223444f83cb22ce31343f48c4a91e30bd417982b505060a4c61d48a18fc6312a129c3b70b5e13c40dc8d750f5a19d41848b53071e0f2c450889d113e4a1c928888b255623c49d282530e8e1f2c3ee861913d227ac64288e3284656b4a9a42539aea1eb415c82f505e60ba417b82b7056a0e1470c844b172e3854129971d13de27c45b88dc9025e501a5cbc613172e1cac4978b952562054c5ae4b9799061fa46384b958dca0b140f9827296a70edc2d784f103720bd417982e905ee0adc15a8b6316a631741c28b97172a38525cbc2b709e2152c62b4b95856e13c417b84ef18ae314c3f4854925ea316c25b8c5496a70c243d687cb0fba317c62d8d6d28392abe15b82b5155e0d54b9c4aaf856e0ad45b0835316c526de0298453050a53ca42cc2b7056a1f9462e8c4f06b22dc2367c2b90d9e0bd417982e90f4a1abc3098d751cce381c73582931bee0a0c4db8c2b1bc609ac1f18859222926de15c867505ea0bcc141950b052630ac62291d30c5621a462187b3054921661df8c3e873746d496094be85730ae442c839b136e37d415c8e06936f5cb470242b990b20e6c33a89b701265cb402082b9056a02b42788dd91c9217540298453232e2abca79881d048a267c10e836b2bbd2abe0498e5d0baa378c12594f2936f5cf442cc39b0cd62164b928db090b338046c888591c4a0a046ba844d0bfa4c2c002800104c624468d3948290b337dc1cd840f1bf51f568cb93dd2ab91e3ea078ddc8f1b0a048da95cb054d1cbe43586dd90be4aea368c6130d8f35d471246bb8b7e2ba215dc2b70576131c26694951ba110be226930a87371a8c7308675073610bc335c0ab1c6510be022825b2c1a158c4568e01085e175464582811bdd17566d882811bed10be70e8da91bde465c96091b487371a8c1cd80a7085e36b4703442f915a39846d6842e8b0b4234a24442f9c92378c2c28df6873722b435186a70cea0e6c2178e248b0b15646d8442f9b2213c4055842f101622d4645855b889a11a22acc2812e6a4bfa217c4f1056a0aeca078cd0873722b47308043007209d41cd8e451b8237bc2fe8a8b136e1d1cad28e108737365c6cc41cf8a6a0ecc08687210d9a12ba0c3c39b01f221fa072c0e51aba13bc6a440e98a5a24c2072c0e51ac21ed46ac40e58f5e1eec6ad406f9a4204b460f406b83b201bc19095c300d5037e06f8b6f0baa2fca06fc5d70ba22db2035c06f030e073c03586fd06f20dec0728a0700ce037a072c3f5086616242c586a90731037e0358321243a037c07280370ab6061c37e80710b1203a4354858a81d3073c074806f06f61fc477885f4830f01bc19095c3030d0f561f984210a12124a120cbdf2db62f7211dc21b04161bf415a8893172e2d4c19d418780d61bf40c3858900de0db4035832103de061c90e823b01be039481a80710d8e1b441fa85590ab6090493683d5074e019c037837b039e141c01b89832a524ae47f68aaf0f1d0f5615a96551e56090a0c3c32100d6061c1f382f92edd061e190806b243a))) (q (ReplayFast.packedGroup 6 0x74c1f38329058a0dbc40187210a563482401c2c5074e1f6415781d307ce0ca41b788e114e20c94177873d05ce1e742bfc1b50362027c29bc143003a01ca173c73b0e7a074c1d387d907ce266cb1885370afd0abe162837d06de0d441d387d91b020b9c43782af1a0630445dd8d27061a06ec07c80cb125e21ec401811a8db31f6433196310d5e18b49bd8294830f1c1c0c342af90de0e9c3ec82c506de360419492b503be252453186d90d7a1bc437797470f4a190c6068cff06524ad40ef82c506de0d441578889164e21cc46d8593045e336a593c30d058e4a140658bb291131f642d7908a855f0c3415787071a363374942822f1111298e3ec89e986524b224a4c3290fb20e9c96486bd0f4a197468f486f8fb20b141b783a711c20b9c5998329256a077c5984527865220da173c3a70fb22384162836f0a4e077c1734527874e1f64470886f0f4a1974ba38721058a0dbc1a88d8107ce0c1c192894913d235fc95385270976298a4f4ccff176a1b7c157870301960b1c43989e918b22fec61e8187845e061a4f4c6df01960b1c43982af0e0627a46078cdf045708ac0c349e98dbe032c1638873055e1c0c606822d030e336a4a4c94b12922cc4293c65b0a4e023c6ce48e183b246ea437c2c506de0e9c3ec886f03be4a9c470894b0aaa154c4f4879d0d5d238625d85550aa6148c3ce8a6313d21aba444c18710e521be162836f05cd211607c8c30858b0e9c3ec91731b0249541f182ed058a1b2c39e873b108a0f940ec82ef03be547c43786af0d62189c2f9486f8e661cec39e86bd0d9a19845f2879d087600cc01080eb07aa324a422c65d283616b41f8845b0aff10ec31686ae858b0e9c3ec8d8122e60f940ec81d323160f8c18381df2a3e1c84ba387a50a1e50bc32e8be5058a347c5968627247a3ccc6368d550afe21141ae835b17512116890911d0e9a405c60d812d17b515fe5f78c2519ee36245a742c58fb20f940ec918b03be547c1628d2105cf130c59842c5874e1f646c0917324aa0f940ec81d323165d1c3d28be50c861c8428783e3060e0bbc0ef81b92a3e1c341298b4316960b14313857f248e21dc29682e68aff1c848c587a517ca18ac31381b90c862d0c28787010c860b9c074857e85cf08b4444839705621c1c5a080f905ce21140c6812d17b115fe99f8edc858b1f641d38d812a3e45cc1f281b903be07641f183072e8e1e94390850f24aa074c8c5864316862d2c5f2870d04a609dc139808d10de1acca578577058a21dc01a848fa48e15fc62942c583e608b41cb82b10e0e143c386852d091e222436c857f11c22d0407c887f10e60b2416280cb174d2386595839705621c1c07c82e7108a06340968ba4911308b4383890f11c2222407c80fd169a2c9a5f2c08f0c5a09da5a6c90f11ba21d40fa86e91e6e0b125a5cc6f16ce2c84620822f124d2d0e5fe8b431816307c36f8b5718322c7c1ac8627247a032c890911d18420b1c3a6887b107e05d404182769687243c46e887518161ba40fa82c506b22d5a596c7a50cba1c84a17850f2e8e347c60d8c6d165a2d0c6b28b4b19e636245f24b43872e0ac45a18cf517da2d341158359025a5df407c8dcb23652d0e5a18bdb124e08ac6744b2d99aa344c5d48b2d1b1308ac4934d81863a0de41f14d7f8a462f3a11fc70f047e0c126bbc669047e19ba6b6c15f02ca3a3a6b5c5fd00f6204440488012f0622126b4d2df0b520fd401b4d63889a59d42344d618c121a8c33444fd890e122427e4d5f877e58f235bc3bd02c254722b9c281261617f4002800104c6469ca5f45718ae21adc2b94d4985020a1486a4c5b86b62dda04ec4d30139315e62d8c569a8b54e4a5a4d418c1210f42329455248e3afc8e64cfd98aa4732676c7a71a853346408940e999f1dbc16a826b299108f63bc823c999b078cb114bbf977e5b0a11ed525177e08f2665c4db0a15331e2388400997b1134b2d4cb59aae35643de8d2e995f152ca9b4ca3917e1aa46514c83995e320a658c1db00e532be645814f007632c46574cb3a86e503a658c087101622d42049021115a1b4c8164caf829e3262656c65d0fe932ae2248ca7810e3d24a244ca587ba4802651d47727dd326620790289917053c8064c89902a17ec442800f2389321eacb8508990b0a048ed43ff8e221c3c1ff4c83829e408a63fc747288931d6343833898cf053c0b4902498cb1a546ba4c639abe35843de8d3498bf1dbc354863898bb0bbc17581b498b7316c65287af1945316e3db87b31995315e6678ca70f7a333262ac4d9086e10ac2d0450389ae1514738850298a70c74192822298a304bc4424c4f987609bc3c14c4da686480a625cc3b04d61e0a624c26b1cf9311e1879252988b1bdc2454c43a74201ca61fc43308621d1454a92470f5e1bcc546478f84da54bc8c5878f151930ee3b28775248d1cbe39782a698731be41704c338a5e527a618c397256206344228890985f0e940da46578f123d3c32b841b0b1e145c24b9694985717ec2268289135200140008911275919de2fd8676902746dc47188eb102a204c8e28001010d309e28d8c0984f61e1c3374bf9911a551a5fbc72b05b92fd6239840697e302fc02582d5090e03ca5e9cbdf0f6e2f8a5dfc43526924e1a5cec07d008224b25cdc0650b46100a5cbc28326d92e56136956e8207) (q (ReplayFast.packedGroup 6 0xf24186816102ca057474b47fd8fc227c23ecc4df29791f0e27094bc8e7732e465f87b519751c2688186df9a923d9a330cc9b185a0a8464b465b85f216a45634587880211c499f453380e217d208ec11d0b8e172c57d452d88ae132494c43398cfa0ce4142800123b114861d1844383b247e2004c67d00125a021e4cf9b061a3a2c0b58ec2872328f43de8a3a861f574401895f8861b0c347e18d6d1ddd0c367cd8eba80af020402b960e85cf138c23193f685974b8404342c788da122a162c1050202150a157c3270746275418281050a850a1e0508290831b0834a67418b87220f220c3c31d06f20f820b8c6ef23c9046e26b850881f7551c0b8883f112103e622380531bc101be1d382c5011a01bc3ec89eb0a5a1cf43d2865d05ce5d1c287837d03be06e415788e106a236040c380f9163e2cfc07e80e70e562d2207cc0fb1816344409680f9031503ee15880cb061a046c6028395182e308460d870901f608ac11791b282370c340658397025a03e40c694170235061e3ec806f0e7a5d1c04681df17260e9c3ec806f0e7a1e9432e808d03be2f6c15782c50fb201bc4f5852d074e02341ec81df03720b9c15888e11b022d5c58d8ba501f20c340c388290236033c5ea8bcd097620dc5ef41bda116353a0c7c02b003603aa0b9c171190605ca0c5c72b1861039e0968c3080bb0174052406f874e1f646c082c506a20df415782e7011a0f640ef81b911c201bc4c18b1b16ae2f845d286d91726039c0678bcd106e130c5ef40e7861a0e5c07c82b1045621cc43a888b1082061cbaa8bdb0cba506c8e5850f17be063c38182870ff901be162808d07b2077c17382af074e1f64470837d06de0d446c081bd019203bc07389b1163e302c61086d904561cac6028873072a222c9588837098601ba073c3a70fb223846c082c5037a03bc23c80c9011a077c0dc82af06fa0d441cb812d01ce2d246888ad515a203e4163883d1086223c0b8818b031a0b7422b84c90e624fd2163c30d250e0b1cbbe86df1aa244bc6ae40e7855e04b41d387d911c2360416281bd01de032404681df06a22fdc447928701ce2ca4372892f05960c3c2c38b4681cf4a1c157872b072e0e9c3ec8d81058a03241a8808d07b2077c0dc82b101f230c42878bcf283658c435e866304563434669822f01ce4b24687422b861a24ba0dec08d03be0abc162837d06a20e9c3ec8d8104561f0c29084431a16352c18680cb0dca2fdc0de82c68a430abc3e1812d074e1f646c082c506a20dbc1be82e7011a14840a081df037223845a4872b17ee224441f85330c5a196c6418f9902e21d347cb465b811e05cc422865a8a67254c3ec83a710ee5064b18873b0a1e10ec618853301fa2cfa32dc08f0c5a3ac22c3c6f123ca4adc5a081f51641110e15787c3025a0e9c3ec8d81058a0d441b7837d05ce0234290814103be06e407c88390b0e3e34221865b2c621e9428787271861196e331865b0cc210ec6d08a2b1f160a047934443811e18b422145878fb20e9c6c082c506a20df4157808d03be0b9c1b781410f8620e407c812d0372032c688872b1862143c2c38bce908b1d3475a4839825a06e42758f911906032c0b98d111072222c5fb47c384560e9c3ec8d81058a0d441be82af05ce02340ef82b111c226c458f8c0b1842305418680cb125e21cc46d86d9180a0e542468509011e18b413a86af0d66190c32e85af18361c1c117887f0b2603ec60c970d182d1b661d387d91b020b141a8836f06fa0abc173808d0a421b62115c3a70fb23604162835106de0df415782e7011a14840a083d903be23843c38675076e11e4283822b13622c7c6058c21019a0c34375872b09de3ee4497887310ea201444589230eb61f0c60286d9ae8e1cec36c47c39b8a0ac438682530cea09ec1ca920f05064b8c13e8fe51e5e03dc330936b014908ae158812d04562ca45a480d109de3e52115c0cd1f2a3e347cc8db909de34443e1830d0dd624dc16384f710e60aac11582a88a4305040ef83a70fb223840198021084203ac28485210f4a1af41ea89551366261456b8a9b019a04b4bd18f948a6f04b442245218cba198c1588955158a26cc526898515ae28b407c8707045e0e5c18680cb236624ba046c3a70fb20b141be870d04a60f9c19283290a6e01f4137808f0d5e1acc32e808d0a4221dc2a985550f3a142c92386fb0be522267ae85e1219644c487c8559215d148629089ea811b0b1429b826f011a023c3ec86af00fa0e9c1f3832511c222240748877129300a403948898fb20e9c1f3832911c2353a437c96912e607d44c444af895e353a29bc3a70fb20f9c17682e7015e14dcb18829326cd14de3318d7a85cf0b141b787d9074e074c1f382ef13360b9c29b904b185e00cc2988877011e02ba29bc2e70cc6074c1d387d907ce266c19282ef11c20b141be836f1b02027c29b87210a6214acada886f011e18b4ade80728aff49e4641857f1d7921be43b850900660084075898510070cf47e59079028e40922bfc1471d4914de39e879d0a6e06c2173c1d3074e1f641f3832911c20b141be8d812c621e94a4382e70a6214d435e8033004203ac1ea8d42855f200c15781d3074e1f641f3832505de2384162836f10de1cf42bf82af058a0dbc295879d14ce0b9a437c7210a5614d459884bb1a39200e1d387d9055e) (ReplayFast.packedGroup 6 0xfac01983f104d60dbc0a185c3215242b48528fff0dbe01ec42e90b90d0e0a0c3018451054a288c4b78c5110d1170e0198af50b660ff4299836f0862050c192802908520fc42e190f7217a40340f286df10ba440c4b48f4b182e49b4052496988a2180c0298289259a288c4a2c12d12dd1b7e19283a3046625a40f745c380662bd42d983fd0a660dbc218814304de2d3c2e18ed3200a1b7c1e98945046625a60558290928b0fc48648c171e86014c42e8c7521a92176219842108521a8c33685dd0c6d1b7e1928029085241541f381ef02920e944b380a502f63d0a2e1c6df15ea16cc1fe853306de09bc19283b7169e10cc218842107e600a421485c307ce07bc17983a7074a1d1405292770c6e19d4351885c8b8710cc21089450d4618dc2f485c2928b0f4c299826f076e10cc2108f0d182e30b442e86750c6e17a4607485d90ba3c046428f6690bb542c141885c8dbf2bd42d983fd0a6609bc1358325169e10a438782fd06021c3470183e71ac2390c3438ddf1be60a4c6ca8c17190a36aa299c433084218f42f3878287fb16cc1928af5169e00d401086df07c60dec1be971f0a6619d412986a30c4630ec1128e031c86377c6ca83fd1be514ce3d2877908661084010863b0bba25a461d8d9f1b8214cc4a249698e1a2eea3d2c433084217ac2f4863a8dbf096c17982fd18762d3c1d383e5074600a41d28429014a1b7c3d28921815a09c23d2c433084218ec2f48bba8dbf0fd41f886a30c5646345078a1f13f2193c38445b38b661b7c3adc62b13951b7e36f89f50b662d3c4f387b52aa227b236fc6df0b660e9c1f1837d13951b7e2d982f105d230ec36f83e48b672bd45a789f318b21a8c2d989ed0f5e27d44ee83a70f4a1ea4a4387270e7e143c291899d13a2276c07e875b064e12ec4a0475b874e4ad41f181b906a2039c4b445b395ea2d3c62c86a313e616c430984330842177c2f2832913ca18fc4f085570dc215bc46b89210eb60f8cb21951f0b6627344fa864f22051d6e194835106de25a44e8872b0eb613bc41b89d898b327cc4f387bb0f6227b44fa89dd0652077c4ef4c4d8f7a2b3a61ec6630d6130be0ef83e6982f00a421481d301492bd62d88adfa2860fc4b73495b87623c3236fc1df13b916ce4f2802908520e8c1d383a5139a27d41c680a50c9e1b7a2d8c5af0b6216cc4ad8af50c5628642e58ade981b0bb48fa4adf8c46094c5a783f507e22b7c38785a50b52197461d82ed05f22bc41f187b715052bd64ad8af5181a173e2e785d715d130362d9895b0c4e28642eb8af592b616cc2d885af169e303457a8bfd15ee27943d7832515f22b140ef92b4981b0fd41f88c0d0b4930461fa83f115be463c4f04c0d87ea0fc48c7865d13da27cc3d789f492b716bc1fa83f112b616a4176872496ef27cc3d989f492b716cc2d8895b0c56283a4adc5af0b622d3c57b895b15f21ecc8458a8492b716c42d783f307e22b1484d901f12b62a7c25a8ab70b7b148c25345b3969e16cc2de465b88660fd421483f10cb516f65a785af0b7a16c41fa83f115e6463c2d482f505da0be46068d6716ee2a241f383e31876170e0ef8bd88b632d3c2d885b38d321a5c87c45b1969e170c2d885b30e2a2bf22dec4330852515460845b38b5e30346178329151216f44eb45b18b8616bc21984212f0e170c5bb85b30b622bf25bbc3b7169e305c5bb4c2f865630325bbc5af07e62bf45ed8ae90d322ec43188e011c062dda60bc715169d274e38686bb8e66491a320c30913a5170e2e186410b6b16d435d4641aab2305c2e1c627185e16bc32085c3187931060678fa6987b2d3c38a89ec98630e248b94c2fa312189c2c78c0a985b0a0c3844c2587222892602cc0513e519061fa80350042190460dc6ef0b1130662e58af4982f16d42e189e098230fc41fa85a51c4238ec72185910cfe2bca2e0cafd15e617044f34c0f947228ec3dd8a3c981b10cc210926f0e3e1bbc31b4bfd97fa2bda605ca190b7e283a602c9d70f7a27b25fecaf50f7a2a125fdcb4f246654bc3998bb097df279c0fa8a5497db10cc21083f30c762eec399927697cb310c5edcba916022bf43de8a8897b32b3c56b87bb15952f564cb898f0f76264a5decbb116061edc57e4bbb943e285c3da8a1897632ec43dc87c116152ece5d987b90f7e2c3a5d9cb030f662c025d8ca950f6a2a325d4cba915221eec5464ba98f821efc5834ba782ae404a5bbccc10e6652f25a7c3f1167f2cfc89e4b4d88a615ca5a5c82f10be5a825a4c33302692d1e19281ee96871e74a5e4b4188420fd41f987672a612cfe2049148966715cc86b4b31a6ee37fa11bc2370b592cb652f897b16420d64bbf8a46965710c4019897b06ca313454849fd940a0d4c4fe4b058e1e0bf4180870d16092ca62108021006602444c781bb037e26ec544836f15aa5ea24a2c94512da032c4fe4b278dfe1242590c97b14be0d745484b1f88c601fc270978e842f047c0314207840e085c01b4ad585de4a7a568cea91d2a054c7894a6397620d4c1b08bbc94572ddcb6b8b7a9363020426e9720933713340a991fc9313065ca174097889e014c0c28097126f4d546ff492381de594c075488f80960b541358fc0908b125ca474843a3121902420c1912bad20f625492c325a520e634b91049053319c93f8fca879331f42729342861b)))) (q (q (ReplayFast.packedGroup 6 0x39e07382a587e20a5e87b80f7881243e2073c2a5076e03e41228b4f07ea00841f9802905360efc1e282a10796039c83488b1052e03dc2bd921917ca189c1c340f79baa10cc2108637189e312c35190551d7a413c07b9080852f0f146ea83bf20d22ecc14b86a312b642042f28c4f1896415475e904f01ef541ca0740e781f20a945a780e70b862b5c3d98ada81cf03e41508245004200a40738cb11595039e15280f901ce170c56b40e7879603e415286a301ce17942ef8b4f07760a6c18885b10c260fcc1f88927145a2b1456197470e0e08b437085570e4e1cfc2b78a6711aa0ac446d887f100e165407b849d25a62ac2493c0f90b87091401080291961039e5a783c5077e0a6c1db83f507e230948ca97472a8a2ff4393873f0a1e08b43d28c4d0f7a170c2918a71137e2aec07e80e713251e965838a7515ae07540ed89971386249c4b143cb969e03e414d82a5076e0f2c3d28c25187a2f6a490cc4d15ad1e961e58b4f0b620efc88d80f905360a943d28867886610841fa863d0c6e09ac60d47a591fa426c3d28c3d14411e9647e901f0b62008401980f11f9a1e9461e8a268f4b033c068893c879716c45a783bf223603e415082a5004200cc5d9829712b623f41e587b314b6407c84d80f1155a49d44b243cb943a2964313826b2e562bb2152c5b1169e0a9471d8e3721fe30ec1df911a854b03e45a787a5054a0ad437c83cb10ce491c39983b712d10a5e3db8297143d219e70183bf1c250f2e15a83b7048a10a41bf8c3b0e1e0bf4180870d1c0635841498866854b1e9407c83cb054922c670183c51bad0f2e309899d048a1c3c99d42a581f209145a7843308420fd40178429079622c470990f11b660f14834875b024612341528f7303b62a6a458c0f9048a14cc5a7843308420fd40178429077e380c8548db307e622c46228021006603ca259c4b3156122c687d848d11623ed23d2c0f923261e92458c483058229223d2c2450eb700844a446bb9d1a4032299c035004215f411143cb9c020efc70842a59f7e370461d40f98a6603e4376870b0d7610cc21083f500420fcc0178429006646f498f919305d20cac4a08c3b1b66273c1e5848b13a227640788353019e3efa07cc53301f22bd41fa83f10eb60a94a0f91950bd90a965a786bb0eb60a945d887a50a6618ac50c87b7143d1e9621984210c760a5c57e475b8d7614cc1528b4f0c462ef42998af50c260fcc38687330d8e49da35dc2a515ea275c35d87a5151a0fcc1f884c3129a52344d146bb854a275c2998b4f0c562a2435d892117611aee152853313ae03e41d894130d76248454646bb87e629fc2918a7b096629e437b88b08a6703e41528af5169e1aec299894517b61a8c3ad8a8d055a551453f8523134712dc53d475b969e0a9457a86bb128a2ea4299875b052e256e58587b3160d1d6e07c86bb15ea2d3c152894517b61a8c4ad46bb81f20a9457a8b4f13ae27cc6028b770f7e279c4ee86a32e8e551435e85232742276c25c894081f30a9457a8b4f005210a407c89d7139a1aec4f98b770f7e279c4ee86a3290e217235dcb4f15ea0a9407c89d713461c2c4e686ed0eb6279c3dc829f13ea380435d475b81f21d6a4d1c9cd13ae00a42148c0513da1edc3e089dd13ea279c8cf86a310bb029436f43cb8e1610cc21083f5005e10a439c8db32d910ab65468bb1152a0ab454442978f7a1edc587862b160503e61528af5169e03e41e58a25052e25146124297969e217451f870d086610a461d82f304a60a5c51c866d0f82178c51d485d8f721edc51c85eb14750f2e07c82a515ea2d3c219842910ba268c4e5870b0bd630ec33783cb1c01272e1fa83f1176225a45448a9504a61a8c8c68c3b150a193c72149a38c261c344cec6c7187525a65d889690f6e2bf43158a1892d32c0c3158a1e90bb0a9457a8b4f005210a442e89450dbe02942d985c3160e1edc56b9487161d170e5a78c4d0f7a1ecca438b0a8b672d3c5488a8d0f5e2a54a438a7e81f30a9457a8b4f0b66170c07c885d128a309405386de928b10cc21085eb0bd218da384ca9116422cac3c78a468dbf1c2436f8d49051242f236fcf4305063d2a1fed0fb219a0a047af40f9969e2bd415285b30b860fd4014842907e21b7c15b918b11f21ce417e83ab248e029405686ed176203e41fe8a89144a2a54351918d0e12193c54240f987e243c488990c320d244547a883c501f11b7e2d98b4f15ea0a942e1842100421b7c0488b4f086610841fa802f085218ac3188945165a0ff41df8e011c0636cc87d8431084200cc0ea96c5130a05648064945969e43c4861894515121a7488a4945969e0f14834894514720a040548f50928b2d3c3e0829f1476248619591bc8dbf41742188029085200cc0a280a50dbe18ac49090f121863d448098281144625144d14921805210a40528033086205142198b2d077e248485e900d0bc60ccc3368a6b144629b4324870892430efc85e900d066629c43e08a6c8dbf1e945028a1913f228043e089fd142e43c47a886a31a91170e2188029085200cc13887a50a66281450c905d0f6e1f045048a1f2316467c5008145014a27f4bb890f121863d446428eea8b67096c57a445187fa43c41e2906887fb0efc1e09060854b2bd42d983fd0a660a941f2825b12410a9657a85b307fa14cc1db8b4f0862) (q (ReplayFast.packedGroup 6 0x3f41528b4f0b62456c34390d105061ac451c40fd81ce0e8c14a829305da02ac1f3408d81fa1a8c0468295011a0f2c0e780fd0d46039c5a786df147a28ec3d78a3f145a0e9cb18852314520a6424e83e685330c9c25d8946811b0a641e581cf01ce03e41228b4f07ea00841f98029011a0dbc1d087830af648642ab81df07ce0e5e1938072811b14cc14c83cb039e03f435180e70a6e02341d1841503dd023601984310532039c1e58433084203f412986a3039e14cc29b8b4f01f202341cb863f028609bc12285b1004200a421480a5074a521c47080eb0afe21bc4cb899312de1cb44cc4397886610c41f9802908520e5c1f382f105da49dc1498745290e0292046c557011a282229bcb4f0a6e077c2abcacf15b61ebc56b4537982e10c401786d9071114ce14c8351079603f4351825301ce10cc21883f306f20c741b68783072e0f9c0dc849d182e0a4c9d1830100d649dc39387452c62143c0cd81df13662614533853712a9127614a86df03be28b214cc0e7079603f4129853305320e5e219843107e60bf41d383a10e8a49da14cc49d01fa14cc31380e7181a1a8c14c8396893b03f40738c0d07ca1a8c24e453381f2091407e86a307ea0fc40738c0d0b5a073c2f9449dac82305a1e5c1cf01fa1a8c12980e701f209141fa83f10c56188c1e595552dca377c61d8c0d0b5a17ca24dd6192149073e07e86a304a6039c3858329039e18ac61d83e52c86305c1cbc6df13f1073e07e80e702e21c2c12984330862108401080330c7e073c92386f10de60e5c1f2836f04de050cbba80f30aaa1b244c2439781ce0ca407c8245004200d407e82530e16073c92396ad0de605c4351843100660e5c1f19643074a0e8460b81450dbe28c4510870914450e5e07e82530e16073c92386f101ce0f4c47081df0593255425f8a9a839f03f407381710866108431f843105920dbc037874481fb039c219842101fa18dc2bd89e9039d0b2619484330862547c6e383e2839f10cc21080fd0c6e15ec07382a5169e0fcc16486d1039e126c93b41cf872e073a24dc43308520bf41808df328aa390c1498283181d0e5e21984210c7a0dbc5a78bd908621d141d38c2e859310cc210863d01ce2d3c010842900660bc41748327063a491c0e7826f07b24b74075857f17a9073e5a78bd903be0f9207ecb4f01fa073c16482f105d22fb2164c0e7054a03e450b829d13f207bc156c1df1411073e219842101fa18ec07c824501ce0084014842907e2460450b81cf158e238403941cf81ce0ca438582a501f22d3c14e868713f2390461d964281fb039caa880e706fa303407c82450c624fc42d88613169e10cc21083f5006a0084017842907e217bc07e85ad27960e8cb218d8105d20c1c6298db3055a073c5788ae50f6a2ba20e7c3f303ea1ba42b890b111b2201416480c90906526c0e742ad94aa295c3da8a5a839f2aa455387b5155903f607c82450c624fc4073837d054a10cc21083f5004200bc214803307e20e9c39991951b020f8c29982e9064e36cc97280f1039e0a745728a5512be03f455341cf804200cc0788a311442251c51380fd83ea3102073c2a501ce03e41228b4f072e126c24e81cf055a1c3407e8a8917b60a743438c3b0c622894b278e4081fb03e407381cf151a0c643818b4f09360ab424e85b10c2618ac31386a315222a0c2d986db135a29fc39585c32e8e5514542873f0a4608b42ab8a5f14f615bc15880fc8e5700a4214885d1449073e24e839709360d4407380f90b62184c5a783f10e161cac129862b0c4e177c5488a83150a08b42ab878f0dc215bc52388d506e630fc46d888b14be25ec2ca8bf707f226b40e78a7a8f1f0c2c37281f510f11cae38583970c26267424e80f9048a10cc2108021005218dc2bd8c42893b0e5c24d826b01ce03e42d88b4f1c7638dc85a8c3b093a291c0fa8a830c4e219c5ed449d81ce16c41cb849b04de3bf4218803306e6297c4bd8143205229fc0968149135a075483e449b81ce28121cbc0e7072e28121e5c03500424fca1cbc3cb093609c207ec39711ae03f4441449b81ce126c07c85b10c2607cc10c8a830ae2236442d878f144a12745e58a8c893b10cc24e84210936086431b88fd0bbe1caa3c7c5b103e6184c073849b04322a0c2b888d511b610cc24e84210c6e03e42e18a85121e190c358872b8936086407c8245263e17ca2e1c3f507e2197c7f9449d89360a9407380f90b62184c5a783f507e218c43158a8315120a7434385c3144a07cc2b888d511b6243c54291950939126e1e580f9048a00d4010924101f209145a78433084200d4010849b044614cc313978717b5126e13883cb854a039c07c843308420fc4136849b15120a74512897b0b86291c395863715220d941e591128e5710c4019863115c24d0c5418a5f0e1307d4bb845c3969e10cc1fa802f08520ad4a978bdb176218c45fd870d2631126e07380f9169e170c24d8a468e0f4454b8b90228b87189c541862b04da07d438490aa8937039c3158a910c4e2a0c370826d01f216c45a783f12a5e1e3c1568a5f05621cac53f85c3076614ac2d981cf2836190c3518a7b150a423c89b849b22a5170e52f8431006626b40a28b2112f616f60969012893b4c7c15643cb95222d3c1f983f117b62a248c087b1150a29fc54a83f90b7a29ea1ddc40921ed) (ReplayFast.packedGroup 6 0x14de1f98c45011a1e040738acf0aae1ce429b855f86fe286229bcaa9004200cc52b80f301a214da2abcaa9011a1e040738acf004200cc3bd86f914ae03cc068853706ee286229bcfcb086200cc0a18a711f220cf409681d5137d14ce0688fca8a471acc5ed44af87ea1bbc2f2858289272b2c3dc8ada891f2b6c3db8ace87971d9c17491bc871b2ae42588aa686f72f6c602837b15da1ef4574437b8bce0fa2156c4bd14f10a661e090f081fb1bc455583f307e252342588abc81cf03f44c980e7263e25ca073c98501fa264c073806f12f602345a78433084200841f9842900660af41848299127a03ac15689970f021bb41a884930ef61f344bf92dd0e72266437580cf250a25dc3dc8fcf1f963e4443984cd111613d472b88c50bfa26aa156c2bd01fa264c073806f12f602345a783f507e61d1c3df87b31b36263c4cc83850bc248643a686f11f96033c4bf429981fa264c073806f12f602345a780350042426cab593a1132e1bbc3df898f0bc217ac3a6822310de42c207ec0e700de25ec0468b4f0f7a1edc4cb898513321f3437b897f098224f42aa81db1309039e037897b169e10c41fa83f3005210a401980e701fa264c3db87c1130a26644c784ff0e1a507c8cf873304a625fc052813f12ce1d9c9238a8f0df225dc4b9835320263d44260817b127a076c83440fd930a01bc4bd80e72ad624f427f897f086210841f983f12d460bbc96984b51301039e5a78431084200841f98033132e142c3de899312ae4c7c37880fc80df039c0ef806f15960ab407383cb004200cc0ec80eb063a0a64932931f055a01bc0468b4f04ee1cea14cc06f011a2d3c1bd8d81071a0a621e5c2ad011a10c421083f307961e0428283d58dee12421e5c06f15962d3c0378bd906520ab404684330852547cb21866f05310ab6073806f011a2d3c2188421091e0ab41bc837d0796077c5ec850907aa261456b92112f461a4c8a743d588621bc41ea449d9b821d9a156c2ad01cd123e073806f03be2b2a20ac1df0a110f2e5a78021006603ac07981dd12ae2f621c6c43308520b261d196aa85330a643488679228d0a668a2868522bd051e30a8a0c81cf01bc0468b4f0862008401983e501ce0de41b7837d02860a641f38329064e2f54075857f05920e34349907f2056051c7e7438d804200cc075895f14aa032c7ce80a716510b26830900d028e3ed214cc433005210a41d183a7074a19bc05286df147228fc3d88a3c81cf01bc0468b4f08660fd4014842907e2039c1f382f907460e9c1d2866f014a1b7c2d68a39147e28cc32391030d26457a073c3e500de2d3c17882e906520c9c18e80e70842008404883ca81cf287450c87bb142d01be210802101ce024414c8ad507ca0b245a7843107e610a41f8837d00de155c1c683e7074a592c2a9438d804200a4192839681cf0b2414c8b4f0862008401983e5071a07bc193831d01ce0dbc1be814301d615fc4cb89930f5e01bc4cc40e785320e340f7831d064e0c9417885c3011a039c16483e504a62d3c01a802129fe28641e58a1d0f5e287cba38c290be50f2e1fa802107e600cc247438d8532023407382c907ca094c1fa802107e600a42148033071a02941d283e711c20bc418e83cb1432105450e848f8ece25b4075882a882b2d3c3d78a09143e14ac2a943cb85e2094c2198431006a00841b7837d00de1d142478274871b0a6405742c985320ca40f780e70bbe02344ef838d0d5d0a660738299055a177c194870b04a602342198431085207640ef806f0d5e19ccb21836f06fa1d1492386f105910a6614c82ac86f71084010809085330dec0468299015209da14cc08d0d5e0dec14c878103be074c0ec806f1d5a09cc04686af01ce0fcc1f883cb05f612ba1e5cc0d086600d4010842907c60a449b18c5285332d3c0ef829886f72d3c0ef837d053301bc2ab40f98a561d72073c0e707ca02b407380f9011a09da07cc08d0d6602343458a1681cf03e414c80e7011a00a4214868b06f60f2c20a83e703de0e9432d885d147110561fa83f105da0c942d485c087970234359437b91fa0ca4937838907420f9a07cc08d0d1603e4046868b006610c41b7814306fa0de414c80e7084200843598b0114aa0dec075895f0afe032c0248fa71f9e0fa42b58ae486f72d3c84d88e115fa0e9c3d78b028533039c2188421004200cc0e981d903be04fc14c837906fa03ac2848985054b02b41184299811a0a944b68421004202440198431027e0a64118c82904610a960108b4f006603ac1bd88fd17b2155c355865d18150a662108021006610c41f985050a121bdc1bd80fd81d61242073c08d169e10cc2188421004200bc214803322b238ec71b80e703a607640ef813f205203f40488efd12da053c0ab8fcd2a02453207ec43108420084019837906fa03ac2848fcd229a054c3a6899681cf0fc489b808d22b2108434590ff01ce3bf402490d1216a15640538f6281cf023407380f98d66263a073d07d1c6e38ec2af814902c640a48a6971916821224923408d81f20914073808d074623843ad408d81ce0a641f285b1011a38dc71d8c3b01fa03e4122843307ea00d4010802908520fc415280a5074a0f9c176831d0b5219b4339806f043a28243c1957f0a562f3a152c0212e3e02ba14cc0e701f209140108029039f076403940fd811a))) (q (ReplayFast.packedGroup 6 0x6fc0658f9d1f8e3efc4f1838510f621d4198883f113e0f041e3812b027e064c0b78f29169a3eb207ec0cd03a203f49d040d181ce03340e8812f037604b407c806f011a2d3c54a8a91148e1ec454485e10e9a3f2c06580d1129a255c53c41d1854a0744066870b07ea0fcc1e5822f03a213fc066956b0dda04bc09680e700de02345a7843100661df439c814305ba3efc7c8814b1f390b762288b16855b0ab46418eeb02a23a92156cfbf1f22055474842a583a204bc09680f9019a1c2c073806f169e10c421083f507e6141453f8a4d12ae124c1af895504a6032c2b8422f83a20334376812f025a1c2c073806f086210841fa83f3006655ac27f81d52d4604fc17492470ece1ce41178fbf1f2205540568e90845f00cc218813f162e16a42d88a430196252a0e8c0cd0dda04bc073808d0866108421487810ef64b74152880282e73f3c7d68fb51f923364794412f825a03340108033025d03e609680cd004200cc07c812f81e6255c07540f980de04bc07c8a4715220334073808d169e0fd41f981bb1b360e1490c86f114f213bc299412f819a023421884210dda1ccc4e9877b05d25a8a07cc0cd01ce02345a7843108420084019812d025e255c28580f301f21efc0b985e1229e13bc55340f981ce00840968033019a04bc4ab80f3084210c4285806f011a2964555835f01a23f3c7df838506622b5c07c83c0825f04b4073808d004200cc07581d112c6296409780cb1f9d074607380cd025a008401980eb037602345a787bf02e617847e78a550196257a0ddc43108420fcc28581758de212420b9cb4f0e9a02342ab9079078a4842097c0e7025a008401980eb00de10844b18a59037e032c1af8fbf1f3a0e14198875d29a63ccc1e0412da63e0336037808d169e04b40668522825b01bc5a780cd025e2a3454887af152a29fc07c919b01ce01bc066812f15222d3c54687af152a02345ed85e10e9e1d243a68a7f01f204b44d6852b045d04b652f843108420fcc09682dd2026409444883850a1620fc0b981bb120e2532097c08d169e01bc0668bdb04a6039c21884211242074438680f90d5e466c0ba8385025e1e7c3d092470dfe142c2a6417586aa2482097cb4f019a0744073892101f204bc210919b00de2f6c04686af0cc60e4432e8bfd0c86020c2d78351070a012415686bd0e4e1e740ba822f83aa154a0bac391045e2f6c2f08029085202941ba83c505360dec6028593063e2374171883b111a03240ba874d14ea0b744e1437587d60fc485e900d21fa43dc7a585fd00a64f22156c0e700de0e145a78bdb011a1abc331865d17fa08bc07c870d0bc2094c2188421005210a492387210dfe0b64287852b0a16200c05283fd0e9a1e92097cb4f019a24840e880f9233604bc066806f070a0dd2097c0e7169e033449081d101f201bc046812f055a0dd41c382d504e90dd60738b4f019a24840e880f906ab0d540ea845086ab0d543de8a710b6226fa1aaca750b62270a156c3f507e62a3c16c921881f310c4019814301f204fa0e8c95b0f7a1edc587412f886210841f98231164e142a066c0e7011a2d3c2188033019a0ab415a86f906ea050c4e9812f03a21edc2478a7706aa08c42af84ff12ca13045564355856a1be44e98421004202441bf85b108a207544e341d18df201bc0468421004229fc0e8809106fe1e049c684ff129a130453c41d180de29fc01980e7086202341ba814307e60fc4118857f0abe13fc2a3894d14f2129c25a8a7a825f02341ba80e700de2d3c097878106fe0d543db8a04825f0ad437c89d3176200cc21881430e8e00840e88a5f1512178453f84ff01da04bc1bf8a04825f29fc49c83f103b61c1c0979021200a40342238585241904be1f583f1025e0ddc88990c3088e17f49df920c86ef052c6c341d1856a1be44e980330862050c01087b7091e29dc27f80ed06aa16c40e889c686ab0ad437c89d306fe287a156c06f169e008401982ad01e61bdc1aa84ff14fe1f042478acb0e1a1ccc129924686ab008401980f3067b1bdc1f9848a855b01bc19e8a4706aa1234156435580de039c53f84ff14f2034424e8fbf06b22cac52f433d969e0fcc3db87c107aa039c04684310842008401983550f020cf429b8557105602441bb81431005155e073843100660a940a194d30eb90cf6046878101ce10841f88fc71f9e3f2c2ab8231067a01240548fad1f4e3ed42ac8f288aaf02343c080e708621084010803302860cfc1bb80911056534ca098a1e87833f2c1f88fc704620cf40548fad1f6a4a44794435581ce2d3c21884210a0a155c2d98fbf07820d7c1aa8f9d14b6290c2a3875c8b6710c40198537233e04fc54785a90b62290c0688a608b630d542de45a9934e03444d745578862108428283f507e600cc3bb849d0a6e1c348cf92190ece04fc1298dcd137604b45364537955a034452d449d87ea0fcc6e1849c819b039c03783f500420fcc0198a8d159e14dc27f8aa9019a295c079835f01a2370c6e08570819b2d3c073806f151a2b3c27f8aa9011a10c41fa83f300660ad41ba814314e20d542ab855f12c203346e185718ece3efa2afc6f9056a10841fa83f306424e3417187670092373c6e1814f1b29155e01080330aae03b21bac6f90e720dd43be4557959e10c4019814314e20d542af9013025a26fc0e8c1d108a1) (q (ReplayFast.packedGroup 6 0x191c12740d180de00bc3ef87d3006a10cc01083f3005210a41f8948d025e01cc56f816f0632251433485bd2f2e170c25f8aa6805f00d4037802f096603443e48536805f00d4259812f15be01bc38c802e825f0fc4073c40f091d00be3858035025e01bc1f983f1248e00bc3c984a701a32ac42588a9a805f10a4097870b248e01bc21984310fee1d1419480d10e4608a407385bd005e093c49286690a42176c1b7814681cf01bc21083f303fe0dbc221402f80de1fdc1948723045207640388433086204bc38592470e8a16f401785db028e0dbc073402f87ea17c40fa858b005e1482127c3f12df244ea017c36f005d08a629b803509dd07d624e8a39093a124c51f403587e204bc01a818b9c421024714412f87e25ca47124035806a0fcc2578491019207d4275806f0f5a008401492470e4e1d842da82290316263c5808ab9025e01cc4f3890714aa1b94184412f863201c40978afc845301bc0fa84af248e1d8421884210a11062e0fa84af248e16d403787610e4e00d41f984910f5a0fd4010803304520c6403880eb063e084c90b85890b160d441bc85af0bba184c3f987910f2a062c2af89610b5225320c5c06f0f5a062c5484229806a07d425792470b6a01bc3b0872707e6124406484eb08660084014842900e60494483811f0bd6190406887db060a08a46bb85d100de1eb4299824f097227b44c9830986160d9418444b980de1eb42e093a5188e24241a88365255614844b787131331093e1fa83f114ae273c25c85c1049e3fcc14e8a208c8301bc1fa83f30fe64864320823714ae12dc525464180de1eb4583864114b22a444808a748bd701bc219842907e227bc3e9951b0bb619a425c8237157a2c3c19e8af6846f1b9411b44b987e229445258a5b067b0fe4323913a846f01bc3d6823706120d842f543098eb25174497423786120c2c4eb4035895e07d40378237006a10247128e29248e16d455c8499159615148a04035806a00841f983f11c42387492385b5157212e44af8071120e088c32490ac846f07d40378433261e16f41f8823722621a5487b423783ea0cf40378433261e16f41f984af092210c40108029085210342048adf1c5224fc9238761028e08dcbcb8791124a1d143348d77075205bc9a8944e8b6b01bc1f9842907e2129c969810d0f264aca11bc06f086610c411b87910e8a1fcc1b785b4895f07d4037843307e60fc437b86fb0de24c3c2578adf046e17dc0dd8071094e16f42af85c38d16258a2dec3f12a1d0cf67128c651c0107d61f9848b0de21084219833d0b8618dc2de8035004200a41f8869f00e6088ca2885f7291a42d48ac81f515d212dc55a469f87e6122c2468021006601c49994315862a1c5c92c95428a470734291439980a62baa1bcc43307ea0de416a83988d17257c30a8958846708cc336467985de421a259c4b3159d196e17882fd07c50df61be83e48c9f291c4e7829b144119265f78ae48c832c0454882a113e51806372864128ba1d5a2f5ca91148e0d944bd45cf9cd244522dac7f30fe249cc17980d081cf10cc1fa842907e214848fc866f2d3d00be01780290066039cac744af87ea0fc42d785cf0b6a12bc608918f0b9627b22f4ccd92189179e21884290a6e14e211bc5f7046e17b22ebce9d0bed17460658b068b830fd41f885af0bae16fc2e885c113cd179625f89608b870fccb1d45c1a31e2bca2d4c6db062a4e6c38b458393462a320c5c351160e0c5437e8b0107ea2bdc2c185a90432184c2c485f51e1a28f414f8649031623ec34f45838dfa10cc21083f50c7a0e642c182130be916c6261894e86bf264c1af8a568aaf1ccc37692fa8967155c54d9521096516961fa83f10b62169224ec5c1093a2c0a2e0c64b0c9e2bca2dec3f30dfe122a2d9caab0c2a2a9a2d4c2190b5107d62d981f514aa185452c45b393e618544f345b1886600840178029085200cc1f88d771ad219a22d4c3f518690e3e1c797588b271c2c38687f28b0b5e5c88043198bd20c622b8c571050a0a0c7a345718ae23d3211bc3f507e208da2b8c289217d157e26184b91575155e54d895509822b3a277cab109de2a6a291c9550a462ac229bc43107e610a41f884a725a6043429f45338dca1b6c52b452389762b3a277c4b512a912be2da8c191821123e2069130863310cc21083f5091e1bbc108863d0b05051e50e8147142d093e18c824e893b192457c44938c8e28ca127c24f248650aa247c3f5183511461ce88f6888f10d445143fd87625e42068c3a701a1085e05d821687ab0e9c3e743cb87da22821e3c44124290f0602d97ae83a31ee40e84391889e57f21bfc0ff18f10a3602391be80bf0a3402f406580ca54221bdc6ed0ff90dde2388c3286eb11745cd435582924f0a19dc2b51ca10ba604f920a85bb5a24b8a42a58d0e585211dc07b24f908be12d965e83a319d46b941bf82be4d720ddc5451ce1064e22a860082df0fd41f89766825f12ec4af412d896e2afa07ec1891fdd03e61d0831d06da0f8a073c36d04750346219843105fa0e8419d40cd87e6241a065c4b7157902360ed855480df2d3c04680e7019a03e4096812f03a206ec0688bb30bc201bc587874d1f96123429b406f811a03345a780f903a203445d984af0bc2039c09781bb025a01bc218803307e21ecc1c98a5915da0c241af80fd12c6) (ReplayFast.packedGroup 6 0x119421e86090d461794a2a842928ee190236ec6dd25fd1ce6417885f02691cd6304930c8e6705748b7472b84e64f521fac6090d460fd42329454821711e40854727a7ba0daa36cc3bd2ba90a6636c829922091c5e3108bbe8e2705dcacf4709816206fa381c0a71e851b7614086dd102d1bf645a88bb221a208442784f901ae0d840e5410b807e042a2d2c0bd273e1692158c2b104cd042e0ae810a8df71184a2b8ece8de70ef4b0f46ef85064eb2375c60711511ba600e93ce8d4311842d886a08dcb132cb5a46db8582120c08b80d68db30ef46c546ab8d3a0f1423488b91176267c42781c702ee35ec13d96048d431184a2a91c908751a7e234868b916a217ca858ed2893742ac1de849a8c9f0a3447483212aa5192603c93e48c8f1a4465e46418ef218da30dd1cf2d790fee0bb827b07f5081e33780a12f850086010820680af008402b461580422c7a2f9c02125b117ae01096ce821f008408741038042040a2f3c0211739069e01081a6846b008411a45e5804247322eec0211259176e01093468677008419d45d1804235e22d0c0210b41170e01088928b8300847c445bd80424c9a2dac021266d038601080e08b6700844de45b180421cd22d4c0212821169601093788b2f00848e34583804247022afc02110ed12560108494842b008410a443b804210ea107c021041d00de01080368a6f17f4af791250a4514c63cb854e89db14c409640fb90be4afc9068dbd0a1a4eb4a1884ed04fe03ea299c26b293914a6a02934288530084351843d239a315421445238d1a4682290c5550a75140e1408138896f06ec28241398666134c0c49339102e20bc42f84b7027113be2049074897322d4459885f102a240c00691c4896f004413044b3a5aa48d20fcc56b049607e2257c7430699127626484f4883b105c20e44938d524c3a247c47529790fd6010860908824734351846500fa35e41fa8c550b2e39e498797891ac111463b8850288671c3cb49405da7060172218c4d727fd10a6138940488430efc15543f982da3c5a1fac0210c12119403f843d19fa4c621f9c289122249ea0fcc61b03f20d8415543f18d8213a21f5c75f262101ae08f806a873323b443642e38dfe0c7c171439385122faa1c6c6ff247d0de62388473267e5eaa16fd56f00fa1374023410b85825784abb4101a9761044a204047804202f4023937d027e4e7c0da8c5d0202042c99982df01d50d7e87d84831f69037669884b71a59035e06e800301ad0cf69f69780863312949eb40a38042137405e9343273e493c21f804726f21424051852903aa317499581b4862b10f4aab923086234f9c47843099502479c273979c84bb0c7c1099584849f3cec05742378bbe19ca0a3c5e3254504be01083b12d9d04b60108931281a1c82068c03b1906022a066c4990a2d032e02c824280df32b43fd403386c21802014c3dd0ff5008609783f1004200a4017d6f3226900a6017814700420fc40378adf0d4e234c35485e1005244c487b913b289222d4459880b10be2054bc08f5b014e3bd45b890c8805300bc0a3802107e201bc56f86a711a61aa42f08675081243e48a385fb0052029c7ae9781050a20744cf88f306d6194c88a83f9073244fcab68888805300bc037814700422b7c35485e10d4e10248a385fb21f20fc446981b908620fac1f980331dee126418484a7157e4c8c558878b20461f8c3f487ef0a9e2af4068855f09d625444c0813f00e24bb4066815b046e193a010c02f00de2b7c35485e10d4e051c33a87ad004200a41f88309049e032c039824504ba095412d812d1c3644c487b90ad089611a445a88b91166202c95f899f11e6503cb4087e51dea05be0538f5a825b19d420490f9215e04b44db8f5c825b38a41298675005210a405393831dee59bc05240cb80de179c2a287ef0fd2143c0dc843107e610a41f8948d00e20b142c183f107e6523403787e90fc6032c5858b0713da550c188892910ea03445c8848b0df6123452b835f15d203244f140cb80de1eb4065816f02590c2eabc964c861300bc03787d70fa22b3c1f983f1096e130c558948d12a905be36d8314828f051c204816e828f051c05580ad02de01bc017867507e244dc87b8f5b1dea1a9c226913b04530a140ffc7c508d107d636f964c82df05bc0a39143086210a403785491d9e00bc12985e70fa21e4c25992470df607d4291853a83eb00bc03787d10d4e451c35485e121f20fd41f983f125a60bfc2d685f3015a02ac1228ef706723d720b7c14702de07d48a083f307e2129c1f8913109322ac20fac3f103ea44c424c914082df05bc0a381ff07e208a424c9136845300bc33a806f07e21a9c12780ad01560eec1f884991eb63bd4a5a82850f8905be0a381f502dd07fe1f896de83eb00bc03783f307e21fa40ed84a70abe25420b7c3f307e2129c558414787e241d401ac40920ed00be01a83f307e200bc068948d028e16c45544147897a1792068c0d1097a12c455d40d1955212dc54b402f805e00d4037843308420fc43f687d30fbe03441c68147155629e45568a9707261ca40fa816f0b4a176c4ec85af0c6e2a7415085b32272102403787ad07ea0fc422886a12eca289a0facaad086610a41f88669067a2a7a0a3c4b1157a10cc210812f15be051c2ed8637156a18542de4147957e10cc2148669156e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x414404b8fa8802f0104204971f222a024c21e85db05be182400b840d212a025c7ee40178812445426e843d002e1db4249850b0af61244366975f018a4d2a178c453081202b476684991dae079497f86dd0502205c40d841b10be233428c826102ee0cc4ae2422f8812408a07ec0cd081224c405680412d6e445417880f7277a206c466822f01fa1b7420d940285e31024066893100825adc88a8609087a01f42d480ad2076424c492817b0296205c870882f10be2d22117d0590722402200bc409002e00fc7e4401780a601dc20483ed045e4ef440b881b10960bc40f28281002e2edc05893f885e341647d8873321d108be029807708120fb40bb818522da416405887da81fb400428190a681ef061407e40cd881203343ab80f72e3a244426e81f3087a182435185770afa18dc11788910ee61d8cb52934281ef1d5c17880f7019a244420486090afa224437591148eaf03dc1788409215e3d7401e830321951bae7ae90232196055498342f18156020c05780f7019a10f4204860900fe17942d484dd0dd61704178911520ee450481195a721951bae20480cd01065bb430986c708511b9e98e84288c0f10f42f284db0e6a1a942bc85811a810bc621e85e509b6136404186090ef209ac4488e4f0c7a52f43ec82f08c0b09c47274303a626021a161c57d056709ac46e80311cf9033620490f91222035c03c80cd0c0a0aca117c70f06060bf43858de5045e1b9a159c4090c0e0b0c983816d056642bc88a825b0f7119b6a8890768c0b033430282c28c0f10247ae4605a81e202440a840925fe3d722b7c19d122d033606682c38812432a066c91100f2010c02a80ab01ae102406682b320ee42bc0b1951104b6204440787b9133e212c88a878f10561baa066c04300fe0154351860908ca02ac06485af081207cca0781e51022202440088af20ee0b0c81180bd006e4e5c3368d6104f61e1c95d82610826106c19896fd019a4502161c1630812388c713940f101e473c4258809115e119430983912b6e54b48a0848108f608ac13d80a5100a05dc8b791488457058ca07880f10962044400885503ca00f495d96790c0a181c403887311aa24642b7875703fa08aca5140d7881244fa03cc409227e102487c840901ae01e449e8169260e432a06bc40901ae43e2159c57d215d035e03c893d244e2034411803b08123d7406b9023016a02ac0df907681af489c40791cf109620344118811100200ec0b48613081204ac05590770566120c08b81bf0f8e035c35f94a3039613e4008841b05860e3c13390ca856702ac83b9227101e473c42581690c26120c08b87c70d7e528c0e586d9056613e203cc40900f244fa04bc15d012d01e64978911081224c44438041127a2504b8f9115204643e48578079219525060208441081202b42ed971f222a05ac87c9077012e450249ec4091f9124e60538f5c9263102477b492f88123d7420480a71ded219e23281770142219c28d4871815621c2496cf2d014e3a52493ce3d27f63fba492c05308124d3495e903a9243462c9e5491f82f612ca3f4c7e9297d244620496ec8dd70ef437594cc921f058ca888811101e267c4258909878a0aa49bb81c6920f11e43e3c163287d0bc6178870b1cde51b40f78c568ea3020405e803687331a641df87510e2a10841cc87c687e316c41f8877e920320147b044218d32108247dcb6d16d217145b7447588ea031a3ecc46500fe198c09683b3049d18562f286150fb123de2a681e091db09ac97948dd85aa47821fdc43507f5236e405885f16e10ba69c482e91af523668a6816d2235235e354853291a7007ca65436986621d441b448c59fc605a493148b198920b54091963891572f4c5e248a7a63e464c72d4431824610c2451c1232b8d1e3ea6683bd02ee1e3c15148a1887a555a44fcbf12b3a5c64aff489b915e0e42449c77904d60b541c4838b07420d3a448c26b2d65180630486a50cd10ace265860085630acc15846eb82ee1e3c154407b80f61344375487584d621d239ac43d0d4a1cd2446c4872181222ea2f87690d412226266912890f70074a4447cd8c1a1f320e2c48108f60712389c465054e09ec389905690f30ccc4ff472f8e5e3b4a43bcfa71ffe3a3485948758d4a5262437c3b32ec121b68d5921a81af0b040b380d6886310c44528de703324b4a433c787279521769dc959290b702ac7b2483f8ebe1fca41dc80b10be2dc4852447f83ca00f413092bb0e62106c30292e909e61b8c23f889b1156247c46b87570ade5cba418c19f1af520ae12282a129da01ca414c69d08d120661989430900b18245a94803807a1a7465e43fb80a62054453809907f64ef23ffc4dd259d1ff697f87e9903a0a04ad144b78a8a12da3f1d6d1268515963d0866e82a315949334079807e0fb402986dd0836054405a807903ca0ccc3ff883123d11f6e97f81e510311f4e3b6906f19451f4616a807101dd1f3e91980ee8efb11843be47cd89c210ea3e4c4632e091ef6344869d22c51ee613595608f4b1c3405e967d23164864ace846d23cd1e5614c8bc48f1f09ec6bd47838cce1fca3c0c10f2bed1df6270861108751dee1358c5e8eef4e3c8694511850614342888f1a81b3001406c4761abd659f23adc1eb2bd51d3e220914e8e93454434490fa835b0c0c17e81ad1dc919061408ed28853) (ReplayFast.packedGroup 6 0x473c4af90672052138c8f390d11f9a5134a7b81170906106c0c186bf0396131427c89a9057e0a7c3df8d708c3722b44a088ad08ba247c0b1840f22a64e6425893a686d3162445689410b1225544a488ad00b6253c4a6840f02c6113422e90b5223600f4a0795911022202433a8899102a46a48ef90672052176c4af97c30f2e186c8ae83692b11257e0bb853517d6256e13d93ca929b162422e825f0aaa2d843cb860104f61134456805b081e42d401e940f1012203440a91a91046520c00581bf1f9a010c4a6906720512566be1918b285d255e021894c92ab25542c488ad128125562c488ad0ffe25242c488ad08ba253c0b1803d0116202470b8951881e454a4a7c9250b1125369cb8750929722b44a349498b1222b412f8947881e41f22c4c5891203005c8984589802e16247ad482b90560a8a2c4c92f11ce097c277892f00fa005c48085d1129243248898589226a0a04051818517d63f1c40d884b128d252600b90f69203110400b90f709de4324889913305020ef40b280952042176c4809134928f1b6487b4931998a20a2497c25f015d24b61de95ba92030614a66935517d5239e020971e91b30a040c295188f2b0f942a987948fb7057c45b4757a70a1932399cf5b0b1243da12fc0ad04bd181688a8f5d0e0e432c87c9149227e408c14087568b13444c86490210a0644d212fc25f0fb622b402d87330c0a16248578f5d1dee23648a14879849621e2302c7db0e6626c412f88ad0c0a44548578ef72286408c8a490f9007a055434c83bf0496239c04541899efa45f481e81892cd11cce12f8f5d04be1f6c45690af1dee450c39988d9a29243e4125869910f33214865473384be3bdc857803d1c4a44fc39987db083245040438d7d10123f2416796cb20451cce12f8f5d04be1f6c4568733222a42bc8a190f9227e24c48a4473384be445477b90af227e503c0b68809101e473c43c9023122a4504402827b0e66432a43cd207228235f4975954f1f91190613d880484bf097c2da87da84bf1f6c12f88ad00b619042c4891f081e42d487f880322b916263bc957b13621cd4352854b07ba51a43fb87fb0b1231ac3cc947306260782320c7db04be26c4456864110f217442a38271140d21e620790b52052427c8a99497281d19067658efd1dd63a9476f824b0c823bec76985d12ca221e2320c69b089a062432093de84bf1f6c12f85b5915a2512167c0430246539cb5d953f017a4ccc0ca8191059e40ccad98421ac5e0c1212fc92d04be1f6c456845d00b62504210840f216a43fc814940f1006055c404915d122a10648a944219282182420790b521fe200c8ae86a50832454c4978d7d1f99097e3ed892d0b6a097c4568f311e7e3d447b196f71022202c4cf88b51e96394c125869b084209eca5a89011ed1097e456805b1282251c0218123081e42d446c90ff205200f40458803099a20248ae92e9122a1a943a3915306ea01cc90083df04bd251e6c28087101e473c207902913363f3241cc69b107116d649685b50fb525162078f628b6b22b44a085b5240e3a344a24941881e45322dac5b5010e022401e816d215516d6456805b101e473c1ba85b5128125166c2840f0c37453446c911b1f9a457404584830c36203a4a0c40f229a23647e6943922a524f634e89189263092c1cc492f808654fc3a8976910c607c2496c7db124b22b448fc40f1df91f6e00b9131112a1f6c00b8ef51eb642b487b803d281e202c45a8925123e44d2492c43d0c12160c81090c9050259e4abd9112923f38843098d75296a1a74651913c9233113448a947a90f309c48fd88788fb7005c89880170fb63bd43098d751eb642b4710913321ee200ca07913d1012203c8e7891902d205b40ab8fc7222640840218123017a539c1e6952b03225e3248cc919204213344cd8915287e3f1c89a84bf0246152458d4919a40e44d46be92eb2a9e3f1a46ac69d17b91f6e00b9131002e1f6c7ad9137215a43dc01e869b1979225600b8873a26221c62079136900f0bbc25447ff881e42d23edc40f1e151f3e199875782b22e8cb3688948e6700f4b3c90228dd73a3479a464f8be60c122e7cf2b018600da259c43d0ffd12761ee854c88331a943b78ca4881b09acac542f1a3a21272172c6350b6248ca07ec43d09ba179206bc045024654fca7381951649033698f8ff6812f114c029891e802f005c04b8887122101e60ac8ea8806b4b943e74017802e244435180790c12025c03e844127fa02b401a80a70bb64f34560804709ce1394a2b92771cf231143274035802e01e404b80ad27fa035c20485cf1272102401a902300a6114c204817b0e0e12ca04bc0cd1261005e0668409002e025c21e84dd0bca3a142ed8f7b1e823d341fb887100820b7c79e971f125a445416083bd02ba03f45d08679095a106207ec43d05ca1bfc3b9850a812f005c0668409012e3b840538f4c812f005c21e80cd08121824498807d015a01042d496b7222a029c79e8f351ef6569c7a34017887a0334204860900a6005c770807d0b52025c8848093015a010483182df2e3e06149a68fb7222a206c0ae884b29ed025e20480170c1210f40668ee100fa16a48848053201e4c5440b882f015a010483196b7222a58b485f4017819a03f421e85db0812450421e85db01261024178893100820b7cb8f9115002e)) (q (ReplayFast.packedGroup 6 0x249e0b681671fb101e681c80791e25243eacd813e920356cc08848fb8c5e011492685b1005a0872438cb8918b62de2433c10f080121363cb85490ff11ffe25284008fbb128c20047cb8dee56ca3dbcea31ade355c3db8d2e82b3056475a45c98b9223ea3dacbdd17be1ed45f145c98b92174c5f345c997e617245f4478f91564482371cb1116aa13045ad46b7809629cc182934f29ca1002355d68f1d3605ac79141d19a7a1f2c69d81d10f7634fa294c5290c71190668294c521e9171e05e804b276a03ca2e2c45d2879159eac0934f23bd14d6186824088ff1dd436b4349a31655041a4438f8c121a944618f10866f57947d1845d0b46197c02e425fab364cfa115c535080d060e24b851681fb113440a88af184e2faa05cc183014e0e3c19b822b030601fc2e880fd04be22b405c9023228243e48579143029205fc01e824b01162044404899f10aa46a4adf936f2292004494d8734866f02e4857838f04be171423f81b9045622b405c8183007a171c89f90232286388c713866d02c61904266824b102220244079141133e215442595bf22921f1c240880525d21e3c23d827b15fe432c0fd953b066e159c9128a0a8c83143c021803d0372058c49395a910222024407943f10aa46a442584792046450c9b88355049600449ca45c7871e00f412f847f037202e4364808b101a208c8118fc9016a06fc89f45c5817243e223fc38f04be08ac45680b90306015489f90f9215e450c0b1803d0496022c408880f10aa473c23f8fc9057e078c0fb82bd0b8a4f1c8a045c5ab5e11e400f447f88ca22b48a190f9049600f40b1808b1022267cadf9149101a22f442a8d7d2282138c0d288050f2e432c13d854303f6120c08b8aff092e1714262438f81723bda1b4c1572011097e0c180b9015641da115c901017302e411588ad0ffd08ae00b90ad0173060c053838f08fe060c05c825f007a22b4309805508ca01fc2c4940f1012203c45791cf081e40a471c8e3502920da48a985d1229a133413087c713364ba48ae848108f6201413d822b21a11626456842888ff02e40c1840f115a02ac83e4429881e43fa1c7c9250171098634e890e8173060c1c7825f00fe005c05c85d12266005c2778ef521ee503c40791cf1096184c0b1840f2042387c70d84cd2b6e54b43718261019211ec214827b04564322214c0171af620140bb916f227909868fe8fc68173005c0c1825f071e13bc77a90f7281e203c8e78809115e46a401e86131aea21c42d786a30852408489a8e1f1c3643248998149099a1124a3792292b5e1f7413080b90dc609ec115438f8156060a130c8671af5097e12f818301fa005c309838f034a35ec13d8589115a103c77e914d1c6a38e487f90d1281e058c0f28811101e267c42a8801239e581423f82612dfe3f322c4c0fd0c2644cc8648ef51c3e386c87b81632a2207947298811101e267c42a8801239e581423f82612dfe3f1a1c7c25f030603f4309805508ca1624456838f1dfa454c8a68e351c7243fca0784490992058c4088809101e4d143558855100222bc8e786751612219c86893971af60afc13d847f1f990e3e07e812b0c26171c34d824b0c8200f4a078811101e202c35b899f1002473c45a82ab2b7e52d48a58163268a104420990cf25d213cc0f286e3071e099a320c0fd0b8e092c34d86091df23bec22484c9296a22e4459899f115e1c4c35295bf1e05171e87e90fb1dbe11240b1803d0116564440888552dd642f22c4c0fd0156005c20791370d463bd487b9135226600f4a0784490992058c404880f0fba50fc35588af10961d1c89e9133226a13242a784bf0962072c28b851b876e5a0a12fc183015613bc456825f034a35ec13d907d20c2394c75e425f815613bc456907d20c23af483d869b2b32503a0c1c58904be26c4497807d0ba2060c02096b7222a43e48a08f5d2046140c86543998f0e256a12fc25f03061624456845d0c12171c03e8441166a43e48a190af1eba44fc263824b0a36408c0bd814d073244549fe93e91f9245249688ed522dd0e660a688ad2286092c1de884d22820e6404a8641229121360a6817b08ae2264af9451ba1f2110430488e70bb644548a08165077a061422b81c7109a211c4cf88af05560a8c28d86751811171e0c18589115a171c8a14757899a1f1a2e3c183215e060c77b913f1eba097c01e93fb1022267c42a8757228243e412595bf2292201413d91db0b8e07ec86542c18582120c08b86be8eaf203c8e7884b101222bc0b1818508ae1d5cad7425f8306097c83b48999092211c41788152885060e2c485b50b12060c03e8041115a097c44c89b12d6e17444a4840f21fe40a488d915318ee24560a58915108e579a4a4c44d209e41f4830907b04961a6c07b93df0502415244cc44d03061624456825f1296103c8a690ff113240a40bd8d630d3a45749f496b12235226645690ff0882117447385db22a6446c0c281651bfe385c423461b9176213c4598185122a071c80983bd20190da622495cd092e477a0c1c3690b12060c4d888ad1292253c2079029216a43440bd8149007a022c404881517d60a0487f418383060da62da8588857f010c3a841838b1222b44a0858912920da430d8351089a22b422e805b129e058c8ef8497081e42d401e93fb2b222024406880f0cea20548d488bd1096) (q (ReplayFast.packedGroup 6 0x1cb430483d707ca02e4022805b0c6e2704211845d12c615840508985042e155488a90f111aa44821ebc45d075e578a119c0b90c72011402d86090c6e27042118427019619a44bb83d703be074c48e8233064625941c68cec8467074c02d845d0466266c4cec20f10ca477a4cdc05b008a01ca119d4d1027e08cc43d49778cd202e4022805b0c1218dc4e0845d12c602bc33c88c32c0201ca334c0b90c72182431b842300b6032c33480ab240225dc1918965041a1fcc3fd8799231607540a087a718fa58bc2e4829121fe265c5e38b6d05362e624cbc997053e0a745b2499796be0a845c64977819619a405c804500b6182431b89c1084611744bb8c7d130a085c4c74985a31655048fd4977a402117402d896329a225dc3fb87992316580443d814292ef534422e81d5028204fc3d3834910f658bc1a282570d8919a631c805b01720114057872d0c12230c05c8639008a016c31b89c10846109c22e89630ac2028402d8e5b291e219410740a192a6462c1a4866f0cd21af4050890f10f60304b3549538282050c0cf960110f525265c48b79170e49145bd47bf996a1efc6ae87c11a651efe3df87bb1a611f2e88a90f10d3a3562121d11511aa43c210bca63173e2ebc1ab8ba08197090c09180cb1292085c314845d0d4a48cc2d880230172012c8ef802b0f9603b216dca99159a13044a9421781961a944a488fd01720b4416d824304a6158422e860900b6258c10b89850c3a565c4cb89771326078448b83e292ef02e4168825308ba016c4b1861d2b2e265c41286090c7e0b6c352804b0ac207cc4bb81e107c6590c1d38dd30dae02fc076803708d6080c2e68c0114c90ae667782b919e126666388c7318dd25de05c82d104a6117402d8963132e02ac16d86a5009615840f9860903a64a044bb83d10e8a1b5c05f80370406256435b81590b99265e05e878492ef016c4bb499387a206740cc88ab060a1b5c24f962e930b016c05c804b12921cb610680728b9b2d9c5f08bdf17c617343968b9292ff038c649412d88ba0f440e9812d12ee1adc0ac8be1176a0d5c5e2497788ba19748798406825b05dc890895925960ecc09642178172032c129845d00b6258c12186a5129223f416882db0ac2077c0ea897712fe18742a6821712c20c1424586d70f3e263c62b8984931f4454207911a930b05644c0cb132d7e2df248cd119222a3d4448c901292ff117402d896301720b6c352825300961584316854d12c2122c36b897b81da00ac3be496188ba127c26f84070cba150a4afd18320863e0c8748e6d22f5252605c804b0486048cb5d8609031e032c8f08031044a18b459a84af0c5603bc4bd824512be016c352867508ba184c58491df0cbe1974ba98949076e077c4b097b9220a0aac435880b01123c0a4a4c1b912920ed46a686b692f702e4025896d0485256635b912091571384b0e43df80c61532115c45d0cba08aa1bbc1a32ec1090e12180b90196094c35283770ac20f7c47e82db08ba016c4b183ab12b2225c1d987b32bca02ba3d9c55507ca1e3c45587951ffa2ed235bcc63145e35743d98d308487117402d896301960ddc05c82d104a6090c22e80af049e01fc9c480bb0d6d258e38895b0848702e41688253015e090c128856684870284168805b04a6258c01880bb2c560c1419b824292c701fc16882530096258a1bbc95f07be257c06583770172012c352897b112e0eac1d983e5015e01c4af2948f23c203bc2a8975300620894315835b0f1d0dde02d80b90096117410f82230c5a00b499f8377080125ee0d180ae92bf182405c895f08ba3e8c5824959817a566c0a1458392b2160a4bbc0bd121d25ce543835314a520fe41f93110fe525be87f911b22ba1a741df8d2e927b43fc1ad9115223244847ab893d203125b6091973e86b70d6cbb68d2286b725b41b0835b1a2d25b667f83571a0d25a61d794552cfa259e1a2834892cb18dc31c84270041258e5398566929f35dc148866e929b253488a49019a0234541a98d248c0b3fb48ef40cb88ba1824a2a80b90ac2253c15a82db01960ebcaf18901017a02fc36b879f0cde09ec1d18881107e18124b0c7cf081e01e23e7ceaf208e40640ab912c8c0b181420790ff2052446c8a690d10f9e4572480c0b9129e1174304805b01960ebcaf1804b0b4617ce057812300e5168e101820d006e109c31d40cb929e0ad405c804b08ba1824a2a82d10b46032c091944e80f301e488a45a385a20ad49a782db0096080cb00820d023e581c31d8427017617cc48040cb815e02e44a782b505a21174304945512c200c405d8305271258042d180ca92c301fc05c894f05a20ad422e860928aa1ada35ac6b50cdd253e05c804b12c2253c4b0860908ba0ebc1efc05b07bd258605c845d0c1251544afc95b04a2095cb6386c3125f016c025892e92b7012cb068223006207ac07595f926a1253e09191e10062253a4aac3d72c860e9c9e5494f824603bc0c796bb00b606e422e8609158e184c8ef975323da1f2c2ee83490c6e1e84211866f29b20e8c0e88949a24205644a443dfaec202ba1d7c3b3075e19ba119d45522560f7c4e2919d046505664a781591e45253e0b68155209125363fd90f122421a7465a494b8ff60904890894994c62eb45d08baf248a2e7a497c0bb29ca047cad08110924f249c789816b1d29) (ReplayFast.packedGroup 6 0xdc03f85f2871b0b4410c82b508ba258c304941520da109c2e180bf017652f445587450f4e1e7c2104353a24206cc0b58958856f0d6c4a64209817202342c082090d4a189c187871f046602e4022834c846702e42b0858108ba016c4b1862504a608cc31386a5015e225c03f85e50c2a05ac257855119221e3a104c08d017216043098209298e0c3c1a982b71aea324488a4353817224bc22e805b12c60114304830507ae02bc1a6c1231245082622e805b12c602e40228581041218cc4918123015e2c24a47807f0b8218542ee43378ff614c43f9432188ba016c4b18081255a08ca173d18b129d007600e95e8850f445487891210d3a1f2c6ab825f8f5e356a119c08104bd0756438918b23f60e8462b8216831b1974584416b80b6117432e8495080d04ee493911482131aac89040f986921cfc1a28d770d8903a66bb92810cdd032e3d391de81830ebc8f540a186ea159a046c0cb017202840748071011a18ac10f83211871023605080f9019603a402d91df2136023422e8b090cba197c05c807112c607cc08481cd024e12340608c7d0b990306082860901820b843608fed2f8620f2084c0a101f2032c074805b23be426c046845d1612197432f8375017201c44b1830d015e093c08483d107ca3b4490f910522424134877962121450426129966505ce0c8419691ff018103a607c80cb0142117405c860902120114038960d031a31f44c29193011a172407481d9024e30e44b78f9f222903a60508071019602e408480452c1a063463e80f900b6477c8c985c9011a0414304845d130a0dd4a2a83e5015e01fc1eb83050642087c31a8b3512de03a488a91851d460752084c45d0c12515407c80cb014202e431b84270846011402d8071255a0dd48ef808d027607640e68127015646ac84d891728a23fb43d381090d9a25943c28349127904ee04680712136514429a915c821305ac7e240f98142032c05c856108ba18243529455027603e43b4875f271a011402d80712c1a088c10f8b0923be1b5c016863506f103e622e86090d4a515405c8637084e011402d92ad16120dd48ef810501f2042209dc44303b2230c05741098fee1fec3cc8dae81f3041435281db14d25abc3c18b6081430284065845d017219a407c86a50c5618a47ef804504ae30e41128031005a16c4972810907ca0dc40e9813d18fa2602084c609014203e4314862b017219a402280cb04ae30e4112802d166a016c8ef845d16121a94129810907e20cdc297851f03c202ba084c0f90d4a0284314845d017219a412b805b1612197c4b1825104a6176cb3280af027623da07cc6690142032c22e80b901f2095c08480af046625541f1423380b6477c24b80b9008a032c12b8c3908ba1824122828718fa02049568233098e1cdc2718349069a1aac493816b10720d4c1df8d1906b234221a9d0fb02da3b7a0b5c8c51d3205ac78f434da22a43c489091190d3a112423488b91166267c45782a70732145a143c0b9008a032c12b8c3908ba2c2402d8609050e18eca0295b9084e08cc901834c850f02e48ef922101960a1c9018865041e262c08e976312e90a1e05c82010c6a477c04085db0bb9042602d91df08ba2c2405c825704a2182403f85c101560f5c8ce9581061a04241ef820f170107565e38bb906a62eaa07cc6690142032c05c856108ba18243b4875f008a016c12b825118722c248ef80f918fa21940ea80af050e155c1bd87df0cde4a040f042878c1211743af80b9008a0d2402d91df04a21da4a2a8561050e4ab410786d7094627141a6cc91131d0a1e49d84c31321075612b845d28aa17041eb86d70946467207cc45d01024ab407c418d8ac2117404080f9031a0b9407a8528831b020422e8609043e21ec31a934314e616c41a4813d075e13b4143866e81f31824a2a87690ebe566c1a496a68183020412985610c12087c380862d2b362cd2050c05b0172011406580c1014201cc02d8045031a080c41291df019f219401b40a18196030419180a10d4a033c1f281df03a60e3418e923f01f20f8c360942f05f6324a067c0cb01820c8c05086a508ba19a40c68b090cba315c89086ab17062e1c2e5915c8183028433a805b0172032c06780ab018231f40ea81df03a619a48b9922b23be21944c1820f0eaa21c448c41d58196030463e80cf01720284352825308ba016c4b186691612477c32f865d10ca07540f083df2c020ed41a686bd028e085c4a1820f18ad085e8908217041e28aa10bc99512e20d844bc41d583aa085a060c0cf01720284352825308ba016c4b1866904ae094458491df0cbe197409d80c122560e8409e942f0f4d04ee0ca85668183011406095972d9a0892060c08104a6117402d89630c5a083c99f813b01820ed4b00472d95ce021a067c0b901421a9412980cb08ba0f9418680af019e19a412b8b090cbe197419b824f0aa2085e1e88217243e4482067c0af04a6117402d89630172033c12b82511d825e2c58440cf861a1a941f280b9043e18b42ed8555091a1f6490f8795174a2c6c5e680cf1f49028605c863900b6011439680a1015602e431c804500b6182431b89c10846109c0658233133a19a64cd80b88467117402d8963008a1824a68823310f658041d78967028108ce22e813f028629cc9408920814308cc31c805b01720114065830d015e)))) (q (q (ReplayFast.packedGroup 6 0x258c02286092d5207641da888f166a123461781d300564dcc5a1853e803702e405685610b020114190845d00b6258c309801b00461b1c128845d00b6258c0558609076a2cd401582090eca188ca5e849f045621b4295894e8413084c135838a804709ac9db86092d520ed459a802b005a532c2469373297a1d943ce894303aa25aa00dc0b904d602b42b08581008a0c8422e805b12c6182400d821304a20824129862300460ed41c194bd0ade486449584a50d89082605c804508ba016c4b185610b020c8413580ad0036081410986090c7a1d9411984370ade0d3c1c0401b84d64edc30496a9076a2cd401694cb055e188c00d8208855f29f4104c1d5130506ce05c808d04d603049db858104361c7c157854d0172117405583d30366188c13593b70832084c104816b10fa30c2104c0b904d60814109845d07a602ac0d981d90c4602b41c485610b020114190826b276e123c1048ad3159a2b644c187af03a910661e980b904d60114b5482b4836709ac30481b30c790abe05c808d04d603049db854d01721174055808d04d603049db8609083218f4157876505e61c844a7448fa67e1d0c11944198c4602e4046826b01824edc2c0821b0e3e281c0b586b708e50e5e16a80de871b09ac10e8383005a0d3c3a1933e856b117402d896306ea46ac03942af8172023413580c108ba016c4b186090c7a1d94a5e808d018202e413593b70b02117410d871f00b611cc53e85868437425c19740c18172160422e805b12c601140468609084e108c312862f1382030410d839716c215543cb8d77071a1c8c19b82c9055e0ad21cbc26b03be0e5c109838a872f016c0228cb0865f095c16683d9024e0cba10dc0c10172023410d838d072d0f063ff8304872f02e4022805b138211744b186250882108c22e80b90c1202bc103879d297a127cb1793830a750e3605c808d008a016c317826b04ae0b341cb838a8437011402d89c10846109c22e8963083215bc1c690970f3a52f424f962f0a7646ac10d81992c020c141ec832e8183023424780c1093a153a060c0b90b0213b4391860908ba189424782c9008a016c4e0862f084e258c28b83e70fe203043c881eb297a0c1425183c08a2f02e4304845d0c4a123c164804500b6270421381d90569137e44783dd08e6123424a835f0a2e137c6ab45178d321a748a144ed891e02e402d804504ae0e5a12fcd5704be356226fc4c116891256b698d4a891f02e4022805b138218bc3128423084e160422e8963011a123c39184950a9a153c3f98ccf01821e443cc848d006207aca5e93590609125605c8581091e1c8c312862f0ff611d2247c62f0172023413582cd071511d63df8473a292110e207915c884334c46838c611a5e174c56e43f18c12515431c83df8eea2d8a1d7c6d7093e1002115c3af0f42150a011c45d093e137c29d8b350a72008c11543d19f4618521dac4df0f850e86192840c873323f48f7821e84370b34105821b0c9d0e36312842308ba18246bb97c30cde4bc4940435386f210021a6c865080106ceabe894e8037006c016884303650d163db82d183aa2e0215bd52b262d07564c381719d6a320c7cc412d8756578a060c7910f3252f49a78037018611cc210408d81724d0404640bf881e4342046c0bf0172011404685810ac2030491f812d0d4a18940b883e50642076463e80b90ac2160402286250642188c31386a500b6477c039886503aa263a096c0c1017202342c0976b0172023405f80c10c1211741648443091a04b463e86d1056a264425e897c8467117402d8963008a4ab401b848f267d04b60228081255a0ad2060c0bf00b602e4022808d0182084cb4b807281bf170c23a933e818302fc02d80b9008a02342c0856101821a9431386250c460c8463e912f0466037c10e812d005a076c99f8353095e324206fc45d008a1a9489785610b021894190862300b6081458491df0cba219406f412d8c46189431386a504a611744b180b90b021584304832f043a04b4016899312c21df4a5e40df806e250c10b40c1817e117402d8963017202342c085610c12037c0dc80c118d601c40ed81cd06ea477c16883450da2007447d890f130a0ada1a2c0450b02158422e86090c2618cc318832118fa26144a542d1909a1fe436a87992355030605f808d0172117402d89630c120b44368834d0cd2095c10a8b0923be0ad423980c10f4e2194a5e84e3068a0502168c05b01720114168434d810231f44b542d1842201ca06fc0bf08ba016c4b180b9008a02342c08609061a02bc03f85c107ae2c248ef82b518d601c406f914305a215544b742d18172158419b862f0ebe0de4a5e42b588ba016c4b1804500e6477c102810f2c0102fe05f805b0172011404682b500d64a3215ac0bf017201140468581056a1a941a683e4856b02fc22e80b9011a160430482c9088608260228922817f082405c808d1102016c022820b0ea20ad416880bf0c46189435280b908ba016c4b180450b021584304838d024604b44c98961297a122c4bd412d8a9a04b40f0438d8c4a1a9422e805b12c602e444b80af00fe179430a816b095e1eca05fc08d0172016c104860908ba01141058751130a0e3431780bf249a16c48f6807f00561b3c07640bf8172023402d82090426182422e8963056a01141058751130a0e343af94bd017e) (q (ReplayFast.packedGroup 6 0x26141e7910522422904bb183670d3625ca046c0b90b021c7400d89b1087a505422e808d04262c2432e89432242286c501836113f50236065808d2242286c501835713fd02364a18663011a4b1487840cb951e549c4a1808d2209008e05c845d00b6258c00d843d0c1215846d98b3509b61364a5e87350c7e3afc06089b10046032c1074023887a136c02d896309b252f431f84af0046263c06f802106fe1ba2081c08902aa40ba06fc70109f60d6a011c4db00b6258c26c94bd00461c92060c45d00b6258c05c801b087a1584304826b11221de49db95250b023afcb90845d225e016c1c3838b0a161d7416a82132412250c20391050cbe023650189c9053627da031c2c9129d008e36082ef05a612a400c8400803702e42b0845d0c120234135804500b6258c00d88752b72008c060855500c60e841f383a7074a0b2406f875512c211fa031c0b910ea1554022826b2b72117402d89630ac2018c3d080df02061b5c24f9504820709ac16b877507060eac3aa40638172040c12b8062820702e4022826b2b721874206934108ba016c4b180af2bca0f02060c0b9011a006c0609341074221d4011855108ba07bc0968103074a093a096c3a110ea09ac0f98609043e1ee407a88fd24b60db41e395970c72050c95a86c90b990306046801b0046030405c805b04d6477c0c48471025a06cc314933f0bca4aba0d9c6090c760f5c22080ae831302e4022826b2b72117402d89630ac20f7c096c0b904d618241e380af025a0e1a060c08d0036008c06081038172011413595b908ba016c4b1960104ae158458491df0142128c1f8865f049e110402440c181720234135801b0c3a117402d8963008a56e4206830525fa19a2011c0b9008a0234135801b2b7221d422e805b12c615844588023091a0e6419780c100c611743d0819d01be1b5c24f96b881bf18243b283411155018e022826b2b72187422e805b12c60f02011c0b9011a006c458804504d656e430e887508ba016c4b185610046018c1e991ab2c02422c2a6848d0206089406f80310322534448787752b2d040e02d804504060b6c43340df80c602e4022845d00b6258c00d808d04d622c430e95b907a621d42a6908b015a46ac1188bdf09862c6a031c0b9011a006c43a854d00c5030616b87750e01018e05c8561011a117402d89630036008c06088b100c50306022826b2b72020406082d70406566c19d833f032a0502060c04504d656e4112838b070200c43ba833f121e0644b004063804602e4022845d00b60234056801b10ea037c0ea80630406260c1a6803680c702e4022801b011a09ac06080232b72117402d89630ac201c48ef81030eea1d9436b846b00c5040e05c804500360234135822503c621d405680df03aa441405583830662110c4af40df8182008c05c801b01be080c02d804508ba182458491df10ca00dc2d1865d2491037e011807101720234135801b008a117402d89630182089401695b90ac22c248ef80df0eea1d9436b846b06f218a465d949309861f045a240df8c72197435b40c18172008c046801b10ea47ba011c0b9008a0234135801b2b72008c1e982b480c72f0459140238172006c046804504d60884016821f05ae117402d89632b72158430480230c7e4cfc3b28cc70dad008e05c801b011a09ac07a840d008a56e430e845d00b6258c21182b70172006c04687b910ea1534135821f11fa02ac056802300c618a41a283b128a243fc65c899703aa1a740c48ad080c702e400d808d0f7221d4135821f08ba18e40c6854d11fa02b462b82d0804702e4022808d04d6006cadc82b48037030400d80230172117402d89630c12018c1e883b5255e2cd2011c01b01720304046826b276e1174304802301be095c1028b4707ce0e9c1d286732bc602bc02d85e70801037e05c808d0036008c02280df05f60bac1d295e30206016c9c840f781ee3d8483d817b204d03de07b8f3902fe3cc20b5cc2318421ebc60f40df8172023413580452d5203049db8581004627c400d855108ba016c4b18ad507ce52dc193802d267e037ca5e810f88e211b46a140df8d9a47b464940238172023413580c10036008c109820501be043c9538232821f1d941a0838281bf02e4102845d0c12037c3b286232afa1ad411940df817209ac102821307064a9c2474063ae5a170405740238172023413580c1276e006c2a88561008a117402d896306a21824b54909700c6008c3b28623297a2b1c06f8a7d06a5037e22e805b12c60114b5494bd212e441465c8a07008a15840f9933f04660de4236820b18d20a8421040238172023413580c100364edc2b08581008a0c8484b806305f6008c2a8805b140e037c1cb838281bf117405c808d04d603049db933f282a05ac17d9097008a5aa400d805b12c61584304812d07520d0433994bd06f211b406f8103a7fa02ba06fc5510252350a031c0b90ac216040228321004609acb54845d00b6258c30480630eca188cabe94bd1aee1f741824063817215842c080450642008c13593b70aa2016c1c68a0705aa082c06f810f091a040c6a1402380b60114135845d05d652dc166802d071a4cfc3b28cc709d1006e05c85810182023413593b70c26086c38f81b300360f4c01186c708ba016c4b1860903b20ed4b008b35033200ac031402387a609ac9db845d00b6) (ReplayFast.packedGroup 6 0x234031801b0c26005c0c786a30c121194a2a82b70172096c07c857d0156153c02280c30ed215dc3af86d710ea0d24461805f110e18049e587f90e36513c11f89d52dc6047c07f938d07923e7cbd340f981860234031801b0c26005c0c786a30c121194a2a82b70172017c03f88870afa011412d80ab02e215440d993cb051e03e414c8c9f0c6a0b942d8822325ca1904186879481f3096c35188870afa0ab413587b90416108ca55834481bf037c0ea8c831fad030e05c808d0aee018c23286090036184c00b818f00fe1a8ca2a82b700be15f4a4e86370a66108c07c88c300aa02ac12d83370a9e1c6c38c87f7060a1e4436b80c30042396cb71811f043503e605c8063011a1a8c29980f908ca182400d8613002e063ca2a82b700aa02ac0b88551053221bc39086cd0d7a47b489e84a71a5234b43df92c9065a12d459b40f980c6119404686a30c1202e4299801b0c26005c0c79455056e02ac89e854d02e20a646998d2f0f6234d2031c08d0172096c04686a3017215f43048063087a18dc07c95511fed018e04686a30c12080c23080f9059202e400b801b0c26063c03187970222547c1f183251fed04463cb86a30c121184a2a82c90aee15f4156826b0a660e841f88423049e0f9c10f9427044e128406181990a760774088420984b63fda101c0f904061d1c00b808d0172221c00d857d0d46082410c42cd9f465992165c7411309025e0a68096856f0fd437342b5ae3a227a11ed72304790abe84b8398855b15f447642a18c2222aa148c43f0e9d093e18e83d4848719f43f2423388aa195a118d06f1e1108ae03b8c888097012c0764225811a5cca110c5fd0595085e3438d5e834f02040d342098c1209ac43a876525f22f3c031420381f2182405c808d0d4615f431b841f00c6005c00d8613031e14cc21182c928aa462c1018e63044e2104399420381720234351857d01f214cc3048637083e018ca8f85f6831b0c0410140f98172023407c857d0d46096c2fb80b9011a15f430486a3087a18dc39a821681f3023405c86a304b6221c304818d01f211843cb894f041221340574209900a118405c808d0afa1a8c9f885770c26005c00d818f0e3208243ef875f23925dda104c0b9011a221c3519201015d03e605c808d0afa1a8c12d85f7002e006c04686a30172221c12d857d031a21d4309818f27e21c6c2f8859d04121e6407c87470431086e191848d10f611da10cd1331dea444c89a812d05e20222104c25b008a513c8d580ae81f3182404686a3017215f40c688750e3618dc20f80f928be1c6400b801b04b64fc42bb8613031e253c3a286d70e6603144b4418d817202342be86a304b617dc04680b90afa1a8c12d8045110e005c00d8609041608242ab918b0c6e108c98f887b044607ac72d832d015e076c3c2835b0319082605c808d0afa082410bc25b114d0636890818d0485082605c801b011a15f435186090c6e107c6bb93cb129e2acc10480b9011a005c00d820b263e15341ad9112841715f4351826b03de14ca104c2eb05f61184211822b09564b22101c2fd052210ca07cc2e7130a0bec07c41efa63e46f412c821e83ab037c0ab8c831f2506262328609059202ac0c441b78d9648ca060c8e1018106cea0983b3076235ea0c7cd751c910636776901502ae448a0c4c3e507420f9a0b8c4ef2109054e0228257040a173cb00414391fa47bc84d8e5a8047047443d8022827b04b4bdc41399a722f1c1ae8d18825b3bd40b69132823b21ec8f040df9e0e3a4c0a98ea6819732542cd911281830114a278073063a0c5a046c01b112900ae5b58ef5204205548894023827a31f200dc8ad0c261b1c22e802300b6258c00d802b0ec61dcc05c8561075d00ae00d80230ba201fc03e80af003610f479980238172011400d89b10c26008c17b82f305ea35d470085c1255a39646e88db10baa06dc14889a08047117402d89630172006c2b0802300561dcc3b687630ef23afc36b83e500b610f40ef97270a0900ae011801b017200ac04686071c9e09b4057408d88ba016c4b180b9003610f42b0860907ca2244ab685811d7e1794057402b8036008c21e84150c12006c05c84db08ba016c4b184d9297a008c4d888910696158475f80ad03be141c37f8489131e0ab4a304023804601fc03e80af08ba016c4b1801b011a1dcc05c85610ec61b5c011802d0056030402280cb0c4618ac1128221063e223461c40cb8036023405c80c1004626c4901876d0056011421e86092a7a037c065863b025a13fc0ed80ed1336083408e813922ba262c1df8a4506b2297209cc07d220a3eec7738c8b131504b653e811d22b9032e00d80b9008a1db4a9e80df1362480c02d86310196076c9468c90819729f48828a13019627fa06fd11521e2448453e869d09fe076c5518afb09822572046c02300fa01fc057801b011a1a9405c87351c9e0844022854b0fee1e6415a40cbaee61a6c383408d8046030405c801b087a1824046863f0c6e04b410680df2242441403e802b00b602e400d89b100e2032c0c7821702aa05c206fc0b92a7a037a096c02300fe01f4057801b0172011402d8cb10259032e03e807f1db63a1c75a8f25019604e2096c43d086e142206fc45d031a250a065c07d00fe3b6c1408e86811b02e42c080230182006c4d8845d0c121c7404682190c4e))) (q (ReplayFast.packedGroup 6 0x15f4b9f85ef023a06dc2d640f9981a49a41b8801724c203e408e92330d961cdc2d380c30b72018c3e78bdc81f3160424596071925037e0ec82d5111e037c1e986c301dd03061bd82c3021d008e01581d903a6077c00d8371018249a4aa8802322560beca4d8c928047496caa8801724c203e401187b481f3005c93086310e75030600b801b24c200ac0ef826b07b2496c5ff926f0e7500ae02280170036498407c8123018200ac087c6ed0efe46f438e931f04b215f48f6948a818309ac3b280c1056503e600b801b24c200ac022801b002e1bb407c857d04b607bc13597930c6a0c8c3bf82230e6e00b421d810981ca119a07cd54d003503968c9973e8187077c0e9814100f21ed2060c2d52036478407796bb069e11bc17e94bc811b030c8a1402b8a9a1eda00dc01b01ca2cfa00dc017003615f4046843d0c6e5dec21a80b90a66096c01580f9052e042420a83bf0181042634e810e8183074421e86371a5e076c98f80c1023a21ec259874081ff1a14881408d8036527400b826d0a6603fc0468108821f1a1c8a34109967e03e414b829503be04248a386870ae233aa084c4090d3a04b45ee40ff803614cc00b80e5167e03e414a8297077e03fc8a386870ae2339207fc3bf052a1a7436f8ce481f35d3c88a40e5803602362be80b90057016ca1e804504b601cc7fb81272ab63fb200dc02b087a006c046865b082a032e21e843509b61364a5e8636811b11cc0158017011a07441e7870d0f461b3435e86cb0b7a119c21e801703a25dec31b87a905f24c0402d890508090306480813880bb44548788e7722361c5469b8c81053633e2015d3410036017401581df03a6422c00b9631050e2cfcbdc80c1061204ec204813c805702b401540c38cfe1a6488540638d3a20e43429110805700ac02e801700c61ea4bbd87a305f20bac35e873d0b561c7c00b8467167e0f3c21d86330b76537a031c05d00c6023684b81428057017400d82af0c72005c205802b04ba023464a402b80ba006c15780170c72536c2c085790372184c06187a926060ecc17580cb05c21e94015840900f22522015c02b226d032e64a971b0195030e02e82af00c501769a0801b00ba030c05c8017052a016c845963101ca44ac17d8b0908024c847f840e583be0a1c0f985cd01ca042406b815881cb077c0e980c10572266412f8309053a12341af849481870174061804500b608440e740c3802e006c02e95670c7230349808b0881835ee403c87cf0d2e097a02ec01b00ba03940608251040202e400b804500b62c24200855d0c6e109c2ee40c1808a005c06080c281cb005c02e80c1008a006c10880c38a9a1efc882805b052a01cc0918109132e2f72060d097017247bc47e804500b6088c2c6871d0e4a101c36088068173107cba5405d802e18e42c0871d0a9a1efc8828cb9052a327c14f8c8c8037006c0c5801b04d618e42c0801700ba10f4a9296c3121610e4997901f01720f4c0a980c0817309ac31c801729b60e2c0e8821318f6457202ec01b00ba0f4c0ec80c32c02037c05c8b3e81bf02ec46e40b980ba0f4c13593410036030cb008017052a011431c820500ae084c2c089f107a6005cb18863907120d3c36692c703be02e2061c05d07b20f4c7958045039d02e600b824101be039420482b91ef245e41429106811b0eb4031c1d1167d0176135801b002e18e42c0805d05d61c7c59f8a4f03a1017600b87a900c5006e135956707fe09ac31c858120da006c21e95252d8610e4997860d0a1211bc02e83d907a6075c09f934f069e170c1c4405d8716016c2e1401b84d618e42c085792ace005c00d8439265e02344f883d907a64d3c02e81d903be137a046c01700365dec031c26b0c72160438e81d108e501767f88bf50429006e13586390b0215e4ab380170c7a109c00d89f107b20f4c9a7854d03b2137c7f882152512580200dc26b0c72160438e854d08e9005e06180b9011a15dc031807f0c121a8c00d8613002e063c00c805d0ed21a843cb8465040e096c3ef8ff68187005c00d808d017215f435185770c26063c031801900ba030c43a84650f2e1804304810f28aa517c1c780f90fda398c7fb40f98f2e017c232828b0fe60c142f182c5008a513a061c79700fe18242a4819b12365f0c445405d80320234031801b0c26005c0c786a30c121194a2a82b70172221c02e80ff02e20f9414c85550186225c5e240c3834a160a02ec609011a1a8c0318019021e006c3098017031e1194a2a82b70172017c2bb857d055a09ac1f8805d0186108c07c410f88ca0a3c2b240f98352128429040c38afa0c14113840c80bb02e404682ad084615f42bb801b0c26005c0c786a304d6018c23283f10a660064304945500be066c0f78ff70bda096406187a10cce0172061c4652796150c14784a1047d006604680630036184c00b818f0d4618242329455017215dc2be80c3059203e443a80190ed21d7c3f387e10dae03fc1f091f9064a0c7410f8635021e179200cc08d0172006c3098017031e018c2be80f910ea1a8c304846501860b24a2a82b7293a517c07f83e10cf2398c0c383290032153c1c7918b2c9e02944a981b081ff02ac03140f9811a02e42be80c300c61a8c0c440c3811a018c00d8613002e063c351860908ca515415b80b90afa030c07c887504b603fc2ab8ff681ff) (q (ReplayFast.packedGroup 6 0x1b4a10dc001238907460e885d6836706cc10d8223219a33640538f5e8447086c0d9802f0486088c34a94b5116a13242248241014e4afc7a1850d11fe28541348f50849f3d6c66c90c8848700bc10d81b30446090c264869508921024a5a88b50482029c7a18f5b2f0a089a121c4c90d2a112412080a70465090634a94b511661024264844919b208ac82a90c921aa0614ba8845d047f17e407e423387d23d0ca428ae32781089e05388ad1ecd088e05681b2843706cc01780ad127244fc83b84c908ae061410890ca84334d6c86542158ab2432a109d43d16124e5c2f34211a52e0a0440b809a83a31fec1d387f0836707440d9802f2dba082634a8449081244cc26494b5268a52ec6598ca7037a22d42778fc7215a00e4889880b02460b54b5d81ef8112055c81041d1836600bc89f8ef72262113c0e882051eb9074603a80ab0cda20247ac85fd219506ce0d98695005e082477c94b5116607bc74081d11da507be34a8ef9296a22d422480ab03de3b4a106ca151422512a0f7c4c903dd08260d98695005e1124104820d196642c2106c0750d2a112426494b5268a52ec6598ca7116a413c7d38ddd000e202ca25950d011242e48558157059e3ffa104c449041208340558f5f041f15cc866420d8d2a112483c94b5194e22d40018007007620bcb2e8fcb204a02f49d590cc84131a5422484c9296a4d14a5d8ca7116a001c405850d0112055c10480af04173eb406b9004841302ac82a41b3805e082c77b913f04123bdc857940f1012132422f820d115a50f4ac19147092e163c0d9420da15e3bdc8a1817103ca432a100c2010455082e01780451dee44fc10590770cda06dc404880f08f246a442591cf29524454107820d1f91083eace82d506aa408a106cd7d1ded082e77b80ab0411081e1038ef684133d74103c457040b15cc8654203877a0722100cf6d0a264ec20f7c50d0a9e2b220f6d4450e8e08c20efc277197107763a3851a83af1b6401d92e71091075698390e483a313242fe852d001e2aba079c7a72c7e03ca0dec16d0379073e8b29031083a43620ded4c107f100a62a587710051066e0cd8f12836f13243e341b388aa22bc464851924d64a2a0cdc19b1ef106a662e9574833715cc86f418f85fe07c20c5d03505c601ca017d141005e25420c4c17b2bcd061e1de85fd05021fa41b5800d03075a2c43541718496468a017d0fd22aa00bc056914102e25b7c4568efb1ec2054c8ab4171815600ba0a9c339048a0a1440985630be2163cb2688ef11ea202c40f91b8801322e400488b2805f43f4017915481f30dacb1986d8805f450401780f9115a054c8ab4159850a59320a9d4ad116a22e445992bf133e23cc7b08e3104865a020a3ccd921d9050e66c90dc81f3029c87e9155228203e405740098012267c479824281f3102489a8efb0d2a22b407c41418cfa17ec142845910260ce48e28f6d22e24ec4a8a8653045a1654027839f25ed04fe400899f0bfa04e41409657233104f614a8c8e827317f490682812c262a2a096c12311b9049e14188db206d043e2a9810e823b3e8c72a4069917201a44594111802e4202087c3e5053234ba061c45f00c21e2422488b3018652e4457827b0b1e4774a2384068213020c05740f9881252c48ab90cf226a236c030845f11de589a072c8db1169037e46d88ee8187117c030868508aa1e2445c88b3297223cc457858f1e9e101c20d81828183236c864402d815600b202ec017220500b602e802d2281008e30180232a1500b606080c30d0e11543c4805d0f5a184c3638f5d003600b485740c380ba43e2060c05d011b005c8a3405d815a0172036c4490d0a32cc34f406991e622bc1194063807a32f202ec7ad0c2635d400d8017296200d43428469116a202c02e8efb281e42ca02ec0170f5a184c6ba801b006a1a14a588469116a202c45c88f300ba005c36f8f4f0c06503c769405da15220ec7654035a2063c047b38803217100b6865802b8c060a2493d8023a9ba195200dd3410036008c015820908e500ae022954d04b6452420480e52279008e022801b00461de401681231bce017412d802b03be44ac17d84a9037900ae00d8023005a048c02e825b002e00ac0228de70ee610f49308035041a084cbcc932c80bb008c016802b008a048c6f3801b0ee61de43b1843d002e498402e81df181a196c99794bd0dae4cb408e96291b020bec7fb924b024601142d5805b12fe598202ec023005a00ac02281230036005c93087b709fe1ba4076402b808a048c6f3801b0ee61d8c385932f297a1b5cb148147263e00aa016c01b00461de421e801724c200b402e825b04ae01c40348c39006a0dc40ef81d32256571492582fb0e76083c03680c708de141201ac017006a1de43db84ff131e2cbc25f8b3c80bb008c0168ff7004600b400d801724c201740ef81d924b61cec3188e5a80bb008c0168017003649843db81db002e006c9308023005a1edc27f80350ef20a5402e8063077e34dc59c84c11a55018e022973f052d00d6031808c805b006c3bc83230056096c910402b8e16011400d8017005615f40f782230c4200b40f68109263100ae3b9871c8047006c00b802b06e2077c0e981d900462a0406080df01f2096c01a837124c21b2c39b8ff10186018c5ee8d571aa616fc3e740f9981a005c060804501f2) (ReplayFast.packedGroup 6 0x1ec11094310dc21d6413f945b2a8d03ee7d18e2081a302ac02c802f002603f40528449289222cc40a88b5101606e41a88695194e034404480050002001c07d8f43262a401207ec059004a004c01784491146512445a880b02e64f8c052ce8119b23b4a04dcf5b0ae6432202cc025002600bc22481b300b2029404d9449116a22ec405884f01fa3bac75295f31d7903f604481a302923fe4809409b80aa01fc2788409008a112426e9449116a22e445d880b133e213c04d8fa301fa493c05e939f033e04f6afc968681fb102404d845f0d2a03f47758ebd1d220dac0ae8b3081fb4f8c7ce97311f7d029602c80ae813703f42774059802600940d9802f01561a542248059289222d440581df0a963c0c081912080b3011434a971d09ba534413b826d180606540e98ca101360634b008c370536323c94082ed00b207aca63861d0ea2591a04dc6df0279009601280a7004a004c0d9802f0d2a112420480ab014a026ca5a88b51166202c45781751dea3a940c3c8452b9905d634a8cb328763ffa052c0ab014a0d4434a844909d609d45088a15296a22d445992bf030e05d46c98d8f1d963c041068d832d02064c15b41878d2a285420481751dea3b4c4569745294d05d634a8ca719663614b7d90a481371a54224809a814b1a5413c8a15030e02940ba8ebd21023fbc0d180890bf6585c40441758d2a1124a5a88b5101605d47808ea509a608320d1cebd1ff241a2052c695170a13c420480550d2a1124a24809b116a22e440592bf10a2267c07e8fa308be02940cf81a302ea3b2c77581f902ba3bf49eb8e9082eb1a540ba40a5814a300c13d93e0830f11242048695289222d4405809b01fa22b4120974502eb5cc465990aa81fb3bd4b98911281373af4659904e804b00940d980ad00261a540178207013606bc07b80fd0dbe0a5460340fd84ae10ac21a84c708121a542249449049e22cc45680fd0465026e05684dd05be095c36f8295030e1a5451b843f08921dc4a98955f289222d445c88b3133e23cc40a82a9076e05d40bb8d4d0136339c7a185111ecd05d6ae2916d260603140ba87f284af10fc03e844908121a54a24824f116a22b459a92bf0bf2185ca428cd9214a148c868421d9e723d440a58f30840f0094020872b0365061e8418f690446458a012c0130366009405741358892152cab9877107ba1fdc9818385206a07841d983130f56136c657841f287a3bd465990ac804b1a540128f691e0642ec01e842f21ad00962a582751971004e0c38f5d014e0094022802f0366061c7ae80ab20ee015403f8ef7040e04d48a3979508aa17ec10e9023029250ec40491a9002656aa10ec5fb08aa0d4403a8e291c46389c27582151f9200ec0ad8085121a2a2c4c6881110121b840c98801110a432c26786ef043307a493341359dee01d483b805500fe432c2fe81350d1e450c456913107da113c10c902309a64ca4a1d4219808a015403f8e29042a3f240ad8085022e20444078801109653dc0e58177053e502cae24135a2921dc483b82192046134c0bf8149287624cc40888091f9220048d482d5026a2d6419895a12f760e1210cc0451c5208547e4815b010a3d545c2880f0ac6212ca7b811702ee2c74ae2916d00e20dcc43d4215817a598415a42079dee41dc88a8161011220444cf8207228e5e54b1290ca840f3bdc83b911502c2022440491a9102220041de80451c4a38a486582770bfa58b481182070d1e450c12d8b7b16ba19e414e82e904c60c740f1821c804b061c7ae80a7215e00bc0d981871eba02ac7118e2709d63bdc03a940f102220242a088f3004a08541a88219115a451cbca958308aa17ec8db94450b1e15b42b486510f16499c1f79666843342bc77b940f102215048a182ad0d1e15aca504215a15e3bdca07881110aa267c2a0911504f2095c1478214804b42bc77b802f0366061c7ae80ab281e203c4258809102220042a0907700aa388c71384eb226208641a8889b204613741598fc902b60ae48a3846529ee05dc01290ca85730fb403a9637032646dca2282b7899e5bba159cff5057e0cc40f1943121950ab68578ef7281e20244578811133e01548a1868f049619dc8d29147083617e438942199dee02ac83b911504f2058483b9115077a44c45bd8679095a2dfa10acef720ee4454103c1611709061e0d9802f055a085410c9131040e061c347828f856e5e5a10cd077030a115c04993bd1036212c466828f2ada0acc88a4187aada445483b8457030e432a10ad077030a42bc10a82b9115a08648a342b9a15e41dc0c2845722861a3c12593df0502432a15bc8ad22850856857821522610ace83b86d907223f2416f9022855b00bc22b80ad051f081477b428ba9222024a294287aada02b416f95dd02520bac62e871b064e571498188f90fe50736091854b2c8a0734038916d04ee0072136c17722da5714143875d1992145413642878a9632e2136c7a7196d097e12d973e84bb3ec49488fd484b3479c9cf96070369095e34781f884a310fc2a584dd15de557c3b59343017a5b42121c39b11c60034b08424187d209e466141b3805e06cc8a791450892102489c82411eca090c83f825122b2029c4568eff22be1a249a24251881e4512121d14510b609062049139229e103c8ac88ad22be1b4c4598815238a003c3bb4223867a))))) (q (q (q (ReplayFast.packedGroup 6 0x19820eac0ab1eba44543a984eb0032481c03c8137115a022440791cf11120752103d0cb0e0e46b20ead009207a1a3c09c4137a40e02ac09b8f7f22d240fc0ab81d4826f481c09b83dd24021d1c0e781cd2062055c044880f239e56da0e7c0ab1eb907369038b4d06d2073209bc4eb240e02ac88a8079026e3dac8188089102220040e790d90502449a09bd1150ea613ac90380790156073479a84cd1e8e17f41998137118e56da0e6c7970a92114c01c808902ee20241fd891c83370a142fd867d00a645c4a7188170f0e4afc63f87f683230a1433e8817103a4afc4cf944506c60aa209acf7f03a64392065c0cb021b461c8b58f81169a439a065c809102a20442a0946b1efe45c48b4401ba2ee441c8b28f7908a6066a00cc0ad00363b7c086801b004a184c0658d7500323c0c6ca8ca28033006c0128019019604347808efb0d1204d42469743154a2a8477c96f510b904d677d80ab0246010c3448d951d0210241428ef51a8a5cfc75282550321043600d891f0197006c77b40c1818222d200dc0ab004a184c0e68d75021a006c882854b0fa610a200dc10d039a00943098d750032032c09a801b040e3d8200dc1cd004a00643098d75021a032c09a8689003504d68b18e431945032e0e68025021a00640ca820d00370064a5886131aea52d465988b30196006c85d40cb881210f43098d750a961db445f906f2abe032c09a8fff1e7e52448554211889a3e1a086c1cd021a084487e90fb1e96380c2048d7d21ee3ed402181232e7e097c12a90a9007a0644bae900c8323048c02181908423043421481cc821b009400c810d041b3d848ab820783a6433a086c1cd004a00640868207041a0844369420d9fa235f48a84207889210240218123041a1a243698cb3116a236c103825f2191083609180430812390c7b3913b22a2097cb9f90b904aa503c40496cb032240b2086c019032a083408694b5042322d446d90cd1afa3eb2106c019032a11243098d75296a32cc45a880b040e006c06b8ccf03660222103cf3f2172074c85241958d121a6c8ad4191ae765aec0ca81912ead0736055802521f207347ae81f9a196074e14284590c06236c4d488170435073600c9146821b52c48ad8fd1021a45420d9c1b3222e055481241b382da2e9a086c69b297501de87c91711eb900e69e88088805f5734a7a88ca804b00940099100804b00e40538025002643ec0178039021a441487c9061052e3d2c03b8185036606bc80684d3085222b4bcb91031372512a0d9cf4b030a10a445681b3220642a40ded35b217906ce4568041050e097a012c039014e00bc009810d052e13ac2a784c921f23d2c03b802503271624881410d815a00e2054c571238500e60098edf005e004c05481b300720432012c67b004904362248409015e01fc02a80fb20c243dc0c98469021a22d487d880b010a503c7da90a9008608540cfd0bd1b7a40320c9c68d03261612086c449268900e601781b30152004c8828edf1c0200e42a583dd0ee21fdc2c981a3005255cc1dd80ab00b61bc4086891308010436021812303c20ecc0cf93d7021a50f20cfc8810e465aec92e4039833e02ac01c419fa1f635f47da403988920eec87d8f4b099200e4806974902ae50cc0cf40398246010c700953f00720b3cb5d975f22065e5c1b9820c8367004c87c41a3883e10ac65740a98026441401790f9015243c42048edf20c243dcb98880b116a067ea5a97970d1a064e45690fe81a31c3c20240a981563b7c87c840921ee02a42a590f11e960a2c806840f21fe22b4bcb8cb904f2518c06840a99dbe43c405490fa81a3073412f40a9899206f201cc0bd0086048caa4953e802700bc0d9801322c200e405480ad20fe451420491392ada42dc8698175081244e422480a71eca0614140935b27be457c12580d0815300bc0d9801322c200e40549145081244e401c817520fe44741de844921a623640c3c0a71ec902a688e81872056434c28180a91ec9061e1289160807345142248eff081244e40c3819320fe00e4815814902ea53e201cceff081244e40ba8081081244e42248e3f296a32cc45a90b710164f8c0438fcf0072016c10a4193a28a3bfc204913921a605d48a2885b05021f14a5a4187a28a3bfc2049139223a061c83f83bd02c20224407880b109622d4add94b50da6061434d915f2a063d920c3c54b228a09dc2049139197205d6344869b22be0346456915880b31b7c14a8cea804b2b24a254015933e23cc40a814080270054053802503660054ab680ad00261a54017844900b203dc06894b51176213c0ba821d19b2430caf9900482eb22ec427861b1bfe3d42068cf391fde134c108905480b3004c0d98015015a0094ab6802f08920b7ca2481731176213c02c86d91ea23364861407b89ba10fc57785090ed61f8a02ccf3919b2415200ac025002600bc22481b3081201640689449116622bc057801500f63bd475281871d7901ee2048449289222d44058045011215fc16a80f3291e01ea07ed0552876401203dc4ef2876408200ac40901f6015403f8449289222d442f92bf06a2011434a84eb042a03f46c98d8f1da6529c90686e102563c04377801503d201ea095c409124a3bd203dc44900f64a0c28640fd82561124a2488b510be4afc40583510d2a13ac65393e3000a001c7d694a7241a) (q (ReplayFast.packedGroup 6 0x54e01d8ca6828306740228141115a097c0a981231fa200ec323419d83aa067445680ab03c31a7479f8f6703bf112c65941d58d3a0754456815303bb018c85c41d588121a7403190ac826b00a409a8029039f11342b980be833b10240cdc0ab1eb5065e65990a4828311340498409013504d620780ab1ec500a687c80ad228a073c77b801900521d343a386930f5a44fc86581d30ae62d348a384572262450445685472ce2450c80f87151aad00a60148018813304b416a887b04b6438a014c6930271006e8988b4d21950066056802900323c0c00b80ab1ed244148b181d321ad006604c801b0052184c6ba8019077604d42144099803200a400d86131aea050409a891f028200a400b801b0132006209ac05b08b6258c2a481348133016c22d89630a92184c6ba80ab16121004252849f013225140c8c17303a602fa0b9c40f22b5050600d84091dea006c01480ab0812005c89d8f5b027710240814137850a1a24a0791db1012091440a8073009a4712081c1d3219100a60819101020600a400d80191dbe44140558f4b026e0eec02d845b12c61524700813b085250f458484a50b3e271416e874727c62044b4d910282773ef46158faa826f16241dd410189060402081c01b003204ec0818e610812453c89c916100b6116c26b94d90a8e38fc207840108064564252849f0321040e00d80ab026e102489e8f0302063da209bc0190a92006c34a813b0156102409b8ef91dea3a0426b805b08b653642078efd115a100c7809513050a33aa09bc01b081200642a4813b005202ac0a084d702e6016c22d94d9026e3ca46d493e3102215042078f63287a22b420184a5032e3d9a0c8c59f0b3206420ccc40f1f9904de22685730d2a04dc7d64173815605ca0a0c4091f9644cc7168e2b1ebe4f8c4088809081e267c4798815229a05044569150832f167c0f64191938a08c464e91f282e73d6c226809a827700a400d80190276458427594e1091a10242a4913902ea351a09dc029003602ac09d8f030d2a3f4c09b8f68827700a400c854909d6123400d86950156351c2418172826f00ec65e4029803200a4882801b026e048c2a483dd03c206740cc96891c020eec22d93d7085104de09b80190052006c88283bb00b6116c4b18e0121f6135ca6c840f032e43fa09bc029220200a400c8e8d2f8a3b7c8788089101e473c444900c8053006c014916101563c0c7b4844d1665040e2218153115a458a014c01b0206006409b813b0a920f74b4494ef024607840ce8db50332116c9eb805b008600a48a7413b827615241ee968902460784b6e819d1b6a066422d93d700b6010c0148ef8827704ec2a483dd2d12048c0f0819d1b6a066422d93d700b6010c0c88029aae600a48d8807283231524b44812303c206746da819908b64f5c4a0413b881202ac7ad81230a920f740f0817708121134a1a88f3226607543b887f70f0e3db489d41378032040c00d813b09d6048c2a483dd03c20674b448db5026e53ba09dc4eb0032048c2a4810307ba07840ce96891b6a006c09d81372db904ee27580190246152408183dd03c20674b448db5027604de02d845b026e233c3fc413b80361a5400c854908123a34810815717b9040e09d916102763c0c09d912100361a5400c80ab1d1a040c40588b50ab63da209dc01b015604ec775911d1ea211342b990c28277006c00c813b1dfe102489c81230086064412f94d68323102489c8e8d04f240ac0ba8155170904ee00c801b0d2a15240ef40cf889a15ca013c401004e033a00dc0ad003643e209ad43d026a2c2200dc01b1ded04de22d8043024607840cc93d7110203bc3788922826b129424f80998b320262065c01700f102662cf89c507d60b7200dc01b002e02ac7ae807983f2451a00dd0f900363bda01cc0791d1a04ea00dd149026e006c8c380ab0269006e0e78019026e006c22d85490132032c8a381d30672091401c8c831f620436021896c807300e4086881127c5032e1ee8549011220442a088f30196451a04cd115033605540b381dd0cfa17ec1428459032202640008087151620441b195a283bb41047468fe08337152404488110a82267c47991470cfa0a14a228f6d03ba0aa20cbc319287905b68c592b2821b3a347f081d31f61032ea2296851ed900e640088f31312138c0cb83310a7e46b43c38f6d21cd006e05580cb041a445400d8f5d07ba15240558039190605b43b887f70f0e3f2409194c302ee043422c8f6d11e650d20b6d1790336459200dc54929a6138c0cb93810036068c29d403987ba1524044816d033600e48bc817709ae068cab994c32ad214ea106c20d02aa059c8118e8d1f910836055808910122054103416d9012205440888f3133e05b2065c0ab01960874106816902ae1bac796421d87ba1524106816902ae0874820819b206108764c48e8d06620972106c0ab041a19f4086420d852a04342b88b98840f451c03b913082db45ac7238e4b0281032e055911502da032c0444137a28a04dc00c820707ba48043b8913e840f02ac7ae91150032481c103881128a6408a103c8010032481c10341d5808610c209bc019015604dc45681d507ba48043a391451eba450c34781398272432a0eac019026e22b402d92070f2e152437d8461222a0754730903f23be12941ba89c504ee0b2c87290890666) (ReplayFast.packedGroup 6 0xe1c98184db09b2565c3fa870b2979013e1358779190d00aeab983dd0ee20262014c0ad003202740148ecb015602b46c78d931dee3b4c1fb867503723a04226828100563bf44568f010c06542c5cb802326b60fcc397886123a6163c116839f009e0914124885310d22c2443f8883021a0aa422d889d11be3a4477d859500da5cbca0e402b9d020a040f28ef7049614dc5e485e1002e3c02014c0ab013a0064014802b00a23d0c79f80ff1ecd014600c809d005200ac36f8675089a07fa015c675002e22b42f080bf0bfa033c7b191a51e7d00a604e80190cea06e486590af1c46389c0148f5d115a32141409147048a0924301927b08b2026c015935b2612043442f80a90d520e7c7e488ef009e01448a4814f1e9e5d32081c42b23fe50f207fd50b01db2004668409d815a5b8400c80ab013a102406bd0c91eb611342b981d30bc2005c89d409d9eba44c486590af007a0c0a014cf5d0052450a04dc5e1002a503a04cc45d00b6477c584806f2a3646c47878912805b02b40164035881244ca016c0ab006a3be47af802d22a2074c866402d805a00d47af844d1df2006400b820f0bc100d60168409003219d401a8e811dea113404c8f01050a026c04e86a91e0620a445c806911e63bec22d8b09019b163c065d5c11da502760168035123d026e7808285089a102477a86751dfe026c77d845b1612163c185846881371134a5a84c9045622ca04cc02d025600d601680190cea026c01a8f67013a112c2048f5b003219d40218123128a097c6598f3e806b026c0168019006a19d404c81d302023eb204cc1011fa100d6065809b005a006433a80430246026435480ed04be00d48b18137217500d62268829006a050406640998246010c01680190cea00e4076805b0132333c06b81b302e63ecca6a4099881e0262076c409020644ea065c02d089a026c00c86750bc21ab40658cbd007608a47e840cb8cea010c09180cb021a097c122833903b9032e204913b1c36387c1049135002a3a340f7409b805a102404d85b51eb502760808f288137006400b85e1005a1024226809d115a026a04ec019002e17840e7802c8133018c85a408da6660b1c076402d815a00b203bd62f0f4e29ca016c0ab1dee3d740658f5d1dee44fc00c802d0cea45143a6813880b3116c58440398d66005c358402d803219d48a4913f005a16bc35486a7228a451c05585fb1dee389c7118f5d14de074c40991150ac60054a079227215e02647e4401590220054404402d81563bdc7ae80cb1eba450c77b913f2292006433a86ad228a00b40228039222a01647e492271afa20448a0880108c215243cb9207039a408c89884cd1266016c0bb853f0a7a10dc43280372196078c9d7405987ba44fc09180d7025a408c86580b102ae027494a914102ee53f201cd13f0cea1d4c09c402d9eba3bdc014c879215d006601c8029002e006401680ab00ee151c87c80ff00b101de05680391dbe01dc01480190072005c07f8029002e0064055808d052a01dc01c910321f642f436f844b11e204043018a37116a3ed432480d72019023601c8edf00ee00a400c8039002e03fc01c8019005200b403b8017220643ec854844b020200f4ac88fb502ae1aea03bd0f9007300a400b8019005a02ac01c869d00ee151c02c4077815a006401c8077005202ac00b808d026a3a0476984b911e104d600c8029002e00b40558077007204d4046819d1e86236c45a88f0833b074c866844b0d3a52ec47888b51166202c40a91c5000238f41054135811a04d4765868b11e104d605581e10d3a143c066806321610336225869d100623c4a5d88b5116621dc4058815043638f2046c0ab006a3c04022869d22a204047e8812304be05ca01cc07700b600a400c802d08b6258c05580170f5a02343438039015a10f4abd854709ae0a542b88a350f9a10ec3058447093e033402292ad0b2d03361388c8e807302b40148019005a02ac04681351dee3d7401480ab0ae2006434387ad03a600e40ce8bff04b603320cec26b002e1eb4157829521c61c5467c4039a22a00e41df816791ca022209ac08d0156059c7a081351d09059e03b8019005202340ce8ecd0d0e00b422d8b090b1e11645cb8ed6811b0234014407780ee0eec03b90f8827700ec0b391d480ef00a400b8019005a01dc0f6869d015a55ec055840902763a0c7ba8f53077e049c7a2413b881202b40ea813b1de907b600c8029005a01dcabd9115077e02b4055801703da3a147c08687024e3d1a0f6c019005200b403b957b222a0efc046868722620a14a8b917080ef01dc05584091eb600a400b8019005a01dc20480ad1dea10240ea81d303da436c22684090d3a52ec7d741ed83aa074c2048e8d21b6102447888b51166202c40a91c5000238f481041d5881244ea03bc0ab1eba00a405681d51dee02ac04681d321be44c403b88351f91075601480ad003200b400b8e8d033a3c4c7828f191d5245c4266881f07963b5a0cec0cb005104d6a0788111002542c7a340a5807a503c7749436805302b40529101014a00a476f8429026a102487b88ad2206066e61590bc826b02ac7a540a58052029477f84092272535c05588ad1eca457c14287c50da502960148135015602920a0c28500d104d60148019081204d40ce80450282066c45680ab04be3d9c091844b1e52))) (q (ReplayFast.packedGroup 6 0x1044222844b089202dca5086e1227644d41a8856902863f1c9e390210292242489e86a70f2e09d48648cc903ca4eb41ce942128ce1ca449481c509e5050e02a840902b6045c0809331121200d40bb88a5227904b600c904f09de251ca0788ad10164204065c8b50da502661dd805b0196380400480990032418421488ad2206560c22594ad0b1e167c45a88b9101623cc042964d1f6a09ec73f82cd033d048e0408214813302647a540cba1520024204940f101622d487b94ad03250266049800900d3020c0fc4023842a430a004c0cb03c2064400c81230012008c09688ad014e02647b08f430bfa3ce4a5a94a5116a4afc90686e1044e17f445a885f05624afc90688b911e6267c14197850dde58943828069099213442678218825b008c0f7819080470644096800983c2002400c80cb02460644049816f081206740a781ff0046050c4568146829f066c111814319b2016c111844d21d6053c234911911720124479841f161a05620a1c409028506760b780090196048c0c8804103c255b40ec8201039e0614a5a8cd91176213c0ce88ad04be431c0898202833b33640c28409012600640ce95f1122a3ebc16f9006839f0804ab684092232073c86e88ad21d9080600c81ff89de22b466c905a83b30644004956d02de11340658123050a07fc111911906d6267c0ec41ff82de032c091819b8032066c83d41fb887e557a0cdc44d033505be0fd840903c2032c09190fd21ee0614a5a88ad1166440c40a839321790026004819103c207fc204822702dd07fe0658191024600240ff8201296a22d442f82052a161c0a102c0a71e7d08060538f6083ff0644004812d814e3d2a007d0ad115a42e2004c0090126032c09181e10812003c011c185296a22cc40a8beb0dbe22b412790f6801f00640f084ef115a42040f0801909de22b400480cb0246113400c905520c2413c096800f004507ee00c90608013032c09181e1089a006471890fd20f6102489a88ad22ae0a14498800908d106460f080cb1df611240918edf296a102445c88b31dea23cc4568f0103223a04066c0cd2b0507d6134809c83df1024053824e829f1a540a740cb83c207bc0fa80a708121a5477a88ad1e02560c22594ad0b1e22e447980ca83eb07bc0538ede83df07d434a81f903de016c22d88ad0806163c0fd8227089652b445c88f32b821c0a0fdc44d19b2512445c88f302b243520fcc019015d07d620490f700b6116c45684032206163ca5688b911e607d20f7c409049d07b600c894683c3247c0538429081e32a20e7c69505020dac0e7886883b71b7c1b541d9917251220ead27b2179073e40a91d327b2520a0e6c0ad2db902fe2418117017d06ce0b183bd20d65432087c019004a1eb4087413f8da622e4479868908960a0cae094a70b6e04fa0d2c15f1166205408b848303661bf400081a48367057c4598815116a208408b8483037e1bf400581a5a38a43c20d1c68921ed06762f490f0833752d445c88b311e6064640a820082af0a0412191b4826304c4646414fa44605944164141995644d2026c689089a2e5c02683f282634dfc64f40df81be04c209fc6892c121b4a098c44b0d1236da026c04d1619028e9a080a280470a0c11d80230a264d6a006c33302f61ce440b93eb001a002c09882668273035ca3d41378e2e55ba097c70d025d04d60a5817b27d62d2c40b412da10241541f9904e8257117c03f85a1093e523a068c71101a1030e47886850185048e33a86910049040e0ab84cd00ea040a06bc81501ad0486405882f2c164fea086c1a50e125192081c6030666105cac640d7830a035c05440ff8c061faa07ac8150512548c9c740d78c8a2faa067c4490c9902fea96882701a902ae27185a481531324ba8409b85aa09acace809b164a5da4acd833f0eea0e2204ec2d50fa2234a04dc2d50b8d00c6134804105aa39f410f803100e203aa03cc2d5061e479c9cf94c72b420c12036d3b50919019633e946b050a23ac27b836a80a31eb43538024809f01540d296fd057e1d6c9b3402d88b62c2402d8956805305940c289372f01006e125856b007e4aec94e81fa802b00549f14019815602b400d80190052005c87c8f4b089a19d476f8469116a22cc40588150dbe46e2014c0ad00364404014802d115a440c87c8f4b03363b7a016c01b052d00ae12d80f48053006c21490f8803702ac014802d015a0064015801b0812013c06b8ef4809f011400c8253115a097c04d82950242076c0ec806500da1c3c2ef85d9009d006e0568ef71eba01e47ae80ad1dee00ac00c8017115a006c2f0402b80560144056891e80a300ac01680190072152c014809d0d5a10f4028876d0dbe557c0c88f431ea23cc40aa966d24e102760158019002e17840e78944805702b477b8f5d00f202747ae802d003200e42a5802b0032005c2f080ad1dee00e433a9115219604fc2b9881108ae514c8a092072045027600c809d1eba44c422991430cea081c8a3881d0b22598c865409d9eba44c422980ad1dee006400b82050bc1013e02791aa80a3005c028409b84b6011412f81db024201b42ec810d015a591410f8277087a18ac79985070206142204cc4490421013e04c86af087a013a04cc771034655cc3fa943d0f3647fa036c05b16125a5418d8f7680a310f43b6854b04a609acabd94b3195e) (q (ReplayFast.packedGroup 6 0x8c007844d0126000400b8f0108d2010445c971f133e076c88f404d8046000400b81dc804f017400040238046018c02780238046003c013804d089a11a425c8223219d013622690fb027243f2013c023004e017c026800f00e6016c22d8041089a0004201858f172e43346b18469200a5c7c01681a51f5901ce204844d219212e4234404dadba3b4c22d804c80bf113423488b510be0752013c00f089a000476590a9008211a445c971f133e126a011c02300c6013c011c00f0372024c000801700be01cc013802300ea0104b5b82950dbe01dc1f282990aa6338203bc213085a10ac00080170dbe0a5402096b700fa016c21e86a90eda124c2bd85750a1601dc051920909224cf406281f1006d01de07b81af180d01d676f82231df5008e02d80d1000210f422680930c2635d400b84d708b60a5436f943d0806129424f858f0b324e5c011807d00825adc21d85bd006e04dc3b993d5018e54c430f818b26da335c67d8b9906ca430a013c001004e103c77e90ff22a60104b5b82852f021c9c88d402780e6024c0008017052a1b7c48f81b900020104b5b802700720f9414c8ce4804f00043098d7500b6116c4b1843d09ae01f421d813700825adc00b854500f6009a039c409089a000477a90f700825adc1429113077a03e4a8c8fc702f6028c810405f801e102422680011d9642b485480412d6e42ac11190b308b6429458496250b1e21a446495c0809f003c204844d215a11a445a88b3101602147d3804f2162358c06b8fff005a42ca027c8b3102a003c852839302ee05ec9278ffe801f0064007844d0002005c840904f01fe4152007c0190002005c840800f00321a24830400f801e0064027844d0002005c840907920f652d445980f520a9013e000805f00825adc007801909de016c22680172102413c83d906120d2013c82a858f0a064d6c2028fef02ee5c0a02fc0191d79003e226800f08b6016c201858f0032013e00080172102413c82a8b9720c1008e00080171d963b4c9b68f00801f0734277400b80b6116c4b1807d008a2f0c05e84e3273e068409e400984d200c48fb809c8003002400780011dfe102489c800b1eca103c8ac88ad22be037c869400b8012003c0008eff081244e40ba844d08d222d4459880b10be205439690d2800300240c38009001e102489c8175089a11a4004800f003241fc204913902ea178445a88b31176208440a884f009e358c815800122be11740059155030a132411f80a8801713ac004800f003241fc0118409227205d42f084e300da002c88e959d1f9e53840af8bd08017533436c817717863f3a000c009001e006483f8409227205d46b1902b04464ec48e2915502ee00040058bc3037e3f3a027c009001e006483f8023081244e40ba85e10522453cab6911d021e062436c845b2056069c7e740238012061c2268009001e006483f90b7081244e40ba805b081e4564456915f0446455422d84030b1e2e5c869400fa202002604c801909e20024204869500d201fc02a80fb001e0114052802304b601d402f845f115a097ca1e9583022604142cf80731fa24f5c03b8811101e202c2a08801109622d4a5a846922ae104c0d5861721aa013c8ee8563205a09ec37993ad223e078c9094077808a5cc4a1d9511223e40b410a915080e7044c00c80c9266204a40bb82eb0526477202fc07504b60294022840901f6015403f801909e21a5489d805f00ee3f1c05b880b116a52d489a95db00e639fc9a840b7808a102405b407788ca102434a803b010a0504408880f133e212c0a1407580ee054c22f943d008a097c08280df0bf6112c20480fb003213c403a94ad194e22d4003880b1152131c7d693d7273e03f203bc409018252b2011c009013201a4007802300aa102407d96e902020064278869500ee202c45a94b5081e05cc7e69153291e0dd473f95db2cf501de004809900d201fc02a840901f6003c05296e90046011400c84f101065cc4a1d9511025a01dc09f95c7042a0afc08f812522a207ac9c482cc827f50ec64c4077803213c4022807f223e404c88b8277278e493c18780771d8104b60cc8101814a5ba422f814e816f5cc4a1d95112226408410a80348047002404c8069001e0294022840901f6015403f80190d2a112c9a28153016e037ca5688b510165cc47d680fd0046433205bc409226e04fc86440a5803213bc0f688ad210201be06f9054801f002404c840900d203ec02a801909e21a5409680b700de22b4ac1859f028e003ca078811101e32cc052899f1002212ca58874702023f4449f938323ba435413d95ee8203117ca1e84a52b06167c4568055003213c40ad8117020253dc48481cb22a205dc8b183b723ba4acc2a283fd05b9054e225815280df02dc004809900d204b40a381590012026420480fb00aa00642788695081e42d47e6915b281e32cc0528043102211243a3899f22a6576ca47958306ea1294182812500e60914195832523b60aac13d83c523ba4574292806e82b3051c004809900d202dc22f812d029f1a54042880b116a52d4042880f109620444cf815b00aa0404a7b840f121205dc2218173229a22948a94147816e002404c806901be112c04c8695032e002205bc009013201a4096805508121a5404190ad2dd2386c70f940f1022203c65980a50a82267c400884b239e) (ReplayFast.packedGroup 6 0x4871405f80024592027c0011c99013600090ae806b0004828402f80023ea2013c027005b000483b4027815a008e0008ef6801f000489f4007a1960006007804d0812009c0118035000e000400b910322764544ac18599005e3f44021802d29e215f412d825f0f72044c0d9911e805b001c01a80550002005c011800f009a102489d802f1fa224fcac1859f0b32523c22f802722a2440c08e86131aea129424f938327ae4774a88957107520e8c130880f2dfa458c8e7902d0d5220fcadb87190e8e1b5c997802c805f001c00080170046003c0268409227600d4ac1859f004e454401d8085289a045c05f880d098e4cc4816882302ee06fc058804e804f00d40038001002e008c00784092276523c24b95830b3e047402a804d0c2635d401394b122ae017c7e8893f2bda40b40a4802e80bf00d40038001002e008c00784092276523c01387a722ae0134ac1859f19c6045c816933109ba05dc027d1dd2bd60512013c0070002005c0118409227600d4ac18599291e117c08e807f087a184c6ba84d70f9a127c36b802726923f42013c4d7000200d40268007002e008c013800f081244ecac1859f08be056c0428117101e4cc44258177039647741e2829322c61514bbb404d8032008c0888000801f10240118007001e000400b8f01044e44ea01ac0230002005c0078f66804f008c013402d89c21d12011c04f006a008c225805f005a1a2406f86d3196622d4011880b010a001c00090a51f5a15f412d87b900e900b6011805f009e001c01a948f092e560c2cf859900aa0344016844b0002184c6ba801721f6058c85e806321fa1e9c0618d7d220a3ed402194f10afa096c12f804d0f72044c8789713020605dc806876123b9018e02790bd0c06017c00380352b06167c2cc948f00aa034400086131aea018c252849f0cea1a1488280692152096c7fb804d0e361b5c9979383060a1d7c3c984e10e8a0ea48ee4069809e42f4301802d21f6017c00380352b06167c02a80d1004600043098d75007a01a49fd893f10224e0c40096c123b901a6016804f21f6017c011803d27f6203c8e7880d117a058c1888007006a523c24b85af0002184c7da835f058247f408b84f9098a1b9435f403587761a24011801909de00b4225934500690136003825b00021aa438c8ff6805b013c011844b005a180c0268069291e037c24b806f215200f404388111012202c40088af116a4aeca5a827b0c9614748ee406f8002008c016804f00be013403480df018644143b680070d52523c24b95830b3e102407d80190896184c6ba804504b6097c2998ff7020a43c438d8161025257b4044939d201901a6011840921ee068c07294b4809b00b4301804f0046017c20480fb00fe001c00086131aea013422f9583291e037c2cc90fd0256129424f85bd0ee6018c33a8685220a1c642a281d080c7013c00395830b3e163c011840901f6015422580010c2635d423488b51172202c47980850ca63ed413d893f2ba501360168023081243dc46d80ca805b008c02f8409009e112c0038001005a42f48648689296a030c65988b521ae429403a876d11ad00b6011844b005a013485e402d809e001c011805f08124324a47845f01f6000421e807f0c2635d485e90cf214a04ac3e6849f008a096c36988b5005a01d202fc04f0032008c830806f09dd01761e28126809f01a4011404d8d1232ca011c023014e008c2258edf0d1211a4204804e805b09ac41940238896003c74080230d12006479c84691172267c026805e800f001c016404d91ce0002011c00f1e95001e2148689089600043098d7500ba020c2048063009a03ec03b8469116a202c886882f11b60214039802300ea022c1a88003000e43346f68df11f5a026c80281212a5a56dc977864902fa120423d920f0e6217fc35c407788520174204804d01f6015403f80630002184c6ba8073008a01dc45a880b11b601d4042826b0ef243247d6845f05aa2fc410a823d07120e2c44980390fde1b2c3a1859680ef1b4c21440759016236cb9890c280e701cc214805d0812013485680df214901ce214805d0d12077a031c05d0852006400784ef00de3ce202fcf512c4a3d0a02ec00f123e029c4a2404f9dea22e447980cc809b003c4a2402d8002005c0b94023837200043098d7502c605845b98bd71c5e026c88b400f8126006405780012682003c011809303720422011c02d0002005c780802d0002005c0279151001e024c01186752172440c0ca87bd009a455c0c2844d00ba3f449fe911f299a059442388b7115e12c4067405d889a120c3ed404f801e000400b802d0126008c33a90b9220606543de804d22ae06142208041081244ecb5b876d223e435436f82130172140c5f58563205a205c0519531104221440858fd0809b000400b84092276016c220807d1c86440c3098d7508b650f420187cd21aa1b7c24f859924ee0794bbc86d704de1c643b4911f0bee39e41de82450bf2060c151402d80ba013c01186890d0a44140268681001e102400086131aea005c3a490a91c06068c87f8edf08b61104a1e90bd093e5de4137935b24f643c40bd886102ca4034411802d0db63ed2026c04d00bb008c344800f215243f40c281bc809f008c344844d215203fc85e404d800210f401186890d0a44142a2876d0235008e0268023004e)))) (q (q (ReplayFast.packedGroup 6 0x2d445c088990a5645bc3388b8a809305340fa825b08f25764a9681130385011e4568020808309a402680c90ab2001a004c0df0016004c00d80cb0012010407b40098196037c04980af001e011c04c800907d2030c0a693650099011e13480c30d1e001c026856b04961e32020c00f0073026444488c103110086117806e802b037c0498013001601cc2a781af00362d5c00a810900a22cfc1e28077029a035c0558068802b22b42e2804329ca12a4079846b1102305425e8c1e8017006c021801301be024c04080bd00421184271935317864f349cf81a1001600e402085551d9e005474e8047011e01240929677079a4ccc07597691dba0f942c5931f0a72593c0984049a4da17ac098404797860684271939f08c23b3c74e937d017a0204021804901220f341b9830511d2167476e88370bea157c29c4041978611843cb86a70082109407440418d4e1e5c5e181a109c64e7c05e8081008601241e6818d060a17acb464039a79a0424005c0bd00b622b400582bf007210942719397044a08e4020403988c2016c4b184e3273e2f0c05e8049079a0282010c0130036037c049854f26a600e40108b3f078a0424023842323ce09649cf8c5d272649b441b95631a5a34c425d8b36808f024c01080390a9e02f40218091008e10ac21a84e509ce0234253812500b22a040278c13030a031a02cd26d020e4bb406e82370cdd008601c8020809f0dbcbce403980b60afc01c91e704b24e7cbb4806d031e06d201cc05b017a010c27286050119004e00d804301be024c9a9807d087e004c01c846109ae1df42d485f900f2013c0d68b3f078a01dc0bd80591bce5924033407780ee01bc03d86930ff9019e21f807d09fa3824b0d86f901dd01661e2843f00fa010c0898067039216cc424884709fa4afc40a93bd01ca1a4c4d2404f81263fd4b8e8059066203e40279291013901e626b84b6807310fc00d956f01be024c16f8073035e00842a98b3f078a304c1be85070a1227ac293816a804301440844013a6a610fc00d956f00fa010cb96845d00b6258c00984d70efa16a427e860f26ea586c36b86f50ece1be413995f501dd004e049801b26a65cb422e805b12c60164456956f01be01cc0d780210aa600e40818013078a304c60f8c1d06fa1eec610402180364d4c06f87ad0026010c03c8de701265cb422e805b12c601640d78073115a10fcab7807d010603cc3d384a900420bbc17f9736810711744b1840728e6196459a8ebf091203bc44082d90dc603dc0a5809880f3016c22e843f00fa047c58491df0cb212a426c8b3480b310fc03e8ff505be48ec02484e3068613f200dc0bf00b2006c08b80df01261234007815f0906216404c800716320a04b6a8b8f25022acca1740598036024c063800f030a0162020d2811566051200dc0cb01be4d4c03e843f008211842d4801b0212020c0648007252204142288000803717e44568b090186001c32c866528e20a0400d804d173255b40ae80f68083037c9a9804101a2031c06480e708ae126406188d100a202642a9807881a322b40684083915a020c082c0c9000e031414087d481a3031c061947108ae0614003828111b24f7c1de824b01ee55b402640ab8d264b8a04ac011037d020e2a281bb15dd01e69ea81fb15de1bdc1a3975f0921019600680a880bf1d44091939680b3153c05f848d022e120c59d81a91829012623080aa805348dc044402781a222b402f400d801a043a00ac0bd00da57e42e3828d060a3cac0f58234801b024c00680cb0236020c024800f2682009a006c049001e037c01480bf019e033400a80230bf60a1422c864301260164ab6829501ee0ef4085800c8093037c01480bf050a190c04984eb02be120c24693b28063058c1de81672a222044407899f109620aa014c0310126046c0418029001e2e54013402981be00c408d93fd01ee0ef4142802902ca0254063809917864d04003817726b60132018c0df050a190c049811b0106032cbcb8031001e009cab6810501ed00c605b80b901be019407b8059009209a40fa8031084601e423c856308b217ec33e8157023a01ea039c17b00e5048609a8068823b05340bd91f12a59018e03190b48237008c06f81d3000d002eb96800a80a3005c028411182aa2d22081d09b0205011e0408046821f00640164109922221ca081c8fd203e03ba013c0270212040a006c099001a001a084c04100b20422085c1b9022e057458a8b8d2bba41c2084c459009a032c00380df2d6e180c0f280f726b61b7410b800d02ee061406480c501325714063845b02d9016622c8643009a001cbcb80df172e15642c7935b0192061402c80c680e70614039410586d621a49ed800680c7542c03140d9822e0362006c14b0019040e4da802682030afc9278ff503d653a2000c0010e0d03fe00082ba81fb00047d040fb8002424207cc0011cc903de000911481eb000484c40e5800245a206fc00121f1035e000917681a300048ba40cf8002388a066c0011c4d032e00091448193000489840c780024502062c0012291030e0009142818300047ae40bf80023f2205cc0011c4902de0008e28815b00047f040a98002451a052c0012211028e0009062813b00046fc40998002408a03dc001201101de000903e80eb00048004073800240ea037c001206101a600090de80c7) (q (ReplayFast.packedGroup 6 0x14c04580271022203c2fe8171133e200442592bb018609ec6bd8033004e012423280df005a000c04f88ad003a03140dd8050805711e402493c7018e06dc0078ff5066203b401540338eae003a015c1e528625594015400186623fd4000402f80a20312015c027015100a6309801a8043509413280a90bfa009a00fc351000e02640009304801b009c05480cb002a0a9c1518683001a030a00ac02701520a0c003400d8afa0f141de80c50ef603da002c0a92f2e5894019802a8007012403f80550032013c010801708ca19ac065802d016e033406f8023005e02244088809101e267c400884b000a026400680bf008600740628015001e13343e3848108f6000c0bb817920ae001c13d953b275a078c0f381e90f020cd41839388800701240108017019601542328019005a037c0278023005e0224408899f101e212c00e80c5002a003c8e780050132133427a874b0f8e11ec240800d017e010c40491a910aa033406780290266071c0898119022a02c40088003077203c402582bd009a07dc0fe8569048d00763498908802b00840028099009e008c06f8019005a00bc044880f109620248d488111002005407b95f3000e031c7068110802b01240108019005a037c0278023005e001404c800d017e010c0448809235202dc33580552c0e580ca3f93890a8a415c063817726e24b6c014400d802e032c044880f109620344118809235220442a080cd019e00ec05a9229022e06fc06380d52946003c242847d018a1514452879702ee24d40e095e7083613541db80f70ee21fdc33a86a7121a18640a880c2800b013c0248021002e008c0658019005a00bc044880f10962034411881110020154006800f000a005405f801f04f64eb400340158092008400b804f0046037c0658019005a00bc044880d1046003400780052542031402a80070112203c42588111002150400b93ad04f6415c3e4817700360144014892d236a044c07b95c7002900160248019005a0154002801103c606fc15f80be801b013c0248021002e008c06f8019005a00bc044880f109602dc3358055001a02fc08b94a3018a007c13d8049002e008c01d80cb011220344118811100202dc33580070bfa4aec1318265009a00440f1833101a60af4022805506ee01fc01b80572712580400e82770ee20f6c1c2401fa0ae05dca7b400d80aa010c15f80bd249e59dcb0391bf003e5d6c080806b04ea0032017c04f0092008401180b7003200b4335846500aa01fc0b1815b0292058400780bf013203dc02182bf017a4f1cb03960306ee017c95495ed0bd6141cb6188630aa61f5c3394021800e008406f4025ace6036a010c019005a008400980a9018a1a1c02e40218026002400c87ad004a00bc065802d01525e5c46d8283024e212443588ef077a0f0c1dc82a701ee51fc2a28021018e16bc945822d006a013401e95ef235e021a01ac0cd019e006401681f32b3a093405f885702b653dc0c0887e805f0024012801300320c5445080f701fa00b400c802f077a075c0568283008a012402a88db024e2124435882a805f361401a808b101e212c36c802f261202b2012c0130012006402093a9004a00b404c814900a5009600c802d0026010400480a90132031c01c817f01ee478c01280be8083012400c805500fe032c01680a901325e5ca1d828302925724408880d23ae014c07b85411002208c1228045236e1bbc0158563000a078c16a8037008202fa029c04d261202a201ac03501e9004e027802280130024009404f814e012600480c08083045c9c5403385aa03da012c43d11261de466540218d5a0092009c0c1001e037c0538019002600b405f80a9004600ec9f18811101a20044118007012a240a009c02d0026008406580a9000e0a0c0198099278e031c22a84c91ad654440184033800e02a4021814d0062010416a802b8112011c408401381be00c4054804f005a014c26480c70996133402a8613005601240f980990f9209ec05f80070186120c08b82a511b61a0c35f801310d600cc154404980a613340b18d850092022c3e4881104f62004031868315fe0132015c021009e014c26480c708c603fc26380b700fe016413580450056096c2be8f8f081a317c9c1855526ce14fc9d1812e80b301040164049809201ea029d44d017d013e010802d27fa008c05480b702c6010c03f80550b66010416a809b17fe030c00380990d060a0c1529511024e031440483b70ede54ec198859a8083058c0204049a61201d201ad309006900e606380072b9e0262010c0210063029c0114021804200c40518fb5007602146be944d101a02942668823021a4032018c0f701f60224407884b004200b436c80be8043037c07b80fb01122044400803100aa02a40038039120600840f182be806303dc07d8043005a0184044880f109624b40bb91dd04f600c2023c2830cfa15044cf8801236e0a9c4818563199901060269309000d00e61419481000659e2015c57d0055009e00b80ca803719d43498024802b030c2b5804c802705a4241970b244d002600c802d00ca005c004400d96f62dd4038829b16b9002e34792928013003405480130036037c049800b002a02bc00485af0196010407b8039004e4094229805302410106456800d06a20104007804702f605342668049009a03242ac8453012e) (ReplayFast.packedGroup 4 0x56c0bb905e803701241bb95db2ec20264b7880c6802f000c23c802b004e002c05f802d009e008c0ad803b002e4f8c4068823000e0d4400d8f6f0092002c0278023004e02fc9f188111002004405a93ad013209ec418401b8bfa012406f93e3101a208c40888010076056c026804500aa01fc06680cf016e02e47b780b1002202d4059803726c24eb404c81eb072a09ec18287c9060e006c13e8bf91515002e02480310092000c23c802d0016003c0db80c7120e13349e3809880170124015804d008a0154016801d1022002c003401d816e50ec044809902c2048c07b400b804e17f405c80b70006121c2448e09009200ac026804500aa119403f802d1002002cb3080370dae3afc0f1843b28624eb42808331000209ec0178ff50e8a0b546bd83b32b4206c2005c99f0a8202e405b84870912382402480df004e0154232807f0162038c05d80bd01320524a1d8809101e46a4425965d003a031c06285a90376576c54996010186002c4ad402facc200dc36b81e310320a82015c1f3000611e40168049000e079406f802b017e00fc027802302b6014c04580271022203440781711002208c42580c3275a09ec6bd817700aa045c06f804901aa070404c83c50f9200ba015c04f000e037c0f281f3000611e40168049004600f401580990292))) (q (ReplayFast.packedGroup 3 0x1c004800126be5092008c02d01be00ac0268045001602a4001847902b600ec00b8613002a004407b83bd0276022c3418811101a030c40088230afa096c003860301b2098a008c61308f209ac00380df002a00ec0ad80450c06022c408880d133e2004411800d04c6091400881e30049005e01d802d02b6037c015804d008a002c054800308f2032c9f18811101a20044118007008e240c15e95e0801700b4024802700aa037c00580bf009e008c0ad93e300762044400801b002e03dc1de802f1af6001c13d801f02ce00840148331285d00be016804901be015400580bf009e008c00d801701ee0ef49f1880f1096) (q (ReplayFast.packedGroup 1 0x37c0228055015201fc003860305060024408899f1002098c0f182bf01c202640a4800501960034122888e8013544400e800e800303dc0b080df0152) (ReplayFast.packedGroup 0 0xc8013001600ac0268003005a004405f80010092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39963 : (runProg 6 (evenMask 217) (s39963,get4 s39963 0) p39963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h48 h68 h72 h78 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R Z7312 u104 104),(R u1 Z3 1)⟩,⟨Z910,(R Z4324 u22 22),Z910,Z910⟩,⟨(R Z1813 u100 100),(R (R Z5215 u22 22) u48 48),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u37 Z2714 37),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3574,(R (R Z7451 u34 34) u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1151,Z4530,Z1151,Z1151⟩,⟨(R u44 Z2129 44),Z5412,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2865,(R (R Z6891 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z544 91),Z3837,(R (R (R Z7649 u34 34) u88 88) u98 98),(R u91 Z544 91)⟩,⟨(R u91 Z1391 91),Z4716,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2372,Z5594,Z2372,Z2372⟩,⟨Z2998,(R (R Z6999 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z731,(R Z4160 u78 78),(R Z7810 u104 104),Z731⟩,⟨(R Z1547 u78 78),(R (R (R Z5095 u22 22) u48 48) u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2585,Z6046,Z2585,Z2585⟩,⟨Z3208,(R Z7150 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3413,(R (R Z7353 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z932,Z4372,Z932,Z932⟩,⟨(R u101 Z1890 101),(R Z5296 u48 48),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2788,(R (R Z6536 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z334 72),Z3616,Z7479,(R u72 Z334 72)⟩,⟨Z1219,Z4605,Z1219,Z1219⟩,⟨Z2209,(R Z5460 u22 22),Z2209,Z2209⟩,⟨Z2884,(R Z6920 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u68 Z596 68),Z3877,(R (R Z7696 u34 34) u98 98),(R u68 Z596 68)⟩,⟨(R u91 Z1423 91),(R Z4945 u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,(R Z5690 u48 48),Z2411,Z2411⟩,⟨(R Z3101 u108 108),Z7025,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z763,Z4198,Z763,Z763⟩,⟨(R u91 Z1580 91),(R Z5116 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,Z6098,Z2632,Z2632⟩,⟨Z3257,(R Z7194 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3460,(R Z7375 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z982 91),Z4422,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1941 101),(R Z5333 u48 48),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2805,(R (R Z6562 u34 34) u98 98),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z443 65),Z3743,(R (R Z7572 u85 85) u88 88),(R u65 Z443 65)⟩,⟨Z1324,(R Z4650 u48 48),Z1324,Z1324⟩,⟨(R u44 Z2239 44),(R Z5494 u22 22),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2933 121),(R Z6938 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z668 u78 78),Z4060,(R (R (R Z7743 u34 34) u98 98) u104 104),(R Z668 u78 78)⟩,⟨Z1477,(R Z5036 u48 48),Z1477,Z1477⟩,⟨Z2433,Z5752,Z2433,Z2433⟩,⟨(R u121 Z3149 121),(R Z7087 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4246,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1622,(R Z5139 u78 78),Z1622,Z1622⟩,⟨Z2656,(R (R Z6194 u34 34) u98 98),Z2656,Z2656⟩,⟨Z3282,Z7239,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R (R (R Z7424 u34 34) u88 88) u98 98),(R u65 Z127 65)⟩,⟨(R Z1063 u22 22),Z4480,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1998 101),(R Z5366 u48 48),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2840,(R Z6618 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z489,Z3792,(R (R Z7607 u85 85) u104 104),Z489⟩,⟨Z1356,Z4678,Z1356,Z1356⟩,⟨(R u101 Z2316 101),(R Z5535 u48 48),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2951 57),(R (R Z6974 u88 88) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z685,Z4112,(R (R Z7767 u34 34) u98 98),Z685⟩,⟨Z1513,(R Z5075 u78 78),Z1513,Z1513⟩,⟨Z2537,(R Z5852 u48 48),Z2537,Z2537⟩,⟨Z3187,(R (R Z7132 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨(R Z826 u78 78),Z4292,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1653 u88 88),(R (R Z5176 u48 48) u78 78),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2680,Z6366,Z2680,Z2680⟩,⟨Z3303,(R Z7270 u104 104),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R (R Z7324 u85 85) u104 104),(R u1 Z8 1)⟩,⟨Z916,(R (R Z4344 u22 22) u48 48),Z916,Z916⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5233,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u101 Z2729 101),(R Z6469 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3579,Z7456,(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1164,Z4540,Z1164,Z1164⟩,⟨Z2162,(R Z5418 u22 22),Z2162,Z2162⟩,⟨Z2869,Z6901,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z554 91),Z3858,(R (R Z7662 u88 88) u104 104),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z4726,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2379 u78 78),Z5604,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7004,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z739,(R Z4168 u78 78),(R Z7817 u104 104),Z739⟩,⟨(R Z1551 u78 78),(R (R Z5100 u22 22) u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2591 u98 98),(R Z6054 u88 88),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3219,Z7173,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,(R (R Z7358 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z936,Z4392,Z936,Z936⟩,⟨(R u101 Z1894 101),Z5312,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2793,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u72 Z381 72),Z3661,(R (R (R Z7502 u34 34) u88 88) u98 98),(R u72 Z381 72)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4612,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2219 u108 108),(R (R Z5474 u22 22) u48 48),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2896,(R Z6924 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R Z614 u108 108),Z3882,Z7703,(R Z614 u108 108)⟩,⟨(R u91 Z1427 91),(R Z4984 u48 48),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2417,(R Z5718 u48 48),Z2417,Z2417⟩,⟨(R u57 Z3106 57),(R (R Z7043 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z768,Z4206,Z768,Z768⟩,⟨(R u91 Z1590 91),(R Z5122 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2644,(R (R Z6130 u34 34) u98 98),Z2644,Z2644⟩,⟨Z3262,(R Z7207 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3470,Z7387,(R u65 Z67 65)⟩,⟨Z1000,Z4436,Z1000,Z1000⟩,⟨(R u37 Z1960 37),Z5341,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2813,(R Z6570 u104 104),Z2813,Z2813⟩⟩,⟨⟨Z459,Z3750,(R (R (R Z7588 u34 34) u85 85) u98 98),Z459⟩,⟨Z1331,(R Z4659 u48 48),Z1331,Z1331⟩,⟨(R u37 Z2278 37),(R Z5505 u22 22),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2937 121),Z6944,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,Z4074,(R (R (R Z7747 u34 34) u98 98) u104 104),Z673⟩,⟨(R Z1495 u85 85),(R Z5040 u48 48),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2471,(R Z5799 u48 48),Z2471,Z2471⟩,⟨Z3160,(R Z7107 u88 88),Z3160,Z3160⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4254 u22 22),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1628,(R Z5146 u78 78),Z1628,Z1628⟩,⟨Z2660,Z6250,Z2660,Z2660⟩,⟨Z3291,(R (R (R Z7249 u34 34) u98 98) u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3545,(R (R Z7434 u34 34) u98 98),(R u72 (R u68 Z173 68) 72)⟩,⟨Z1138,Z4490,Z1138,Z1138⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R Z5383 u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨Z2853,(R Z6625 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z501,Z3816,(R (R Z7611 u85 85) u104 104),Z501⟩,⟨(R u91 Z1378 91),Z4684,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,(R Z5567 u48 48),Z2325,Z2325⟩,⟨(R u57 Z2955 57),(R Z6980 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z689,(R Z4128 u78 78),(R Z7773 u104 104),Z689⟩,⟨(R Z1524 u22 22),(R Z5082 u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2548,Z5863,Z2548,Z2548⟩,⟨Z3195,(R (R Z7136 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z849 1),Z4301,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R Z1658 u88 88),(R Z5180 u78 78),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2688,Z6380,Z2688,Z2688⟩,⟨Z3307,(R Z7294 u85 85),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R Z7337 u88 88),(R u1 Z15 1)⟩,⟨Z922,(R Z4353 u22 22),Z922,Z922⟩,⟨(R u37 Z1879 37),Z5255,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R (R Z6494 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z298 u78 78),Z3595,(R Z7462 u104 104),(R Z298 u78 78)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4548,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5431 u22 22),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2873,(R (R Z6907 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨Z560,Z3862,(R Z7683 u88 88),Z560⟩,⟨(R u27 Z1399 27),(R Z4904 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2394,(R Z5636 u48 48),Z2394,Z2394⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7008,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z751,(R Z4178 u78 78),Z751,Z751⟩,⟨(R u27 Z1558 27),(R Z5107 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2600,(R (R Z6062 u34 34) u98 98),Z2600,Z2600⟩,⟨Z3239,(R (R Z7178 u34 34) u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,(R Z7362 u104 104),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),Z4400,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),(R Z5318 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2797,(R (R Z6549 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z406,Z3670,(R (R Z7525 u34 34) u98 98),Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4624 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z5479 u22 22),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6929,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z639,Z3888,(R (R (R Z7733 u34 34) u98 98) u104 104),Z639⟩,⟨Z1447,(R Z4995 u48 48),Z1447,Z1447⟩,⟨Z2424,(R Z5735 u48 48),Z2424,Z2424⟩,⟨(R u57 Z3123 57),(R (R Z7058 u34 34) u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z773,(R Z4226 u48 48),Z773,Z773⟩,⟨(R u91 Z1597 91),(R Z5127 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2648,(R Z6138 u104 104),Z2648,Z2648⟩,⟨Z3266,(R (R Z7219 u85 85) u104 104),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R Z7403 u104 104),(R u1 Z100 1)⟩,⟨(R u68 Z1018 68),Z4452,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1970 37),Z5352,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2827,Z6582,Z2827,Z2827⟩⟩,⟨⟨Z478,Z3757,(R (R (R Z7593 u34 34) u85 85) u98 98),Z478⟩,⟨Z1347,(R Z4665 u48 48),Z1347,Z1347⟩,⟨(R u37 Z2290 37),Z5510,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2942 121),(R Z6960 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z677,Z4092,(R (R Z7757 u34 34) u98 98),Z677⟩,⟨Z1500,(R (R Z5058 u22 22) u78 78),Z1500,Z1500⟩,⟨(R Z2485 u104 104),(R Z5841 u48 48),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3174,(R (R Z7118 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z810,Z4268,Z810,Z810⟩,⟨Z1632,(R Z5161 u78 78),Z1632,Z1632⟩,⟨(R u36 Z2664 36),(R Z6262 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3295,(R (R Z7255 u34 34) u98 98),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3551,Z7441,(R u72 (R u68 Z184 68) 72)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4504,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),(R Z5401 u48 48),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2857,Z6658,Z2857,Z2857⟩⟩,⟨⟨Z509,Z3823,(R (R (R Z7633 u34 34) u88 88) u98 98),Z509⟩,⟨(R u91 Z1382 91),Z4692,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z5571 u48 48),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u121 Z2975 121),Z6988,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z694,(R Z4138 u78 78),Z7789,Z694⟩,⟨Z1530,(R Z5086 u78 78),Z1530,Z1530⟩,⟨(R Z2564 u34 34),Z5871,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3200,Z7141,Z3200,Z3200⟩⟩,⟨⟨(R Z878 u85 85),Z4307,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5186 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2696 u100 100),(R (R (R Z6411 u34 34) u85 85) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3311,Z7298,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,Z7349,(R u65 Z19 65)⟩,⟨Z927,(R Z4360 u22 22),Z927,Z927⟩,⟨(R u37 Z1883 37),(R Z5292 u48 48),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6526,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3603,(R Z7466 u104 104),(R Z323 u8 8)⟩,⟨(R Z1199 u88 88),(R Z4594 u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2175 44),(R Z5445 u22 22),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2877,Z6913,Z2877,Z2877⟩⟩,⟨⟨(R u44 Z584 44),Z3873,(R (R Z7692 u34 34) u98 98),(R u44 Z584 44)⟩,⟨(R u27 Z1403 27),(R Z4912 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2404 u48 48),Z5659,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3089,(R Z7014 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z757,(R Z4188 u78 78),Z757,Z757⟩,⟨(R u27 Z1566 27),(R Z5111 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,(R Z6070 u104 104),Z2623,Z2623⟩,⟨Z3246,Z7187,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R Z7371 u104 104),Z35⟩,⟨(R u91 Z973 91),Z4408,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1903 101),(R Z5326 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2801,(R (R Z6555 u34 34) u98 98),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z424 1),Z3694,(R (R Z7529 u34 34) u98 98),(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4636,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z5490 u22 22) u48 48),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2929 57),(R Z6934 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z644,Z3930,(R (R Z7738 u34 34) u98 98),Z644⟩,⟨Z1469,Z5008,Z1469,Z1469⟩,⟨Z2429,Z5748,Z2429,Z2429⟩,⟨(R u121 Z3138 121),(R (R Z7072 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,Z4239,Z777,Z777⟩,⟨Z1614,(R Z5134 u78 78),Z1614,Z1614⟩,⟨Z2652,Z6171,Z2652,Z2652⟩,⟨Z3273,(R Z7232 u88 88),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3512,(R (R Z7415 u85 85) u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1030,Z4464,Z1030,Z1030⟩,⟨(R u37 Z1974 37),Z5358,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2833,(R Z6610 u104 104),Z2833,Z2833⟩⟩,⟨⟨Z483,Z3783,(R (R Z7597 u85 85) u104 104),Z483⟩,⟨Z1352,(R Z4670 u48 48),Z1352,Z1352⟩,⟨(R u101 Z2307 101),Z5521,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2946,(R Z6965 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z681,Z4100,(R (R Z7763 u34 34) u98 98),Z681⟩,⟨Z1506,(R Z5069 u78 78),Z1506,Z1506⟩,⟨(R u121 Z2516 121),(R Z5848 u48 48),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3181,Z7127,Z3181,Z3181⟩⟩,⟨⟨(R u72 Z820 72),Z4280,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1644,(R (R Z5172 u48 48) u78 78),Z1644,Z1644⟩,⟨Z2674,(R Z6318 u104 104),Z2674,Z2674⟩,⟨Z3299,(R Z7266 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3568,(R (R Z7447 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1147 u88 88),Z4520,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2117,Z5405,Z2117,Z2117⟩,⟨Z2861,Z6674,Z2861,Z2861⟩⟩,⟨⟨(R u27 Z518 27),Z3830,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),Z4708,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2355 u38 38) u48 48),Z5581,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z2979 121),(R (R Z6995 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z725,(R Z4146 u78 78),(R Z7806 u104 104),Z725⟩,⟨Z1537,(R (R Z5090 u22 22) u78 78),Z1537,Z1537⟩,⟨Z2574,Z6034,Z2574,Z2574⟩,⟨Z3204,(R Z7146 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R Z905 u22 22),(R Z4316 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u36 Z1773 36),(R Z5191 u78 78),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2700,(R (R Z6420 u85 85) u104 104),Z2700,Z2700⟩,⟨Z3315,Z7304,Z3315,Z3315⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7321 u85 85),(R u1 Z5 1)⟩,⟨Z911,(R Z4326 u22 22),Z911,Z911⟩,⟨(R Z1814 u100 100),(R Z5218 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u37 Z2716 37),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z247,Z3575,(R (R Z7452 u34 34) u98 98),Z247⟩,⟨Z1152,Z4532,Z1152,Z1152⟩,⟨(R u44 Z2130 44),Z5415,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2866,Z6892,Z2866,Z2866⟩⟩,⟨⟨(R u91 Z546 91),Z3839,(R (R (R Z7650 u34 34) u88 88) u98 98),(R u91 Z546 91)⟩,⟨(R u91 Z1392 91),Z4720,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,Z5595,Z2376,Z2376⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7000 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z732,(R (R Z4162 u48 48) u78 78),(R Z7811 u104 104),Z732⟩,⟨Z1548,(R (R Z5096 u22 22) u78 78),Z1548,Z1548⟩,⟨(R Z2588 u98 98),(R Z6050 u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3209,(R Z7151 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3415,(R (R (R Z7354 u34 34) u98 98) u104 104),(R u65 Z24 65)⟩,⟨Z933,Z4376,Z933,Z933⟩,⟨(R u101 Z1891 101),(R Z5297 u48 48),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z335 72),Z3619,Z7485,(R u72 Z335 72)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4606,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2211,(R Z5461 u22 22),Z2211,Z2211⟩,⟨Z2886,Z6921,Z2886,Z2886⟩⟩,⟨⟨(R u68 Z602 68),Z3879,Z7699,(R u68 Z602 68)⟩,⟨(R u91 Z1424 91),(R (R Z4959 u22 22) u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,(R Z5691 u48 48),Z2414,Z2414⟩,⟨(R Z3102 u108 108),Z7026,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z764,Z4200,Z764,Z764⟩,⟨(R u91 Z1584 91),(R Z5119 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,Z6114,Z2639,Z2639⟩,⟨Z3258,Z7196,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3463,(R Z7376 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z985,Z4424,Z985,Z985⟩,⟨(R (R Z1957 u98 98) u104 104),Z5338,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2806,(R (R Z6564 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z3746,(R (R (R Z7578 u34 34) u85 85) u98 98),(R u65 Z447 65)⟩,⟨Z1327,(R Z4652 u48 48),Z1327,Z1327⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z5495 u22 22),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2934 121),Z6940,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4062 u22 22),(R (R (R Z7744 u34 34) u98 98) u104 104),(R Z669 u78 78)⟩,⟨Z1483,(R Z5037 u48 48),Z1483,Z1483⟩,⟨Z2434,(R Z5789 u48 48),Z2434,Z2434⟩,⟨(R u121 Z3150 121),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4248,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1623,(R Z5140 u78 78),Z1623,Z1623⟩,⟨(R u36 Z2657 36),(R (R Z6196 u34 34) u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨(R Z3288 u48 48),Z7242,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R (R Z7426 u88 88) u104 104),(R u65 Z129 65)⟩,⟨(R Z1065 u22 22),Z4484,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1999 101),Z5370,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2841,(R Z6619 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z495,Z3810,(R (R Z7608 u85 85) u104 104),Z495⟩,⟨Z1357,Z4679,Z1357,Z1357⟩,⟨(R u101 Z2317 101),Z5536,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2952 57),(R Z6976 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z686,Z4116,(R (R Z7768 u34 34) u98 98),Z686⟩,⟨Z1516,(R Z5076 u78 78),Z1516,Z1516⟩,⟨Z2541,Z5853,Z2541,Z2541⟩,⟨Z3192,(R (R Z7133 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z830,Z4294,Z830,Z830⟩,⟨(R Z1654 u88 88),(R (R Z5177 u48 48) u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2682,(R Z6370 u104 104),Z2682,Z2682⟩,⟨Z3304,Z7279,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R Z7332 u88 88),(R u1 Z9 1)⟩,⟨Z918,(R Z4346 u22 22),Z918,Z918⟩,⟨(R u36 Z1824 36),(R Z5240 u48 48),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u101 Z2732 101),(R Z6470 u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3589,Z7458,(R (R Z272 u22 22) u38 38)⟩,⟨Z1174,Z4542,Z1174,Z1174⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5420 u22 22),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2870,Z6902,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z555 91),Z3859,(R (R Z7665 u88 88) u104 104),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),Z4728,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2380 u78 78),(R Z5618 u48 48),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7005,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z745,(R Z4174 u78 78),Z745,Z745⟩,⟨(R Z1552 u78 78),(R (R Z5101 u22 22) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2592 u98 98),(R Z6055 u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3225,(R Z7175 u85 85),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,(R (R Z7359 u34 34) u98 98),(R u65 Z28 65)⟩,⟨(R u27 Z941 27),(R Z4394 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),(R Z5313 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2794,(R (R Z6545 u34 34) u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u72 (R u68 Z384 68) 72),Z3663,(R (R Z7512 u34 34) u98 98),(R u72 (R u68 Z384 68) 72)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4616,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2220 u108 108),(R Z5476 u22 22),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2907 u88 88),Z6926,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z618,Z3883,Z7704,Z618⟩,⟨(R u91 Z1429 91),Z4985,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z5721,Z2418,Z2418⟩,⟨(R u57 Z3112 57),Z7044,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z770,Z4210,Z770,Z770⟩,⟨(R u91 Z1591 91),(R Z5123 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2645,(R (R Z6132 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3263,(R (R Z7215 u85 85) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3472,Z7388,(R u65 Z69 65)⟩,⟨Z1002,Z4440,Z1002,Z1002⟩,⟨(R u37 Z1961 37),(R Z5345 u48 48),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2815,(R Z6571 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z471,Z3752,(R (R (R (R Z7589 u34 34) u85 85) u98 98) u104 104),Z471⟩,⟨Z1332,(R Z4660 u48 48),Z1332,Z1332⟩,⟨(R u37 Z2284 37),(R Z5506 u22 22),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2939 121),(R (R Z6949 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z674,Z4076,(R (R Z7754 u34 34) u98 98),Z674⟩,⟨Z1496,Z5042,Z1496,Z1496⟩,⟨Z2477,(R Z5800 u48 48),Z2477,Z2477⟩,⟨Z3166,(R (R (R Z7108 u34 34) u88 88) u98 98),Z3166,Z3166⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z4256 u22 22),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1629,(R Z5157 u78 78),Z1629,Z1629⟩,⟨(R u36 Z2661 36),Z6251,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3292,(R (R Z7251 u34 34) u98 98),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3546,Z7435,(R u68 Z175 68)⟩,⟨Z1139,Z4496,Z1139,Z1139⟩,⟨(R u121 Z2093 121),(R Z5390 u48 48),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2854,(R Z6626 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R Z506 u78 78),Z3817,(R Z7618 u85 85),(R Z506 u78 78)⟩,⟨(R u91 Z1379 91),Z4686,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,(R Z5568 u48 48),Z2329,Z2329⟩,⟨(R u57 Z2956 57),(R (R Z6982 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z690,(R (R Z4130 u22 22) u78 78),(R Z7774 u104 104),Z690⟩,⟨(R Z1526 u22 22),(R Z5083 u78 78),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2554,Z5866,Z2554,Z2554⟩,⟨Z3196,(R Z7137 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z859 65),Z4303,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1659,(R Z5181 u78 78),Z1659,Z1659⟩,⟨Z2691,(R (R Z6402 u85 85) u88 88),Z2691,Z2691⟩,⟨Z3308,(R Z7295 u88 88),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,(R (R Z7343 u34 34) u98 98),(R u1 Z16 1)⟩,⟨Z924,(R Z4354 u22 22),Z924,Z924⟩,⟨(R u37 Z1880 37),(R Z5261 u48 48),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R Z6496 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z300,Z3596,(R Z7463 u104 104),Z300⟩,⟨(R (R Z1196 u85 85) u88 88),Z4550,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2168 u98 98),(R Z5432 u22 22),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2874,Z6908,Z2874,Z2874⟩⟩,⟨⟨Z565,Z3864,(R (R Z7688 u34 34) u98 98),Z565⟩,⟨(R u27 Z1400 27),(R (R Z4906 u22 22) u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2398,Z5644,Z2398,Z2398⟩,⟨Z3052,(R Z7010 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z752,(R Z4180 u78 78),Z752,Z752⟩,⟨(R u27 Z1560 27),(R (R Z5108 u48 48) u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,(R (R Z6063 u34 34) u98 98),Z2616,Z2616⟩,⟨Z3240,Z7179,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,Z7365,(R u65 Z32 65)⟩,⟨(R u91 Z967 91),Z4404,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),(R (R Z5320 u22 22) u48 48),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2798,(R (R Z6550 u34 34) u98 98),Z2798,Z2798⟩⟩,⟨⟨(R u1 Z408 1),Z3689,(R (R Z7526 u34 34) u98 98),(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4626,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2226 44),(R Z5480 u22 22),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6930,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z640,Z3890,(R (R Z7735 u34 34) u98 98),Z640⟩,⟨Z1455,Z4999,Z1455,Z1455⟩,⟨Z2425,(R Z5736 u48 48),Z2425,Z2425⟩,⟨(R u121 Z3132 121),Z7059,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z774,(R Z4228 u48 48),Z774,Z774⟩,⟨(R u91 Z1598 91),(R Z5129 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,(R Z6140 u104 104),Z2649,Z2649⟩,⟨Z3268,(R Z7227 u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,(R Z7412 u85 85),(R u1 Z101 1)⟩,⟨Z1019,Z4454,Z1019,Z1019⟩,⟨(R u37 Z1971 37),Z5354,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2829,Z6590,Z2829,Z2829⟩⟩,⟨⟨Z480,Z3763,(R (R (R Z7594 u34 34) u85 85) u98 98),Z480⟩,⟨Z1348,(R Z4666 u48 48),Z1348,Z1348⟩,⟨(R u37 Z2291 37),(R Z5514 u48 48),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2943 121),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z678,(R Z4094 u48 48),(R (R Z7759 u34 34) u98 98),Z678⟩,⟨Z1501,(R Z5059 u78 78),Z1501,Z1501⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5843 u48 48),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3178,Z7119,Z3178,Z3178⟩⟩,⟨⟨(R u72 Z811 72),Z4269,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1635,(R Z5163 u78 78),Z1635,Z1635⟩,⟨Z2665,Z6294,Z2665,Z2665⟩,⟨Z3296,(R (R Z7256 u34 34) u98 98),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3563,Z7442,(R (R u68 Z191 68) u100 100)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4506,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R Z5402 u48 48),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,Z6660,Z2858,Z2858⟩⟩,⟨⟨(R Z510 u78 78),Z3824,(R Z7637 u88 88),(R Z510 u78 78)⟩,⟨(R u91 Z1383 91),Z4696,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2351 u38 38) u48 48),Z5572,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z2976 121),Z6990,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z695,(R Z4140 u78 78),(R Z7803 u104 104),Z695⟩,⟨Z1531,(R Z5087 u78 78),Z1531,Z1531⟩,⟨(R Z2567 u34 34),Z5872,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3201,Z7142,Z3201,Z3201⟩⟩,⟨⟨Z883,Z4308,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5187 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2697 u100 100),(R (R (R Z6412 u34 34) u85 85) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3312,(R Z7299 u104 104),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,Z7350,(R u65 Z20 65)⟩,⟨Z929,(R Z4362 u22 22),Z929,Z929⟩,⟨(R u37 Z1885 37),(R Z5293 u48 48),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6533 u34 34) u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3613,(R Z7467 u104 104),(R Z324 u8 8)⟩,⟨Z1206,(R Z4596 u48 48),Z1206,Z1206⟩,⟨Z2181,(R Z5450 u22 22),Z2181,Z2181⟩,⟨Z2878,Z6916,Z2878,Z2878⟩⟩,⟨⟨(R Z586 u4 4),Z3874,(R (R Z7693 u34 34) u98 98),(R Z586 u4 4)⟩,⟨(R u27 Z1404 27),(R (R Z4914 u48 48) u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2406 u48 48),Z5674,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3096,(R Z7015 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z759,Z4190,Z759,Z759⟩,⟨(R u27 Z1570 27),(R Z5112 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2626,(R Z6071 u104 104),Z2626,Z2626⟩,⟨Z3247,Z7191,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R Z7372 u104 104),(R u1 Z40 1)⟩,⟨(R u91 Z977 91),Z4412,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1904 101),Z5327,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2802,(R (R Z6556 u34 34) u98 98),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),Z3696,(R (R Z7530 u34 34) u98 98),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4640,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),(R (R Z5491 u22 22) u48 48),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2930 121),Z6935,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z663,(R Z4050 u78 78),(R (R Z7739 u34 34) u98 98),Z663⟩,⟨Z1470,(R Z5022 u48 48),Z1470,Z1470⟩,⟨Z2430,Z5749,Z2430,Z2430⟩,⟨(R u121 Z3142 121),Z7073,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z778,Z4240,Z778,Z778⟩,⟨Z1615,(R Z5135 u78 78),Z1615,Z1615⟩,⟨(R u36 Z2653 36),Z6176,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3275,(R Z7234 u88 88),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3515,(R Z7421 u85 85),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1031 68),Z4468,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1995 101),Z5360,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2834,(R Z6612 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z484,Z3784,(R Z7599 u85 85),Z484⟩,⟨Z1353,(R Z4672 u48 48),Z1353,Z1353⟩,⟨(R u101 Z2310 101),(R Z5525 u48 48),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2947 57),(R Z6970 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z682,Z4104,(R (R Z7764 u34 34) u98 98),Z682⟩,⟨Z1507,(R Z5070 u78 78),Z1507,Z1507⟩,⟨(R u121 Z2523 121),(R Z5849 u48 48),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3183,(R (R Z7128 u34 34) u98 98),Z3183,Z3183⟩⟩,⟨⟨(R u72 Z821 72),Z4284,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1645,(R (R Z5173 u48 48) u78 78),Z1645,Z1645⟩,⟨Z2675,(R Z6354 u88 88),Z2675,Z2675⟩,⟨Z3300,(R Z7267 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3569,(R (R Z7448 u34 34) u98 98),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1148,Z4524,Z1148,Z1148⟩,⟨(R u44 Z2118 44),Z5408,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2862,Z6676,Z2862,Z2862⟩⟩,⟨⟨(R u27 Z522 27),Z3832,(R (R (R Z7646 u34 34) u88 88) u98 98),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),Z4710,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,Z5582,Z2356,Z2356⟩,⟨(R u121 Z2980 121),(R (R Z6996 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z726,(R Z4148 u78 78),(R Z7807 u104 104),Z726⟩,⟨Z1539,(R (R Z5091 u22 22) u78 78),Z1539,Z1539⟩,⟨Z2578,Z6038,Z2578,Z2578⟩,⟨Z3205,(R Z7147 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z906 u22 22),(R Z4318 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1791,Z5196,Z1791,Z1791⟩,⟨(R u37 Z2703 37),(R Z6434 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3316,Z7305,Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R (R (R Z7322 u34 34) u85 85) u98 98),(R u1 Z6 1)⟩,⟨Z913,(R Z4328 u22 22),Z913,Z913⟩,⟨(R Z1815 u100 100),(R Z5228 u48 48),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u37 Z2719 37),(R Z6458 u88 88),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3577,(R Z7453 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨Z1158,Z4536,Z1158,Z1158⟩,⟨(R u44 Z2133 44),Z5416,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2867,(R Z6893 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z548 91),Z3841,(R (R (R Z7651 u34 34) u88 88) u98 98),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),Z4722,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2377 u78 78),Z5599,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7001 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z733,(R (R Z4164 u48 48) u78 78),(R Z7814 u104 104),Z733⟩,⟨(R Z1549 u78 78),(R (R Z5098 u22 22) u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2589,(R Z6052 u85 85),Z2589,Z2589⟩,⟨Z3210,Z7163,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3417,(R (R Z7356 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z934,Z4380,Z934,Z934⟩,⟨(R u101 Z1892 101),Z5305,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2791,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z352,Z3620,(R (R (R Z7491 u34 34) u85 85) u98 98),Z352⟩,⟨(R Z1223 u22 22),Z4607,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2214,(R Z5462 u22 22),Z2214,Z2214⟩,⟨Z2887,(R (R Z6922 u34 34) u98 98),Z2887,Z2887⟩⟩,⟨⟨(R u68 Z605 68),Z3880,Z7700,(R u68 Z605 68)⟩,⟨(R u91 Z1425 91),Z4980,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,Z5703,Z2415,Z2415⟩,⟨(R Z3103 u108 108),Z7030,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z765,Z4202,Z765,Z765⟩,⟨(R u91 Z1585 91),(R (R Z5120 u48 48) u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2641,(R Z6118 u85 85),Z2641,Z2641⟩,⟨Z3259,Z7201,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3465,Z7383,(R u68 (R u65 Z64 65) 68)⟩,⟨Z989,Z4426,Z989,Z989⟩,⟨Z1958,Z5339,Z1958,Z1958⟩,⟨Z2810,(R (R Z6566 u34 34) u98 98),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z450 65),Z3747,(R Z7579 u85 85),(R u65 Z450 65)⟩,⟨Z1329,(R Z4656 u48 48),Z1329,Z1329⟩,⟨(R (R u44 Z2246 44) u48 48),(R Z5496 u22 22),(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,⟨(R u121 Z2935 121),Z6942,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z670,(R Z4064 u22 22),(R (R (R Z7745 u34 34) u98 98) u104 104),Z670⟩,⟨Z1489,(R Z5038 u48 48),Z1489,Z1489⟩,⟨Z2464,(R Z5796 u48 48),Z2464,Z2464⟩,⟨Z3155,(R Z7098 u85 85),Z3155,Z3155⟩⟩,⟨⟨(R Z800 u48 48),Z4250,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨Z1626,(R (R Z5141 u48 48) u78 78),Z1626,Z1626⟩,⟨Z2658,Z6211,Z2658,Z2658⟩,⟨(R Z3289 u48 48),Z7244,(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,(R Z7428 u88 88),(R u65 Z130 65)⟩,⟨(R Z1066 u22 22),(R Z4486 u48 48),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z2000 101),Z5371,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2845,(R Z6620 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z499,Z3811,(R (R Z7609 u85 85) u104 104),Z499⟩,⟨Z1358,Z4680,Z1358,Z1358⟩,⟨(R u101 Z2320 101),Z5538,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2953 57),(R Z6977 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z687,Z4120,(R Z7770 u104 104),Z687⟩,⟨Z1519,(R Z5077 u78 78),Z1519,Z1519⟩,⟨Z2542,Z5854,Z2542,Z2542⟩,⟨Z3193,(R (R Z7134 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R u1 Z836 1),Z4296,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1656 u88 88),(R Z5178 u78 78),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2684,(R Z6372 u104 104),Z2684,Z2684⟩,⟨Z3305,Z7281,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,(R (R (R Z7333 u34 34) u88 88) u98 98),(R u1 Z10 1)⟩,⟨Z920,(R Z4348 u22 22),Z920,Z920⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5251 u48 48),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u101 Z2734 101),(R Z6471 u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z285 72),Z3591,Z7459,(R u72 Z285 72)⟩,⟨Z1193,Z4544,Z1193,Z1193⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z5424 u22 22) u48 48),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2871,(R Z6905 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u91 Z557 91),Z3860,(R Z7673 u88 88),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),Z4730,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2381 u78 78),(R Z5633 u48 48),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7006,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,(R Z4175 u78 78),Z747,Z747⟩,⟨Z1553,(R Z5104 u78 78),Z1553,Z1553⟩,⟨(R Z2593 u98 98),(R Z6056 u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3233,(R Z7176 u88 88),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3441,(R (R Z7360 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R u27 Z945 27),(R Z4396 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),(R Z5315 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2795,(R (R Z6547 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u72 (R u68 Z390 68) 72),Z3666,(R (R Z7522 u34 34) u98 98),(R u72 (R u68 Z390 68) 72)⟩,⟨Z1254,Z4620,Z1254,Z1254⟩,⟨(R Z2221 u108 108),(R Z5477 u22 22),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6927,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z621,Z3884,Z7719,Z621⟩,⟨(R u91 Z1430 91),Z4986,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2420,(R Z5725 u48 48),Z2420,Z2420⟩,⟨(R u57 Z3117 57),(R Z7045 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z771,Z4212,Z771,Z771⟩,⟨(R u91 Z1592 91),(R Z5124 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,Z6134,Z2646,Z2646⟩,⟨Z3264,(R (R (R Z7217 u34 34) u85 85) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3473,Z7394,Z88⟩,⟨(R Z1013 u4 4),(R Z4444 u48 48),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1962 37),Z5349,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2821,(R Z6572 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z472,Z3754,(R (R (R Z7591 u34 34) u85 85) u98 98),Z472⟩,⟨Z1344,(R Z4662 u48 48),Z1344,Z1344⟩,⟨(R u37 Z2285 37),(R Z5507 u22 22),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2940 121),(R Z6951 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z675,Z4080,(R (R Z7755 u34 34) u98 98),Z675⟩,⟨(R Z1498 u85 85),Z5048,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5811,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3172,(R (R Z7110 u88 88) u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u72 Z808 72),Z4260,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1630,(R (R Z5158 u48 48) u78 78),Z1630,Z1630⟩,⟨Z2662,(R (R Z6254 u34 34) u98 98),Z2662,Z2662⟩,⟨Z3293,(R (R Z7253 u34 34) u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3548,Z7438,(R u72 (R u68 Z178 68) 72)⟩,⟨Z1140,Z4500,Z1140,Z1140⟩,⟨(R u121 Z2096 121),(R Z5398 u48 48),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2855,(R Z6627 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z507 u78 78),Z3818,(R Z7625 u85 85),(R Z507 u78 78)⟩,⟨(R u91 Z1380 91),Z4688,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2339,(R Z5569 u48 48),Z2339,Z2339⟩,⟨(R u121 Z2973 121),Z6983,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z691,(R (R Z4132 u22 22) u78 78),(R Z7775 u104 104),Z691⟩,⟨Z1527,(R Z5084 u78 78),Z1527,Z1527⟩,⟨Z2559,Z5869,Z2559,Z2559⟩,⟨Z3198,Z7139,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z866 65),Z4304,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5184 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2694 u100 100),(R (R (R Z6409 u34 34) u85 85) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3309,Z7296,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,Z7344,(R u1 Z17 1)⟩,⟨Z925,(R Z4355 u22 22),Z925,Z925⟩,⟨(R u37 Z1881 37),(R Z5278 u48 48),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨(R Z321 u8 8),Z3598,(R Z7464 u104 104),(R Z321 u8 8)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4552,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5441 u22 22),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2875,(R Z6909 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u44 Z572 44),Z3866,(R (R (R Z7689 u34 34) u98 98) u104 104),(R u44 Z572 44)⟩,⟨(R u27 Z1401 27),(R Z4907 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,Z5648,Z2401,Z2401⟩,⟨(R u44 Z3069 44),(R Z7011 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z753,(R Z4182 u78 78),Z753,Z753⟩,⟨(R u27 Z1564 27),(R Z5109 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2618,(R (R Z6064 u34 34) u98 98),Z2618,Z2618⟩,⟨Z3241,Z7182,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3447,Z7366,(R u65 Z33 65)⟩,⟨(R u91 Z970 91),Z4406,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),(R Z5321 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2799,(R (R Z6553 u34 34) u98 98),Z2799,Z2799⟩⟩,⟨⟨(R u1 Z411 1),Z3690,(R (R Z7527 u34 34) u98 98),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4628,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2227 44),(R (R Z5481 u22 22) u48 48),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2915 57),Z6931,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z642,Z3891,(R (R Z7736 u34 34) u98 98),Z642⟩,⟨Z1461,Z5003,Z1461,Z1461⟩,⟨Z2427,(R Z5737 u48 48),Z2427,Z2427⟩,⟨(R u121 Z3136 121),(R Z7060 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z775,Z4230,Z775,Z775⟩,⟨Z1603,(R (R Z5131 u48 48) u78 78),Z1603,Z1603⟩,⟨(R u36 Z2650 36),Z6154,(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3269,(R (R (R Z7228 u34 34) u88 88) u98 98),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3495,(R (R (R Z7413 u34 34) u85 85) u98 98),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1025 68),Z4456,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1972 37),Z5355,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2830,Z6596,Z2830,Z2830⟩⟩,⟨⟨Z481,Z3775,(R (R (R Z7595 u34 34) u85 85) u98 98),Z481⟩,⟨Z1350,(R Z4667 u48 48),Z1350,Z1350⟩,⟨(R u37 Z2296 37),Z5516,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2944 121),(R Z6962 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z679,(R Z4096 u48 48),(R (R Z7760 u34 34) u98 98),Z679⟩,⟨Z1503,(R Z5064 u78 78),Z1503,Z1503⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z5844 u48 48),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3179,(R Z7120 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u72 Z812 72),Z4271,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1636,(R (R Z5165 u48 48) u78 78),Z1636,Z1636⟩,⟨(R u36 Z2666 36),(R (R Z6310 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3297,(R Z7257 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3564,(R (R Z7444 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4508,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),Z5403,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2859,Z6664,Z2859,Z2859⟩⟩,⟨⟨(R Z511 u78 78),Z3825,(R Z7638 u88 88),(R Z511 u78 78)⟩,⟨(R u91 Z1384 91),Z4700,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z5578,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z2977 121),(R (R Z6992 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z697,(R Z4142 u78 78),(R Z7804 u104 104),Z697⟩,⟨Z1533,(R (R Z5088 u22 22) u78 78),Z1533,Z1533⟩,⟨Z2568,Z5919,Z2568,Z2568⟩,⟨Z3202,Z7143,Z3202,Z3202⟩⟩,⟨⟨Z898,Z4312,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5189 u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2698 u100 100),(R Z6414 u85 85),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3313,Z7301,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,Z7351,(R u65 Z21 65)⟩,⟨Z930,(R Z4364 u22 22),Z930,Z930⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5294 u48 48),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2781,(R (R Z6534 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z326,Z3614,Z7474,Z326⟩,⟨Z1208,Z4600,Z1208,Z1208⟩,⟨Z2185,(R Z5452 u22 22),Z2185,Z2185⟩,⟨Z2879,Z6917,Z2879,Z2879⟩⟩,⟨⟨Z592,Z3875,(R (R Z7694 u34 34) u98 98),Z592⟩,⟨(R u91 Z1421 91),(R Z4917 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2407 u48 48),(R Z5680 u48 48),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R Z3099 u108 108),Z7022,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z760,Z4192,Z760,Z760⟩,⟨(R u27 Z1571 27),(R Z5114 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2627,Z6078,Z2627,Z2627⟩,⟨Z3251,(R (R Z7192 u34 34) u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R Z7373 u104 104),(R u1 Z41 1)⟩,⟨(R u91 Z979 91),Z4416,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1939 101),Z5328,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2803,(R (R Z6558 u34 34) u98 98),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z437 65),Z3727,(R (R (R (R Z7568 u34 34) u85 85) u88 88) u98 98),(R u65 Z437 65)⟩,⟨Z1307,Z4644,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z5492 u22 22) u48 48),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2931 121),(R (R Z6936 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4052 u78 78),(R (R Z7740 u34 34) u98 98),(R Z665 u78 78)⟩,⟨Z1473,Z5025,Z1473,Z1473⟩,⟨Z2431,Z5750,Z2431,Z2431⟩,⟨(R u121 Z3143 121),(R Z7074 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z780,Z4242,Z780,Z780⟩,⟨Z1620,(R Z5136 u78 78),Z1620,Z1620⟩,⟨Z2654,Z6178,Z2654,Z2654⟩,⟨Z3277,(R Z7236 u88 88),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R Z7422 u85 85),(R u65 Z125 65)⟩,⟨(R u68 Z1035 68),Z4470,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1996 101),Z5361,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2837,(R Z6614 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z485,Z3786,(R Z7600 u85 85),Z485⟩,⟨Z1354,Z4674,Z1354,Z1354⟩,⟨(R u101 Z2311 101),Z5526,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2949 57),(R Z6971 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z683,Z4106,(R (R Z7765 u34 34) u98 98),Z683⟩,⟨Z1510,(R (R Z5073 u22 22) u78 78),Z1510,Z1510⟩,⟨(R u121 Z2525 121),(R Z5850 u48 48),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3184,(R (R (R Z7129 u34 34) u98 98) u104 104),Z3184,Z3184⟩⟩,⟨⟨Z822,(R Z4288 u48 48),Z822,Z822⟩,⟨Z1648,(R (R Z5174 u48 48) u78 78),Z1648,Z1648⟩,⟨Z2677,(R (R Z6362 u34 34) u98 98),Z2677,Z2677⟩,⟨Z3301,(R Z7268 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3570,(R (R Z7449 u34 34) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1149,(R Z4526 u48 48),Z1149,Z1149⟩,⟨(R u44 Z2121 44),Z5409,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2863,Z6698,Z2863,Z2863⟩⟩,⟨⟨(R u27 Z531 27),Z3833,(R (R (R Z7647 u34 34) u88 88) u98 98),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),Z4712,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z5584,Z2361,Z2361⟩,⟨(R u121 Z2981 121),(R (R Z6997 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z727,(R Z4154 u78 78),(R Z7808 u104 104),Z727⟩,⟨Z1541,(R (R Z5093 u22 22) u78 78),Z1541,Z1541⟩,⟨Z2580,Z6040,Z2580,Z2580⟩,⟨Z3206,(R Z7148 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z908 u22 22),(R Z4320 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1811,(R Z5201 u48 48),Z1811,Z1811⟩,⟨(R u37 Z2710 37),(R Z6442 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3319,Z7306,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,(R Z7323 u85 85),(R u1 Z7 1)⟩,⟨Z914,(R (R Z4342 u22 22) u48 48),Z914,Z914⟩,⟨Z1817,Z5231,Z1817,Z1817⟩,⟨(R u37 Z2720 37),(R (R Z6462 u88 88) u104 104),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3578,Z7455,(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1160,Z4538,Z1160,Z1160⟩,⟨Z2150,Z5417,Z2150,Z2150⟩,⟨Z2868,Z6900,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z550 91),Z3854,(R (R Z7661 u88 88) u104 104),(R u91 Z550 91)⟩,⟨Z1394,Z4724,Z1394,Z1394⟩,⟨(R Z2378 u78 78),(R Z5601 u48 48),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7003,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z737,(R Z4166 u78 78),(R Z7815 u104 104),Z737⟩,⟨(R Z1550 u78 78),(R (R Z5099 u22 22) u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2590 u98 98),(R Z6053 u88 88),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3211,Z7165,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,(R (R Z7357 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z935,Z4388,Z935,Z935⟩,⟨(R u101 Z1893 101),Z5308,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2792,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3642,(R (R Z7493 u85 85) u104 104),(R u72 (R u68 Z380 68) 72)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4608,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2217 u108 108),(R Z5463 u22 22),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2890,Z6923,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z608 68),Z3881,Z7702,(R u68 Z608 68)⟩,⟨(R u91 Z1426 91),Z4983,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2416,Z5705,Z2416,Z2416⟩,⟨Z3105,Z7037,Z3105,Z3105⟩⟩,⟨⟨Z766,Z4204,Z766,Z766⟩,⟨(R u91 Z1586 91),(R Z5121 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2642,(R Z6122 u88 88),Z2642,Z2642⟩,⟨Z3260,(R (R Z7205 u34 34) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3469,Z7384,(R u65 Z66 65)⟩,⟨Z990,Z4428,Z990,Z990⟩,⟨(R u37 Z1959 37),Z5340,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2811,(R Z6569 u104 104),Z2811,Z2811⟩⟩,⟨⟨Z455,Z3749,(R Z7586 u85 85),Z455⟩,⟨Z1330,(R Z4658 u48 48),Z1330,Z1330⟩,⟨Z2276,(R Z5504 u22 22),Z2276,Z2276⟩,⟨(R u121 Z2936 121),Z6943,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z672,Z4068,(R (R (R Z7746 u34 34) u98 98) u104 104),Z672⟩,⟨(R Z1494 u85 85),(R Z5039 u48 48),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2465,(R Z5798 u48 48),Z2465,Z2465⟩,⟨Z3158,(R (R Z7099 u85 85) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4252,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1627,(R Z5144 u78 78),Z1627,Z1627⟩,⟨(R u36 Z2659 36),Z6238,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨(R Z3290 u48 48),(R (R Z7248 u34 34) u98 98),(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3539,(R Z7429 u88 88),(R u72 (R u68 Z172 68) 72)⟩,⟨(R Z1067 u22 22),(R Z4488 u48 48),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2009 u104 104),Z5372,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2850,(R Z6622 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z500,Z3814,(R (R Z7610 u85 85) u104 104),Z500⟩,⟨(R u27 Z1377 27),Z4682,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),Z5562,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2954 57),(R Z6978 u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z688,(R Z4124 u78 78),(R Z7771 u104 104),Z688⟩,⟨(R Z1522 u22 22),(R (R Z5081 u48 48) u78 78),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2545,Z5857,Z2545,Z2545⟩,⟨Z3194,(R (R Z7135 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z842 1),Z4300,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1657 u88 88),(R Z5179 u78 78),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2686,Z6378,Z2686,Z2686⟩,⟨Z3306,Z7282,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3376,(R (R Z7335 u88 88) u104 104),(R u1 Z11 1)⟩,⟨Z921,(R Z4352 u22 22),Z921,Z921⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5253,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u101 Z2738 101),(R Z6486 u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z289 72),Z3593,Z7460,(R u72 Z289 72)⟩,⟨Z1194,Z4546,Z1194,Z1194⟩,⟨(R Z2166 u108 108),(R Z5427 u22 22),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2872,Z6906,Z2872,Z2872⟩⟩,⟨⟨(R u91 Z558 91),Z3861,(R Z7676 u88 88),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),Z4732,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R Z5635 u48 48),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7007,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z749,(R Z4176 u78 78),Z749,Z749⟩,⟨(R u27 Z1554 27),(R Z5106 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,(R (R Z6061 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3234,Z7177,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3443,(R (R Z7361 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R u27 Z954 27),Z4398,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1897 101),(R Z5316 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2796,(R (R Z6548 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z3668,(R (R (R Z7523 u34 34) u98 98) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4622 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,(R Z5478 u22 22),Z2222,Z2222⟩,⟨(R (R Z2909 u88 88) u104 104),Z6928,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z628,Z3886,Z7728,Z628⟩,⟨Z1446,Z4987,Z1446,Z1446⟩,⟨Z2421,(R Z5734 u48 48),Z2421,Z2421⟩,⟨(R u57 Z3118 57),Z7047,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z772,Z4220,Z772,Z772⟩,⟨(R u91 Z1596 91),(R Z5125 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2647,Z6136,Z2647,Z2647⟩,⟨Z3265,(R Z7218 u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3475,(R (R Z7401 u34 34) u98 98),(R u1 Z99 1)⟩,⟨(R Z1014 u4 4),Z4446,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1969 37),Z5350,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,Z6578,Z2824,Z2824⟩⟩,⟨⟨Z475,Z3756,(R (R (R Z7592 u34 34) u85 85) u98 98),Z475⟩,⟨Z1345,(R Z4664 u48 48),Z1345,Z1345⟩,⟨(R u37 Z2287 37),(R Z5508 u22 22),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2941 121),(R (R Z6959 u85 85) u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z676,Z4088,(R (R Z7756 u34 34) u98 98),Z676⟩,⟨(R Z1499 u85 85),Z5049,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5820 u48 48),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3173,(R Z7112 u88 88),Z3173,Z3173⟩⟩,⟨⟨Z809,Z4264,Z809,Z809⟩,⟨Z1631,(R Z5159 u78 78),Z1631,Z1631⟩,⟨(R u36 Z2663 36),(R (R Z6256 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3294,(R (R Z7254 u34 34) u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3550,Z7440,(R u68 Z181 68)⟩,⟨Z1141,Z4502,Z1141,Z1141⟩,⟨(R u121 Z2100 121),(R Z5400 u48 48),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2856,(R Z6628 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z508 u78 78),Z3820,(R Z7629 u85 85),(R Z508 u78 78)⟩,⟨(R u91 Z1381 91),Z4690,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,(R Z5570 u48 48),Z2348,Z2348⟩,⟨(R u121 Z2974 121),Z6986,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z692,(R Z4136 u78 78),Z7788,Z692⟩,⟨Z1528,(R Z5085 u78 78),Z1528,Z1528⟩,⟨(R Z2562 u34 34),Z5870,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3199,Z7140,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z872 65),Z4305,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5185 u78 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2695,(R (R (R Z6410 u34 34) u85 85) u98 98),Z2695,Z2695⟩,⟨Z3310,(R (R Z7297 u34 34) u98 98),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,Z7347,(R u1 Z18 1)⟩,⟨Z926,(R Z4356 u22 22),Z926,Z926⟩,⟨(R u37 Z1882 37),(R Z5285 u48 48),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6512,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3602,(R Z7465 u104 104),(R Z322 u8 8)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4592,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2170,(R Z5443 u22 22),Z2170,Z2170⟩,⟨Z2876,Z6911,Z2876,Z2876⟩⟩,⟨⟨(R u44 Z578 44),Z3868,(R (R Z7691 u34 34) u98 98),(R u44 Z578 44)⟩,⟨(R u27 Z1402 27),(R Z4910 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2403 u48 48),(R Z5656 u48 48),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3074,(R Z7013 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z754,(R Z4184 u78 78),Z754,Z754⟩,⟨(R u27 Z1565 27),(R Z5110 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,Z6066,Z2621,Z2621⟩,⟨Z3245,Z7185,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3449,Z7367,(R u65 Z34 65)⟩,⟨(R u91 Z971 91),Z4407,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1902 101),(R Z5323 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2800,(R (R Z6554 u34 34) u98 98),Z2800,Z2800⟩⟩,⟨⟨(R u1 Z417 1),Z3692,(R (R Z7528 u34 34) u98 98),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4632,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z5484 u22 22),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2916 57),(R Z6933 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z643,Z3892,(R (R Z7737 u34 34) u98 98),Z643⟩,⟨Z1467,(R Z5005 u48 48),Z1467,Z1467⟩,⟨Z2428,Z5747,Z2428,Z2428⟩,⟨(R u121 Z3137 121),(R Z7070 u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z776,Z4238,Z776,Z776⟩,⟨Z1606,(R Z5132 u78 78),Z1606,Z1606⟩,⟨Z2651,Z6166,Z2651,Z2651⟩,⟨Z3271,(R (R Z7230 u88 88) u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3508,(R Z7414 u85 85),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1029 68),Z4460,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1973 37),(R Z5356 u48 48),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2831,Z6598,Z2831,Z2831⟩⟩,⟨⟨Z482,Z3780,(R (R (R Z7596 u34 34) u85 85) u98 98),Z482⟩,⟨Z1351,(R Z4668 u48 48),Z1351,Z1351⟩,⟨(R u101 Z2304 101),Z5517,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2945 121),(R (R Z6963 u85 85) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z680,Z4098,(R (R Z7761 u34 34) u98 98),Z680⟩,⟨Z1504,(R (R Z5066 u48 48) u78 78),Z1504,Z1504⟩,⟨(R u57 Z2490 57),(R Z5847 u48 48),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3180,Z7124,Z3180,Z3180⟩⟩,⟨⟨Z813,Z4272,Z813,Z813⟩,⟨Z1642,(R Z5169 u78 78),Z1642,Z1642⟩,⟨(R u36 Z2667 36),(R (R Z6312 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3298,Z7259,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3566,(R (R (R Z7445 u34 34) u98 98) u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4512,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2112,Z5404,Z2112,Z2112⟩,⟨Z2860,Z6670,Z2860,Z2860⟩⟩,⟨⟨Z512,Z3829,(R (R (R Z7643 u34 34) u88 88) u98 98),Z512⟩,⟨(R u91 Z1385 91),Z4704,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),Z5579,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2978 121),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,(R Z4144 u78 78),(R Z7805 u104 104),Z724⟩,⟨Z1535,(R (R Z5089 u22 22) u78 78),Z1535,Z1535⟩,⟨Z2571,Z6030,Z2571,Z2571⟩,⟨Z3203,Z7144,Z3203,Z3203⟩⟩,⟨⟨(R Z904 u22 22),(R Z4314 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1765,(R Z5190 u78 78),Z1765,Z1765⟩,⟨(R Z2699 u100 100),(R (R Z6418 u85 85) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3314,Z7303,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,Z7352,(R u65 Z22 65)⟩,⟨Z931,(R Z4368 u22 22),Z931,Z931⟩,⟨(R u101 Z1889 101),(R Z5295 u48 48),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2783,(R (R Z6535 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z331 72),Z3615,Z7475,(R u72 Z331 72)⟩,⟨Z1210,Z4604,Z1210,Z1210⟩,⟨Z2207,(R (R Z5457 u22 22) u48 48),Z2207,Z2207⟩,⟨Z2881,(R Z6919 u85 85),Z2881,Z2881⟩⟩,⟨⟨(R u68 Z593 68),Z3876,(R (R Z7695 u34 34) u98 98),(R u68 Z593 68)⟩,⟨(R u91 Z1422 91),(R Z4930 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2409,(R Z5688 u48 48),Z2409,Z2409⟩,⟨Z3100,Z7023,Z3100,Z3100⟩⟩,⟨⟨Z761,(R Z4194 u22 22),Z761,Z761⟩,⟨(R u27 Z1572 27),(R Z5115 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2630,Z6086,Z2630,Z2630⟩,⟨Z3252,Z7193,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R Z7374 u104 104),(R u1 Z43 1)⟩,⟨(R u91 Z980 91),Z4420,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1940 101),Z5329,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,(R (R Z6560 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z441 65),Z3742,(R (R (R Z7570 u85 85) u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1321,Z4648,Z1321,Z1321⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z5493 u22 22) u48 48),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2932 121),Z6937,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4054,(R (R (R Z7742 u34 34) u98 98) u104 104),(R Z666 u78 78)⟩,⟨Z1476,(R Z5029 u48 48),Z1476,Z1476⟩,⟨Z2432,Z5751,Z2432,Z2432⟩,⟨(R u121 Z3144 121),(R (R Z7085 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z789,Z4244,Z789,Z789⟩,⟨Z1621,(R Z5137 u78 78),Z1621,Z1621⟩,⟨(R u36 Z2655 36),(R Z6186 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3279,(R (R Z7238 u34 34) u98 98),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,(R Z7423 u88 88),(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),Z4472,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1997 101),Z5362,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2839,(R Z6617 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z488,Z3789,(R (R Z7606 u85 85) u104 104),Z488⟩,⟨Z1355,Z4676,Z1355,Z1355⟩,⟨(R u101 Z2313 101),Z5527,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2950 57),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z684,Z4108,(R (R Z7766 u34 34) u98 98),Z684⟩,⟨Z1512,(R Z5074 u78 78),Z1512,Z1512⟩,⟨(R u121 Z2529 121),(R Z5851 u48 48),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3186,(R (R Z7131 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u72 Z823 72),Z4290,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1651,(R (R Z5175 u48 48) u78 78),Z1651,Z1651⟩,⟨Z2678,(R (R Z6364 u34 34) u98 98),Z2678,Z2678⟩,⟨Z3302,(R Z7269 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3572,(R (R Z7450 u34 34) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1150,(R Z4528 u48 48),Z1150,Z1150⟩,⟨Z2124,Z5410,Z2124,Z2124⟩,⟨Z2864,(R Z6889 u88 88),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z541 91),Z3835,(R (R (R Z7648 u34 34) u88 88) u98 98),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),Z4714,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,(R Z5591 u48 48),Z2367,Z2367⟩,⟨(R u121 Z2982 121),(R (R Z6998 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z728,(R Z4156 u78 78),(R Z7809 u104 104),Z728⟩,⟨Z1544,(R (R Z5094 u22 22) u78 78),Z1544,Z1544⟩,⟨Z2582,Z6044,Z2582,Z2582⟩,⟨Z3207,(R Z7149 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z909 u22 22),(R Z4322 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1812 u100 100),(R Z5208 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u37 Z2712 37),(R Z6452 u88 88),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3321,(R (R Z7310 u34 34) u98 98),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39963 ok39963)
