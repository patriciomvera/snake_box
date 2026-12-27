import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s26186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900884195442732) (lf 57349) (lf 57349)) (node (lf 3288670217) (lf 1062947927880466446) (lf 3288670217) (lf 3288670217)) (node (lf 130856783569038) (lf 655420) (lf 130856783569038) (lf 130856783569038)) (lf 16712114357)) (node (node (lf 112711552966797) (lf 9150611967044938924060) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783057) (lf 140749501890640) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698569883) (lf 990879885126402080) (lf 14698569883) (lf 14698569883)) (lf 141304358756543)) (node (node (lf 101715631349897) (lf 1144046258022760488) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 990866690986786824) (lf 16711688377) (lf 16711688377)) (lf 15101321377) (lf 3195163)) (node (node (lf 8191210140627843104910) (lf 1144052859924365436) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115288670369) (lf 84671925010446) (lf 106115288670369) (lf 106115288670369)) (lf 139104396091565) (lf 3375457))) (node (node (node (lf 1335431) (lf 131955623592020) (lf 1335431) (lf 1335431)) (node (lf 4094042157) (lf 15972810803) (lf 4094042157) (lf 4094042157)) (node (lf 186924762103893) (lf 17180917840) (lf 186924762103893) (lf 186924762103893)) (lf 2039929)) (node (node (lf 927828394321764486) (lf 8265006123018195828766) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8855301943827363070096) (lf 8190984947447971807240) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709890928797) (lf 999895880608301104) (lf 123709890928797) (lf 123709890928797)) (lf 70926889394241)) (node (node (lf 837756402579759250) (lf 9298167914032467279916) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860085) (lf 8117206980551277395980) (lf 68723570860085) (lf 68723570860085)) (lf 16443613413) (lf 3211569)) (node (node (lf 106113677910173) (lf 98415418064904) (lf 106113677910173) (lf 106113677910173)) (node (lf 125358017413252) (lf 720654011073822734) (lf 125358017413252) (lf 125358017413252)) (lf 132507192058031) (lf 3482023))) (node (node (node (lf 4765048839) (lf 1080973871932833816) (lf 4765048839) (lf 4765048839)) (node (lf 34637904994319) (lf 96761721282608) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150809) (lf 8781442897289941483546) (lf 14430150809) (lf 14430150809)) (lf 17114816731)) (node (node (lf 792721505079378060) (lf 9297969753449839362088) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 466967) (lf 87970057289736) (lf 466967) (lf 466967)) (node (lf 69825364418591) (lf 122052099571782) (lf 69825364418591) (lf 69825364418591)) (lf 9482770506746634698944)) (node (node (lf 88521223397517) (lf 1144046259230720058) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592303) (lf 693631312455745548) (lf 4362592303) (lf 4362592303)) (lf 8121000009) (lf 3440961)) (node (node (lf 8265006124671490523280) (lf 806229005090111500) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 876623) (lf 999877188910710798) (lf 876623) (lf 876623)) (lf 132507124990128) (lf 3441023))) (node (node (node (lf 7379382255801213173892) (lf 7084324429206577840156) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819226767) (lf 129754385449030) (lf 12819226767) (lf 12819226767)) (node (lf 1008923978503880856) (lf 792721500045443104) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224653533)) (node (node (lf 10268893319) (lf 1080981569588084776) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 6493974564656153624584) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051153) (lf 1071977664975962192) (lf 53332690051153) (lf 53332690051153)) (lf 3244301)) (node (node (lf 86441664369572614550765582) (lf 1080987070099095636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 999876089399001100) (lf 17114325167) (lf 17114325167)) (lf 16040943843) (lf 3293521)) (node (node (lf 11342766243) (lf 999897532962947084) (lf 11342766243) (lf 11342766243)) (node (lf 14832738445) (lf 10737909792) (lf 14832738445) (lf 14832738445)) (lf 2056419) (lf 131951865495580)))) (node (node (node (node (lf 90119) (lf 1116987275252531244) (lf 90119) (lf 90119)) (node (lf 101166882300070) (lf 12013797408) (lf 101166882300070) (lf 101166882300070)) (node (lf 184723389923400) (lf 15972810812) (lf 184723389923400) (lf 184723389923400)) (lf 16443547861)) (node (node (lf 918828892453707908) (lf 1135039057962696732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030833321) (lf 1112519964609069148) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725987057749) (lf 1153009474127659040) (lf 68725987057749) (lf 68725987057749)) (lf 9445881521099733975230)) (node (node (lf 1269787) (lf 1080962878158569516) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1152996279988043784) (lf 1531963) (lf 1531963)) (lf 141302345474209) (lf 3440927)) (node (node (lf 18144022470681) (lf 806222407751811080) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194036617376) (lf 9530032142) (lf 869299194036617376) (lf 869299194036617376)) (lf 9298240007368016167116) (lf 3309929))) (node (node (node (lf 872488965) (lf 131956831551590) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 98416626106394) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443482325) (lf 140752253354076) (lf 16443482325) (lf 16443482325)) (lf 16712114361)) (node (node (lf 79724190736521) (lf 1144046257351671838) (lf 79724190736521) (lf 79724190736521)) (node (lf 417811) (lf 78074452492296) (lf 417811) (lf 417811)) (node (lf 9298167940976811344076) (lf 999895880608383024) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304359002361)) (node (node (lf 981886983952621714) (lf 1080969475362652206) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977645) (lf 84671790792716) (lf 35738221977645) (lf 35738221977645)) (lf 7449927751) (lf 3375413)) (node (node (lf 106113677893785) (lf 135798813491208) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217821735768226848834) (lf 8781370833098833657870) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 9372026984762366017742) (lf 3408249))) (node (node (node (lf 10134610055) (lf 6198817663272125448220) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 98418102501424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430052505) (lf 84667764621338) (lf 14430052505) (lf 14430052505)) (lf 2072701)) (node (node (lf 1812127763) (lf 9297996775047603634216) (lf 1812127763) (lf 1812127763)) (node (lf 1515687) (lf 9127460872) (lf 1515687) (lf 1515687)) (node (lf 140202833862863) (lf 999920069864292422) (lf 140202833862863) (lf 140202833862863)) (lf 3227907)) (node (node (lf 87971467575436) (lf 9150593972437638709312) (lf 87971467575436) (lf 87971467575436)) (node (lf 8523341883) (lf 720652910220017676) (lf 8523341883) (lf 8523341883)) (lf 1621361843396968520) (lf 3227975)) (node (node (lf 6778429475) (lf 1112485874379390988) (lf 6778429475) (lf 6778429475)) (node (lf 12175328519692063621130) (lf 8781641049076476379150) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 958547) (lf 131952669949963))) (node (node (node (lf 7379454317793767399556) (lf 9297933718055750565916) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131404458745999) (lf 140749501890630) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 8707655924293503942688) (lf 1794139) (lf 1794139)) (lf 1153060609606975708)) (node (node (lf 14429708439) (lf 9150593959243499175976) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 8117288043145546956808) (lf 3825639449) (lf 3825639449)) (node (lf 53332689952801) (lf 1153043558988234832) (lf 53332689952801) (lf 53332689952801)) (lf 3162383)) (node (node (lf 122606352326811) (lf 1080990369439334496) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738356260913) (lf 990868890010124300) (lf 35738356260913) (lf 35738356260913)) (lf 2056427) (lf 3539285)) (node (node (lf 15503515811) (lf 1112519959240359948) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 122056528871456) (lf 6376005711) (lf 6376005711)) (lf 1859763) (lf 810734804009386014)))) (node (node (node (node (lf 286739) (lf 864793392700719162) (lf 286739) (lf 286739)) (node (lf 101166882300040) (lf 1466438) (lf 101166882300040) (lf 101166882300040)) (node (lf 6107619411) (lf 14898937926) (lf 6107619411) (lf 6107619411)) (lf 991351)) (node (node (lf 9961593097067773902854) (lf 8486258965512056012830) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751733905) (lf 76974940848136) (lf 106114751733905) (lf 106114751733905)) (node (lf 12839492374438441861148) (lf 9445723845626832846880) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841401)) (node (node (lf 85232590957988797898440714) (lf 1080969475228434476) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16845889723) (lf 1071931485487497224) (lf 16845889723) (lf 16845889723)) (lf 15504023779) (lf 3326241)) (node (node (lf 35736342732825) (lf 1112473779482869768) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933327044768) (lf 130851414065166) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9298226494919463764140) (lf 3195245))) (node (node (node (lf 1122437) (lf 6198808653873847435288) (lf 1122437) (lf 1122437)) (node (lf 7315234829) (lf 1071955127940530202) (lf 7315234829) (lf 7315234829)) (node (lf 52232641470535) (lf 720660606801412122) (lf 52232641470535) (lf 52232641470535)) (lf 8389615723)) (node (node (lf 97316511015049) (lf 8486276985408123666472) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466515) (lf 639585917903945736) (lf 1466515) (lf 1466515)) (node (lf 9298154428528259072156) (lf 8781641067768174051376) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358969585)) (node (node (lf 51129505521691) (lf 8265006135112823734324) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661785629) (lf 9395814412) (lf 33538661785629) (lf 33538661785629)) (lf 135255434215590) (lf 3408183)) (node (node (lf 106113677861009) (lf 1062947927477813256) (lf 106113677861009) (lf 106113677861009)) (node (lf 1646665) (lf 78070023684110) (lf 1646665) (lf 1646665)) (lf 9372026984762097385646) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 8412471988117571960860) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468655) (lf 129754385449020) (lf 16040468655) (lf 16040468655)) (node (lf 15101239449) (lf 1071941381092065306) (lf 15101239449) (lf 15101239449)) (lf 70926889361469)) (node (node (lf 945853788618670227) (lf 1080969474959999016) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466535) (lf 130851011411976) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 1062971565098647622) (lf 140202699579551) (lf 140202699579551)) (lf 3383707)) (node (node (lf 120957017759884) (lf 1144046259633373248) (lf 120957017759884) (lf 120957017759884)) (node (lf 12953575611) (lf 792710504929165324) (lf 12953575611) (lf 12953575611)) (lf 1925227) (lf 3162443)) (node (node (lf 10773132750418941853700) (lf 135799081844748) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 1794255) (lf 10335256602) (lf 1794255) (lf 1794255)) (lf 2023669) (lf 138554572242955))) (node (node (node (lf 1155085) (lf 9297996768450533867548) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681343016) (lf 135804450734160) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376087579) (lf 999887084515196960) (lf 6376087579) (lf 6376087579)) (lf 2089087)) (node (node (lf 1261025489527685128) (lf 1080989266169593896) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8120705081) (lf 792708305905909768) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313249) (lf 8707863122861712195676) (lf 70925010313249) (lf 70925010313249)) (lf 3293455)) (node (node (lf 122606352326799) (lf 1080990369707769956) (lf 122606352326799) (lf 122606352326799)) (node (lf 70922862567473) (lf 1152998479011381260) (lf 70922862567473) (lf 70922862567473)) (lf 1639370194860933164) (lf 3539287)) (node (node (lf 1384489) (lf 806232303759261710) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 11811733552) (lf 7449731143) (lf 7449731143)) (lf 8121131093) (lf 774711504548495400)))) (node (node (node (node (lf 1106053) (lf 963880281084444744) (lf 1106053) (lf 1106053)) (node (lf 128655344124076) (lf 14765416540) (lf 128655344124076) (lf 128655344124076)) (node (lf 981902380739747986) (lf 14764703824) (lf 981902380739747986) (lf 981902380739747986)) (lf 2040055)) (node (node (lf 96217938927759) (lf 7822194193255813709854) (lf 96217938927759) (lf 96217938927759)) (node (lf 8855301943827497320616) (lf 630578718649188360) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103053766869) (lf 8781713116566119088160) (lf 139103053766869) (lf 139103053766869)) (lf 70927023808577)) (node (node (lf 120407194837147) (lf 1080981569856520236) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026781) (lf 8781650052977196253192) (lf 35738222026781) (lf 35738222026781)) (lf 1053968771944571042) (lf 3408175)) (node (node (lf 10625756950164884652056) (lf 74770817638408) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15369674953) (lf 8707556835206096961550) (lf 15369674953) (lf 15369674953)) (lf 13503584176538450182222) (lf 3342701))) (node (node (node (lf 4764803079) (lf 1080956279746527256) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 98417028759584) (lf 15906218125) (lf 15906218125)) (node (lf 14967038103) (lf 792718201510559770) (lf 14967038103) (lf 14967038103)) (lf 16980599019)) (node (node (lf 97317584773261) (lf 7084360464600666636328) (lf 97317584773261) (lf 97317584773261)) (node (lf 134152768102578) (lf 8190993954647226564616) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332690001951) (lf 129749620408380) (lf 53332690001951) (lf 53332690001951)) (lf 141304224686273)) (node (node (lf 33537319477261) (lf 1144046258828066868) (lf 33537319477261) (lf 33537319477261)) (node (lf 95509714830349899919622172) (lf 129751768203276) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6913040425) (lf 3195197)) (node (node (lf 8264866511433774596240) (lf 12013633548) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5436416009) (lf 1062927584633339918) (lf 5436416009) (lf 5436416009)) (lf 141303419363505) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 9297915703657241051164) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458762415) (lf 120958292295750) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101141145) (lf 1071941381092147226) (lf 15101141145) (lf 15101141145)) (lf 141304224768221)) (node (node (lf 2080563219) (lf 1080973873006575656) (lf 2080563219) (lf 2080563219)) (node (lf 2023615) (lf 693629114774667272) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161129118) (lf 1153051255569743942) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293449)) (node (node (lf 18144022421519) (lf 1080989268317077576) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325103) (lf 76970512056332) (lf 12819325103) (lf 12819325103)) (lf 16040960235) (lf 3178833)) (node (node (lf 10773348927599370584068) (lf 990868890009886732) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 1810637) (lf 122056126218266) (lf 1810637) (lf 1810637)) (lf 2007219) (lf 711654512695427100))) (node (node (node (lf 9887652997285959254020) (lf 1080973872201269276) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524526761) (lf 135805524607056) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832853147) (lf 999887084515278880) (lf 14832853147) (lf 14832853147)) (lf 141304358985967)) (node (node (lf 1261038684137005064) (lf 9150620980841263448104) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12416622761) (lf 74771488800776) (lf 12416622761) (lf 12416622761)) (node (lf 15101321437) (lf 8781713150650979549278) (lf 15101321437) (lf 15101321437)) (lf 3424537)) (node (node (lf 122608365592719) (lf 1117024664419237990) (lf 122608365592719) (lf 122608365592719)) (node (lf 96718788228421268288241696) (lf 9445723834631716569100) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132507057873125) (lf 3293533)) (node (node (lf 401449) (lf 135799216062478) (lf 401449) (lf 401449)) (node (lf 7449731087) (lf 129754184122416) (lf 7449731087) (lf 7449731087)) (lf 7852433461) (lf 131952670801960))))) (node (node (node (node (node (lf 155653) (lf 1026915282704957484) (lf 155653) (lf 155653)) (node (lf 97318121824393) (lf 1112518859862933518) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412361) (lf 14764703804) (lf 53331750412361) (lf 53331750412361)) (lf 16980549861)) (node (node (lf 918820095555379332) (lf 1080990364875931676) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030849681) (lf 140746079264848) (lf 132503030849681) (lf 132503030849681)) (node (lf 16846119067) (lf 999887084515360800) (lf 16846119067) (lf 16846119067)) (lf 140204578824415)) (node (node (lf 10805780617) (lf 9298275998224501112872) (lf 10805780617) (lf 10805780617)) (node (lf 12416524441) (lf 999873890375745544) (lf 12416524441) (lf 12416524441)) (lf 141302345490593) (lf 3244315)) (node (node (lf 8191210140627843072142) (lf 135799081689100) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197695665) (lf 87970459942926) (lf 141300197695665) (lf 141300197695665)) (lf 139104127590605) (lf 3440993))) (node (node (node (lf 1335443) (lf 131956428898400) (lf 1335443) (lf 1335443)) (node (lf 3288702989) (lf 15973376110) (lf 3288702989) (lf 3288702989)) (node (lf 1745107) (lf 122060555403356) (lf 1745107) (lf 1745107)) (lf 8658034745)) (node (node (lf 927837190414786694) (lf 1080969474288910366) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 434227) (lf 8707493781512778776584) (lf 434227) (lf 434227)) (node (lf 139103322218701) (lf 1062946276331012144) (lf 139103322218701) (lf 139103322218701)) (lf 70926620958785)) (node (node (lf 981871590655615122) (lf 1080989266438029356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064438813) (lf 8190993956846249820172) (lf 33539064438813) (lf 33539064438813)) (lf 134156258156770) (lf 3244337)) (node (node (lf 106113677910161) (lf 135798813409288) (lf 106113677910161) (lf 106113677910161)) (node (lf 125358554284164) (lf 8117288046444081840142) (lf 125358554284164) (lf 125358554284164)) (lf 140203907735759) (lf 3391859))) (node (node (node (lf 9597689991) (lf 9298059816646293913624) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 98418102419504) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101255881) (lf 84667093450778) (lf 15101255881) (lf 15101255881)) (lf 17114816699)) (node (node (lf 792721505079378056) (lf 7084387486198430908456) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 93696104730989123072213014) (lf 96766150443016) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105784551419033653416149022) (lf 129749620490310) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9482770504547611443392)) (node (node (lf 121506840682651) (lf 1080981571198697536) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592287) (lf 693631313126834188) (lf 4362592287) (lf 4362592287)) (lf 8120999977) (lf 3547567)) (node (node (lf 1335331) (lf 806232303625043980) (lf 1335331) (lf 1335331)) (node (lf 647179) (lf 1062927584633421838) (lf 647179) (lf 647179)) (lf 1153054011731837104) (lf 3473791))) (node (node (node (lf 7379454313395251101828) (lf 7379472334386467536924) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583343) (lf 135805524607046) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867253227672) (lf 792721500716531744) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139104664527069)) (node (node (lf 10671546515) (lf 9298122875837170237480) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 720650711196762120) (lf 1515577) (lf 1515577)) (node (lf 70925010329693) (lf 1153042459476590672) (lf 70925010329693) (lf 70925010329693)) (lf 3260685)) (node (node (lf 88521357615255) (lf 1144046260975550548) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 1062926485121712140) (lf 17114325151) (lf 17114325151)) (lf 16846282987) (lf 3342673)) (node (node (lf 11745435815) (lf 1112511163147206668) (lf 11745435815) (lf 11745435815)) (node (lf 15906480269) (lf 10737991712) (lf 15906480269) (lf 15906480269)) (lf 2056403) (lf 1134992877669023772)))) (node (node (node (node (lf 155655) (lf 864790094165835828) (lf 155655) (lf 155655)) (node (lf 96768366002312) (lf 12013928496) (lf 96768366002312) (lf 96768366002312)) (node (lf 184724396580942) (lf 17180917820) (lf 184724396580942) (lf 184724396580942)) (lf 16443547829)) (node (node (lf 1171471) (lf 1144046257217454108) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 1071986465699643500) (lf 106114751766673) (lf 106114751766673)) (node (lf 12839492374438441861204) (lf 8191345248612301635616) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881518900173848766)) (node (node (lf 85231410240267290920763402) (lf 8486340038001930223660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638710399003) (lf 990866690986868744) (lf 34638710399003) (lf 34638710399003)) (lf 17248821409) (lf 3211553)) (node (node (lf 53328528793629) (lf 1112467182413004808) (lf 53328528793629) (lf 53328528793629)) (node (lf 1153027620231119024) (lf 9530114062) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9298240007368016167084) (lf 3391851))) (node (node (node (lf 73733) (lf 136355549151352) (lf 73733) (lf 73733)) (node (lf 59926672416781) (lf 990890334647713818) (lf 59926672416781) (lf 59926672416781)) (node (lf 2007253) (lf 129757271130206) (lf 2007253) (lf 2007253)) (lf 17249018041)) (node (node (lf 88520417992845) (lf 7084324435803647606824) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482931) (lf 5682236760618164142088) (lf 1482931) (lf 1482931)) (node (lf 8265136760400524181660) (lf 1062946276331094064) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304359002353)) (node (node (lf 1286173) (lf 1144046258425413678) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 87970325725196) (lf 35738221977629) (lf 35738221977629)) (lf 6912794663) (lf 3391797)) (node (node (lf 106113677893777) (lf 990890333439754248) (lf 106113677893777) (lf 106113677893777)) (node (lf 98530627489893313900199942) (lf 792711604440793102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9372026984762366017710) (lf 3424633))) (node (node (node (lf 11208351879) (lf 8264852999531353325596) (lf 11208351879) (lf 11208351879)) (node (lf 11879702695) (lf 12013060156) (lf 11879702695) (lf 11879702695)) (node (lf 16711868569) (lf 990876586591436826) (lf 16711868569) (lf 16711868569)) (lf 68727732019293)) (node (node (lf 5570256915) (lf 7379562412976084877352) (lf 5570256915) (lf 5570256915)) (node (lf 1515671) (lf 120955406614536) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 1062970465587003462) (lf 140202833862815) (lf 140202833862815)) (lf 3318163)) (node (node (lf 990879889489084556) (lf 9298167925027583557696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228243487) (lf 720652910891106316) (lf 4228243487) (lf 4228243487)) (lf 1621351947657871400) (lf 3293511)) (node (node (lf 3557138473) (lf 98415686418444) (lf 3557138473) (lf 3557138473)) (node (lf 1695949) (lf 9445723835731228196878) (lf 1695949) (lf 1695949)) (lf 1007699) (lf 131952670171176))) (node (node (node (lf 106507) (lf 1080959578549895196) (lf 106507) (lf 106507)) (node (lf 8781505959783715618958) (lf 120952453726259) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376104027) (lf 8781442900588476366880) (lf 6376104027) (lf 6376104027)) (lf 1153060609606910172)) (node (node (lf 14429642887) (lf 9298167911833444024360) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 8191075019440519381000) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329633) (lf 1071986461069115472) (lf 70925010329633) (lf 70925010329633)) (lf 3211535)) (node (node (lf 88521357582479) (lf 1117024664016584800) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222010417) (lf 999876089399083020) (lf 35738222010417) (lf 35738222010417)) (lf 1941613) (lf 3359063)) (node (node (lf 15503581351) (lf 1153019920293822476) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 129753110380576) (lf 7449747535) (lf 7449747535)) (lf 1728691) (lf 837756401773658142)))) (node (node (node (node (lf 548883) (lf 1008911879311720512) (lf 548883) (lf 548883)) (node (lf 15772115119) (lf 974918) (lf 15772115119) (lf 15772115119)) (node (lf 14430150867) (lf 15838576710) (lf 14430150867) (lf 14430150867)) (lf 1040503)) (node (node (lf 9961593105863866925062) (lf 1080956280149180446) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132504104607913) (lf 5682227753418909384712) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492372788973043740) (lf 8707863089876363362336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841377)) (node (node (lf 85232590957989897410068490) (lf 9298023798844391161900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16845856923) (lf 1152996279988125704) (lf 16845856923) (lf 16845856923)) (lf 15772459235) (lf 3195173)) (node (node (lf 53330676293661) (lf 806232303356608520) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027619828400288) (lf 6493947546356924235790) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 9298240007367613317292) (lf 3244397))) (node (node (node (lf 1155205) (lf 6346391613663047041048) (lf 1155205) (lf 1155205)) (node (lf 59927477723149) (lf 87965628260384) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672278) (lf 720660607472500762) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523833435)) (node (node (lf 97317584773263) (lf 1080958479843557416) (lf 97317584773263) (lf 97317584773263)) (node (lf 7852236853) (lf 639585918575034376) (lf 7852236853) (lf 7852236853)) (node (lf 9298167940976408625308) (lf 8781713125362212110384) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358904033)) (node (node (lf 33537051025421) (lf 1080969475765305396) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 9395896332) (lf 68723570810925) (lf 68723570810925)) (lf 135255904018598) (lf 3424567)) (node (node (lf 123705863905425) (lf 1071955126732570632) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436416071) (lf 78070694854670) (lf 5436416071) (lf 5436416071)) (lf 9372022478413690945710) (lf 3219847))) (node (node (node (lf 9740061028098481635332) (lf 8486258964412544385052) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 130853897093180) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711852233) (lf 990876586591518746) (lf 16711852233) (lf 16711852233)) (lf 68726792364093)) (node (node (lf 1677910035) (lf 9298023796645367906344) (lf 1677910035) (lf 1677910035)) (node (lf 1466519) (lf 6493947543058389352456) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194702) (lf 1071978764487606342) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178761)) (node (node (lf 1302559) (lf 8486511190180933402696) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 792710505600253964) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 3195211)) (node (node (lf 10773348927599370633250) (lf 98415686582284) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1925327) (lf 10335338522) (lf 1925327) (lf 1925327)) (lf 2056437) (lf 138554572243011))) (node (node (node (lf 1206980094170578948) (lf 8265006121918684200988) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369121227842879528) (lf 135804584968272) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967087323) (lf 1071944679626866720) (lf 14967087323) (lf 14967087323)) (lf 70927023726687)) (node (node (lf 1261038684137005078) (lf 9150611973642008690728) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 3825541145) (lf 792708306576998408) (lf 3825541145) (lf 3825541145)) (node (lf 70925010214945) (lf 9445732885811436437596) (lf 70925010214945) (lf 70925010214945)) (lf 3326223)) (node (node (lf 122608365609119) (lf 9150621013826612281444) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862567457) (lf 8191345237617185357836) (lf 70922862567457) (lf 70922862567457)) (lf 1639378441399517228) (lf 3178845)) (node (node (lf 3288670247) (lf 806241099852414990) (lf 3288670247) (lf 3288670247)) (node (lf 5302181903) (lf 11811815472) (lf 5302181903) (lf 5302181903)) (lf 8121131061) (lf 864783497096069160)))) (node (node (node (node (lf 1204357) (lf 1008916277358231624) (lf 1204357) (lf 1204357)) (node (lf 128655344107682) (lf 14899634270) (lf 128655344107682) (lf 128655344107682)) (node (lf 1744981) (lf 14898937936) (lf 1744981) (lf 1744981)) (lf 2089207)) (node (node (lf 113810124972175) (lf 1080958479172468766) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855234388183685070992) (lf 630578719320277000) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510733455517) (lf 1062946276330930224) (lf 121510733455517) (lf 121510733455517)) (lf 70927023611969)) (node (node (lf 120409073885339) (lf 8412724198492798189612) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311931) (lf 78074720927756) (lf 68723839311931) (lf 68723839311931)) (lf 1876069) (lf 3440943)) (node (node (lf 10625756967207516225564) (lf 98415417982984) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15369576581) (lf 6493974567954688507918) (lf 15369576581) (lf 15369576581)) (lf 13503516619794991923246) (lf 3162479))) (node (node (node (lf 1543626759) (lf 9150341748868272947224) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577741) (lf 135800424103968) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553951382) (lf 792718202181648410) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599003)) (node (node (lf 97317584773257) (lf 7379508369780556333096) (lf 97317584773257) (lf 97317584773257)) (node (lf 134152768102578) (lf 8707502788712033533960) (lf 134152768102578) (lf 134152768102578)) (node (lf 69825498701855) (lf 130849266253884) (lf 69825498701855) (lf 69825498701855)) (lf 141303956250817)) (node (node (lf 51129505521677) (lf 1080969476167958586) (lf 51129505521677) (lf 51129505521677)) (node (lf 95509714816837451367415836) (lf 130851279847436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8121016393) (lf 3277117)) (node (node (lf 8265006124671624773784) (lf 9396215820) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1477224663142154248) (lf 1071934784022298638) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 141303419347121) (lf 3441021))) (node (node (node (lf 110510650499207) (lf 9371702679952213475356) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403519221903) (lf 135804450734150) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950489) (lf 1153006175592775706) (lf 16711950489) (lf 16711950489)) (lf 139105067180253)) (node (node (lf 5838725143) (lf 9150485872852442087464) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 8707556831907562078216) (lf 1368215) (lf 1368215)) (node (lf 9371954918370892693662) (lf 1153052355081388102) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326217)) (node (node (lf 34636831121423) (lf 1080990367828721736) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325087) (lf 990868890009960460) (lf 12819325087) (lf 12819325087)) (lf 15906726115) (lf 3211601)) (node (node (lf 10773348927599370633220) (lf 990890333708189708) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1941709) (lf 129752707727386) (lf 1941709) (lf 1941709)) (lf 2056439) (lf 756690508969213980))) (node (node (node (lf 95117487743109) (lf 1080987066340999196) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030849709) (lf 130853897093200) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967070931) (lf 1062937480237989920) (lf 14967070931) (lf 14967070931)) (lf 141304358985951)) (node (node (lf 88520954929289) (lf 9298194933431208296488) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 990866690986704904) (lf 16711622837) (lf 16711622837)) (lf 141302345490653) (lf 3473689)) (node (node (lf 7010483411371519295630) (lf 1144046262183510118) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115691323553) (lf 8707863078881247084556) (lf 106115691323553) (lf 106115691323553)) (lf 139104127639781) (lf 3342685)) (node (node (lf 3825541129) (lf 135799216144398) (lf 3825541129) (lf 3825541129)) (node (lf 16040845519) (lf 130853695766576) (lf 16040845519) (lf 16040845519)) (lf 16980582645) (lf 1134999474738790440))))) (node (node (node (node (node (lf 286725) (lf 1035922481959714860) (lf 286725) (lf 286725)) (node (lf 101716705222793) (lf 1071955127135223822) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513262256791076936) (lf 14898937916) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549845)) (node (node (lf 918828891648401540) (lf 9150620974244193681436) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751766697) (lf 999920075568562268) (lf 106114751766697) (lf 106114751766697)) (node (lf 9224371956933029675162) (lf 1062937480238071840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881521099734106334)) (node (node (lf 12416458905) (lf 9372080988917983051816) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 1062924286098456584) (lf 16711622825) (lf 16711622825)) (lf 17248821469) (lf 3277083)) (node (node (lf 8191210140077751713934) (lf 630578718045208584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695649) (lf 96766553096206) (lf 141300197695649) (lf 141300197695649)) (lf 139104127590573) (lf 3211625))) (node (node (node (lf 89070240841860) (lf 1135030261064368224) (lf 89070240841860) (lf 89070240841860)) (node (lf 7315267629) (lf 16577839214) (lf 7315267629) (lf 7315267629)) (node (lf 14832804051) (lf 129757136912476) (lf 14832804051) (lf 14832804051)) (lf 13872528070710259515448)) (node (node (lf 927837191354318991) (lf 1080973872335487006) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 483379) (lf 8781280757807751200776) (lf 483379) (lf 483379)) (node (lf 139103322218653) (lf 1071953475719970864) (lf 139103322218653) (lf 139103322218653)) (lf 14167680482238421270592)) (node (node (lf 981886983952629915) (lf 1080990365949673516) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860077) (lf 8781289767206029213708) (lf 68723570860077) (lf 68723570860077)) (lf 1892455) (lf 3309873)) (node (node (lf 123705863954577) (lf 98415418146824) (lf 123705863954577) (lf 123705863954577)) (node (lf 125358554316932) (lf 8191075022739054264334) (lf 125358554316932) (lf 125358554316932)) (lf 140203907735727) (lf 3424627))) (node (node (node (lf 10134560903) (lf 1080987066072563736) (lf 10134560903) (lf 10134560903)) (node (lf 11142112670088899641358) (lf 96765009772592) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16711950551) (lf 990876586591354906) (lf 16711950551) (lf 16711950551)) (lf 16846250171)) (node (node (lf 792721505079361672) (lf 8412553059507934543912) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515699) (lf 9127297032) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664121374) (lf 130849266335814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9482761497348356702400)) (node (node (lf 121506572230797) (lf 8412724209487914467392) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523358271) (lf 693631313797922828) (lf 8523358271) (lf 8523358271)) (lf 6778593321) (lf 3162439)) (node (node (lf 1368227) (lf 1112477078286237708) (lf 1368227) (lf 1368227)) (node (lf 876611) (lf 1071934784022380558) (lf 876611) (lf 876611)) (lf 140753663541424) (lf 3211649))) (node (node (node (lf 7379454317793297612932) (lf 8264916049926136627228) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452239) (lf 130853897093190) (lf 16040452239) (lf 16040452239)) (node (lf 1117015867253129368) (lf 8117360113933724549152) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445872513900345131228)) (node (node (lf 14429642899) (lf 8486511172588747358248) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 720650711867850760) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051105) (lf 1062971565098647632) (lf 53332690051105) (lf 53332690051105)) (lf 3293453)) (node (node (lf 88521357615247) (lf 1080987070233313366) (lf 88521357615247) (lf 88521357615247)) (node (lf 9371810785588751483038) (lf 1071933684510670860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1958123) (lf 3391829)) (node (node (lf 11342766215) (lf 1062947927746248716) (lf 11342766215) (lf 11342766215)) (node (lf 1695823) (lf 10738073632) (lf 1695823) (lf 1695823)) (lf 2056371) (lf 756691608480841758)))) (node (node (node (node (lf 286727) (lf 900818891184865332) (lf 286727) (lf 286727)) (node (lf 101166412513416) (lf 1466428) (lf 101166412513416) (lf 101166412513416)) (node (lf 184724396580936) (lf 655430) (lf 184724396580936) (lf 184724396580936)) (lf 16443416757)) (node (node (lf 25840603750407) (lf 6346436652957855711262) (lf 25840603750407) (lf 25840603750407)) (node (lf 132504104607917) (lf 1112519965682810988) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839366271999406669852) (lf 8707854082677108604960) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9408965512754617893054)) (node (node (lf 85232590831888008332066826) (lf 8265006130714777223212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 67624059232283) (lf 999873890375827464) (lf 67624059232283) (lf 67624059232283)) (lf 1153045214564941984) (lf 3277089)) (node (node (lf 53328528793625) (lf 12013600776) (lf 53328528793625) (lf 53328528793625)) (node (lf 1153027620231119008) (lf 120955809267726) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8855504637150434525356) (lf 3441003))) (node (node (node (lf 106501) (lf 138554572406908) (lf 106501) (lf 106501)) (node (lf 4094009357) (lf 1062947928685772826) (lf 4094009357) (lf 4094009357)) (node (lf 16443482325) (lf 130857722298476) (lf 16443482325) (lf 16443482325)) (lf 1153058410315284664)) (node (node (lf 97316511015053) (lf 8264916056523206393896) (lf 97316511015053) (lf 97316511015053)) (node (lf 1532083) (lf 5903597689503081414664) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344028) (lf 1071953475720052784) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304359002337)) (node (node (lf 18143888236557) (lf 1080966177230372916) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311925) (lf 96766418878476) (lf 68723839311925) (lf 68723839311925)) (lf 135255904018658) (lf 3522869)) (node (node (lf 123705863938193) (lf 1112510063367127048) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 792711605111881742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8855513644349823500462) (lf 3449251))) (node (node (node (lf 747680011046158471) (lf 7084306414808068325404) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12819243183) (lf 16576462908) (lf 12819243183) (lf 12819243183)) (node (lf 15101239497) (lf 999883785980395546) (lf 15101239497) (lf 15101239497)) (lf 70926889492573)) (node (node (lf 10403111059) (lf 8265006128515753967656) (lf 10403111059) (lf 10403111059)) (node (lf 2023609) (lf 122054918258696) (lf 2023609) (lf 2023609)) (node (lf 122610245099679) (lf 1071977664975962182) (lf 122610245099679) (lf 122610245099679)) (lf 3514795)) (node (node (lf 120957017759898) (lf 1117024661869101120) (lf 120957017759898) (lf 120957017759898)) (node (lf 8523341871) (lf 720652911562194956) (lf 8523341871) (lf 8523341871)) (lf 1621361843396739112) (lf 3424585)) (node (node (lf 6778429481) (lf 76970511982604) (lf 6778429481) (lf 6778429481)) (node (lf 1794253) (lf 87971265249306) (lf 1794253) (lf 1794253)) (lf 679987) (lf 131952938606636))) (node (node (node (lf 122891) (lf 6862999529118679597084) (lf 122891) (lf 122891)) (node (lf 1450033) (lf 120958292295760) (lf 1450033) (lf 1450033)) (node (lf 6241869907) (lf 87965628334112) (lf 6241869907) (lf 6241869907)) (lf 1139548161054703836)) (node (node (lf 7895918115861830975622) (lf 9371954888128416448552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 8707583853505326350344) (lf 4362543145) (lf 4362543145)) (node (lf 70925010313297) (lf 1153051255569743952) (lf 70925010313297) (lf 70925010313297)) (lf 3244303)) (node (node (lf 122606352326807) (lf 1135039062526099552) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222010401) (lf 1062926485121794060) (lf 35738222010401) (lf 35738222010401)) (lf 68726792478765) (lf 3424599)) (node (node (lf 15503515783) (lf 12013649934) (lf 15503515783) (lf 15503515783)) (node (lf 5436465167) (lf 130852622024736) (lf 5436465167) (lf 5436465167)) (lf 9224480056518695862450) (lf 864777999537930270)))) (node (node (node (node (lf 548899) (lf 131954281414720) (lf 548899) (lf 548899)) (node (lf 102266259734690) (lf 1466448) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698586323) (lf 15972810822) (lf 14698586323) (lf 14698586323)) (lf 974951)) (node (node (lf 9961593105864873598986) (lf 9150341752166807830558) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132503030800529) (lf 5903588682303826657288) (lf 132503030800529) (lf 132503030800529)) (node (lf 12839492374438441811996) (lf 8781650066171335786528) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841345)) (node (node (lf 87421711769747) (lf 8486403088396713525292) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004372998078618) (lf 8707854069482969071624) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15369789603) (lf 3227941)) (node (node (lf 53330676293657) (lf 1112477078017802248) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 693632412638461966) (lf 581699) (lf 581699)) (lf 1957999) (lf 3260781))) (node (node (node (lf 1105927) (lf 7379454317788934766616) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 98417028677664) (lf 11879686285) (lf 11879686285)) (node (lf 12618104419007622332438) (lf 720660608143589402) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523833403)) (node (node (lf 88520417976457) (lf 9297933724652820332584) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966136882) (lf 639585919246123016) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1826911) (lf 120952453644348) (lf 1826911) (lf 1826911)) (lf 141304224751857)) (node (node (lf 51129237069837) (lf 1080987067951611956) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 120955675049996) (lf 68723570810909) (lf 68723570810909)) (lf 8121016421) (lf 3522871)) (node (node (lf 123708011454609) (lf 806222408020246540) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453641) (lf 990869989521670158) (lf 44535120453641) (lf 44535120453641)) (lf 141303419363565) (lf 3375485))) (node (node (node (lf 9740205143286557491204) (lf 1080956280014962716) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 12013142086) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711852185) (lf 999883785980477466) (lf 16711852185) (lf 16711852185)) (lf 114852675792889672658288700)) (node (node (lf 2080579607) (lf 9371810772940340330536) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 693629113432489992) (lf 1564839) (lf 1564839)) (node (lf 8265145767599913156766) (lf 1153043558988234822) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211529)) (node (node (lf 18144022454287) (lf 1080987069293789256) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 8117360102938608271372) (lf 12953575583) (lf 12953575583)) (lf 8255283307) (lf 3244363)) (node (node (lf 10773348923201055637508) (lf 76973800554508) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 1925339) (lf 10335420442) (lf 1925339) (lf 1925339)) (lf 2007267) (lf 900803498022076440))) (node (node (node (lf 1206988890263601156) (lf 1080969474154692636) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369129474381430828) (lf 129749620490291) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832853203) (lf 87966299504672) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634747966)) (node (node (lf 1261038683667218440) (lf 9298185926231953539112) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639513) (lf 8117360100739585015816) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450596896) (lf 8781713149551467921500) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3375385)) (node (node (lf 122606218076303) (lf 1117024664285020260) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862469153) (lf 8707854071681992327180) (lf 70922862469153) (lf 70922862469153)) (lf 13429788191944845590572) (lf 3195229)) (node (node (lf 26940786663433) (lf 98415820636174) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 120958090969136) (lf 7449862223) (lf 7449862223)) (lf 8389566549) (lf 1008898685172187176)))) (node (node (node (node (lf 1335429) (lf 1035937875122503752) (lf 1335429) (lf 1335429)) (node (lf 128655344124066) (lf 15839158380) (lf 128655344124066) (lf 128655344124066)) (node (lf 186923151433810) (lf 15838576720) (lf 186923151433810) (lf 186923151433810)) (lf 2023655)) (node (node (lf 113811198713999) (lf 9150359766565317345310) (lf 113811198713999) (lf 113811198713999)) (node (lf 8855301943827497320592) (lf 630578719991365640) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 139103053766813) (lf 96762392526896) (lf 139103053766813) (lf 139103053766813)) (lf 70926889590881)) (node (node (lf 102815008776339) (lf 1080987067414741036) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 639588117598289932) (lf 33539064504365) (lf 33539064504365)) (lf 893029) (lf 3457327)) (node (node (lf 10625756967207516209176) (lf 74774777135112) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 125358554317000) (lf 720654009731645454) (lf 125358554317000) (lf 125358554317000)) (lf 13503584176538449985582) (lf 3285391))) (node (node (node (lf 2617368583) (lf 1080958478769815576) (lf 2617368583) (lf 2617368583)) (node (lf 129754184654988) (lf 1071955128343183392) (lf 129754184654988) (lf 129754184654988)) (node (lf 14430150857) (lf 8117360110635189665818) (lf 14430150857) (lf 14430150857)) (lf 16980598971)) (node (node (lf 720655664502898824) (lf 8412526037910170271784) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16376045746) (lf 8781289765007005958152) (lf 16376045746) (lf 16376045746)) (node (lf 69825364451415) (lf 1071977664975962172) (lf 69825364451415) (lf 69825364451415)) (lf 9482770506747171700960)) (node (node (lf 51131384602653) (lf 1080987068354265146) (lf 51131384602653) (lf 51131384602653)) (node (lf 95509714830349899516968988) (lf 140746884644876) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8121016361) (lf 3309885)) (node (node (lf 8265006124671624773776) (lf 16577036300) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646729) (lf 1152999578522927118) (lf 1646729) (lf 1646729)) (lf 140753663541484) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 6641602571436743295004) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419407) (lf 122057803939910) (lf 11745419407) (lf 11745419407)) (node (lf 16711753881) (lf 8781641055673546145818) (lf 16711753881) (lf 16711753881)) (lf 141304224719085)) (node (node (lf 10268893331) (lf 9298059825442386935848) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 8781343808202534502408) (lf 2023591) (lf 2023591)) (node (lf 9371950412022486253726) (lf 999920069864292432) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178765)) (node (node (lf 52229017165839) (lf 1117024662405972040) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325179) (lf 76971183226892) (lf 17114325179) (lf 17114325179)) (lf 16846266603) (lf 3244369)) (node (node (lf 3154452519) (lf 990868891822161932) (lf 3154452519) (lf 3154452519)) (node (lf 1679501) (lf 130852219371546) (lf 1679501) (lf 1679501)) (lf 2023651) (lf 774704907478728732))) (node (node (node (lf 95118293082253) (lf 9298167905236374257692) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783081) (lf 135805658841168) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846151899) (lf 1071944679626948640) (lf 16846151899) (lf 16846151899)) (lf 141304358887647)) (node (node (lf 10805780631) (lf 1117024660258488360) (lf 10805780631) (lf 10805780631)) (node (lf 12953526441) (lf 1071931485487333384) (lf 12953526441) (lf 12953526441)) (lf 123710025212065) (lf 3490073)) (node (node (lf 8191075032088930599054) (lf 1135043461646352504) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744817) (lf 8781650055176219508748) (lf 141300197744817) (lf 141300197744817)) (lf 139104396091621) (lf 3162463)) (node (node (lf 466985) (lf 990890333842407438) (lf 466985) (lf 466985)) (node (lf 14966972559) (lf 140749300564016) (lf 14966972559) (lf 14966972559)) (lf 16712114405) (lf 864785696119324716))))) (node (node (node (node (node (lf 548869) (lf 131952939237420) (lf 548869) (lf 548869)) (node (lf 828759099802173576) (lf 12013748250) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1513262256791076936) (lf 15838576700) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549813)) (node (node (lf 918828892453732493) (lf 1117024659453181980) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390276241) (lf 1071977669606621276) (lf 97318390276241) (lf 97318390276241)) (node (lf 1810525) (lf 1071944679627030560) (lf 1810525) (lf 1810525)) (lf 9445881521099734106302)) (node (node (lf 12416393353) (lf 8486313016404165951532) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 1071931485487415304) (lf 16711622809) (lf 16711622809)) (lf 15101304993) (lf 3359007)) (node (node (lf 1318945) (lf 806221308240166920) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 9529950222) (lf 141300197630113) (lf 141300197630113)) (lf 139104127393965) (lf 3228009))) (node (node (node (lf 1089541) (lf 1135032460087623780) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 98416626024474) (lf 33538393350157) (lf 33538393350157)) (node (lf 1810645) (lf 130856648556636) (lf 1810645) (lf 1810645)) (lf 17249018101)) (node (node (lf 927837191354310790) (lf 1080987066475216926) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 417827) (lf 9445363544462503018504) (lf 417827) (lf 417827)) (node (lf 139103053717661) (lf 990888681219424304) (lf 139103053717661) (lf 139103053717661)) (lf 14167680481138641207360)) (node (node (lf 981886983818403986) (lf 1144046258291195948) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860061) (lf 9445372553860781031436) (lf 68723570860061) (lf 68723570860061)) (lf 6913024071) (lf 3326257)) (node (node (lf 123708011454623) (lf 74774777298952) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 8707583856803861233678) (lf 56630687899719) (lf 56630687899719)) (lf 140203773452463) (lf 3252619))) (node (node (node (lf 11208302727) (lf 1144046256949018648) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567662002214) (lf 135801497763888) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711868617) (lf 1071941381091983386) (lf 16711868617) (lf 16711868617)) (lf 16846119099)) (node (node (lf 1204243) (lf 1080966176425066536) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 9127378952) (lf 1564857) (lf 1564857)) (node (lf 140202833862875) (lf 140746078945350) (lf 140202833862875) (lf 140202833862875)) (lf 3162371)) (node (node (lf 121506840682637) (lf 1080987068756918336) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341807) (lf 8117261023746805940236) (lf 4228341807) (lf 4228341807)) (lf 8120770601) (lf 3211591)) (node (node (lf 1859747) (lf 806241099718197260) (lf 1859747) (lf 1859747)) (node (lf 876635) (lf 1152999578523009038) (lf 876635) (lf 876635)) (lf 140753663525040) (lf 774706001822973982))) (node (node (node (lf 7379454317793767399558) (lf 8486276978811053899804) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403384938639) (lf 135805658841158) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867118911640) (lf 8191147090228696973344) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1153060609606975724)) (node (node (lf 10671546503) (lf 1080987067146305576) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 720650712538939400) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329681) (lf 1071978764487606352) (lf 70925010329681) (lf 70925010329681)) (lf 3326221)) (node (node (lf 105014166282395) (lf 1144046261109768278) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 1152998479011299340) (lf 1581121) (lf 1581121)) (lf 1925347) (lf 3424597)) (node (node (lf 15503532199) (lf 1071955127001006092) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 120957017227296) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 774706006990356510)))) (node (node (node (node (lf 548871) (lf 131953476108340) (lf 548871) (lf 548871)) (node (lf 828759099802173576) (lf 573491) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 14764703814) (lf 5839167571) (lf 5839167571)) (lf 9298276040562678857908)) (node (node (lf 9961448981879698046982) (lf 7379454321087469649950) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132503030833297) (lf 5239505895649074839560) (lf 132503030833297) (lf 132503030833297)) (node (lf 105181121531399715726983196) (lf 8781641058972081029152) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2105473)) (node (node (lf 85232590957989897477251082) (lf 8486367059599694495788) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325083) (lf 1062924286098538504) (lf 12819325083) (lf 12819325083)) (lf 1859683) (lf 3293473)) (node (node (lf 53330676293663) (lf 806229004821676040) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231053472) (lf 129751902421006) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 9298240007368015970476) (lf 3178861))) (node (node (node (lf 9463472261) (lf 139654084034686) (lf 9463472261) (lf 9463472261)) (node (lf 7315365933) (lf 1112518860668239898) (lf 7315365933) (lf 7315365933)) (node (lf 1761367) (lf 140753327095916) (lf 1761367) (lf 1761367)) (lf 8523849851)) (node (node (lf 88520417992841) (lf 8412490009113151242280) (lf 88520417992841) (lf 88520417992841)) (node (lf 1466531) (lf 6493893499862860808200) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811278492) (lf 8191345257408394657840) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304359002305)) (node (node (lf 33537319477275) (lf 9297996781644673400884) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221912093) (lf 9395732492) (lf 35738221912093) (lf 35738221912093)) (lf 1108016365720846502) (lf 3359031)) (node (node (lf 123708011454621) (lf 999897532694511624) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 8117360104038119899150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9372026984762365821102) (lf 3506553))) (node (node (node (lf 1122313) (lf 8264898035527627112476) (lf 1122313) (lf 1122313)) (node (lf 11879702671) (lf 120958292295740) (lf 11879702671) (lf 11879702671)) (node (lf 16711950549) (lf 1062934181703106586) (lf 16711950549) (lf 16711950549)) (lf 70926889492541)) (node (node (lf 14161240211) (lf 8486367057400671240232) (lf 14161240211) (lf 14161240211)) (node (lf 1564851) (lf 129751499767816) (lf 1564851) (lf 1564851)) (node (lf 140202699612319) (lf 1153042459476590662) (lf 140202699612319) (lf 140202699612319)) (lf 3547567)) (node (node (lf 120956816408716) (lf 1135039060378615872) (lf 120956816408716) (lf 120956816408716)) (node (lf 8523341855) (lf 8117288045344570212364) (lf 8523341855) (lf 8523341855)) (lf 1621361843262521384) (lf 3457353)) (node (node (lf 6778429485) (lf 98415686500364) (lf 6778429485) (lf 6778429485)) (node (lf 1925325) (lf 96767358402586) (lf 1925325) (lf 1925325)) (lf 111830139851395718072385586) (lf 131956831207435))) (node (node (node (lf 221195) (lf 9297969746852769595420) (lf 221195) (lf 221195)) (node (lf 35737416622121) (lf 120954265763920) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869851) (lf 990879885126238240) (lf 6241869851) (lf 6241869851)) (lf 1153060609204256988)) (node (node (lf 1253401) (lf 8486529186987256873000) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 8781370829800298774536) (lf 4362543129) (lf 4362543129)) (node (lf 53332555735073) (lf 1153052355081388112) (lf 53332555735073) (lf 53332555735073)) (lf 3260687)) (node (node (lf 105014166282383) (lf 1144046261780856928) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221944865) (lf 1071933684510752780) (lf 35738221944865) (lf 35738221944865)) (lf 1639378441399517284) (lf 3473751)) (node (node (lf 8486285992611741450374) (lf 806229005224329230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 11811651632) (lf 6375989319) (lf 6375989319)) (lf 8389599349) (lf 131951999713310)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135012668878323776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654538801314) (lf 2023504) (lf 128654538801314) (lf 128654538801314)) (node (lf 14295916691) (lf 17180917830) (lf 14295916691) (lf 14295916691)) (lf 974935)) (node (node (lf 96216999387271) (lf 7084324430306089467934) (lf 96216999387271) (lf 96216999387271)) (node (lf 132504104607889) (lf 6493884492663606050824) (lf 132504104607889) (lf 132504104607889)) (node (lf 139103322218715) (lf 9445732852826087604256) (lf 139103322218715) (lf 139103322218715)) (lf 70927023808609)) (node (node (lf 102815008792731) (lf 1080973873275011116) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026805) (lf 8781641045777941495816) (lf 35738222026805) (lf 35738222026805)) (lf 15504007331) (lf 3309861)) (node (node (lf 10625612834976808796184) (lf 806241099449761800) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15369609417) (lf 693632413309550606) (lf 15369609417) (lf 15369609417)) (lf 69826438324271) (lf 3309933))) (node (node (node (lf 1006706695) (lf 8486258962213521129496) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 135800424022048) (lf 15906250925) (lf 15906250925)) (node (lf 14967038163) (lf 8117288053041151606810) (lf 14967038163) (lf 14967038163)) (lf 17114833147)) (node (node (lf 97316510998665) (lf 6862999535715749363752) (lf 97316510998665) (lf 97316510998665)) (node (lf 12349513906) (lf 8117206978352254140424) (lf 12349513906) (lf 12349513906)) (node (lf 69825498701911) (lf 122052099489852) (lf 69825498701911) (lf 69825498701911)) (lf 141304224751809)) (node (node (lf 51131384569883) (lf 1135039059573309492) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 122055186694156) (lf 68723570745373) (lf 68723570745373)) (lf 6913040457) (lf 3178813)) (node (node (lf 7084274890716363292816) (lf 1112467182681440268) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4899528713) (lf 999877188910628878) (lf 4899528713) (lf 4899528713)) (lf 132507192107185) (lf 3391869))) (node (node (node (lf 9740205152082650513412) (lf 9150341751067296202780) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015240155279) (lf 16576544838) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711950537) (lf 1062934181703188506) (lf 16711950537) (lf 16711950537)) (lf 141304224768237)) (node (node (lf 5838675991) (lf 8265042157312772997160) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 693629114103578632) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194654) (lf 1071986461069115462) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227913)) (node (node (lf 52229017165851) (lf 8486529204579442917448) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114341567) (lf 8191147079233580695564) (lf 17114341567) (lf 17114341567)) (lf 13355992209000642732130) (lf 3293515)) (node (node (lf 10773348927599102148612) (lf 135799081926668) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 128657491869900) (lf 120956614574106) (lf 128657491869900) (lf 128657491869900)) (lf 2007251) (lf 131951597060120))) (node (node (node (lf 1206988891270258698) (lf 9298023790048298139676) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369129474381414440) (lf 129750358917200) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16846135515) (lf 990879885126320160) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186634616894)) (node (node (lf 10330428900450345598984) (lf 1080990365681238056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526453) (lf 8781442887394336833544) (lf 12953526453) (lf 12953526453)) (node (lf 12987084341976316379168) (lf 9445795936206219739228) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3408153)) (node (node (lf 122606218043535) (lf 1144046262049292388) (lf 122606218043535) (lf 122606218043535)) (node (lf 96716463925156082222497824) (lf 8781641047976964751372) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1639378441399468076) (lf 3277149)) (node (node (lf 3288670217) (lf 98415820718094) (lf 3288670217) (lf 3288670217)) (node (lf 6375989263) (lf 122057602613296) (lf 6375989263) (lf 6375989263)) (lf 8389566517) (lf 1026913083681701928)))) (node (node (node (node (lf 1204359) (lf 131954818285640) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 16577822828) (lf 1417261) (lf 1417261)) (node (lf 186924762046546) (lf 15972810832) (lf 186924762046546) (lf 186924762046546)) (lf 2023639)) (node (node (lf 783713206245908614) (lf 1080962877219045406) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8855301943827497287824) (lf 8117197971152999383048) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 139103322218709) (lf 990888681219342384) (lf 139103322218709) (lf 139103322218709)) (lf 70926889590849)) (node (node (lf 120409073901723) (lf 9150593961442522431532) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504349) (lf 639588118269378572) (lf 33539064504349) (lf 33539064504349)) (lf 15906676963) (lf 3178801)) (node (node (lf 88521357631633) (lf 135798813327368) (lf 88521357631633) (lf 88521357631633)) (node (lf 116561924391044) (lf 720654010402734094) (lf 116561924391044) (lf 116561924391044)) (lf 140203907735787) (lf 3309935))) (node (node (node (lf 4764852231) (lf 7379562404179991855128) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 98418102337584) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 8191147086930162090010) (lf 16711868629) (lf 16711868629)) (lf 17114816747)) (node (node (lf 792713258540826760) (lf 1080962877890134056) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 516153) (lf 84671522357256) (lf 516153) (lf 516153)) (node (lf 69825364451359) (lf 120952453726278) (lf 69825364451359) (lf 69825364451359)) (lf 9482770506747171569856)) (node (node (lf 51131384569869) (lf 1135039059975962682) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 5903651734897633214476) (lf 1564735) (lf 1564735)) (lf 6912811049) (lf 3350935)) (node (node (lf 8265006124671624741008) (lf 693631311851765772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 745551) (lf 990869989521752078) (lf 745551) (lf 745551)) (lf 1153054011731837104) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 6862963500321660567580) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452263) (lf 135804584968262) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867253227720) (lf 8781713113267584204826) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304224719069)) (node (node (lf 10671562903) (lf 1080980470076440616) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 9445426594857286320136) (lf 2023575) (lf 2023575)) (node (lf 1843297) (lf 1062970465587003472) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 52228882915343) (lf 1144046260170244168) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 990868890010042380) (lf 12819226783) (lf 12819226783)) (lf 1941739) (lf 3260753)) (node (node (lf 6912598055) (lf 1112510063635562508) (lf 6912598055) (lf 6912598055)) (node (lf 15906611405) (lf 96767761055776) (lf 15906611405) (lf 15906611405)) (lf 2023603) (lf 864776900026302492))) (node (node (node (lf 112711552868493) (lf 8486529180390187106332) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524493969) (lf 140746078945331) (lf 97318524493969) (lf 97318524493969)) (node (lf 14967070875) (lf 1153009474127577120) (lf 14967070875) (lf 14967070875)) (lf 141304358887615)) (node (node (lf 10268893321) (lf 1135039058768003112) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 74772159971336) (lf 12953526425) (lf 12953526425)) (lf 17248821471) (lf 3162395)) (node (node (lf 8191210140627843104918) (lf 1144050660901109880) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744801) (lf 9445732841830971326476) (lf 141300197744801) (lf 141300197744801)) (lf 132507057823917) (lf 3318163)) (node (node (lf 335881) (lf 1112510063769780238) (lf 335881) (lf 335881)) (node (lf 16040714383) (lf 573500) (lf 16040714383) (lf 16040714383)) (lf 16712114389) (lf 900814493138354220))))))
set_option maxRecDepth 524288 in
private def p26186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b41f28e19196e2eec5db8bb106e21a9c5598813173e02d46fa8bb50cd6388a6fac4fd1c21204e1f683e9176e1e543ce87770f221ecc3e283e5077e13cc35286711026387c5da481388e637d2353c3ed07d22edc1f58bbb0f2a1e743bb87910f661f143ad868f07ca0efc02788130a0238445da866b09da122c20686a7104a252c20d83b10c4206c42334e1187c2051c23984d9095612bc34186050ccd204e3478b9f071e030c2798817102613e43354cb79c320f0460985730f2a1e743bb87910f661c84347826d07ca32dc7128af906e209d411f80a501560e3c7084e25808602a40504e118e4209b41f283bf06e209d411f80a5014e02a400f8ae509e638445808e1f827a1242708cae509e60fa4581868f07ca13e47084cb79c320f0460985730f221ecc390868f07d20f9470f80ab0142029400c823f1c0a09d43358371196e32d4711c50109da209270fc3c1182615cc3c887b30eb6387c63684f31c430ee42064e1f8782304c2b987910f661c8470ec3711c37080413b4e1187c2243403e88730cde384463c812f189938661f68b890782304c2b987910f661c841f28e191c262b1c70ac043015e0282709ce150086384c0534e1998262cc470bc0291be5385613680c5014a384e11f827506e20dd46364e1188e63802707c3391c1b0c24705c565043937f65b183e507861b7c6fe8077008604e405080af18f5382609c80769c0f11fc0914d3987860efc09f8d389227244c03e88169c0b0f8405581470105380e1e08c7b18da08a42b94e0189b2251c6ffc59f0b8537f636f8791078215cc5828b631bf700a403a4df9881a09dc6fbcdb50ec137d627c84d89be70f046e64df18c3e186c26e4def89be372c2574ded8c3e186c2694deb82f20d840534de985a217a42974de780e61b7436f87b10f661bfc36a810d0016015a6f2c0b31bc7096c0514ddb841623626e5cdcb07ce376c2768c169bc307dc02b4dd78052015a6e5c3db07ce0fb41e183c11b960f741ec8dd71bc22ee45da8dc7163937861ec8dd707ba0f9c60783e707d60f0c1e084df079a0f2c2778ddf02e2136433e8b651b8e335a6efcc7b1b8e2d2a6ebc3e707d60fb426f83cd079632d465d8bb109de19f46eb8c6c9bbb05c40ba8c329bb70f641f38c0e8e0b1e743824dd98b5e16e411e47098b7216ba06cc10f0222036438481609baf05c426c4dd58cfa13626e9c03100c937460fc8d469b171e3c3cb87b10efe1bfc3728d8a9b9f08ac6e6cdbf00e9372e1f38dc987d230426e3c653046604fc6e2c5731a1a01da3bccda90ef1370e1bf838505c1370615882af004936fe68685729a8b00a41008d449b7b07c413b4dbb8d8a169435f4db984ca028a6dbc62b08c536d63bf87249b6705940914db1870a1b126d7c3e3011134be1ef8d2e9b5b05ac0b782e09b5713bc2064da98efe1e5a26dc3dd0111135e26d83d109ad168e1e983d509a9167e2d1859f07ad1cbe30d835d0e5d1a2630d86889b4f00c41de83a28dd31ba43d886d29b4b0b2c16381849b4713f42574da180ea367e2038d9d8dce1cfc3b14d9b8dc2366602b8d978f4e1b5a6cac6eb1b271ecc3c847bd8f7e1ef2316c619060a18b26c8c47102be04326c7c1af071d36360d5838e9b1701cc001810c9b131d143c74d879a221b726c2c7490f4e1bb26c1c77d0f621d626b5cd6b0569360630c862c9aff040c0304d678c32359a6bec619060a359a6a7c5e30cd11cb61b085ac85af180c16b47098586353c38446cf8d9e1cb215ac2a3056935ee30d86370d090bde3dc876485730aac17b8607057135e630e8d688f5f1d043d5c7ad0f551cae30186688d9b1b343d742bd85560af216bc57d0ccd060639587a882fb05f416b81809aef1ecc3854d7597a204d46014d738c0e19a237cc7ad0df135c630c85fd1ad20b243164d6f8c32180417d862c9ad735ac07946f78f721bda6b6c76b0de935ae39586f69ad31444298472b8f721caa397c6430d111b46368872f0585359e2fd862c8dfb182c15d46cd8d9a1bf26b2c2ad0c36190c2f642bb85560aea3b5c7bf0ed5358e31b86868cdf11e409142b785560ada335c66f0ba619aa6b0c84d11720c7c4614d5f8c0619b46aec5e10a450e4e302866c871f0e4c163838e9ab70b1c16a820c9ab325344be869512fd355e0a387898066020a1c1c38306fa0b82365c6cb0f11355617e820f1aa70b541c54cff806633fa6a8c71b1a9f1eb43994d4d80660f740424d4b85fa0c0c0df4d498f221ecc3c247c38f861c763d0871c8423079c299420b84160b241084d47805a088c6a2c0751a8709cc6a0c6df0f661c8269fc3b71a4134f612885ac9a7708041394d3980ee124469bc6e31a6b1e743bb4d338a3a07fc0ea4d31805607fc02b4d2f8abe0f5a696c55907ad34ae11c858c8e2f1dfc38b4d2988f617b2693c2430125349623f83d69a1700b468580749a47194c2ba407580d601d2690c03900ad024e03680929a3f093c0514d1d860608223d1c7b90f451d163d887449a371ecc36a472985861ca43df872e9a3300fc04949158a52245268bc6dd1a2b1ec43744d1381f60b82688c7b10dfd343e38087b30dd534363cb877f0dc9342e0ea86e10e2b1e9c38a4d098a3a15c2683c40f0865341630e81e705c1340e1ae8643062934061ff80a699ff0f741d04cfd8a6e257267dc07d0479) (q (ReplayFast.packedGroup 6 0x332a6eeccc30ca632fa373c4031bde372c704826d07ca0f0c1df83ed07d638ec6ef836f02722acc37286dd0dbe1dfc3d887b30e4a1bfc3858275047e384c3738e3f1c4e054c0ba8e1109de312c6ee810e9c272ee43298bb49b972d8c3298b5e8dcf37bc6e58ddf0dbe1b9c3d981530e1638426efc3c30782377c63b4e1186de066a373cdef1b961b9c39f8763081a1b7c3d9870b0dca1dfc3928e0907ca384c708836f033a09d413b823f00a2029c0218e4e9bdf100c6f78e5f1b923032731c21d0042029a72fcc0d07da2e241f58e5f0c9e304a72fc3e502e2305465c8c169caf10fc35f4def9c120f941ec8def1c7e330c5ae8c7519822acc1b783f70dca2ecc3bf872504ea09dc11f8e570146010c72ec20115fd395e63a8b5d15661b943bf83c11cad38fe70483e507da0fa463c8bb716c233441b78ab30dca1dfc392827504ee08fc72e80a3008638fa72ec3c107d231e45b08ab30dca1dfc72bc7970ae2146c13680c51c3300c41de83a09bdf0f6470484030c9209b41f284731bde330c5ae8c750c9e2acc1b78cc70dca13ec3bf84af0e4a09d411f8e191cba2ecc1fc8e2f198938661f280c1018a010c72b4def87b2382413683e507da0fac70c8e63177231ec5b18cd706de2acc36f87b30e16397c0628def1c5a13cc0a9819a9cbf31ec7048b6307da2ee420186490086397a731c3ed08e60f6420186490c9e398c6f78bbd09f6398621384a89bdf38641f584731c12100c32483e517c639841b78ab30dca1b7c3bf87b30e4a1c2c13a823f1bde0292731c4030c9e0fac1ec8e090c9209b41f280c1018a010c5f18e5f1cc311cc5b38b6509f632e43b284ae9cbf0dbc70c847307ca2acc37286df0efe1ecc392870b04ea08fc0538def82a605d40cd81491bdd39763b280a49cb709d40cd823f02a6029a1face59198a0fd46604e5987d60fa46694e57814e1d960ba81488def1bdc3b24d1b9a361e4272ac47f0249394e0e3821c9bab140c6ea4e5199a2371c6644e4f87860f0454d8b051b8e2c02726c67d0b5d39062fd866c9193050472080828e731ecc39c48c191920c5c4604e4b85fe0e22724c4e30921391e17e838a9c8b0f0c1df878f0f2e1ec43bf86ff0dca043400180789c87370c0df4e41879a048a56bc7b10dfe2b5c0874e3f84022c0a71ec36704e938ee1e183c119ae2d946e38ccc9c7300646dc4e3587aa0872201c403181938ce23f81289c332cc409c8be29c1308a41138b629a731cfc373440388060fb45c44b4b884e12aa559c3c31c11100e20183e9156605c46084ad7861209942b2821d0042028a559cbff1b922acc56b470d8f3a1c3256bccb70806054c0ba86a716960dbc69c8ad7025e386256bc3e50782313c56b8573008602a43c880a30f6608fc714c72104e938661f283c11c3215cc5828043015236e270cc36f07d60fb41e183bf0f1e1e443ca87b10f661e7437f870b0e421cec087810d032e09d413b833d061603240ee82e7049203d437c871a9a73100c0a98cb704da34e409c812f168534e61e183c11a722d0c6e28c4e9a730f0469c83c3077e1e3c701c7b10dfe043c1328ddd8612362e2b2823d04312d2e20181530d4e0f941e183bf1c062b946ee804304ca028c0548b4b0266362a69dc7b30ee92ace65b83c1156634e62b98c12972b15942d74ab38f221ecc3908be306de386a409c0211c1d1a9e1f58c1488070fb41f58cb707d20f941e083bf0d4e204c5dd8bb9176e2ef45d88cb90cfa15cc5da87910f2a1ecc3ce87210f0a1ddc69c8b9f0a06136426b83cd07aa11fc5ca81370922124c201841b087227e44fb83e507860f046e38b1d1a762acc01780b5020606fc1b38dc304ee011c0f8805e9a7734ec11f85b30a4a08042a580331bfb146c1d24d39877e38d2409cbff07d632dc35383e907ca0f0c1e088131c2a34e45828b03160e26844d18b091c32140c33e8b0109b2135c6e3847d153602ac05080a5009601241348dc31bf934e640983eb196e0fa41f28e291a7233446698e1716c202ac716c265014938a61f583e9196e1a9c71c826d0cd638cc05585c7105934e61f583e9196e1a9c4098e3907ca140c69c80ab014a099460a4dfd8c3e06fc22581050d7e0b842ec866c9a730fac1f28dfd1c521ecc33e86d509b2135c1e683d508fe187c7168b63199600a469c840304ca029c01a8de09c5b0f941e083bf0ae6385c3ca8b5f16861e7409b87771c5938e61f28c331c5238cc65c8cd11c2e2d82719ccd91c2e2d9a714ccd71c2e2d92619c0ab1c0a0064050481387da0fac65b86a707d20f941e083bf1c5201c47128c3310262c1470c85731c662c02619cc33078232dc609857306de38de3c887b30e42386a71ac4ef1c3d38ce277813d1c631e5469a84909c5f15941eb4c3387d632dc35383e907ca31fc7018c7918fa19f43ca879d0eee30cc6fac4ff09b130ce1f283e918f20fac63e867d1bea31dc51b83bf079a0f5423f8c33026e38b6249841b04ca029c2d98019009635a41d24e2b88e61362714c26d07ca38441b78dfd0f661c8413a823f1c4f02940538e23808603126fec3c10f2215cc6fe4e1996062c1c5848cb988e619f465c4e1187d20fac1f283c3078231fc63c8c7d1bbe19f463b8df588e632e627d84d8996f08841128cb890272e7c5a58e2515c91a9e1e08c130ae61a3c1f483eb07da) (ReplayFast.packedGroup 6 0x44236bc3e7044232141b78cdf027a09b436b847f0e160e3c3358ced0ca21cde48988768e170f9c1f88ceb07ca37d236bc3e507ce0fcc5e183f119d60d1c642836f027a0f9c62b83e507e62f0c7128111961e08041e183bf04ee1c8439187b30f4e1c0436b8111000634fa0eec1970316100c1f983e70e6e2e2c38583e702ea0774097813d18a50776385817502a608a41f383c10cb21e5c2b9878f0f221e543d887b30f3a1bfc390873b06de0f9c1f2827504ee08fc6d581f7134e077456c479786de08a41f283c3077e193c3298ce318a619f44fd810f0dfe1ec438f83e50f2d27ee53889d5861209942b289d48f2f09d413b823f040236ac585470b86de08a41f883f307ce0f941e083bf0f2e1c2c4fd8bbf178a194c2b987910f2a1ecc3ce87210e761ddc19c84910612137c2788bc70cfa13641ea8d6913ab16cc10e81c7038a14c23cbc13d18311d9600f81288e170f941b7822907e20f9c1e087650e160f9c3298c188ecb0f94712836f04520f046708b110ca638dc2b9470b8ae61e543ce873b0e151cde65b84028e170ce41a3c30905e709942b28e62832f062c20183ef07ce0f0c1e08197054b33745b58dc719c9065e0c5840307e60f9c1e183c1032e2c7c5df8dc71785065e20183e707e6062c179836f07e209b41f282a508060f9c0c583f305e60fc41e08229068e054c0ba81970ca615cc3cb877f0dca393a0cbca6f14d62da40cb8c52868f100c1f383f103160d1c13683e504ca389a1a3c3c3078233846e38b6e85e70f0c1e08c851902371c5a6418b88060fbc1f38c1b09f2062a124c12f1689062e20182f303160f9c1f98b8a8317397c0c58248867b0ce40878d110e6d09261f38c1c831711cc12483e104da0e3c1f383e5078208a465b836f067a15cc3c887b30e42062c0ba8e45068d19661f883e7183d0d1e1b783e104da0d1c6e585c2868f0d1c40a418b84da35a426c80a51c0237fc0c543479c72244219ec3e70c9e3082124c3f307ce0f0419e8249163e2f0c5d08bc70456193c6df8ab2867b0fbc1f383c116d633a4672822b0c9e36fc3b2424987e20fcc1f3826d07ca11cc5f2836f04920a9653a8a7716da089c55986e50efe1c9413a823f1c4e054c0ba819718ad09261b783f107e60f9c1e082290cb2054c0ba870b0c9e15cc3c787910f2a1e5c3d887b30f3a1dfc37f87210e761b94559827704ea27545a2812f03bb07741f883f307860efc19c833d054a0b9c1a3810d01920922385cb71150629fc0cb8c5a8cb308a41b7826d07e20f9c1f283c11c4e136411f86590c9e15cc3c887b31c5119661c78cef0b4a2c12179c40307e20fcc1f783e707ca196453a8ce514ee2f0c6758c8508e632e40a9817518ae065c5b683e11c5d065e097836f07860efc1138ab30dca1b7436f877f0f621ecc39286ff0e1609d413b810d021e065c0ee834701920bcc124c2c31aa2092232cc4030cb20fbc1f38e651835399e37385ec9ccb0f841f883e708e6372c60f4e45825e2f520c5c8a31222062c71cc07d10e932de1f38be48cb30f041148cb70ae61e5c3bf86e508060fcc1f387650cb22c7c5598ba08ecb0fbc1f38b6b1566320a32cc40304520f0465b85730f2e1dfc3728e390f221ecc39083e704da0f943b28cb90cb2054c0bc81751c8a0dbc559827513a608fc18a8d8a9c9f2acc5994e45969a30d40998e449c730fc41f38c8715662dba3b2c22908060fc41f383d90ec932de20183f107e60fbc1f383e50c9238e41f08cb717822f142398e4e996f38e43248403196e397e1f383ef183538ee28d8570996f0f841f883e704da0f9465b8c1e9c73192420183f307de0f9c1ec8e39178211cc7304e3988060f64324822907e20fbc1f38c1b0ecb09b41f28473095e32dc5b7826d07ca321c1b78ab30dca1dfc3928275047e1d947134e139a761d6a201c40317fd37be0a680829bbf1e443d9875a9ad308fc13a4cb7997205e471d4b05847a24423b6c3d90ed9298e13b86d70f4e1c8a3b6c4a9085a10946f7474d8f5a1d32387c7ad0ed91b9e2b383d68d4f15a42b385ec88073034373840307ca0fb41f583e90d4e384c582870f1bbe19240558171014a028402580491ad2194c5318a6119ae32dc66c4d6982e2296452d8ccd199e32de6e182690a0619f435f81bf060e0b82582ccc90ca63342387c40307da1a9c70983eb196e1b9c1f28d6902a638e463d8ccb19ae0dbc277813d04ca38446d5870f160a386e3bf87251c3538e63298c0e9b57010c05480a29ad3100c1f686a71c26377c65b86e707ca389471c8d6918f6332c582836f1b5537de1328b949b5708041dc82771bee36aa6b4c653199e0fac666867d14b60f9413280a7009613fc00c84d909ae0f542d98d691caf0e8421e83a49c730f946ef83eb079a38e466b8df519b138e61e683eb07ca194c6668ccf1beb19f46fa4dc99c0a02ac71c4da388e6368a353c6a71b913946021802f0152018a388c73f0e21393e65c867d095e12a4269814501d205ec1aa8e569c7711cc27d867d0952134c30f8413087e10a435f8389058a37be1eb8ddd8ac615842f646a78dce11cc35383e11b970f9471746e788060f947048def1b9637741f683eb07d21b9c7098e3b1ca205c470a8e4f005201d436f87b30daa0f9413280a7006a0ee46f04e5187860f047284e3f82e237526efc64f0ca2))) (q (q (ReplayFast.packedGroup 6 0x19da33ac6130ce90ebe1ca83ae822701bc089410b80de042a087c06f021d0ea61ca83a8875b0e541d647878a6a33f2086c06f021902560368094811f01b4047409180da02421d5c395075501ce035807280ef01ac03b407980d601e21fac78707e91e361ff8df68f170ff43c8478787ce39623b3c3fb1971173e3d685ce85871eb4161473f8f5a1d9a379c73f0de51d463d987508e271ecc389474f8f421d3a3a9c7b90ea51dfe3dc87b68e0f1efc383473d8efe1cf200bc7a7002d1df63d387868e931e9c3a446c98f621b22363c7b10d8d1d5e3d8879a8eab1ec43be45cf8f4a173a2abc78d0aad1d4e3c5855687931d541e447518ea60f22399c75707911b263a883c885871ccc16140178d92005a363c6c7002d34661f9806d1a3137a601883a09ac7186c6b142118c3a0842342c61b0d091a3630d868c8d0f186c343468b8c361a2a068c2b101a114c630e85308a5b1874296452f8c3a14ba299c61d0a6510ee30f843a84cf0ffc13345df8bbe37a26f8c4791bcf141c5a54a7188ee29c20b1c2050406059c0b182e096970f645a54de38a2a00926e5c3cb07a212aa6e4c25305c11e7e3bf879e9b8b109c1d24d7787fe096c2d64d6987fe378a6abc51d0aed354601883d9084e340e1de839e996f0e046224c6f8c7a086a622c04518892cfe05a8b3e988b011c1704c378c9230d628d85768a9314a42a44bc587b202e46ab4b4f85861ccc3d6871b048d2d061fd847309fa135259fc3e1028e2c1601780828db71cfc36d4ad787b2355a337c1430cdd2ace1d9840880d30ed4204406780ce00640344a838c06199a53fc56504a2085a53bc65309211e8e01c8dd68e630b0c2e787a30e61099e0258267014529d6301866c882b10542424a7188ea17b23a1cd031bed0fd61fa83ef07e2339a124c743027209223a1cb4d026630d239ac2c30e861cd2537c6c11c821b0a380c7b30e0129ae5358137027a30d2535cc81025e314a4fdc5671ca52756170804b04ba029a3bacd770ee91e4623f81750f21269e4d38b49168204c45ad49a7934e04b409d8c44934f31bc09a8c3092271b5436fc7b30dbd204e36f87b30daa1e76014818a8f2f0ab4681479182461e1600f80a08eef1904344476d8ca615ca39dc029040201d46a082768e4f00a46f347259a8209d218ac2ad06b60c52385c35507120b2c0bf46d78dae04e4097813d168d1bfe1328d008daf1b5c09f8137167d1b5e5a78133186d065e1e083bf0ca6065a32cc36f1029158e3298816880717842b185310b650f0e278849086d70ab418a436984ca159410b426186de09d20eec5690bd901fe20181dd08060fcc1f3807f1715036608181be80ff01fc20183f107de0f9c1f280d904c20da40b8816519ce31546e4813719b90da61f2840307ce01fc06c80ab18660fc413080a10032007c4648e2d19c204dc62c426180fe0364055840307e20fbc1f383e507860f041df826102a605c40b28ce719ca31546e4822119ba194c2b98ad70f1d098603f80d90156100c1f883e707ca029413283e501560284052823f0092012c61983c1077e33ac53d8a7d19c208a432985730f221e543d9879d0e421ddc24884df04c20b8471e8105037d036603f840307de0f9c32c80d902a605c40b28c5504422dac099826d07860efc03b8e030db90a962b2821881b3100c03f865907de0f9c1f28e1501b20d1c1528ac8868f2ccc09f8c18854b306c60e83e519723084110864f1c2e2cca0fac73f0e4d03661f2807f1c2a100c1f3865904420fbc1e183c101b22a745868b0f03ea371c58541f587ca38541e183c119722c4c3278dc481b3100c03f80d903ea0f9c32c822107ca0f0c1528b6d00ee1b943bf87250e7a09d411f80a700421c2c70742a5880601fc06c81f50cb208841f283c1054a088438541f587ce08841f783c303ea0d1c5b541f587ce196411083e5078613f42398cb91be207d45b6834780ee386c37241f584420f941e081f5054b15cc3c887950f661e74390873b04ea08fc40980a683eb0f9c1f286490c9e2a043b640d987ca01fc70a840307ce196411083c307821b5c06c8a9d1616371c58740d9880601fc32c83e704420f9470a86d707de0f0c1e082a5080601fc32c83e704420f9470a86d706d20dac1b88367030e0fcc1f783c3077e1c2c3c28a7514ee2db467680291c7e01dc23f86dd0dbe315c3d887b3068e1bfc36a80d903ea34fa3c2c07f08060f9c1f283c1077e15cc3c887950f661e7436a87850eee385c5b4849308362dc4281867d1c7e0f3423e87970cda180c1008d3f004e0e923cbc6bf0c4208041db8d3f0a9e009c6fe470b87ce0f0c3cb86530e162db23cbc3e707862da4385c02900ee1b7c3d986d503151b5e1b883ef07ce0f9436b8b0d19722c4a36bc3ef07ce306c1b883e707ca13f42398cb91be233b45b88a811c2e19243b6433d882617b20eec3e71801065e71885728317080469f41118c561afa03fc40307ce300420183ef07ce306c0cb818b08060fc41f983e707ca077466f8bc319d6321409e836f04421b5c0a9817518ae044419e830904ca159410c821d0042028c03f8e2f099e1c2a19ec3c3077e0cf2088c40307ce07741f98bc30316065c36b817518ae0fc46758221190a0dbc66f813d07ca1944676867d02221c2e53c89d482230f9c1f88ceb07e62f0c1f282651b56) (ReplayFast.packedGroup 6 0x34de69b848c896700fc1d644ad895a0f342594f9f825a08ac03b4f9d87aa047c10e41e380c2018c0f18d1c9f37018403181e3020d18ee017863a9b7f36fc03c4f99807e0eaa7cbc65309253e5611c8f938abe086a7c8cd9d08153c3e01c83aa9b57018403180df0f5918ee1f18f0e8b270ffc6d5458b8b160f3c2c946398c7218ec1eb4675869a19d2134c26902de02927c7c3d907ad3e361f0814709553436016851d1a191ebe1a8836a8d9b17c407986cd0c49167e2cf8686862b045c18a43798d3e0bc431287af06f13e2e1f684090de6024a7c4c5590b1d3e1e31b86889c9311ac7244f858172021a7c1c47307f60f5a7bacf7515893e06538865b09513cee0168f3a9eff00b411880749eeb3dd45ff4f7d8b6e0ffc2d64f7b87d610227bcc51d1a150f261ca83c89eef1bcc68c4f759e8e30027b9c4e108093dc6127856507fe379455983d7004205947b84f6b80723dac6ea4f719ce2382a7b7c54b0d961d2a7b6c507028612a43cb83d10b653dae3a2875900d13da609d8f3f1e913d9e2828f429ecb1544324858e9ec71b243c785729ec30f4c2d184d306c61a1a7afc0b302e206fa7aec5cd08653d6e23c84aa9eb30f5425544fb89f639ca7abcf551b3a3d227aac0291ea704ec0394f51820a03f41704e7387f639ca7a7ce6f0da53d3601a855b87fa05c4050442d8aba156c21684250bd91bce37987629e971d6468a8d069e9313bc20343c99baa154c1e44f4780563d1676987a50db71b6c3b14f438cc212a27a0c7490eb93ab62ac85b704b60ffc1338ead0b193cfe6ce80729a1b15c468680749e7b00a479dc7a51e73367403a4f3788de1d4279ac171156539ee0b88e7a9e67345438f4f3187ee057404a4f2f9a2a3c72796c01f00c93cae23f81829d6715947594f2983aa3c9e00680569e4b18f41b54e9387c63a4a791c0ad046a093c04280a3079e008410b4f218a2217b277fc47d1dfd3c7e23e847b1e0d1cce6d48732919f14a44674f1d807e0fcc04843c98e920f2278dc24301293bce0178ef29a4f0fe46934f1987c205140414f178486346437687491ba93c5632684f109293c4e25784ab0c0a18e42f64f118c860d743434f0f816e3c3611d80849e17120c2408f069e13158473c4f078a3e14842f64cb9815a32e2782c6d30e8a3752781cd131db63c06379877a9dff15a41eb4efd87e63bee0aa8d069df3051477bc23501113bd601983dd1de702dc11a80848e071d243814ef189f212a2777c46909193bb62a985709dc7010c7714ee580620f6c6f4839f0a3e3ad47728e78820f041c07f82e09dd7180c2914ee988e634ba6e4c0a11b92028a773c4f9095505de0bb817905c137261af8dc89a2713946894ee589060f5a771c0b11a3d3b860ab847102193b7e024804b05c11dc675d83d68e6b1cd43b884330f2211b42464e6d88de0554736810c9dbb377469246ef8e1a1bba76dc3f702ba024276cc43708313b5e01f83f302aa04b468bc0911a2e01ca76ac5591a493b4e0ff8d3e80ab00dc02a4ed18aca3492767c0331d9b08e426d4ecb805e02d40414ec987c602e411d80869d8f088c03a4ec5838e1462125c24b042d3b0e1fb815f01293b0631e83149c2b05c41fe8e149d7f02bc0218db987fe36e275ec509095d37961ff8de487530fc429483a89d7715742ad85ec9d5f0f7c7574eb98b7619842c74eb7875a08fc29285ac9d6b15742ad8e789d67099410e4eb187b60f5a757c58d0b2219842e24ead9af216b2755c2370b193a5e1fb8e969b0b0eb46c28d189d53088c0fb8ea79bf6244c6eb4ea58abe08dc10b4ea382ca029a750c2231bf53a7e24085ec9d3b088c74dc79d122637ea74cc6df1bf53a5e0af80909d2b0f8c01780b51d2708e40424e2587fe3892748c30504113a3e31885cf0aad3a3636f80789d171bac36f80769d1302e411d8d4c9d0f00641d04e858146067c0534e8386ba190c3464dd587e23752297c5110a5d3a061e583d30b1939fe050804905c139f62ac85b70b1938c61fc8e309027204c0394e7b87fa136273cc423085617b2689c46b091904060808d12821734e4039408d80d608fc10c82170612070c04686dd00e5023668886c7011a042a1acc35906d539de1ed85210b2218141d24e758e8a1b4a20bc41701a139ce33e84d29ce3191c18a4e6f9a2a0242736c7050dde0242735c2d5041139a632685769ccb007c0304e63846a29fa38ac1d50e2a1e4c2b84e5f8a3a152a692c3fb1a4939660498e538de236d41394e4f873e390630485229c7f19342b94e3d8206019a71cc0b91c6d1e261ee87889c6f08d46a641bd870e06f2718c0371a4d38b628084d49c5309341704e278b66135c29283af885e0eba70dc24f0149385e237810e9c1f15cc701c3c70921380600e82169bff11fc3d04dfd8022075207dc0fb0f59004e688846f002604326fbc2c30f81004e00986c89bab14a41d640d98176036265bc37b196d364601480729a0f00dc0484cfd845637ea65cc25b01492ace059825b07fe02923dfc03701251ee61e982168f6f01d400080928f67090c68c47b182be1e6c005c00b012116762a982430b391eb6101820505c11e9e36e8d150125176e1ff82f28807176c20147a587ce2aca034c3e700d11e861fd8dd48f3701bc6c844338c2e10ca3c8c6171a0d18963088624886b185c21a46778c26)) (q (ReplayFast.packedGroup 6 0x198c09784a301c2181459c8b3f1f1a02ac567847308f230745c78c2b17b60fb401b84e702be0244379840a825f04bc070866317d613cc60e41cf87e20eaa097c663180e197c30186630c0e0384251812f0b420e6c1c781cf19f624321cdc5fb0c06198c07084a30cbe16842d3839b050e25244a285431199169e2fd86030cc60384251812f0b422fac305822d02562ce40a280ad0b4e2f6c5c78c1d07da055468386ef0335073e49881cf1289182e486891f12360a442a188ac8b4f02dc56745a186e62faa097c65f0c0a198c07084a3025d143e3af8406825f04bc1ec84aa825f2fac603837308e611e46158bdb09d604bc0ab887310960d540bf82cb0719128e30286630c06141c25184df073a0e941d8802700662fac6038c1d167204e403986df0eb6101c27c849b87d230aa24cc6df0eb6103217fc2ff071911761ec83a487370a2c1c7431580620e92186c3f31f310c2e1f684068567057c683425f845a01e20d0c3d907390386331865f185d03762f8862481a7132c064c3630d15023601b8f4f00ad01ee213807b095a051c069407b819201ec1e686610cbe023401983a50a4617740e3851101ba068423c83d507a216843cb85b281bb038406e80248343041412f408d8cbe198423b847907aa0f341e8808d03420e92046c65f0cc211dc23c83d507a20074046861d0566168410b87971bb10ace1288263047a0dac10d41a18a46071c288808d834216a42d68797011906862dc86ab047a16cc10d826306d5034e0d0807b08ee11e425682b301a606a43628dbb0b6a362a064c07b020617641568f7104ca094415783d504360b4416981a108ea11cc21d8d0f006608f421380c90736117a179c3ed01250b9e03f840883431864313807b060e11e41ea83d101fa117422a81a114e2097c4fd87970b5e1ad44fd83d5079a12b47b685110739097e12f826305c10686313861900f6117422a81a0856f07e447841a19f520f54156821b043e3dc41328251047e17a41e6839d073e148c01380330cc212b409589b900f21b7468a8faf1f9a27ca064c6611f81023610d8251047901ee064847908ee01ec0a3849d0342023413682e700f604ac15b808d05e608ac03b86e51b6a032424e823f06190bce15b808d04da068406483d1079a0f5423c847700f6051c179849d09360c2c11f826306d608f464d821b003a0e942fe8dbb06ce3ed45ed430d84ea0d9c3138dba8617023413681a1019211e423b807b028e127417342b7834201ec0a382b716710b9e6c5862701a50ade046826d034203241e683d508f211dc03d8147093a126c11e8225056e362c10b80d3003a17f41d242b784be098c1b5821b003a0e942fe8dbb093206ac1c288051012082429e87f0811b0324313808c83b3344468a83f70f61032e36f875b0811023604681a1019211e423b807b028e127424d860f0566034c6c58dbb070a0ada046c47907a20f341ea847700f6051c179849d019217f415981a10196126c09581870d1e0232069c7970f5e1afa046c47908e60f545c28bf7179e2cb42fe815f17f208f41188e8d005a20cc3e381d901a60232159c3870b721b120d0c0c900f6127424d81870d1e16d47e0860b0bfa1b140d581a1101e1f5c41087ef10560ba406a86cc83e716d47c441d9913a226441982f50d99032e0d083151b76362a064c3d1079a0f5423c807b028e0bcc24d8e051ee209447e58fa91f66086c10f849d0936051c0958fc11f9608fc7e78b1b08f22ca42398b2d0a362cdc2348ec302be169c375801100060aa406580c90e021c4c59789b91376043c53881d903aa0c2c186850f05ce0acc0f987309f9f3f047e7847508ee282c7834fcd80ee1b946da8fcc9f9f01dc3728db5047e3f360fc82729d1b3b0c2d386eb00063a327e5c61f0c32118a7d9ce051ee2094403d814707aa3ea47d94fc781ca00927dac4731f693ea615781c714e11536365854c9ee33f1c2d04e0587aa11e423b807b028e1274156879706d61ebc36082d904c616d42dc8a71038e1d0e11e821685e709947428f710042085c70582ad0e8616d411e407b88ee11e41e8807b04ca3f1c70282f30cc23f047388fa90b413f1e1ea83d10c3a186c2d94c9b844608b464d4fa98cbe1824256408f806e023a0dcc35f06b6382a03dc47308f206e41ea8427095a198432f8e711f523f1c0c282d305be039c0718a710b42071c12880250436118c35b807b03813f263de87809f8f0b641af85a09f8b1d6c3d24fc387da10227e0c3d5079a16d42c448838a7a220a7dfc3e708113ef61ea83d11f77187430d85a89f7300ac7dbc03700ad3ed66158b8f1d861bc46da827517f13ece11e821a9f6304cc03b4fab877200dc7c54d0f85a601346e041b983721e6e21384ac8d7309d47998d188b4f3b0c687879a8b43382c4fd82af14e112662d385a10d7906e60dd847908ee1ebc1c381b907aa0f4433084990cbe1adc35786b90b523eac2314faf9a3228427d6cc4500c903b600d801901d93eae30e847508e60f5421d82d301d6039453881c70436009403dc07b04793ea630f847908e603a40c28e71059e0d7c4fd8a709c0b11dc23c83cd07a209947b882f31ce2362c705801d1c090bce0dd87af05e53e9e2a983eb0d9139be01b8e6f0db93e9620685710762146c1d147098cfa1c227d1c15309a93e8601780b500c1) (ReplayFast.packedGroup 6 0x15da820c371191140fe2a983f10d913d8e11486531ec50d5e1ab868a9fdb3b142f64f2787fe09943c68fed014d074679381d0a07b08a43f8503b886e39ca818c06f2061043e0a9810ea07308a481bc653206b154c2b950338452194c707c13d1c1d38161ff861b0c3a099470241138046031c089503188de3e9a816c67d205940be2948c2ca05b13fc361502b80861bfa130c22904c140a6681895aa04f028c1e983fd004a087404f901781c6405a0c0c1810c093836114876c8f0b0ff40ba87850251044e7068112a04311bc810501d86ea407473450259b5239a27b1c5531ec5408e80e8576a04304c42464ec787c23b1a80fc3e1028a11e425844c382ae11c4261501da03609da6fecdfd0219406e6c98720a03319cc4a84f139e260f5a80bc35b023a05fa80ac37504ed1dd609e84e50fae1dd4708501389e240461b9819aa01f04e45f2500d87a20f2c258844d095d1d960ba87651a01402e09c9002a0132c242738b02a00f0f341ea858e9b93012c6e4500584ae029262ec1650249311e6238133027e3172623cc47026a32f2801cbe7027e2f82800c133157d05be059825702de027a7ffc3e707d22c0a073c0b304b636b4134855907fe16dc2d780e7053a17941c386889e733ce42044eab8abe3aaa7fec3eb07ce31f264bc4e109da325a689c13b1a253fee1ef858907aa12a27efc3cb1fbd3fe61f584049fef0fc47874ff587d60f9c6664ff388de11ac62a4ff18abe093c10c412785620ab40934cf389d213cc6794fef8abe16227f6c1530ce2131274fc4831d3d0d6610d8359042d21ce27488729fd70f341ea85909fd313a41f48f909cff3e440394dad87fa05c40524d6987fa029a300cdad1cfd039e12d83ff0ab218046b485af05360a7405280e706c60bf46824fe78c3e03a41704fe585360a747f1c2fd04193f867d787589f63367470940fb817603ea498c0af126120ce11988329cdb04c4736401380de004a3dbc3ed0f6d20861fb8820819b03340be4f6b87723daa686c2311a19371e0358dc6929304c44a44f5b8a063d6a7bec2331f6101ee284807a8c03096c7be40838156020a259c3f309650d261a4860084d30ffc1344ed988f63b6265cc3ff197137fe0b48dfe9bd70ff46f545a78066169a097c3dd025d3b162b38ec49fbf0f4c2c74fdd86a609aa7edc55f0b1d165e2cb84c49b07360c262472d8e5a16a226dc03309b538ee1d88e3b19fd3f6623b8f069faf0f9c1da87b09de311cc77840fb9fae018407d80629faf011c02281010f5a019a78bc03f1e2d0ebe29283af09a93f567098d9d1e4535fe02180af1afd3f4e29488289fa3048c1e880a09ee70fa47b94fcf806e3b6a7e6c46b09213f2e0568d689f8300ac0fb8c2e9f6b00340ea4fb380521e7448986cc9f5f0e5423583ef0d910f261db83c89f5311e40a18de69f4713a42064f9b84723532287c48d07d234d42874f998772101a7a5c55f042d38f60ff8e3c9ce30fb47a58f488b430f842d0411f823e39c27c6c033084e169a7bbc3ed1e913dc61d98dd498e30edc6ea4c31808602c46b445b188060daa2d5c5b107a616aa4d3cc3102be31c236bc6d7134d3db617a80dc830b03a40c24e6f8bee0ad2302c5f30c0923261b0868a8c5f18bc33b47c787da1dfe7378d908c6b189432a877f0f510de62f783788c0318d433b42c3876e1f1a01dc03b007a0b0a1c6c35507190bee17d8601057520161f98804810705940a088c90106007c1e580a086bf0d7c7cd4f6784ee350403b4f5b8d0205cc26c4f4f8bfa18b27a1c1e704113cce04a8f3304e91a961b886510d493c8e09d80768b2709942c94f059eee1e92176c27305da09d2769c22104c13b1e0a280889d87089c09f80769d6f00b47634b3787da00dc1008b369d1b1e5c26b4e5384421fc2723ce310486394a159c3f7056538f60158cfa9c2713bc205491f86e2247a617c039076a30bc0344c3387fa05c46194e058aca16ca700c0bb1c7937d601f8dd49be7384c2484dd9849e027a6ddc2350f71361e01d8159012134fe0158ed29a6f0fc43d84d0f8a5a14cc2f089fb0dce0b5423f836a9a0714442964cfb8772326e1f68037081230be36d8056966f0ee420486db1bad26ee1da80690db61e8a4a4c46f02aa043a4a2c039076e3c1469f4931808608141018dad013d247e328833892370f840a28b04913b0fec6fa489989c221ce1f4840a909700c41d148338ca6154c6df482182ba0232409c3eb08151f1e1f987c6901315641ef8f830eee0f5a3e0c7c10ced201601f8d150e8a3adc04947b9815a093c4028085003200743dc80a2900b093c1e583cf1c023c8a3f8c36f04ed0436237813102191fbe01783dd1a051f5e09e84e508d629da3e3c7451a2a00fc7cc8091085e3e8a3d8c03907591cc6324856e8d9b08ac03a46c58a3e148453884a88d6b0f0411885708d5708ac6f9465f805204ec409460f814206fc024804b1b85042e248810b0ef5106606784188c17361c03945c99a6e01da210c3df1ecd10761ef8f42858310842e4841c81f312242fa842081e303e416080f08c0b0bac31240cd804603340dc81828b4f0f741cf45a1828a3d6a065c3e701950e6e1488e4681c3198c302860307360382251c22d00e90eae09981d88737301c1ec83a5062a009c567822d00ea1b846cb8ed3182504be01983a481c3)))) (q (q (q (ReplayFast.packedGroup 6 0xfb470947e9943226343f3c3ed02aa341c68a817b8eb2384a084c2cf05a604240bd89e102aa1f9c15782ad055608d410a82810506283444d88a30652227a3f3c2ad05561fac3f48a0d063a08d43f349e1859e0b4c084817b13ca05541f689eb13ce278477d8091130e367e01a893093c334544f08cb98eb2204a4f5c2af055a422a4f0cd150eb21bac6c984f309d227ac4f0876713ce154c7bd83b103412a165088a0a93833454688800a824f054c15682b1136a27040ae812908fe2782090c2cf05a60ab415881211e56049a511cf2f0db9286e15682b1145638cc5424a11855e0ab411b8f928ecb08fc70544ab9412282c65c8d9f09560ee486244ab942243444dc83e7149a0ab47ab8a1b1446286412d83d9084e13e423984ab0eca0522864c2af2169367e6dd8a0a9973282c16782d3096a367c0bf8cb9140e4324862d0c5055e0ab486550c9855e0ab48668fe9825a3fa46c850c5816226cc52689a0997332e45118a4d1421367e50580b11b3e28648628f730eb61b7c8648dbb13714346058898ca19f096c1ff85590b6e16b2866c9cf149a279c865c25b1c1543267aa898ca18b02c48634d9f8162431409581451b3e431e1dc898c9b3f13a41f4898d1372367c6c84785828a431202ec47f0f09016e02d805d1b81431623c8126a18701f40a840098012003c7d350b78a36106c1d142df827a0b7a857ca4d01622b1c52690af16620fac7d890b70aa6430c6074fb19f623d52861c02907b211cc21384f91de22d2c324812b046236fa0d0c3d9084e068477850b7982221cc3ad87318dbe3dfa0d0c731034142be59990a38aa63432850c02920d942368188758a10f18f43344ff1a15e1d2a7ecc19500a53dbe1e884b09e1b3bb4774cda9210d29366dd8a4c9dc705d40534df78a0a19841ef8ffb085a1622398c51b0e6135fe23a8fd898e300e46384a4d93a2293252fc55f1d6129360588a91149a297a69bc3fd1dd1293601680b1211a29340394c31a14612b2539c23100f21b946d490ba94bf02c45644a4d8dbe1d6c1d98f7a93c70f8c78643c980720fc41e44495805612524e8c02b03fe25124e2c64f2141219e326907a8ba314a41db81ff0a3a3dbc69b449584620db603a86e11b2e34fa16fc653092904061b68df6816304040588c31144902c605882d980620ef46bf40b19b76040416c82df016242dc4f140b193a202c402183b30a522714018861d09d20ef4771806112a60f2c228839e85bf0b6408082df146e174485b8a5e8ba300b4439875b0dbe01d41168a4c85bf0b640588101076614a430e83bd10390b6608082d91b76275a16cc10105b242dc53942d98202295c2948101147612d4058804305b20b7c30e8ee3049e0f2c04f817f0ba214b411b8117213e300409c88668ba317742e885231c3104060218931020107be6dd8b648203040405880430062093c81381c7077a07ba6d5c043126300c46e0452d846e3fc212fc13302dd07be77183cb049e0e841cf8dab1c8105be016825e82d700c41de80fa820302c4018804302de30c4127809f126205ac0b2805f0202071401281ef01a2179c29650c18a6620a285ec4f308153ae601883bd21790f4e1e983cb1d7142fe7df8f411ba942f60838060a09f0ecc82750bb8a3a3bb285ccddf1dd9287e50f8a1d05c142de1fe8ee2a16b093c752401387e2004a859ca8b151a0b82858c1651bb1353e2eb8d4e9aeb35d4099813f17ad1f760a587dca15f1e7c2cc40df81be05fa6d5c0430162027c11b8ff11e960d6c00e8daa99e713bc67944f189e23372856cbe3025a2f4a855c13b183142a61968868a14f3e4403a50a58af612a2851c479029142368468ac092bb25744ad853d11b140068008ac4a1430dcc19c410d82be30aa005c1550016043284fc22d180142760e18f4aa13735942d54c6f98de0d6284cc6511c91425e0ab8b96a12b27dc4fc85eca1233454848508f82ba3c72807d00f1801095612a908ea1270ff40ba80a09a7b159469e5091847e0252847c25905c1423609c8ac4a1170944705508989fe39ca489c67d17290c2e03a86df0eb61b7468a83ed1226341c0c6830a972b09445ca4f5f94fe00846804601855a0abc10e455b827e04cc6294381816636b412b850102e241542ad804b07fa3d4430083811ebd421e3b08f7aa10b02cc841c24f1b594206010801d00c141fe3018664a0fb21d434f8886a0f7154c2b750798c3616aa83bc13f185141d61e3848a9bf710e40b684d6922737ec4898054a0e7186430d86c2a0e30fb479c506f827e2ac2419c13f106519fe12c867f0b5527ee09d83c38c9a0f0a309c6130c2a16620eec21d13f60772836c3eb1e7141ae3cb85daa0d308fc6a3411d823a034280bc20112893b8680b821c8c1704b43058ee0a0cf07ac299506588f204a2770c12d1dc103b621c80ec9a87350c36645698ad2085a831c40920c31d6c36f8eb6a0bf13cc2064fd1855a0abc70540cb843e032c03a40839fa2020a82ec3fd02e2029a3bcc7790aed416e69a875f1ee53f4600c801b015605940a08fd09c87142c72150599bbe101282bcc9f0a5232c22d8ce0b0f2e16c282ac61f0c36135a829c2292085414605582651b59413e294854aa09b13b4206504b8ca604dc24841bb9ea2370c0dd466f82ca19ba824cddf0aed411e1a9838aa08b186423250438ca6) (ReplayFast.packedGroup 6 0xf740a08b0480d301a40848121006e0fb44054121942224b40e689970b0e261a084c3bd00d2042450883db1bd2016c16882c50412048438f81f90f8e0ecc4e780b5010a20462bf87f88f8f23642bf87308e3f24b44e341218f8e00b483883b30242290a034c0690e3e28044f9892d024226d238fc109055e0ac46d58025006a064c38f893107722042498c7c71e762682408c7c71d4e3cf44fa8a428e3f24b44dc419385a20b3c16282d3143d01a60c98a1114c202c44d88069043e3cf46dd89e480d302c450889b114c2016c0598d4d13ca01a479e419394222802084c193021200cc38f89b5006e0fb44f2880b8de2024c68a86d30f6d1c7e084871f13d91fae0b481288e3f009c38f80750dc2365c0c980370f6f0ee4698471f844608b451f8a1114a11bc611f81cd8abe18020d0c23f1fa1064e018898c821300c40198109130e26c486489970243157c2c38600821300cc4dc8a1d055e42d42af8a0b0c0207dc8344069855e0ab410f824f0429016e02d8a1d0212064c0908eb70dca1b7c6d4875b0e3e1edc1d881cd07ce01a4205899309de21cc4d589af08e606841fe85511f1d07363788121039a0424136871f018a0b14168820703263adc36f875b0dc2365c3728db5005a08ac51a89f5134221cc13b8a5d06ea0ff453484ff01461fd401a8fd88f6f048408481931d6e1b7c3ad802d045641b47df812714c91c7e6d581208de304240c98587847e37420c9c10904da016c09081cd05a20b140c98dab018a261c10381f70b821fe20c9c121024f0abc1568eb28243073408482af055a049c11f8121136a090c70589e68243016c084819313e2280411585870eb61b7c03b8f9f025604844f74587832627c44fb8069131e26220c9c127047e016c08482af055a090c0c9822b1c16180451e8551079e0f542c380751f3e00043f58a308b0f0fb437286df1b521d6c2b98e130816192454384df1cc1064e15782ad1c162a2a093ca09021209b410d821f024e27b41f681930f6e025437286df1b6a1d6c13a818f0815064e37586f11a2a1b7c6da875900ee09d40c9840a824f0424136821b043e07344e189b507da049c799836f1395049e4da8155024d025e1ff8d011c46029202dc1cd02120abc156855f043a08fc02d8dd11395016e0848a0906de0abc2af82ad043a09b416782c50712073402d871f018a030404b893080b70424504836f0e6209b416782c5071216142c08587039a04241368815018a016c6f447258e4a01da3e3c21f0e630abc1568f9284370b4416782af055a085410d856504d51c7e15682ab101620441908816839b24b40848a0904da0b3c16283890f4e00d416882af055a07342a885650e3e1cc4021826b042a087c4fe87c714ca1e943ad8d931a111f1e03f89e1048614747768da90ec21f1a4fec2d1059e0b1416990b31402090c4f04731821209b44fe810906de087c16282d104da081c39881f7131927d60fb89a08e3f07342b28551125a042452889f50e3d27f63d382af055a353410a8097018527d652987a7006a09b416882cf055e0ab40218a4b13ea09ac3d98243042a1bac7c5821f1b2638ea0e6c92d0212282413682cf058a0e243d38035055e0ab410e823f039a1c7c021807f13ea024c68a87591c263544527471f8212266c0fb802b185e292a0e6c2af055a087410d821f0f4e09b416882c506de27f4103873106de0abc156821d047e00d40fb89b104c21c8438f8d931a2a07341798988839b0ab4157821b043e08741558265012e26cc0e68eec93fb08fc3d3803500862786769807f0e3e36d468a876101261f1a496c2af055a3e52398c2ad055622ac6b0807d0fe507363f981cd101517ae196831b125912ae68a87590f490c2e1e384928213282c2558a09150a042418585eb1dea26d22f5c1090bd217ac2ec85e506164254398875b131f0f9c3e3ce131aa227f2398c1090e6228023d3c0331b810c2e0848a0113120ee418589b5055e0ac40198025006a398c5028f7b0eba365c698430b8f4e0fac18547a7931208c43c2c02907723ce2185c9eb140904261f68109061605540968785043e0abc156802d00e61b7484882148f0b0424185812d00ee1e141f681550dba34546cf80908f0b0c2c0aa8109025a1b7468a8f1d0f8e2682185c1090f0a00fc3d389e1131e00a41da830a931f1fac4c749e182121e143d3803f0fd6278436f8d510eb628ac1d98f768fd70fb4090812b00ee1b7436f8d150eb6024476d81530fd6384c50d47a78f0a00fc08483ed055e0ab410f8231145a04840958215005a08fc3d380728f0b04243c28a07145a263c1188a18940f1e140848121140e1b7468a8a0d1342286601483b90615283610f898d07da0abc15687bf047e0852503c12b1b2226323c2c1090f0a1b744f08121025600b403949e19efe28b23f5c2ad056241923c2cd1507da0ab41588d9f01223b6c0a98a06821326e43c287eb0212367c4f04a07944e38cc52e49e187da34540488153113e0ab41588129079a3bca084c7eb07da04244f080371319278668a82af055a0ac4048809302a608fc4e0ce35025104260848785029a048450347eb8f0a1faa44fc0b70fd305343c44785937204243c28a0682f70f84779410987da04243f489db13820fb40bd47e982aa0fb415782b10fd200bc0128035012234543f5c7591432)) (q (ReplayFast.packedGroup 6 0x17040268a7b041e0b4416785df125a07343988c01047e09ac2c0857f05a609c418d81d10a821aec4678a5483a336ac39086df13a600b44d28079066a074218dc8d311ea23ec35d853512050b4e15682ab11820ab4155831b065a22da107c04d0b8615ac0348a8114920b3c16282ad05561cc41c58c010b020dc445c88c30642234a026c979125a064c4f582c505a2199410789790bd217640268a0b0a3a07e429187f6809b0abc156804d132e292402d80ab165227ca026c2c505a2083c2f485d9055a0aac0fc8523009a147445788bd118a01f4428831f180101363d382d105a6016c055804c8ccb27b44bc8dab0cca1d944f589f28ecb0ab4157876513f919964b981930bd217942ec8a4314aa02dc2dc805b14d2148c59f851d14b219945258651104d27f678289eb149127b64bc89ed167a15ac0348a55007e0fcc4fe4b3d805e01fc4fe80351b8127f60d089fc93db049c4f649fd83f239624bcc979024e27f44e989b503423c144e74b298eca3eaa4fec1a11ba11e161f6878492f3049c4f582af055a29244f98a430eca3c124bad01b04e525ce2b585b700d2292210dc127043525761de8cfe91e700a479c45e39bbe102a074c4d106c603a434485e308751dc6290877080c7011c031488198ce2564632487b90f623cc443487f93fa0862149c2931cd60e4242bc35506a625c2429c95d109d18be16e8dc88a8742ac5f244bb87b60e921a7c4bb069e18ba29ec53d10ae220229ec53d10a214d4429453d8a7a150c43f49718086027a4aec85b097621221a4c7bd0691256627284e118c51e1e3c3895892b70f2c7b748f9980204dc5ea44d987960f3426c48f38d3a2222442cd7511e62cba2a3ca4d15c909261248c008a7f14fc4ae853b0a8e23da441c8871106215229fc95d12f214fc47e47878f0e22144ad48f39aea2ca409b8b3491df41dc59e454191de14dc2a2854111f123be477853b0a7e23ca477c8ef0a8e25ca4acc95912e214ec4ba48858a8225e242bc8850a72215a7c2c1c50096409a2bac2330ca615d2129c04b04a6027a3d7c63d0f5d3dc6025809e83c307940f04f5f87661e947a0830c9eb3040c1de80669eaf15945044f3d807e3dc2799c64d1c913cbe23981471bcd371601983e11b8910b61f0842d214a04ba795c1451d99169601f83b30b4a3dc2790c01d1cc53c6e01780a90109294e0ae8a529dcf3c7418684b9080d3b2e39785aa9a5b094415241e183c200923d6c63f0d091c8e1ff8d2c82e7198425640ed82063804102820301da05cc0b68fe7208a1eb2076ce01020602ec82a81bf196e0dec03080ed0f59076e1e78f5883a300ac39087230e26365c0e841d38abe0862002c1db000a074a75ec1f903fe2bd2732c46f00de0f226aec5d31ab939562f385e10909105e69d8d93082d32e66ad829e934f269c5ce47719e3e1dc2380c3ed0e023dda497c55907f63ac2438c4ef1c4121be2b284c890db3e9c65c46b1807e38ea2d2cf411f8510a63358824866f42e4409433388523bc2192c0230251041e0338063008e041a191c6b10b490c76191831d06660cc44384323864621b419b892e86470c94191886e9ab30c4c0ee4a358d3223f2518ca351ab228c44a84e3b9f461bcc76d4e35806608e47668d4d028e030a719c3dd0e9702a4582454d8a9a1d2a713c41b0915388e82e80c49a4300ac0fb8d209c0704ec6014a358ce228d2044c3e30111289e1ef8a269bef061c5264de184ca3d7a64bc4ef192d16761fc859c821302d40844a3980b628e26cfc3fb1c4d1c9e03787269b2b18fc1eb4d8588fe05d444e4d69807e19f41fd85af0b5208fc2928d8490071474401400f87ee01b468a86c9001e3b6a6b0c395207d1c261fd8708985f172437286df083636a43ad8fa48e031d6c380875895af00ac6f04a8b83ee3ee252ec3ff14b92a1e2f38522950b36543d94a6586ea302a530c2431ba129766dc856504ca00841eb80a5023e382a529c3f91e35294601883bd00c1293e00d8e6482df04fc0b74a3f805a01d251ec5290aa60fc42cd45a58b4a0d843434a359ab228d4518c699146128d6348894e94631a7c4c0427d84fa0bf48234a2d81562b5a48dc0a9123528ae05687888113051411d80330111289e3308ebc8ebf1bf42c4448d89c211ac2468d350ebe226250fc1411d95287628d812e943704bc26d8585096128662138df70a42147c5388420941b11cc2138ee68acf00c46f4839f0c12159a504c3fb0b6616b433e85c6940f054472a47018e0234540054a018086424a4fec55f0acf159c29149f587623e324f8c17509b1244e1fd89128cbb11ec23e83d507f619f42da81f30b1a16a432e8f2093df13bc709875b1a76364c81948178cd60e3c40b49e584563c8c37286e31b5234d471f83c713f5278609a8d909397216403e87fa938f00a403c4517808635a20f4c1e90a2e14c24aac1551e3915d603b86e50dc636a469a84179c0615d208ac0b50f11038e0718115082d2106420845112a913261ec8f82898f132426383d693870f7c33081f2914b255445284bb12bd26c609a8072935f04cc1138078935708d47c24993805a41c24c7c069131b00b41188d0d07823ce24c4c3ff07ad1fae0a08ec8856311fc15682b10fd524c61fd8e4c901708fc82e47c783ee351a38fc55907be3e0a034c0691439048620d87ee8213) (ReplayFast.packedGroup 6 0x34363158c4499f705fc4854c6f825a2d3e745895496930fcc6c38f1d1a32056c5a74b3d89563d7c78280db06962d3a597c0291b36271a2cec22f0b392ca609d89ea9337187c4cd43ad9e820eb2540cccb0a5233d253aca4d144929be5af84b3164129ae5358c0094d30d6c10e4a5984522faa06ec2f101b9028605080a294970f547b0425d84ba3e121a7c693069d1ade2fd86b6949300747494a4387e635a232ec3cd0cb928761de8ee494370f6450d4a0b87d642f2502c187215d27f609e90128ed7057c5e646118c220bd407b86f50ed63d7436849f78f2e08724f9c3631ac527c605181a3014d27b61648d5281eb0ba407a49eb82ba345a4f3c155095527060f880ef00bd26e683087a490c3365c0c5477187b61dc242ec85d215221822b3c3cf0acd16c612885b0936b0fbc01f815d012223d63778e108def23d437b89b3827204f459a45a983d635e42d449978c3a265a4d0cb8918e22e424cdc61908bd265e30c853e92d31a5c4b447798eca0f6c1d041ed83da14c2337c24f0cdd124e2d38cff0836146c3bc8492840708ac0e882430002350a083c0b7020e08141018c451d71263e1de8031119e0f6c772842b084637a41e88f0706260c946ac410780620ef408349879b2634ec276864d20ea38fa47ad003165519b631e866c8def1bdc70188f516b51bde8018b4886ab11fc1fe89f086a70d541a980a481eb103c07a86f7083d25e62f7869d0c491ade35b82ec92e7161453a438b894e0e4a08bc1171d810a1617e8285071525760d48e4a87130bf4142838892af3d3c2c54915877a374a2ffc5ff05d9167e6ca859e921f138c2708c5a92173b7c05347298e5239ba483c0231c15240e2f98d6a83d716a40f585ae91eb04f459744a3805a128a478ceff1ccd233e1ed839e918b07a401246ab8c9a13b435548c386de04e47b3434986921e02460c32110b922f630f90448bc713b42f18e68917311bc09b822f0ef21242366c3ed214d1aae35586cc916f25ac4b6869f128d22be7c88eb68d9b3e4436648518a523fc463848278c92368a401ca711e251fde6bf8fea8f830ee44c644af80f612ba182c5b71f110c0e181830508c915ee2bd858307ad1e9e0fc87f88ecb3c7c4974757843e3ce2379c3c70add1aee0e2825d1e9513f611c855f07fe09947a582190042029c08f84fc86f30f9c1da8f4886830d041bc466f816619bc0b2801f013d1a361f680910de63dda332cd3b0ea23d942484613847636ba300c3bd01db1404076450f89c211ac28745df84563bb43c787991a2a34e469380010d99170e1d990be87a708dc1e98d2e8b3b08945f74581844a0db22a0cc6f0b1d14d6187824d138112ae2558f1c89fb157c1f183d6897f080467d44a184863c1221acd3b1c910db61008e4686bf08e47a5427587c608e478d403b84861e3c3cc8da900761d5c0fa87610b3a09d434d8812868b00b41b643358f2e382a050c35f01410c6e329810a85e70fec2da8e4c85db0c046c042d3806207846e942af89421432156c0d701ed03ae0758fc681eb035c07a42ab81ae103c21a8d6d01e90a363d68d7b0b1d0a0e1dc8f7a84f7106c50e427983fe2082106ca0b00ea08320e6c41b1b4d01d60e68a1501760ef470080750bd21764034856b0a4608c46f483cf009a201c13c860084e311ac270810a843719f4537420d941627ac03a8a11032608344c783b91a1a154c4d9420d85a20b14106804d0bd217644d281ff1422064c291851d11e1073602d8a1480eb285402d8e3913710136026821f0e6201d4026821f0436170203aca11009a073450a821f00ea016a0e6c04d032608c44dc407581723532026c1cd009a01d415790b5032509ae0148dcc842b0ff427e81711c55013610a856b009a16f403a81cd04e20a3c13d828d0bbe02c413585e5059e016c6d6868d05060aac863856b0bb217a4291851d055a14a44ab42ab8ad6073403a80b104e20a34147827b009a16f402d85e5059e36b4346828304d60ec428582ab0d7e188428e8eed0f261df42a482ad939e42844d042ab876209ac3248ee920690a0e2f485e50bb20f740198bc50a460e841d2866d08a6142c35f427180ea08540e687b9016209ac13889870ba2273a138c04d0bbe073403a80b104d609c414189a107724282141c3b3122909c62b5804d0b7a073402d83870bbe01d4058826b055a0aac1d890a1134214a44858907121e0c5c4cd421594aa073403a80b1134a1744135407580ea09ac0e6821513a628448518192842b073411a81cd055e0ab46a68283042901d613580690aa6343402d81cd1c7201d44c38e3d136901d6034826b04e201d44da89cf0a3a3cf46c48eec80eb263c1d88075076627da03ac02d006201a415782ad00ea1b9436e8da91a2a3bb428d8de9079e370401a82f3047e0872138c0690ad617a42ec852312b909ae0e6804d0bd2176453d805b00d215ac13889b3017609ac1448523100509c60268a7b04e2279c1dc898e84e301340e682711b762812138c04d1c7a29ea135c04d14f6016c0e680bb1eb2016a107c029202d074612183f91cb107360e682d1058a082201dc3eb0aa61e3c3ab86130f3207d468a82430b3a349c04a827505da0d1400484bf007618cc3e041cd83a207e40e641d1809a07420e6c04d039a07460e88a48839b01340e681d180d215ac2e041cd809a))) (q (q (ReplayFast.packedGroup 6 0x28061fd863910f127d61f1823b015a3ab24dcc3e30abe34aa402c03f1c7620141fd8b72934f0dbc53249958dde27f243cc3fb1f7634a41eb46db86f21b6c69047cd9a7604c423785471d1e12422a3c06f1e6d12861fd8efe8197032c5f1449387b616ec8148de8878b35b438440cb878a2cac06583b3131a2faa065c0cb077a124c2a3803107b616dc4678de90c12108c28f823704a23a940e981e921350a6e48b87cd21861bdc43c40cb894235d41d983c5152a124c4c68aed0b6e032c05e823704a23a9414e829b038a3f8a065cd7507660f1454a898d15da124c250802d132a016c0658480894335d425084929103054c11f8d9e89272f7c4dc84928fff0ff43b847cd87b60e843ff857f103d047e2ac804307fe1c8c13286ff023e382c0f485ad0b6616d41b18795899e1dda332cc971921151e0588bed0b4a2e0a250c547173e2bba249cb2b078b124c1e28d7507c23bcc56043c58926354424983c500663c645e6878902561e546ba8aad13ea0fb425084090eb215940ec84c915d512866ba8ae50f2a2ab401f849313ea2b843328aee89270f1471b84a118c22ba451b8493174a28ca250ca0115d22e942508be7160a2e6a250cba509422ba43ca8c8d18d228cc4d344a1940200fc44087cd0ad612823e6cae9005e0f1474987cd18d12ea60f485b2922716e44894ba7a11a3dea51bcba50f9a28da5d2cae9005e0f147494ae9878a35d45728ae91a9a087c7cd8aed15c62e8e3298714973f169455647158f4a147482443c5878a02dc6ba8ac08ccb090c7c543c58cca1e546a880c2802b00541e28714973b0ef43bc46658cca2f7a5cdcc6918ca29661d98bef0ca60f9c204875b1b2616746ab4a3798c21e5464a48818b8631aa332c8810f2a030c33287cd14672f9c51983ed07ba016c5f58b05146e31b452c865317360ec467f85a70a3618242f1857718fe36a43b08899081631e426f847f20763b725cdc65307da0f74204875b1a76364c76885771c1a31e428d83c709c2389c0974b0587660fb41ee84090eb6364c5f08a590ca615dc28d8e1894671e545cf8ba3173a2e9c52c8fc50ca60f7469d8d931c1a15dc1e3851b1da204bc5d2841b09c2122a3e6cb05094228cc63e8c6d0f9a31da250cb050f2a12845cd83b314b23ff4204875b0eb2364c68a87b31aa632625cdc03f17352c163ca8b9f17462e745d48e11174d1f366478c7a8ccb22043ca80c3005e0f8c5828ed517d231b463b8b9f18f201b41f6846b09c222643ad87611b6a08840fc827706e231fc11c8ecd0b6a04ac3e6866497d30ecc1f18ed5005e2f9c766812b17d204842874b9b8b8631ca582ca0117c61e943ac8d150f662fb2500c795170522063ca80c3179a2804440849318c22e6c1d98565007e3c1425583ad047e057c2928a0918cd124e4408bcd0f2a366c23789a718da124c63d49a7979a368c4d383b3026e0f9c2048d490aca0f9c204875b0eb2364c68a87451a3212cc11f85251412324c1148d52934f2f346d1803f0aca12ac1d98f05075a269c11f8b049b4711bc5ce8493174d366e4408bcd0f2a31dc5d1803f09560ecc78283ad02be08fc2928f57191535260ec8758960b14945044a438ab216d45214a018f2a030c5008b0518c2325663585a517352c167fe8795160a28cc63e8c6d18ee31ec5cf8c8fa07208a401d4b05979a01bc1ca84a108de2c142d28b9d1ec62e9a582c46f18e63264249c1370452124a500c7951102030a250cba30942323a440c02f029a3b323cacdbb0f2a0f744408a5c865b14740fc832c823338941f1872302322c12440cd7501522b023cacd9b1b5e380c3ca8c6d1102354463b48818f1204ac6a6821f1b46124e32983bd09251e567018d51072a380c6cd8d4d0f1204ac10f8daf192a35246328bef0ca640d43c78795206234d45e68a0111023f346334d499b5e366c6a68e03192a087c6a44e11a0721e4c3be8529076607e472f4d49876614a40fc851d0a9635247764c958f1204ac6a6821f191e31cc32987e91402325423584e1092612441d8905a9c07366c019825d1b5e15ac6ba8ae115de2b942e0820b0a6614a40fc88f69ba7194c6e4c3b1092536be6cd80331d26097463d8c991b5b17042998fd29b4711bc2358bcd140231e26cdcd7501522b845778ae51b362bb46d18ae913ea35d40548ae51b462ba457182291ef61d6c6c98eed0a3637126d1c7a50aa61d6c6c98e0d15c5366e05482390d7635d45708aef15ca14cc10581f90a5222c41108ae29b13187483c4d7fa19e07a485a49bb83fe26ea6bac02b1e8a2f8a333c67d0b51038607086669adb0f5444e441988ea109420c44fb88e613ea50cc5b5143135ae6cb87b699f70dc413b448187b639f4182825b07fe433c39187650c7235e478382db05920b542408cfa94ef1b6c7b94971806a1eda363c13f14ed15ce3298573032e4162196c577000a0cb413b45478162151c57742f98abe0872154c0af12e10a9e15382a90d8d0aee30682f90575079e0f38d789ad3393c6f44d6382be0fdc09a8d16867b182419e4d598eb621c245cc6531171354e28e90429097106c4254a0b807e0fcc73680031dad1ef679f8a0a8f773c4438f872e8f6b27b47ee46a98d52358a312c7bb0f6a1eac3de8625057e19da3bbc7771b2a1a22690c3b51a410eb61f383ad0f49350e2fe842b1095) (ReplayFast.packedGroup 6 0x398c0f487288a8f2cfc0a38ad31d922b6a120cf4706be090408683e11de636ec2a3435f843204346a88ac28483279c08680cb167e0d7c01f85c30f4a12ac3ae8f5f02a6057c6cb842f1a7e09021afc10d028e08641f089ab145a2e1210cc35f0432032c248c3e708121d843658db50eb61c4c11285f486bf0d7c10c80cb021a371428d84910d76301a248c10d06be013c10c8dc50a3609b410582010922030c27e876f13a230223b7c0cb0d7708844cf4491902235321afc35f021a354455f435f8432032c136810d13ce0d7c0198acf171e02a4577825d1b5a30b21afc10d04da0d7c2af827504721aec27e8eaf041626645628d7903f214a411088b086bf354455442199f8204340a384db043e0f9c10c84090ec236d43ad87131b262cfc1af832d15a90d7e1f08b3f028e28b426d821f07ce10243b08db50eb61c4c6c9835f065a2ac21afc3e708121d6468a87611b6a1d6c3898d93007e3a5c1968715104e3012120cad116822b3210cc10d028e2cfc1f083e700d2090451684db043e086456d8a2f173200e42838de70f360f441ea84751b8a080478b86031006396462f85110a2a08fc4fb421984320432120c10d0432090451683e107ce08045c78f17005630b4046856502be3e0c6154241967e2b3a10cca2d167e09b471a410d821a08640658491113e0d7c61e87a50eb234544aa8241175d0d7e0868bd704321e943ac8d150196255410c835f0f4a1d843658db50eb61c4c24880cb07ba04345c68f1b043e17d21afc4910432032c0868bd7184a09045c6803f12aa38ec78b8d151846309c3ac8a4306bd1b6e4aa8bd6892304347a38aca86bf417c614421986be08641ee810d07ce12447798bf48923300c05a8d4d043e10243ad876f0ec10d7e10c80b50066043455742199c72086210dc4a1043508660868bf51f822b2a086c10d06be032c44f8491043204341af84910196227c38085479e8e2aa2248c0ad0fd10d7e71c810c84332afc02a8b8083032684554412189de032a086c10d0432032c0c0812104822e02090c3e701963d243ad8d3b09de04848104241829a38ca0c0c3e71e921d746cb81811a7e2b0a0c0c1810db62afa0c0c3e71e921d6c69d84ef2042106c097851b04820f9c7a487610d9636d43ad87130db606041128ace84830f9c7a4875b1a7613bc810841b025e04c42484219821a090410c82d91709086612087a50ec236d43ad87131b2602d474a83dd1a9a08642ca85290b8220a40fc82110ff1086610f821906be29741968c0886bf0cb45c342418482151c1ee87a50eba365c52480ab14ba0d7c61689d1159d09061208ac3170a27444ce424184821e92524cd2115510d7e1ca8fc1157e2aa41ee8ba70156297456842418eba365c6908aa9006602ac7494219971e30b41ee80ab14b904361f3810d01963d243808761179e36d40fc8e5317a1043610c802f016a04346a6821f17de2e8c5f3410d843200fc2e187a51ebe3c141d687590c2e08fc0ef82410a4a345478e80db021a0894151410d9e3a02d4017810d1d2a3d5c616410d9d2604345ed421984320d7c2a3cf4715850d7e3d2875d1b2e00fc1d685251f1608fc3ad84ab0ad6170c1f383951516057c2a38c610aa228247e08ad08433086471e8ac2843300fc2e183e7072a1e947af8f05075a1d6c3ac875d085e08fc2928d151b2e3c740a98a8b0a8e3a5c2a88c6104322824616421984720d7c10c801d14923b340d68e8c98c338f45664a8b95162afa5f4cc250c762b2a5f3ce9317f12f8e5218bfc955f3a4c612499f9a421b5436c87131b6a1b2c0c042a387ce10243b086cb1b6a1d6c3898d93065a0a8a4cec4fd17f5150611c855f149215024ccc4fd15a11fc64cc87cd0fe1266669f8aba8fe334fc55847cd89de107a2fac51d0301152e7a38aae898708941108c06830307e43f880050a9e09dc2f982eb056a0dd40c0449187ce3d243ac87550ec21b2c6da875b1a7613bc28d856b00d20e540fc86db1ca6413c2a5899d15fa267c4cc8ad50a4e1d942379021180a12442fa84c308621f323c8c7a51e8e1d6c3b08afb0edf364c3898db506591ca61288d2d0f2e16aa38ec02b0d1b05540ff808c85e307e472942a38a3a1c540fc8277000a153c17882a30e51056e7a487591a2a1a347c58e3b1b0e056c3c882470e3a1dba5f0c3fb0ccd2f7e27e8cb093ef27dc2d94ba59fc23dca5cfc65320ea38325cdc47d07ad2e0e1fe8ee28f530f7476846f388fe422220fc6f304f60b7a17bc5f10f520bdc20f4a6581622c5a379c6530de62992595c3ff1c5d2c161ff8aeb87b22baa577c3e101522972576cd5d0a0a2a0a575c4731c5d2ba62b28f8295cb2aa45268ac295c307dc72949a7934e2ff41b98bee95830f84556c47307fa0f5a4e0c695105d241e42b83888667198c1994417845e194c09e8416839b146c0e648799e3a34640a9823f120e04a239ac0351e4d0de61f38d3b06f22a843eb8a9886f305d46f08a99043e06720fdced11809067632984ef1c261d6c69d8d931c1d06261b78e5313820672050c043014105662b283fb1dfe21e202ac3790eb2345468c87451fae077c30a83b507ce3c3c3ae8d970eb634ec738815902b600fc71d806d09de0e540158fb700aa0a9c0fd81890e692a56117903694cb194c70f4a3787f63ef46f64a339b762aea00dc01b1e59)) (q (ReplayFast.packedGroup 6 0x35c15686f50da20cfc512816a86b31dbc010801f19f22a346b1816b18be059c29a42718ede008467a8a89143a05ac11b855f049a15a41ac41898b4a0afc1d9898d00d200b40c083e704e2032c7b4853103122adc58a89ad0eae1202298ca65179109c62d282bf07662634034802d03020f9c2e586d90a621ca42db83db046e0964755830513161d943248ab920de09c2394c3b3131a2aec38cc0b30e5114c655b8b1501660e041ff90cf1566099c2ac8eb10a62059472a46d987ce0ecc0c0898d057e16942e5805501760a741de80bb020642040588a03036e05aa2e5c069005a172c55e8b1707022c642708da10d9308b457e45cb81622e4214ec5b704a208dc53f8d2d053a07a41bd83871a7a16ac1fd86430d1110460f485ac857f3544153cf3b045a3dd20efc0cb076600fc71d802d131a01ac1f383950f4a3c147af83ad0eb2077c30b85271a2a0a9c5a48d87057e091c38d87190e1e10cc2e584110ea61b222d2cf3b0b2b088c36c418187663dec3ad86df0b8600040c080cb1ea63dac2d28eb70e9629342ca8b8c8e972fd42cacd5115c906061d98f7b0eb21d142e180010eb61b7c01a8f6b0b4a165425187490e961dbc0c080b315f626c48588abe8edf02ec3b1c10314a11d2e75b8b8505b22b0a3a4cd511ee91ca65598de504d2099c1ff8165004216c212cc2370e5106de12c837b020602ec70581b9061e053c0db416b84da08340b543af875e16b2394c0b30a5a42d412780210146027c7ef81651d810c4611b831110fd1b661168bee820b41ac3c640fd820a03f44ea46b189de04ec73f430b8ca60c2c6e345e39aa22a922a8ce751fed152e59182d915410bce2ac82f28a8f088c016848389da1b3210cc48304310d7e01f8d150e8a024c4408f1c854713b4205875b0bc6261c12ec51b109505ee5f18b56821b3c8477b405580aa05ec01983e107663be408640e1884e2d2c28280e1096105ee1d98055021a05ec151835f04ba0a8c5fd8f6b15850d7e48d8b8485470154086814508f20a8c2138a1a8547097402a82a3021a246c6e28d03041617041af81f9205e23da1afc055021a0a8c48d8dc50a36051426d821f08f20f843d2875b1b2615c42bb81f90aa219246ed900d07ad0a8e1518d5100a9097602a8d5100aa04340a2878908f20f8412e8b2b0185097602a825d021905ee02a8d5102f50a8e02a810d0253051423c812884bb05146f8417b80aa04340a28479011604a63c48de70185033e067812880ab0ecc02a40b988d613846f98898815b02ac6a6405580aa02b405c817b031302c45c6417b817202b402a8dbb1e8e2ada05cc10d00aa02b45c680b902f609d405480330106164c12e8a810b8243020bdc3dd021a01540568b8d01723c6c10f808301961e9428e875b0b26364c776835e817302b4565810d015a01545c68083019602e475e8d3f13a21b646cb8db50eba05ec5ef905f081a394c2748cbd18163614602417ba0be33d467b840d09d2361467840b997ea08943c840ad80aa02e40bd80ad0c7602c45c740ad87ce043412080cb1e921d746cb8d3f006628cc4f180ad155105ee05c83dd00aa04341f3817b143e032c7a487610ec636d4388818904ea2e1408683e707ba287c0658f490ec236d40fc8e53170d06261ee8a1f019613bc0198b8f0152010c3a5812b0b26097460385c10a663f4c0c48cb282f70f9c0bd80cb1e921d843ae8db51b2e34fc56181f91ca62b120bdc0b900aa0434041814109b608e45c740b987ba0154086856b0f4a1d6c3ae8d3b1b26365c05c80cb092229646dd8ef30fe102e63d2875d1b2e020c0a081090f1202e4524854a80ab0a8c02a817b0a8e309c4e88be88a8f01540bd8bf51e2e309a0bdc05507ba04340bd85471daa308a2a3c10d054601540bd83dd1da233c20bdc17b0d62032a02ac2a302f6032c01f810d07ce3d2471d85c300aa151c3948c2d0c762b42394c0cb00aa0f74394863b1daa2b32394cacf0e5230aa2a3c0cb0ec236d401f85c30a8e2fec0fc8e531811151e06587611b6a0f742a38bf91daa2fda2a3c3dd03f2394c0fd42a39e8e05ec06583dd0546151c7798aca8e5334941de85668a8f0f743d2875b1b2634ec3e68ef315890a8e1ee817b0f4a1d846da803f075a170c06582a30a8e415c0fc903d1979151e0bd803f0f4a1d846da875b0e26364c0658e3b021a151c1128bf48a8f34242a88d25195e0cb40fd42a3819600fc2e182a306bf12445fd42a38f4a1d6c6c98d3b0f9a0f7401f8e3b03f604320bdc17b021a09060a080b90f1105ee086817b1e8e09040848a5915e909060bd810d0282136c10f803f075a14ac7af86171f1612ac1a580db05450866189887882f738f40868109159e04340a08ece821b3d1c0868219048205ec1af854707c23bcc6dd8aaa8a8f0f845c98f470f4a1474569875b1e362bbc6c9821f1dda31021afcf4706be090408683e11de62afa1afc241043204341af8b3f1e8e2b4a1afc241043200fc08683e1019638ec2e18c3f15d231020bdc17b04820d7c01c85c317b90d7e1208bdb0d7608641208bce82f7090410c810d0a8e0d7c0bd87290c7602c45cc472995b62aac4fa8a4d15b905ee1af872902f60432394c10d043209042a3803f06be032c0348adb13221aec56e8dd50e923714290851f0eba29c482f83d315bd1aee11d85b70beb) (ReplayFast.packedGroup 6 0x108c5c583db0ab20ffc3918dab1f7616a43208f1f1e16121219fc3ff0ab2087c13284111e950c3609d8f230dca1b8c6da870d06ea396a172c3db023d0ab62b5821104460ab40ad851b0afe07e46e88d0b047e427215fce9d15690ab600282a79d362b22149c4e5136908661ed892f0eca128423d8fec84230864108427385fa0a4a10cc27304310a760fc8bee853730044d3904118c509ce27e824484e307fc0fc8af2848f18e43344245800a2cca073d0cf01ce18742404219800a3072108c005171507f616a8d790e5907b61ec8ed0839b0f541af40f1845601dc3718d350dca36a4078830a830304e4604417b8d06100a078c1cd20a5036e0f381ed12290156237904a801315745cd40059e8e060402a8a91001200140fe821901b6121c0ad851f00620ef446783db0b6e00fc2b580690766015478283ad103e08fc29280bb0b560a6c30d821f1cf218dc18240db842208640fe800502b6146c1de855907b600fc0458009090e15ac0348181076601547af87a51e0a0eb421787610eb208fc292852b0d96345478e815301b60d2c0bd82450182207c40d85b50a1a131c078424582b6146c01883bd119e040c122854f03f227243b28b56848b061c21786210c22119442087d50a02142c2be81b516fe210c34f883e82f700243d287610d963d7c217800503020ecc02a84df09da13bc065810308ca18842a781f902f50846002821903fa00fc1d98e3b0196077c0fe818100aa2cb4004806d07662e9427082111a7611ac0028031077a233c20d848b0c62056c28d8f730eb21d142598527061a10c430b8d151a3208fc78e8153007e3a5c3b086cb0b8615ac034818100aa07e42a785570bde173c4c1898f137d08660fe803f0b86060402a8b3a83fb00240028181076601541f381fd048a00c41ed856b00d20ef4467841b048e101c3ad8d3b04e21c8c10c8eee84e326dc3bc8b22848f056c2ac84ed09de032c16c854b164e0fec2da8666848b00c41de88cf0836143c58d8219890e15ac03482d907fe1b5c4de8a1c83fb08640188009000a15ac0348181076601541de815b119e146c6818423048e14a47bd82450ec202c424986cb164e13b40fe4247964a27a43ff8b7c848b00140ad851b03020ecc02a8f7b0ec21b2c82781f916590866004800500620ecc7b987610d9613840c08055077a056c467851b1a062cec0fec3bd076614a42e1904f12a600d40f88451122906de783839c8013002402a8181152100260048005036e00fc2b5806903020ecc02a81fd019638ec6a889df16e600c45ce41fd80aa060401f856b00d20ecc6a889df00620ef40ad88cf0ef2147c5b98e7903fa10343ac8d151d2e08645a341fd89be139c5bc85b50cae19e440f86c1034622920dbc009007e060402a85c3057d00260c08055036e02c400441b7836e07f4065818100aa1e943b08db5054e07e47298d5116b507f60c080551d7e00220dbc005030201543d287610d960afc15381f9209e146c0adc3db1c3100266a88b20800b001400440f187f613741ea85b280833b1473c400980aa060459c40058a3a00243d2875b0eb21d143b086cb0e2606041d98055036e09c402082451ebe12cc30b852b01e2261459e81fd0a9e0bac002822f153103c60048271048a03c401f83b31f1606dc28e87a50eb601043ac8745096614ac255834b048e1c6c38787ab1ebe036c30b806d1a2a1d8436587131a760f9c1ca84ef211e056c21985cd08da2cf43a8848b03fa19342b6854f0c0a0012078c00904e2091401f83b31f1606dc28e87a500821d643a284b30a5612ac1a582470e361be40658103017603c41de87d4848b14743d2875b036e010469d818100aa09141398a8f04a2159438c80cb06f22a4c098829d08de0f0c5508709154d0a7628e87a50eb601540c084e1082e2a62139c0b11635091655280b1164901063d287590e8a1d843cf875b1b260ecc1f385291bea154c2e182ad20f6219c51e85990082192c1a686770f860912138c009036e2962089c1e908de044c01241b78f4a1d843658db50eb61c4c6c9851d076607e41128491065a153c1398715068209da004c18100aa09c414e826d03020ecc02a87a50a3a1d843ac86cb1a2a1d1400482bf05ca2a7c4ed89d913ba02c40db8565164229bc06588050a562d242dc81fd16f2188c2a742e5830201546a88a90857f178c5bb40098f4a1d84365879f0eb6364c3ac851d07660f9c29485530b863bb483d8549055a1664004822f0bde18cc34886250ca90ab63d287590e8a1d843cf83b307ce14a42a985c30752166425e8008853b060402a829d152e0a9e6a88b54853b060402a829d04e309c45ba429d83f20ecc3d2851d044a1c543ad87611b261c4c6da86cb065a15c400282770a9e15542f982e50d3e18d2138cd51154506261ef85590b6e094411b8eab1e960c144e1860303d2071c0c4421187ce1bac3a3875b1dcd077e05d829c82e714140b94181937606020c4c2511a5a2804765418187ce0ecc83181810312077c10885a500aa0ecc15f82a7131a01a40dbc3bd1c0208143b78045004209440db8a7f02d6341414490788423060410886c91e7508460c081891442061c01f808b0b4a0afc1d9898d00d200b41de80310ede040c05d8e0101da01143ea82110802207430a852b04e20d644678423057610ec406881905d2))))) (q (q (q (ReplayFast.packedGroup 6 0x75e5db84bf1941045e07381df0526041408b8cc9176a00ac1dc81ff011a20840af80cb0fd6312a08bc1170d76041208bc10507c608ec73e83050b6e039c0ef83b30a360a4c0158d2d04a229fc086863d022e070c0f481410e5616ac06586af0d5a13bc14c840703e2075c0ea8329171230440ae88a0880f1c5c3b08f98876732d45d882dd18090c7e3fc88b3118e01f442a831f06320c9c45f88d1057223fa1d6c2390759062e0c583b287530ea446643e7818637ba1d9c58d0e56401a1d6cd4d09b6050406141df89fa041608281de875323ac34a88ec86f308043fc410581b6039c1d48a9b134604142b5806906f22bc475b86df0eb61c7c7ff840b143240221d4c0e716620ee408283a907d206242ca88f287530414073871f18210de608281898ad601a40c443599b3a27821a0c3e91b06101a10cc02d04310c5609a846f0e4d0c361748902820b04140738c0e85e70ee4831410586820c5406d830d1afe0bcc1ff80e7077207fc1ac84ef09da032c08282231ba2418c753823f077e00d4751905d1a0231340a981350e4d04166508bfd02e237fc2da810486b30d6475b8d9d1c410d661dc80e719420f6c76a8c39093227821a0c31501b60c346bf82f301ce0fa41dc906317e10bce0738af11d6e1b7c3ad86e51b6a088c4d1856b00d237440fc823f11320bcc58183db16121d9480a904d01960ec4743905c8147388c05142f39d6e1b7c3ad88991606161c179430d81b60c34073833f9c7a2e22186c0e7158d0b9671e8bb485bb00dc166c7b7077229da159c4ef0619036e17280da855f05540ae8bd884e713442d9421984461b320f9c02d1cfd0346068802481b7036c0efc0e71819036e06d821903be039c139802f1d9a04ac11c83e3019615ac03485590fde056c6a883bd048a106c0a68d2503e60e3c4d382af19e624341108cb5091a07ea0f9c5b503e6195c78382cd05ba08244cb4273948e00bc766812b0ad601a43f78d51077a1de420d8c9f091a32820efc21901b6039c06080cb03be07e46a880cb0dee05443f087db0b6a09cc4d387de83bf2d44523856b00d22fbc6a883bd193e13bc0ef42198ad601a42db8251046e34b46c48ea503d234f42d58e810c86091478341df80621de4467841b0565036e74a8d5101ce30340738c0f0ad601a40ef8103077a056c28085210a3e036c45e821883bf039c0ef831517e23adc36f875b1132304218ac0e716610ace09f822d0b9211ac608429387d20fb45db424580620ef421188ce831715641fd865d07ad05661ed82bd0c1a148418a41198d32222a043c3e3047204640a0808682330f8c2a040e7823209b4106818901cd04a62759010823f04dc5a2411981ce0a4c00283df0252047c23c8723163e04640ac411f82520a4c002811f16a613f45d6411f852604a408f818b000a13f45c5418b87be00142ac8b1f153a00ac7c18b6b076e062c1f786d30e8a1ec429283ff0ab209942d985ad0b6a1eec40483630bb5047e0948293000a047c600855907be3e0c59f827504722e845cb817d1782270c0ab8221067d047e0028b1f07be047a0acc239028a0f7c0438fa9018504a604583df0526056476a8245025200141388b6b153a00ac1db8fa910422d32122c245005e3caa0acc3df0ab23e0c0028d5104e2082c04582b302fa030c3f282bf02b10ace0028c1b1aa2141c002829306820acc26d879b0b0a3712159c005153a2d1469f86e905650d060a38b32867f0a6c1c787ed112e08e406042bf82ba1daa149c2931aa2039a149c00517e600145648293044607dc01c8005076e375c36a86df201e271a149c223005a039c0028293134a26a450c8fa9162609c48008c0100f20ab66a08cfa8527039c7d48005180200b43ce86d50dbe26bc5ea4279942e28542f6421189c62dc208ccb8b166602a408c40e7800a039c60c41a193623d4c5e6415987e600145868c55190600ac1db868c81cf039c10880051592427c1a240e782b206840ef80e7042209e40028be514162f5213cc0e704220f6c01f83f3000a3b542a18be5183600b44f5421181ce0014149821104f23a245994279800a09e4599823b029a136a13cc3db007e001476a8b33006608ec309830502561924156827907620edc4678b0d083611ac2728edb1e02123a156c00517c909e60028ac9183600ac13c4211800a18ec59940e78ad608440028c01057e039c00282ad1569039e1498159041a08dc07342bf852600140588b8a855b08b41a2424787b6156473b858d0b2216d4123429382b206860028bf282b3001460c8159006608e47498ecd055a022c13680050342082c13880c3180205040cf81ab04422234455837115922f5461083b702be290c60d41a182b200cc766812b1d260f6c1568005016a30040a68ed517ca0a4c60d4159855a09b4122808b000a3004113813f1d3601dc3728db502b202fc105827119f62c4c2da87a682b3089c09f80770dba345478e8153000a34640d0823f0dca1cf41ed803f00620ef40ad88cf0a42147c21182bf0afe056450b8c1b131e3a5c5ea42bf8ab2085c0e981e90612359448f85ab0b6a3082156c56b042200141a082bf06820ab42b58211000a0cfc1ac8e9b16150d661ed87230ab20ffc002826d04e2082c3c682650c8216b40f4821d06ba0dac600811b027e21521a0c2ad000a00c41de815b119e) (q (ReplayFast.packedGroup 6 0xf6c0c08189846e16420c0c951065e1d2207ac68f0a1a109c6a883db01b603d43458e830f5a0d5c34288c9051a0b1c6ad85890c8208ec37e829f096202f40958a4d019609bc5ac802d0f7903d634783db01b6260407a882f05de28c208cc10507d2139c2b580690d1e036c00281891af606442868497094a127c6a88a1b013a072c08c82b903021f84403880f066230220c0c0db017a299c33183db1d5642d42968d2f0a3e008c3d7809b0315046606d81810231072e002821f0631060600280cb03022d9204ec3db1afa1adc15081f3017a16142bd809d0531064627388230322072c243868f1ade359c35b893505c6251c21389610bf20b043b486cf056a0dcc5f6419189ce208c2b580690d1e06440e5c53505160a4448e88e70572072a0c8c4991a9e192430c8d6f0bf6359c35b85ed126a0c1c4a3863d108a24f418b8c73032232f20c4c0db020a00141f484e707b61a3c0c4850d05560a3410f823b0633069c5b242ab89ce0fa40c482ab14620f6c20382ef85163f6a155c4270ad601a41ed861903e6115c28f85210b4e0e7c5388027096200140958e7f16c906263478281024a19c41d6830103120bba13fc5ff05da14847fd4105820a19cc273827e85430f6c6be86b7054216140f940f59ade116c2278457088a014449c884712c6257c4b383b50bee03d2140c68f0b4909fe136868f01b609fc1408d7b105e141c079c1b512a206b4445868f01e60cac18c89391282181c843428181b609fc00283db0d1e01441408357063a02cc20085ca850320bc0da8a3080a314ac6b7845b089e115c0f984451272211c4b1895f1e9e259c4808051055509fe347858d0ada06220f9c44f08ae0e72092c68f0249041611b810483a70fa427380db1676069e205875b0dbe28fa0c4c68f10460a2c092c59907cd0416273856b00d2036c092850707b61a3c14685e30cc624744118eab0a3e04141bd82b90736155a082c8230d1e041430c8d6f1afa29c42b48de6824b036c74483db0d1e0a3459d8eab07b6139c2f1868f03a614840c4872b034e0f4431e81f30256049462341a78d1e06940d384310641074e34788231d561cac31e81d3050209fc0828d6f0ab1178e1ed8fda85df0bb46b385210b15072e0e589348323064405c40f392a2061c0d981a5108e22a4177834301aa03ca0f9c3e903e5175629082ec897f07e425f45d3800a30422e7c0cb190510ce3478432825305747e786ef02511636347858d12de0d9c6bd88c9116e255c14c443392a21a2c74187ad0865173600280db1829172e3d686850c820f5a108c21118e5170e0028b5084df0dcc13745b7871e269c4a345b5800a2fc22d2c96f06ae35ec2ccc52b116d10ce6bd82c70ebe10ca2c8c28d124d0dde339868f0b221a3c06d8c0106e20ddc46487b512a10dde4958357125103ce1bb87410df203ca2c8c23f04730f8c11c855f1372163c0e9863d0e5516364b78357128d161e06d8c1e8217194408545839d0623240e9456d9af625ba2b4c1ad0ab1156e4688a351201156648e8557926a072c473454b89a20bb22a4c0db14621eb4342864108023ac22a0c96f114e13044b24535820a14d4351869b12fd14d608289510d2e2532194c80706522052298cce109c6339a08cc887023221d2193c1df064d14ae3458685058e174c6c0452789fe40ea245c437091512ae2558c0e8a1f208c4158697105d13f61e8879482f70fec0bd43f187e22142245c3fd09150cf630f833c89670b4425944f18b7219fa199c3df066513461de8d42898f419c68744bf844e230a216c3d5085912f606d8a0885a7011c16942ab85d20aaa259c2db0c5d0a4e1498cc107ee2eca0ecccc9189607645da44ab966204d45e94137891e04fc09b40e588ca1e1c07288c4826f04dc5a1410b827e042a24cc5d50bc219a2249cc051802123465a4491894a1432247cb59188604d465a448b82e238b2240c0cb18e911be1bf838502063eb2236c10308c90c9e4a78875064e24ea219c37104dd10c61768f4f054103ae075843a81cf039c218843309e2320a228c2bf212e2e821d6c96b075a25b2219c4eb09c63202218c4f3192e139c645441189c22dfa206c40d09c613b4654440d995e139c6534407905620bc348882c87cf25bc4b68695128d039e0738c20876720544e0882c875b1a444b743298652203a190c32110290d1e1a38c00864320ac34c882e863b20b4415869f10290c164778c0a85bb2fbc1008ae284df24ec4998321129d094643a885504de21aa123c3630eed08461b88946830b3f9c0c284d103d5077e2f58937062e24fa08fcc010ab6047c5b441d796d208445b5418b9d3e048a0c4c5830c721caa0afc31d10d2230442f41178cfa140c361410592de25ac34c894681cf33cc33240db81ce3034082811703be036c0c48e3482830dbc2748df8822f045c07380db158d045e082856b00d2045c0a083e30ab20fec1eb847b094200ac073818b097e00cc2b58069148e057a0c5c10501ce077c1f18117094215ac03480330ab20fec1eb847b13f2057e7838239048d05061f1855907f60f5c25085b704763eec0c5411783be041406d80e70766045c149802b03ae3af46648bb507720234410815f019600cc76681411895075e105802b07c600cc1d682391a9a136c1f381ad03ae138412882dd175509460fb82211159) (ReplayFast.packedGroup 6 0x1641de8d510206035c08480b50fde33fc7d08f592102108c28d8047180203ac748846509be142c67188b918b5035e02c812501be108c08183bd0062089406b823d1246245c07285450a6e22cc49283031e85039621f843b008a039206bc225024a016472085110a2a037c2118103077a00c4027818701d611b417d823d1232245c41e8909124a035c17483a701ee0eec3a786fa824b369c1de803100b2040c06f846108ce134429185e70a2a03aa06fc50b1841025e105827111cd01665f28059012e042c0c88f8d084e082c13881250396168406f8839032a0634468870b1125037e22488e1096e12e4480889306c6037a0c8c059021606cc0c841cb841609c409288e68367082c0d98399030506ce138820b024a239c2728c18824b237c221845908ae238441c812511f9064602c8097006633fc2d38423041609c472088d90a2a144407588f711c20e9c606418b90ae2572071c3bd0fde1e2401980431ca2294468e81e303c2038c7b841838a3a0ada02cc10b012e1fbc01983bd19fe016403188290306115421f844f149e019c18182d30411060e40f853b105501665f287ef044a0162066c15d0ee901666a883bd015233fc211803307ba35a428a851101d6060c65f805903f2236447083a711ed01660548d51077a33fc0c18bbf02ba144428a85e90bba108c215803300b2378c06684db01c6226a0c1c18b171503360f88cbf177e0fbc01f8e5903a208fc67081dd0b5603341ae8c010712064204bc097018a060c0918a9c8307025c062820b0ff2397404b822b054d049620782f71ed9048e100820b0ff1025e0858d51012e106c60c8b3304562f94235813b09ca172204bcd51077a00c40858da7073e0f2c1e683cf012e03040d981fd00c616b40f180c1003e01140c1812502a2048a031cd7903ce018a04bc10b00860ef4018839f079e0f2c0e58265012e16b40f48ee11189072e6d381b38a36354468181d3183e08942a98eed03961e3c2a181b283a72da48518ce0839708942a98eed0f1e1e6469c807703672d7429487cf1f5d069e0738822832305741b788a2831705743ba8c00831308a46004181861e0d92092c45102961b5c3ec410b8ba6306a078c13f01e104166e8809d047e070c3a140f3800a26345b040ad8a3a0cda04ec22b03f23de203ec55304860fe42ef82030a72166a03dc07b1c5d0146028868f01b601f4056809d0ce603cc6bd8d51041609c448040f381b61a3c14083db020a1a143208e60813b02b406d868f00fa014453d8a7d195a03cc6a8842716220274100820b180235ec480837101eb1a5c46886b711f903ce06d8cad0d1e30041b889471aa22c446aa820111cd02b606d868f00fa014407986730502103427180e701ea35ec092810b015a0dda092c0db0d1e35ec1ed858502b630045858371040210cc6aa890082171a3c0eb8223124d03d620683db0d1e036c600837108660d5c4c0855f0d3a16242ea897e80fb036c03e80f504763a2401986130f72042c253849d025e10042bd410b80a21a3c06d80e70b0e19cc14040f580a201f406d868f1af6161c33983db105e2ccc07a85910b0a0a2c14389770a6a240429c8d6712f60b2429940f580a2427a079c0510b0d01f6136820d00a20f6c34780db00fa08ec744858f01e613ac0738a3b085903ce2c5852107b61a3c146812505da0eb203ec26d041a036c03e867301ea0a04082861b01e5041634789810d421a744a8827f12fd03d603e867300a20f6c34780db0502075c600822d031101f606d805114fa09b4106807d01e7109c04ec3db0d8a3fea03ec05101b62dbc670853108d63004016810a80a301f434780f500a202742c28d4d09b606b4248409d806612ec2268cfe80a303d406d868f00fa35ec04e83db00a214346a8838f0416031440a83210ff2269c6b781f305ba1614194405181ea001406d868f00fa35ec04e83db030e0414339882f036a06cc0d28951108e22a406a850701e60604028837102b225fc18689388303036c3478d7b036a25441ed80f3041601441b8829d0ab5041604e80db03a6165459d40f581b61a3c04e84e70502208c33980f5020a036c05a820b11ce07e40ff8af6820b16dc1c7821118d503d606d84e7013a0a0433983e9167616540d340d3848a3c1c0ad407d81b6139c07a8673050202741ed868f000a034c082838f0a1a062c213818114620a342e5807d12b5041606d818107b61a3c082868b1d061eb41ab828d05aa0b1c2c4818b00fa1bf41048327053a234447e869f11fd034e34780db01a60e3c286818b1aa20312069c50707b61a3c06d8fef00a204143458e8306ae1a1446480d305aa0b1c0c585490c820aa4103852f0dfa06b462e8327091e220a08cc68f05020494338854b075903d604e84e70d1e036c00280f502320e3c2868d51084e062c0628181025e28c429080cb19763a0c15e826e83171a3c18e852b0765046606d84e7013a03d408c85070d1e036c0c08105119208e20c0c44f08ae169a08cc5e3043e074a07ac68f024a03d41c74105946206d420340f587b61a3c4b68281024a208c3488671034625ac2a085ff05da111c290839c813b041427383db0d1e036c08c8673050214342438d51084e03d46bd8497094a258c50d888b013a25fc2f88181057224e417582c10ed21b3c15a83310311060606d868f1af6))) (q (q (ReplayFast.packedGroup 6 0x84458f4115807600bc1088b3314c2036c5b780f1844607e475b86e51b6a33ec60040e9963a2ed45dd84ed03bd021e1118993076203c2042c547199900ee042803b01f1021601d8c1c80fb15cc0cb83c71be6101201dc02f007602d459f868f0cd604541de8f5919fe3d3c03e8d8f063901f61de8cff0d1e02d47ac8f4f020622f4232807d146203a40df407d822a06a405a8d4d0fde0ef47ac842b0846420413e8285059e0d440ee403b9aa201f401d85c305b200bc03e803b046200b40028bab0906327a03ecbf300770894017807d077a0b6401d8189000a0a8c1f68b1c80fb00ec017802d0d563adc372879f000a354416c807d176900ee6a88c19005e08945998eb70a3a4094372402f810a047c0eb803b0a0600bc0434125800a2e2208bc005182900ee042811f010a00ec2b5806903ae0ef41ed80310742147c4678503020622f473c867b0cae1af4360862b087e0dfc62284d703462942078c2431d6e351c36e81f11a2a019401a8d26807700ec2da80848077021407c808503ae03c411280051c2a2d9c58e811716ca273401d8124822f273c6ff867d07f60ef42808e150aca2f8449881eb1bd2098c1e6811709b103c60428d51000a03c46074195883612240ca4117822e39ca078c0f1000a2ffa08fc005182d021e59f80b50399021608f80b5010e0792017c02f016a0f8c042810302b60ef47ac8a4f0b0a07847488db104110796610811f03ae02d42818b3f039b040c1de8f5914a233fc0f28e910412357c6d8411f97e62ccc08f81d7039a04ac1018473144e3082101c347039b047c0eb8c0101b638540c2cc1f005a089c03c86dd1a2a30343d98b8a830719f428183f3012a01dc0a986dd039a1e8208fc185023e3544653411f830a047c6a88b68823f061408f81d71c2a086c0c18d5119bd060e11c85df0406146c0f88182847335445df421b9aa233820c2cbf31802047c0eb8e150436300409f8227183e061403b421b96da2c7c5ae8b6f150a40e20c2c6dd1a2a1b946d4903917861ecc661411f8472075c08f82391aa2338a08fc56507f6385433e8dff126207ac131811f0ece13ec21b81170bb217942f48278823f37fc33e850119be2da46538a6d197e2efc08f821b045613640a9809482db0fcc1af411782da140451b83fb030a370c31581168437140451b867d04360e146fd82e08473075c2808e15183a2ccc5f98c21181a2e2c115867d1bfe0fcc5ea81350aca01dc1af86dc83af01640eb8211816a021a0ecc0051999075e02c8d5100620ef416c88cf083607645fe81d716fe2dc45bc83050919075e06d81d7000a2ef45308cda83b30ef416c81030a1622f40ec81e381ee2cca0ecc0db0802056c290851f07b609146a8856b03c601a40028a1d0bda3aec5f884ab0cae163c10f80770dba1b7c0ec875b1132334c5308bb683c72fcc0f18b8a83e707e40e841e394c2161a0efc3eb115d075e06d8cef14c22f1a080c4e1026e39fa04aca2300ed00f61fb84e508d61f5c01e87730aa6003a01ec15d08d61f5c09e87730ef634543aa800f0e223b6c6c38095098a15540cd803d0cea0d3408041d38b6a2fca046c02b011906ce05a802f0a16040c7ac83bd14a242040238e9101ad01660d980590b6906ce02c8bf2832b30d46d3419187561b747be4109800a2c7206bc46708ca104c075405981ae016407cc0051825035e0c88d510322035c02c810b00660f741de87ef084633fc6b4851501d604240658873000a1d6c3b08d930e2636d407c81cb196903e6439875b1b2634ec00284e901f22ffa084c03307ba0ef46b485e90bba33fc6ae80970fde042405a81031eb2294452782bb03c2357c0228209058e0bf46d2836b1c86302c34481df12a2228c26089428323035c02c810b032a37140c880cb10e600143ad87611b261c4c6da81b315f2072e114832c836721cc3b08db509d2082c10088e7207a141460541918a360f741f48a2d028e136c10f820b000a064420583370eb6364c2bb864903662c245838509095d06ce002820111ce142471e8bbc83230fa426f8f8d028e136c10f83b1073210246ef8190832b042c02c80d7000a065406584e910e61d6c69d8d9303662c0420f8af88367082c06584e910e61d643aa87611b6a0014100903d0ff21f2c3e480c3196a00141f4846b10da32ec39a82cc832b0164002810b01ae082c0ca84e111321d6c69d8d930e2603e414e8af9044a0b34015851d1f6906560028b01032a02ac1bc419585ca2c020c8c12f186e12b207cd05304f62e7a06bc05901ae03de0028b3081af035c02c810b07d2032c27488ae81af035c02c80f701f206260028d5116bd03e6085805901ae03dc00284e116ce142c11280f8824b2d9411290ba800307e428e800d0002075207cc23d123901f603e8ccd0aca041207bc3bd0ace0412071c9ef16b1037628e8f2881af082c11e822503f222ca04bc0a901c5016660e80d704e2082c02c818701ee062407c8487028e3e346e284270a0e1e6c1d8851b11be025c32484f7204615dc3c187930f561df406e854e81f30624138820b01f2338c600866b0ca623fa07cc20b04e2142c04b8c0101f210ac60c8653024a23fa07ccc0104e2082c0c3812f11be357c47f865309ee1e0c39f80f8824b19b418f40f781ae09c41058225047a22ca072c12f01bf175c54340d78062) (ReplayFast.packedGroup 6 0x4de06d8055000a04dc6668b651d6e1b8436f8d970eb62cdc6e887b71c42060c11f803520ba048209bc055026e0564718413787d60154002813705e62c7209bc05507d605a4136820b0402036c0028157018a048409181370fe905a600282f316bd055e1fe8a5f08f611fc1ed800901b601a402a826d02e2140482a8f1f098e3b14255814f0bda21542e286270a7905061108140824709b40914145800a2b845ff40e18ce61a9204fc1b90b6102262e0805880ab16d40928055013e022407080051b762e22070c3dd01b606547c68427076237140708479028a168457684b081c32f14065800507da05a2044c09f1b76027c02a8195178a371428d800502ae2e246e281a70066109c1ee808908f2051478c84b101c2178477541a787da2f1406580051f1a0ec40b4c71d17a5055e0658005171200147c683b1182a0fb400280331ef63c343ac821f1a2a3b1c77d8bd281e708bc684409f834e055c04f800501b6015438c80cb01e6332c5828cd11fd206cc62740f380aa069c04f81570e3206541ec8b050352032c00290ad1b220ee436f875b10e603ca0abc09f034e055c06d80050f822ee20abc00501b61e141188c12813f069c02a809f04b62cd40db80cb01b600145b183d907fe0ee42b28b2b099211a423c8b61168613a47d1815706821d8433886cb02d216ca0dbc0db1bca0064059826707b2109c283845d1af206dc1ea85611dd612a20dbc0b304d22acc1ec825b07fe3e3c6bb85b30b7213f20d9c3d9035311e459541a781ee001460a83eb000a00a41dc8f39045a2ffa0cac005181d057e28f8521084e0f6c4cd8f811e0d015602a85b4826f13fc2e240b987b6157475a81b680ab0154092403d827a02e401e4125800a2b1a08fc02d0d610456329807702231b946d48d5680fb428c567405580fa0152082c645020904260148832820305443f140a7838e085a04fce3d163501f603e8dbb041a01f4053809f0ba2281406580b316b20ee4080908316c104067b9875b1b262a52053cdbb014e027c08083b5149a0e0412c85bb022a057a080c3b5149a057c270838116f5029e6dd8b31013f428c1f5809f1f62032a04fc0b3000a00a403883eb090e0e041278109013e0594053813704b216ec080811f1cfd042601080351d4a0492053c005189e0d64141407d800a0cfa02ac0550212001408881ee80ab04240888195034e01f40658121014e36ec0028b4310e21d6c69d805516b1029e6dd800516c205d4438875d1b2e029a03ec0cb000a04840d4807d03663f2a03ecb590772194c03e41b3806a0b320d4c12b027a28ac5ac40a784b60ffc4b880a68173193405c41118212065408880ca834f065406d80cb000a04446dd8b62832b1c640ca8dbb1675065e12790b50042027a0cac3b9000a02cc0ff819718a2278418a86e102a6365c0ca87b71e9a334a0cbc005016605940ca908319a5065616680351bb1062e1ee8639071606166af812e824b001409241099c7a0422092c2cd19a10426092810880fb08bc03e4109830a1f0408441698a4a07fc72f41259c7205a409287e7019505a60b4818b17da036c5f5418b830a00dc1dc8f771ad61d720c2cb9101b62e3a0c1cbbb01b62ee20b4c1691c7a2e020b4c3dd000a032c5c48bff141e284c0b48c151da230420b4c13d025200f20b3c2351a5a043408d8e2e801f11ac007415f98e23d047fc41599a2a1d6414141119eaa1b7c6ac41058c8e0f5a078c0e90a1a069a06bc38f0cd61cda02fc043120e062c02f40b5a072090c3cc81f504c1018609e84e500c1021e113822916d902160fc851d204501860ae88f514a500be16c802f03a5011e09f822700ee1b943718da91a6a04fc82990b7061500be0178047010a01840ad857f010e03da030c085008e00bc074850b1aa20ef408180310b8203dc05a83dd19fe06cc0308d4d094225cc33e838502210216023802f010a056c2bf8b33010f02d46a64085877a040c01780e90a1622f4018804d0b82021405a83dd0fde06cc7ac80610856108c1fd88f11a96133418140859666011e1de8103005e03a428588bd1aa200c40268071008e021400280d701b6056c46780d30b2a05642bf85790afa03c4082867b02be2ec40438cba820b0ef401888cf0836036c6a88401143a0414442849281e30014078415f8a163b0c09f86e51b6a057c35f843f09ae067c42e415f8206142c45e83671b7a11ba082c15901a6354450e8885029e057c3238eb081af02140028c13077a159c0388104810b01c46a88c01010a036c1a38184808f0ef4081850b117a354401887632102011c0228dc31c8607040a7816902ce343406b40859aa200bc07485c1077a142c027808500e20d1c600822700ee1b9438b8db51b521a3c0c3823d032a37fc0a7886510c6065c27a81830f061d341dd41978e2e36d46d481cb178506560e58ce4810b354403883471802089c03b86e51aa202142358c1d00ee1b8c69a86e51b520c2c0ca86c6823f13b466a411589da1042078cbb5000a021c66640679c12301c1158b5880c301840338047041103a62e380db0b89021638b8db51b52072c66f403b844e1c92017c02f17e200145f9802f85b2021401d80f101b600bc6a88005042203a2042c03b01b600bc0788211000a00c40818d51010a021c5984085800a02145b240f1822a00ec01782d901e2)) (q (ReplayFast.packedGroup 6 0x472242a9800229aa153c0010a85092600082488547000447c42a18002403a14fc00113490a760008cea8533000453c429180023002146c00113a50a260008b6e850f00045b6428580022952141c001190d0a060008a1484ff000453d427d80022a7213dc001169909d60008b4484e700045b8426f800229f2131c0011475098600084f4849b000458742458002330a11dc00119c908e60008cec845f000464242298002307210dc001195508660008cac84230004653420380022da20fdc00119bd07d60008a6c83e3000467141ef800233720f2c00116d507860008ce883bf000458641dd8002307a0ecc0011831075e0008ac8839b000461041cb8002285a0e0c00117c906de0008ce68353000458841a7800233820cec00119dd06560008ca8831300046314183800232220b5c001190105a60008bd482b7000462b4159800231620abc001145105160008c52827f000462d412580022b62090c0011891047e0008c3a822f000466241158002330207dc001181903e60008afe81ef00045ae40ed800232fa071c0011939035e0008a5681a7000466340cb80022c2a056c0011625028e0008ae681230004579406980022d4a033c00113ad017e0008b8a80b700045d0405580022f0201ec9f309a5002e000802f18c5001632880d6800303ec056805f01b60004005803d0936047a000c05500be036c00080a30016001401e8bb90086328c01780fb0242032c1fd8031044600b475b82b30dca1b743718cd90e2e344469a867d077a13fc6c28c4f2042106c6d3839f0a3613640fc81531bf900f602a800b014600bc065803d00ce03ea01ec0a30016015401780cb024a028c00280ed00a9002e02a805f01ee164c0028b890003000402f80db01f10006056806900020fb400582191d6e1b7468a86e51b6a08ac04e81f9001a09dc0c780908017001405180e3193d000600280d307ba02b400283ed00aa00c407d80011bd20e7c28d8609001627bc5ff400b883602b4277800507da0154051802f00b6017c5228bef1482291c211841705be00f46ee86eb0ee632846928d11001630e207dc00500d2303a079c5650992303a076cd51193d034e1f680a300be036c02a80f3031100061ee80ad000a0fb4051805f07623ddc380875b0eb234ec6c987131a2a034c4f78c4303f6167400040d381461f345f7400180023b6a056c055014600bc06540a380be036c07c80ad000a08c405180550162034c5d8813f0229034e056805f0462028c02a807501b60fb47ea80d30195028e05680a30196001402f823100aa02c46a88bb5005a1b3427484f31992244c66740a3822e015405d805f00ea02c406d8031077a354408187631c0227fc8408045040a03ec65b825501da29fc705850b05120d745e5866b014628c208bc0ad00aa017c03a80db0462034e01686cd09be03b2056c0551dea03da051c4d10c5901a66a8805480bf01546a8805f03b2017c7fa8069015a001402a80a301a609d45af40a394b60f6c02a80b1005e032c6d584e919920ff405140d380aa02c44578c9e815b001402a80690162025c02f8ccb21462d7a051c00901a5017e02f811681430ff405040678456028a02fc00507d6015403480b1005e032c02f811f00cd017e02a805f04ea01a2033c055005e04840658b5102ae2d6202fc05500d202c41f5802f0196017c0798fd500ce08c4651405f80d201540548d4d016200bc018878900be087c1f580cb028a02b42e08659180d051602a802f01962fbc0ce8ca281e7015401780cb16a22d644f78b6281c7015401780cb1faa088c2da4069832a045c0798055005e038c0a2805507d615ac0348f7b08160ec426f8103117a05620a2c0050289056611b80310abe39dc0ad80d302d6093418841458eb61b7c0a284a317fd051602a802f1d122cc2079c0f3028a001409080cb17562ec40abc8130ec236d4178414581960fac70987611b6a00145ff85b504863b4a079c0e3019603cc00280550c762cc2079c3eb023d03b605d803102060ef43b188bd2102159c07d8cb7049a29a406c40e381c6032c02a802f017600140798cd701da38dc5b240ed800a015403a8f7f0dbe1d6c4c68899076203b466940f381f2038c0658055005e02ec71b80e301e613840028055019600bc03a81450eb63dec1d890a302b1051600286df02ae08bc0a2415981da2d82079c8130eb6364c36f8553000a03cc0a241579b2640d432986df000a05167bf8b5881c7051400280e3194a2eec66b83ed13de32ea071c0051826051407184ef10261d6c6c98d3b083e2fbc11280ac81c705141f580e31faa08ac2da40e387d600140718b50828b045c0a28ef500a902b627780ac828b0fac08f80f6824b08c4051cf230dbe1d6c277840b077e0f0405140dd8d1e0162051c05500623c8c09d8c2e80ab04941dc8055014615ac06e82e6828311ec29340dd8eba365c3ad87130402089401580dc826f159413282730dfd028e0028ac701f2028c09b805504da08042af8e35158228b406583b9000a30440a08bfe8147036c02a800504da05145b283b9166e060c17987c71d520f941fa823f006a028a0a2c3b900aa0fac0028b31044623ca09bc5cd026e001460780550402055c0198e930156032c1f58e130ec236d40a24157877200ac0028c9b171104de09b8055000a2cc406d83f505e5) (ReplayFast.packedGroup 6 0x282c57581068123023403b801b000602441158c6f1f660492048c11f05be0242046c08d0902023406d8245011a018c23f80770036000c06d817d0276038c04e889d02a603e403f877e813b000c243807700e2006c04580c1015a03a4091409581e6018a046c0770006006c06d808d045e0624049cfb30145023603b80030036036c04680930436197c12640938006023409d848700c611fc038801b0116030406d8093045602540a9889d05220a6c1c7866b0ac5024e001808d0276121c1f9806308fe01dc038801b0116030406d80910efe054c44e8bfd0c9a0a6c40b408d81b6023404e81fa811b024c03180770006159426480cb011a33f204ec1ed00c5024e00d806303da084203bc0fb038201dc6a8801b0006036c03180931416056c08f89e5045604fc79184ff0cfa05b2049c1fb04220514080822b169d01de6a880630006006c06d847f0126030c24080e3048a04ec18b822b00ee227437281531b52027428e802d0d6a003468b40c380c611fc00180710036022c06080db021a08bc0c4822b1efe1b7468a80c31e39043601f83f30006024c031847f00e2006c04580c101b604ec05e802d0446345c061c153113a08f418c40bd8036074a049c0631aa2000c06d816b03f603b47bf808d8dca1b7439e8d151e3a054c0b34003838203ec086808b003604a406180db017a121c03183fb07e6000c04987890762082c138829103161fec329815b049a05540464003807e0fcc086801b025202f4034827d04ea3bf473686ed00062182098c7a903c504a607d810d077a02f40f1809383960a0406d82290b4e10ac211841b00c60f742508cff00360fec73c8ddd0a220f5c25e8469047e00fc1f980930dd634ec243829105523e5a086c1e30f52018a05ec14103ea04c200dc1c101f60434031801b052201c4124818f01b6282c0ad82331e4602540a981290179063e06d818f046601dc36e80f31a2a07ac1fd8955028a049427c8473058507ae6a886db01d902f609d8a0b017a04940a980291eaa1b743718d151a6a346411f83c5027e19344fd83c704623732094ca0b02761b9436e86e31b52345469a8d19047e0f1409f8f15083604a46d3418f82b607ec6a8824d05be0912080c12b025a05141ec8a0c817b08c404a401b81b60404122810d02fa018c1488653003604ec24380710116054405e80db04a9040608680710116018c00d80bd052205f409d848708fe036c1f9818f049a1dfc0a9889d0cd608e43288100831f0434038808b00c6006c05e829102fa04ec243847f01b608cc329809502a6227433581008037018c148810d02fa04ec243807101b609b4106801b048a035c11982351e460f3c37286e303d61cf438680d3138a0aec4fe401b877a018c148810d02fa04ec03880db04da08340c78299046a0f3c0f582390ca2006a0c7c13b090e01c411986531e46025437286e302a61cf469a8a0706120ce40c7825c82cf0a4406d81fb046611fc0388a07113a059a0bec06303da07620b3c1f1061204e2086c17d090e059c08681e2830b0e4c0c24255862a1f8a0b3c06303c60f741fd816683d707ac3794235877a00c4692839f09423c2200dc48702a20a4433587e3063e0dcc0a98877140e381c1a8839b05fe006a0bec26d041a04c20a0c86f00c504c60ec80db00c60fec1ec84f908e6109c7788ded03c60bcc09784a10ac22a0c30181410bd904a628d82e4820f1dfc06540638382042c0ae83f700c6041c0eb82a10efd041e0e08063019a042c07d83f7007e00b459440cd9aa20762031c12900c6070406d8229021609540ec406383ae04a403181e2816f04c40b4406380c61fbc0e080db0452106c14881d9019a042a031c3bd19fe0f7401880db00ea02dc1488d691abe018c2ee810709e20b8c15b41299aa2036c04581e3064205f4157812901860c42094c1d703820a4408582ab025207342dc82348643109c6e285a115da407a18fc9951e3904e609c89c485cb0f0c1e382e483d710e40f5431d8692098218cc38f05361ff2056c0a3019627940564317890203b44f280d28527022c1f98292810b0dbc3298084862b244c3354311841609c43f240cd827a0334781803f01c50b8e17882e303f508d611a85f4861b193406942559f9e1bac69d87d7052107ae33e85b907f616bc0f58255070618ac816430b871e19ac43b4305846208a2181c1510dee0e3c43a42fb807e0fcc68a87451e3a34640a9823f075d001610d822f05220dbc0fd800504710bde148866b071e0bc439b42b78a1a039c41242af855e0ada179c3e11f050bc6327865303e10bbe3298233010e36fc37183c71a6a1b1a175c02f03bd0ba6119829082db15940b686dc85cf147456b8d1b20a50b96326856e83fb16a40fe8f8685c7194411c428b92420a2c4a5410d87ba053408642e18a3a34c420b86d485bf00a476b42dd81f63b5c0b4425d8aea097416f42d9826204ec13a42d393a20482166c0df07490aee0a98309140d048e0278122810b0894042424b94220aea09bc3fd026d014625a8050812f02c404b41c5838a092a160c47b09150afe16484b2857b35ec342864109510056294854c800f001c00a42bb8abe08dc7a5824b1c510ade15f85ce810f08cc03c403d807a1352000c001010d0ad6000834684e30004138429b80020a6a159c0011fe509e600082788557)))) (q (q (q (ReplayFast.packedGroup 6 0x78a06ec0fb01a2074c06d81dd01a200bc10781d681a3017c06d8097019a030c00581d70a5a0c2406880d9016609640cb85bb02a60784069827302ca243c63881350e06385a06cc05309ca01d2068c05f01b6025c06681b7033a13942dd825900e9033627180970215028e17580c303bd025e1fe805e806736ec02f400b80663a4c02f8097052202ac00b800b0145032e290851f04f100261fe8008818f0d8405240c38162017a060c8d50d26234a050c83b0a7620da04fc02b00720dbc531805680d3002c148405b87fe093c15f8d1f014a008404f400b83ae35440eb805f001602a40f1805f016212fc0e9400b83ae016c00581e280b7025c02f400b83ae0764005841b02de1b8c69a8d1300be00c46d583bd03960284085405583ee22ca023c50b02ca159437f85db13120124025830f023606ea001c00302c100b6001805a8027000c02a400f84f613940f2400b8fde03046a88031019a002c6d383bd0a36233c6ae80df001e004c02f80b10b8200bc044868f01ce143483f81188027017c02180b100262e0c11f80259ba20092009c05f016200940fc805f0162004c012c21b21460862009c05f016200bc01681a10dca1c5c0188043044607540e180d0801f017c058802f04f601a4143828903f208947768553203a1e3c0078089047e145c0ba815301ee0b6400982748017078c1de805f01b6033401880b1005e0094005822f008e0a42012c02d01b600c41d180df0a36017c8158153008603342b2826507fe030409d8f530dc61c3401284b509ca066407789150186079c2d9402580be010c0168f530dba344481581530aca099401880b1004a065406381130979009602f8043005a3d4c372871720560994018822303f207540e18025023a382a063c05f016206540ba811e818700c41de88cf01823544061843b08c1030e02f80b1005e143435980dc81830b6c165805f0162010c07f8209122902fe05881d7002f036c00b81dc817b00e40158ad70daa1b7c75080bb928a0a2205bc03901f502d611480fb01b629340ee40a7940a045a04ec5cf140a06da03bc0211d65017e001805e807f02dc0ec400f8a3a07e44ba85708007000c0074037807e0f5a001c00303ba354401b400f801e0762030c55307e100fe52584d3003711f46ca400f801e006c05f8ef5006f005c0eb401b83a6006c01b8291038202fc2b58061007e042a00dc0370522074c00d878f1a2a027405f80b50381006e05f80032072006c030803f047500de0178077006e075a03bc1d3005e0a4405f822103a207dc0eb40458d4e029c2f6403f845202fc00b8045001e02fc14880770146120431d803f031208840f94077801e02fc14881d701f618ec0e9824304420dbc35c400f801e078a036c66b0b7a20b2022c07700da003c07b800305121744022406d9c72011405f85810ba2038a022c00303ba003c02289d101ed0116022806d1d12074a036ce39043501161b682210521003e00781d7017e005e4e880fa801f000c0ee8d51018201c403681d9005a011415381c1001e01cc08586e50dba1b846d4873d1a2a03ec16e8f1d1a320e5401f8153047e0a440a88a07045a381c1848023018e3a9400b82290ca602f40e4833a808b354401681cb018201c405d8103018608141de8a51210201141258229056a29ca061c0c101763d62060cd51005e02fc0e081d301f61ecc37586df03b200b47a940bf80060772007cf530dba1d5468a83f9001d02f62a982331a4502b61998eba801f1394235815d001e165c798409d80060a741218d191825025619282f8812700bc0d4408f853a2934122408d84f60a1c502828881170a2452680f680eb0a0c526848080a7173c0db8df70229006e1419039045d00360068d988007036c11480530462006c001805300ea024a03bc1d700eb00bc03a86008037014c148801b0322042a00dc01b02d1014e001807703c63cbc02983dd09420fec017801b01b60764138820b052216741518653011606144e5408b89b6062c45a407780a6078c001802f003601dc148859d03b20acc151865303a6075c01b8dc905cd01de1ee80330a0e109c0a3845d1b96076c256807b01d207f2029c0031c72078a00dc0db0452000c00d850107f611fc6ff8077011a025404786e50dba36d4074856505f60a4411880e31c3a034a00dc0db0452022c03b8003011a3ea404e801b015a142c149808b00e200bc04786e11b2e1b7468a86e50e7a00a401b80bf01b61efc683823f02a60a4411882b51b16194c184833906ce06fc077827100a502b6038802f017e03a409181d2813b000c0468095805e075a047ccfd03a5023606d822900ee0ba4001808f0a160e1c2dc9073011a024e0eb8091868a03ea046c26d041a02ec046408f80ee000c7d4802d00e20a4415a823305e204440434077826203ec06d822900063ea406d801b00ee00bc0f18291041609c4329808f0762074c01f82e703ad023e01985a719fe108c7208d5f0a22145446e88fb01d60e9c471408d9eb2058c06c40778006018e12081e28037000c7d481d88007018c240800301b6018c117801b031201dc049406381b608a4048808d00ee000c03180bd0456025479186dd1a2a344404e85650cfa0fec07c812102aa25240478309047e2ea47054095812a024604680770006036c03183fb07e602440ad8155025a) (ReplayFast.packedGroup 6 0x1432066c00d05220bc42144093818e09ec049816a818f402c4d9827a8177017c15a81510f161434073887c8117022c02f40a7839a042c79981d8813b08e40fd9099047500ae02f800d00560672020c8b700821a8434e894c8083253c351897c8073031c02f402b949a034a007c05f014e023a006c05f001a1414019800f016605940a181bc801f017c007804100be06cc006400f801a11e41e9400d80be00cc01580bb013a3614007800d00be02c40eb83b701ee03b424080ef027614742ba8290801f00ac05d809d01b608a2006c00d00be02c400781d6801b017c05881d703fe0032007c20304f603dc007803905c20a42006c05f0162075c28e800c8177017c136820d016605941c3850b04a641cc0df80bb1ea1027604e804b8066012a04ec0bf00bd00ae02f80330b7216ec0158003008100ae02f82910b7616e401980b103ae0ad4066802b011a027401480870dc634d406788330fae0a0a067c05f02d628140d3402b80be00cc2dd85b9016605941c3850b037e076402f80b103ae00ac23581b702120792015c05f01660594129826d041a02c40eb80cf00ce00ac7a8867104ae0602067c05f0166094c136820d0162075c0148833063609bc00990051ea103362dd8228818f29d406b408f811e017a05ec12f08a633fa05dc05f0162095c1be8cb8817305d4052825b018d028609e809380520bba03ec6510c9a301a02bcd3700bd015602f800302a21e2a025c05f008307041148a0503b9009e595805e804b05d41fe8e1a801b08c40148f7f1a160034370401982ea033a00bc0030902005c034400380be010406890851c2a075c012867100060ff4013801908fa18fc758802b009600a408b80e3019a09142a98dce809703cc10d820f053900ae14480f700c20a1a00cc0d1004a009c84282c10a0238540eb80031e22186c140817107fa1a1c6f583610032008410e83cf0b4609c472b842f079e144c19e877100560e7a020c0250c36000c06883fd008211cc7c7863f0d0e37ac00c83d908e60ff47c7828100060b042138ef1015a2a0c1d24041804a009c0688e1503ae069c842821101da083c1014027800603441fe80ab07ba006c01640258006421407490851c2a09c410a81710a0239ec23e8355210a38540018187096a082c44988e71202002447f8d73117e0094130831d0f06231c3d58f250c0a0b1c6b388fc804b1a5c47e85fb0cd10026349834f1f920982001c009043e000c70a820d01a20a7c0128027186603aa013c20d04da08f2012c29f125a1bc46a2828c8013000c10680090e6208940c940098006385416282d1041a09b4103804d00aa0a7a001c041004e10fc21e8441210a05c4281868f01a238540c384b504e2082c02b8009047e4174025853300060984474853b11c9000e3c08707004a000c06a80a0804b224429d889480070d2c00140099c2a009c02081710a06110421e908504e2075c215905507fa183c05582c101a2037401280090ee202e42f683a10032007482e90670a31015e46d888f106a235c17a80d504c21e0c3c087ab0e0e18144bc8003117623741a182b91195009e07c9085008205c4281905501a238541fe8271004e0f341ed83dd1eb6075c02b80fd08cd015e217802b876200ac0804027a10a385413880f900820b0421781710a06415406883fd00ae002c3b884bb03ae0e7400c80270762417411f809300fa02ec07b4093843202f408b407d80fa1f1c071407d8aa21e8a02bc271085e040c1d884490c1e02ac080802b012601f413e402b807200ac05d80570daa1b4c36f87451efe073c14e41038b82082c1ce8d030a7d03e6842804108720b040b8850320aa034470a83fd088e18ac22582710c1e02ac07c8f5b079a11f41ce839f1e0e075c00c880b004903e61fe89d481bb09c41ed802503ad010607c81710a06135c34083fd09aa11f406885a320aa010482e890b0042012c06e862b08ca14cc1cc85191cf1010611f81710a0641541fe80f90c1e02ac26b868109aa11ec23e83cd01a238540eb90850b4609c402086a9064600943b88588804b040401580250175040608b80f721460912020d06708c611941cc804081f305c428184d70d020ff482a80fc81e7018410c8fb3051103ae158827f02ae07d41428e65032503767a88db681a3414406d80d081b303a483e888881a33cd40b886ff004208f41b440cd861a0912060c0c10d421a6c48240c780ba3c441aa406f884e057c1ce404984ca36e40528021009206e47ce817e805b1a1c0bc80c68027025c03780cd0026139401640cd812e034403780cd07fe0364044406f80be0ffc01781d701a201bc14e80c393a20912037c05f00de030c04182a28187121c15a406f80be025c061806f056611ac04181e480df030c01781d700be0ffc0688097019a01bc06e878f0da603ac2a980f3079203da079cdbb0b3a1db414840eb805e075c14481171b7600e410c859d15ae374c148406f87fe01bc075828901060562075c06f005e075c075808305a503ae01781d70ba203da06ec0dd01ee358414440dd9b760222061c02f03ae00ac02f83ff00e61b846cb80c31a7e045a061c02f03ae00ac539402f818600ba068c0d1012e037400580ef01d625640ca40ef822a139424040eb812e037406d800f01d606dc2e7820f00d103ae06e84e50381037606e80df8016)) (q (ReplayFast.packedGroup 6 0xb601e8049004a1a3c00f84f908e6000c04b804d07b2023402780eb006e00b4223850e80930f6404980250d1e1594071808f015900960e6803d004a000c04483d900f6009602e8049009a00f4117802504f5017602480b903810126024804d011a061c01e804f1f1a0ec414880f7013e03ea024c187084e0f64045803d00ba0124044405d81c613e402e81da81170f8401e80b5009a022c08040b784561cea056c0a10147091c397809c809b0f64018842701fe0e7a01ec03d009a1414047404d809a02b4051802e815b01341318069009a028e00581e301b6035c079826e80df271c07682ac80af03b43ed404d809a00f4047842702e5013602b849d0256023400581e300ce11d401e804d00de1fdc10083b1043e02dc5974067805e017e03481c080af109c01e8421011d014610080c0807b00f40c3805100161414213805e80a300f40c3808d05220dbc0058069009e01e440a403d807a141c0e0403d807a0f7c21384a91ff611dc23a80ca807b19840e6808d00ae0144033803d05220dc4331866101760bb46be80ed11a100f606d866107be01a40518a3904c600f42e740678016036c33083df051a019c0f2803d81c611cc01e8437015902ee148808d06e2002c06d80570cc2196c05d8535102a1a14001804e8177015c02880db0cc201e400181b701e6045202bc65b0cc2036c02b86850a0e031c005808d00f202ec03480630402013c3f9405d80ba052205dc079018e173c141901903050126024802680eb02ec03a4099809e01a413d404f809e0262035c04f00d5018e027806280cb01940eb40ff877a075a058c0ff03ad00be01781d6806300c40eb405b80b6075a014c02903ad010e02181d68013214c0044005818e001204fc1f7013d01be1ed806e808f02c40234107812e23c201bc097006d040e24386f6807b025c01e41018246023207ec093080503e639d808c805b00b42e5404987a2012203dc09300f5034e069808c81ef130c046400180020232079c20f011901fe03f808c81e3025c26e401988fe006200dc0970035028e00180a281df021c15240ed84020232032c04300c901d617e807481d7013c7c68099024500b600d802c80bb011404b805d0426012a074c1d7008602ba069c22304f50016069800481b300bc13581d6802b080400a40c181820ea202fc41d0cc230c2024c04900bd00b6016805e800f001c06c4047808e017a03bc07700bd006600c805e81c72ab402f4089800e022206ec007061503560038302800b001c00240d3800e0bda068c00701e101660038058819f36cc02f40cd93e2017a063c007053503161aa805e8187275402f40bf800e27b205dc35300bd02e6516805e816b297402f40b3800e12f2058c12700bd02be6dc805e80bb017402f40ab9bd6017a041c08300bd02a6134805e814f3a1402f40a584ce017a050c78d00bd02762ed805e8137001c6c64099800e0312049c3ff00bd023e00380e8811b001c0e9408b800e1702043c26500bd01e6003838e80eb001c1c84073800e08f2035c007040d010e021805e80c7001c105405b815e017a029c0ab00bd012e052805e808b05d402f403982ca017a01ac09900bd00ae04d805e805302a402f401f800e16fa00ac01518e1003e00382c905aa0e42006c36900bd002642d884f10622164424818d0011001e02f800f0e3207740068169003e001c0998290800f001c015805f001e000c08a84710166007c01487050dc6097c148402b80be02c44e881d68053017c29681970612043a003c05f03ba003c00183f50162075c061805f0162075c0ff801f00d600342e885530462147408a81210ae2001c238873280230acc0f784710289003e02f800f00ea036c015822e801f017c007800d006a056406d815b0162075c00f8f7f0dc2365c69f8120801f003c06d803503b9003e114805f003e04b405881d7005201cc025800f0c1600443728717060a017c05881d7003e00a4699400f801e042a01ac05f003e01c450280b4801f21bc00780339c0a017a007c05f001e16e4136820d04b60ff400f8071001a016c2b28295051e071410b8d2d1bc205ec0bb8023004207a40e3835b026e16cc73c84cf09963b642cf80450c52117c1cb8249029614f2015c05f003e02c40eb8025892a1202007c05f07fa003a00fc03303c5003e02f825b001a34f45ca81e906690036007806300be003c0b280b3032e017c05881d70052003c0b28ab30166094c0018033052200342de801f056a093c7f2821f00f21b8c69a80a70139007e02f866f001f017c00f847907b22cac01982910162075c03a808b004a023c00782330689009602f801f08f20f64595802b0072093c006826d041a34dc85a852d046e157c029801d062639dc0228419084a12ec467844309520b5c028401f80be02fc02f8033001a009426f80e706aa05d45038f110dfe007c0a88e06804b017c0198291001a02c40eb8229012600940f880a104e5009602f80b103ae00341488033004a08a404982f10cd60dcc0438203011a096c05c850d170603dc01a83b705c102e64a5829712d9021e02f82910162075c006803301260dcc17880c7005208cc04386e50dc61cf4386813903360c240a98a070a1a0a2a012c00d0cd60a4401980b9004a08e40fd8651017502e602f800d09be039c1fe80b8804b017c00680cd004a) (ReplayFast.packedGroup 5 0x694064803680131a3c00480130e5e027434780130a560022008c005009e0042009c0050006012400480970c321a3c00f80bd07ba17f46b880311e22004c01f8019059e11fc0834031810e1594059401f8006025c30c8005009e010c01880ff0156370403280b1060e030a004c009009a007c01fc001000602340e0803f06ea0094000868f029a01f406e404d8006012e00280498016013c02f401f88fe031422280f08023001402d805e80131a3c004808f01410026002868f00ce002400f8011035a00de047803680230004002805300220234148837110ee19440ec401f8002019c002868f009e1434005801f006d0026024808d000a1a3c03c809b036a06c40fb800880930004002868f056a014c03c403d8d1e01e200dc3010719005605185ca80271ddc00d8686800b005400980db000600143478583007a023c417403d81b6042c33981dc807707943398288802b0004012801300160234347801501a601a41ba810301a2000404b805502961f7c03a8056802b004c00580050d1e000400a8055110a1f7200ac0010a1a039c4004013800200ec0fd808d0026080c11580050d1e201c00a801e807708a40098005011a19340f1822b13ca070406c855303ba00560068021015d004e6a68005800a1e2400880050fc21a3c047401180020ad2002c00103b20014095808d05220dc4008823f0076078a008c001000a00440a8814f00720a4406d80150256019c10f808d00960f4400980950612247c39e87390dca1f144e381e501c20a22008c001000a0044049814f02a200e4043804a805b01dc057401180fa0004347806c800b0004095821f011a1a3c0058081016a0a44335801f06e2001400180830022009403e87d30fa2253c0d7896d09c601fc11d8f63036d009600081d8800b0004005868f00090056000800302a100061ec808d00920094347804d007a0004283801f00c6080403c80c711a100060168049004a1a3c0008427057900060468049004a1a3c01e801f0002109c2d3805d01ee01cc1488371122201e40d5880680030ec401e8049004a1a3c00f8001011a00b4026805d011601ec11d811500c214a44b48014811701240ee407b804a02341488371007a0124347801f0ce6254404d882e806f00dc1f386a10d362602000c00100bb01740468025009a1e6c03182011202239c34d80f480bb0124012868f007a007a01bc3e712a21a4c4a74001804a02341488371007a0124347801f006e051c000805d017e14ca02ec03d00e6244201bc025011a0a441b8803d00921a3c00f804d00f214d46b88815017a013a016c473012e00f401683e10dce109c7788eeb025d))) (q (q (ReplayFast.packedGroup 4 0x87c13b87211a760a4411487d70381006e00083dd004e024c07784db020a046c20a80e509090056034801500b6070200ac00501d20222009c007011a0dbc14840078382001c06f8011800a000c04481e30013014c04180a5005a02a4043879701fa0daa003c1c10012001a007c0db0609002606d802f0452125407d4007838200bc0ee80f301f50016000800700e20014347808d05220ad40478371044e0354037805a800f0004003868f0cd61924002808d01b60a440058203056a0264001800903ca00ec35284350f89001e002800f00b6018c003400f8d1e0044007800705fa01ac00a40118026002c003800500360042009c08d00260dd400380050382006e031805a80271a3c047894f00fa0092004c001000a014c00181e509c6080a003c0070002001400980530569001e00280130d1e023c004801b035a06d4003401b802600240028041035621ea00cc0010256033c4424013800a004c076803d000a1a3c0278019011e234200cc00100160234347837502d608bc326808f11fd0056002801380520042004c0050d1e002400981a30035004e0008005001200d4046868f0026014c0cf8039110a023c12840138002004c00280090056023434780190022143401483dd002a014200cc009008a00fa009c0db00960024002868f0006) (ReplayFast.packedGroup 2 0x360f1800500260054044800f01f1002600d8005002602240438009002a024c02c808f011a018c100801101de00340118021003a029c066801f0032213200fc0010066024c1e68047020a105416684848023004c0468201043e09dc3908e990021006e002801501120094046804f0402006c0858013011a)) (q (ReplayFast.packedGroup 1 0x17c0098009011a02dc114400981b600140ee80f3002d0016033808d000a088c0044005800a002c04881e28013037c002c0050112002400683dd0169) (ReplayFast.packedGroup 0 0x2001c00181e3001608a40ec808d010a0a42001c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26186 : (runProg 6 (evenMask 217) (s26186,get4 s26186 0) p26186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h74 h82 h85 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s26186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4806 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z1008 52),Z6158,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z2009 u99 99) u104 104),(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u121 Z2976 121)⟩,⟨⟨Z293,Z5180,Z293,Z293⟩,⟨Z1235,(R Z6626 u104 104),Z1235,Z1235⟩,⟨(R u101 Z2320 101),(R Z7462 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3247⟩,⟨⟨Z608,(R Z5414 u56 56),Z608,Z608⟩,⟨(R u91 Z1427 91),(R Z6850 u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u108 Z2468 108),Z3443⟩,⟨⟨Z774,(R Z5871 u56 56),Z774,Z774⟩,⟨Z1649,(R (R Z7037 u10 10) u74 74),Z1649,Z1649⟩,Z2794,Z3758⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4872 u8 8) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1106 18),(R (R Z6225 u10 10) u74 74),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R (R (R Z2143 u10 10) u34 34) u44 44),(R (R (R Z7271 u10 10) u74 74) u104 104),(R (R (R Z2143 u10 10) u34 34) u44 44),(R (R (R Z2143 u10 10) u34 34) u44 44)⟩,Z3052⟩,⟨⟨(R Z348 u69 69),Z5261,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1253,Z6726,Z1253,Z1253⟩,⟨Z2368,(R Z7655 u99 99),Z2368,Z2368⟩,Z3280⟩,⟨⟨(R Z665 u69 69),Z5492,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1507,Z6895,Z1507,Z1507⟩,(R u98 Z2584 98),Z3546⟩,⟨⟨Z806,(R Z5994 u99 99),Z806,Z806⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z7074 u104 104),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2839,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5017 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1156,(R Z6457 u99 99),Z1156,Z1156⟩,⟨(R u108 Z2253 108),Z7341,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z403 u104 104),Z5350,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u27 Z1365 27),(R (R Z6749 u10 10) u74 74),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2401,(R (R Z7771 u99 99) u104 104),Z2401,Z2401⟩,Z3314⟩,⟨⟨Z699,(R Z5704 u56 56),Z699,Z699⟩,⟨(R u27 Z1558 27),(R Z6921 u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2661 52),Z3616⟩,⟨⟨Z829,Z6038,Z829,Z829⟩,⟨(R u37 Z1880 37),(R Z7147 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z2908 u104 104) u116 116),Z3883⟩⟩,⟨⟨⟨Z189,Z5091,Z189,Z189⟩,⟨(R u85 Z1188 85),(R Z6590 u99 99),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2271 108),(R Z7425 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3198⟩,⟨⟨(R u91 Z546 91),(R Z5393 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z6781,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2437,(R Z7806 u104 104),Z2437,Z2437⟩,Z3375⟩,⟨⟨Z749,(R Z5798 u56 56),Z749,Z749⟩,⟨(R u91 Z1597 91),(R Z7004 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2738 101),Z3694⟩,⟨⟨(R u91 Z964 91),Z6082,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1940 101),(R (R (R Z7191 u10 10) u74 74) u94 94),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2939 121),(R (R Z4764 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4810 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z6174 u10 10) u74 74),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z7246 u10 10) u74 74) u94 94),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z298 u69 69),(R Z5188 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1240,Z6668,Z1240,Z1240⟩,⟨Z2341,(R Z7467 u104 104),Z2341,Z2341⟩,Z3260⟩,⟨⟨Z618,(R Z5439 u56 56),Z618,Z618⟩,⟨Z1447,(R Z6855 u99 99),Z1447,Z1447⟩,Z2477,Z3463⟩,⟨⟨Z778,Z5958,Z778,Z778⟩,⟨(R Z1653 u94 94),(R (R (R Z7044 u10 10) u74 74) u99 99),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2800,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4894 u8 8) u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R Z6262 u104 104),Z1110,Z1110⟩,⟨(R u108 Z2155 108),(R (R Z7282 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z380,(R Z5309 u56 56),Z380,Z380⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6731 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2376,(R Z7662 u104 104),Z2376,Z2376⟩,Z3291⟩,⟨⟨(R Z670 u69 69),(R Z5538 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1511,(R (R Z6901 u10 10) u74 74),Z1511,Z1511⟩,(R u52 Z2600 52),Z3563⟩,⟨⟨Z815,(R Z6000 u104 104),Z815,Z815⟩,⟨Z1786,Z7080,Z1786,Z1786⟩,Z2853,Z3859⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5057,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1174 u21 21),(R Z6462 u104 104),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2258 108),(R (R Z7362 u99 99) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3158⟩,⟨⟨(R u1 Z417 1),Z5361,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1380 91),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2416,(R Z7782 u99 99),Z2416,Z2416⟩,Z3321⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z5735,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u27 Z1566 27),(R Z6935 u94 94),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R u52 Z2668 52) u56 56),Z3645⟩,⟨⟨(R u18 Z892 18),Z6056,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7161,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2917 57),(R Z4297 u56 56)⟩⟩,⟨⟨⟨Z193,Z5100,Z193,Z193⟩,⟨Z1194,(R Z6598 u99 99),Z1194,Z1194⟩,⟨Z2276,Z7431,Z2276,Z2276⟩,(R Z3207 u94 94)⟩,⟨⟨(R u91 Z557 91),Z5400,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),Z6787,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2444,(R Z7811 u104 104),Z2444,Z2444⟩,Z3382⟩,⟨⟨Z754,(R Z5843 u56 56),Z754,Z754⟩,⟨Z1608,(R Z7010 u104 104),Z1608,Z1608⟩,(R u101 (R u85 Z2746 85) 101),Z3715⟩,⟨⟨(R u91 Z977 91),Z6096,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),(R (R Z7197 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2943 121),(R Z4771 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4838 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R (R Z6198 u10 10) u74 74) u99 99),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u57 Z2076 57),(R (R (R Z7260 u10 10) u74 74) u99 99),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z322 u8 8),Z5203,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1244,(R (R Z6714 u10 10) u74 74),Z1244,Z1244⟩,⟨(R Z2353 u38 38),Z7478,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3265⟩,⟨⟨Z643,(R Z5460 u56 56),Z643,Z643⟩,⟨(R u85 Z1488 85),(R Z6861 u104 104),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u121 Z2516 121),Z3475⟩,⟨⟨Z789,Z5968,Z789,Z789⟩,⟨Z1657,(R (R Z7051 u10 10) u74 74),Z1657,Z1657⟩,Z2804,Z3811⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4905,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u18 Z1114 18),Z6286,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z2181,(R Z7296 u94 94),Z2181,Z2181⟩,(R u57 Z3110 57)⟩,⟨⟨Z385,Z5322,Z385,Z385⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6737 u94 94),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2380,Z7676,Z2380,Z2380⟩,Z3295⟩,⟨⟨Z675,Z5601,Z675,Z675⟩,⟨Z1517,(R (R (R Z6908 u10 10) u74 74) u99 99),Z1517,Z1517⟩,(R (R Z2644 u99 99) u116 116),Z3574⟩,⟨⟨Z820,Z6018,Z820,Z820⟩,⟨Z1818,(R (R Z7119 u94 94) u99 99),Z1818,Z1818⟩,Z2857,Z3866⟩⟩,⟨⟨⟨Z161,Z5082,Z161,Z161⟩,⟨(R u85 Z1178 85),(R Z6522 u94 94),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2262 108),(R Z7368 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3174⟩,⟨⟨(R Z455 u74 74),(R Z5369 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1384 91),(R (R Z6762 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,(R Z7788 u99 99),Z2427,Z2427⟩,Z3341⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5749 u56 56),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u91 Z1580 91),(R Z6973 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2700,Z3661⟩,⟨⟨(R u18 Z904 18),(R Z6068 u99 99),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u101 Z1895 101),(R (R (R Z7177 u10 10) u74 74) u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2930 121),(R Z4713 u56 56)⟩⟩,⟨⟨⟨Z247,Z5136,Z247,Z247⟩,⟨(R Z1223 u56 56),(R Z6608 u104 104),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z2291 37),(R Z7439 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3211⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z5404 u56 56),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1401 27),(R Z6820 u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2451,Z7834,Z2451,Z2451⟩,Z3388⟩,⟨⟨Z759,(R Z5853 u56 56),Z759,Z759⟩,⟨Z1621,(R Z7015 u104 104),Z1621,Z1621⟩,(R (R Z2776 u38 38) u56 56),Z3724⟩,⟨⟨Z989,Z6110,Z989,Z989⟩,⟨(R u37 Z1970 37),(R (R (R Z7229 u10 10) u74 74) u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57),(R Z4784 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4860 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6210 u10 10) u74 74),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z2112 u97 97),(R (R (R Z7266 u10 10) u74 74) u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z334,Z5213,Z334,Z334⟩,⟨Z1249,(R Z6720 u94 94),Z1249,Z1249⟩,⟨Z2361,Z7486,Z2361,Z2361⟩,Z3271⟩,⟨⟨Z648,(R Z5484 u56 56),Z648,Z648⟩,⟨Z1503,Z6876,Z1503,Z1503⟩,(R Z2537 u97 97),Z3538⟩,⟨⟨(R Z799 u8 8),(R Z5985 u94 94),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u98 Z1752 98),Z7065,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2827 u56 56),Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4948 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1131 85),(R Z6318 u104 104),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2203 108),(R Z7334 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z393,Z5341,Z393,Z393⟩,⟨(R (R Z1356 u74 74) u94 94),Z6743,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2389,(R (R Z7702 u94 94) u99 99),Z2389,Z2389⟩,Z3305⟩,⟨⟨Z685,(R Z5649 u56 56),Z685,Z685⟩,⟨Z1524,(R (R Z6914 u10 10) u74 74),Z1524,Z1524⟩,(R u52 Z2651 52),Z3599⟩,⟨⟨Z825,(R (R Z6034 u10 10) u74 74),Z825,Z825⟩,⟨(R u52 Z1837 52),(R Z7142 u99 99),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2894,Z3875⟩⟩,⟨⟨⟨Z173,Z5086,Z173,Z173⟩,⟨Z1183,(R Z6578 u99 99),Z1183,Z1183⟩,⟨(R u108 Z2267 108),(R Z7375 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3187⟩,⟨⟨(R u27 Z524 27),(R Z5378 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1389 91),(R Z6771 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2432,(R Z7795 u99 99),Z2432,Z2432⟩,Z3357⟩,⟨⟨Z729,(R Z5775 u56 56),Z729,Z729⟩,⟨(R u91 Z1590 91),(R (R Z6983 u94 94) u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2729 101),Z3689⟩,⟨⟨(R u18 Z908 18),Z6077,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z7183 u10 10) u74 74),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u121 Z2934 121),(R Z4751 u8 8)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5153 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1228,(R Z6620 u104 104),Z1228,Z1228⟩,⟨(R u101 Z2311 101),(R Z7456 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3239⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z5409,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1422 91),(R (R Z6830 u94 94) u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2462 108),Z7846,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3434⟩,⟨⟨Z770,(R Z5863 u56 56),Z770,Z770⟩,⟨Z1629,Z7026,Z1629,Z1629⟩,Z2780,Z3747⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),(R Z6136 u99 99),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u37 Z1974 37),(R (R Z7235 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2956 57),(R (R Z4795 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4807 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1021,Z6160,Z1021,Z1021⟩,⟨Z2016,(R (R (R Z7242 u10 10) u74 74) u94 94),Z2016,Z2016⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z295 u69 69),(R Z5183 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1237,(R Z6627 u104 104),Z1237,Z1237⟩,⟨(R u101 Z2322 101),(R Z7463 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3251⟩,⟨⟨(R u108 Z609 108),Z5415,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1428 91),(R Z6851 u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2471,Z3445⟩,⟨⟨Z775,Z5878,Z775,Z775⟩,⟨Z1650,(R (R Z7038 u10 10) u74 74),Z1650,Z1650⟩,Z2796,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4885 u8 8) u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1107 18),(R (R Z6226 u10 10) u74 74),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u108 (R u98 Z2145 98) 108),(R (R Z7278 u10 10) u74 74),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,(R u52 Z3070 52)⟩,⟨⟨(R Z349 u69 69),(R Z5264 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6728,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2369,(R Z7657 u99 99),Z2369,Z2369⟩,Z3283⟩,⟨⟨(R Z666 u69 69),(R Z5495 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1508,Z6896,Z1508,Z1508⟩,(R (R Z2589 u82 82) u116 116),Z3547⟩,⟨⟨Z811,(R Z5996 u99 99),Z811,Z811⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7076,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2840,Z3835⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5019,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,(R Z6458 u99 99),Z1158,Z1158⟩,⟨(R u108 Z2254 108),(R (R Z7344 u94 94) u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z404 u104 104),Z5352,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u27 Z1377 27),(R (R Z6752 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2404,(R (R Z7773 u99 99) u104 104),Z2404,Z2404⟩,Z3315⟩,⟨⟨Z701,(R Z5728 u56 56),Z701,Z701⟩,⟨(R u27 Z1559 27),(R Z6923 u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2662 52),Z3620⟩,⟨⟨Z830,Z6042,Z830,Z830⟩,⟨(R u37 Z1881 37),(R Z7149 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2909 u104 104),Z3884⟩⟩,⟨⟨⟨Z190,Z5092,Z190,Z190⟩,⟨(R u85 Z1189 85),(R Z6592 u99 99),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2272 108),(R Z7426 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3201⟩,⟨⟨(R u91 Z550 91),Z5395,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,(R Z6782 u94 94),Z1394,Z1394⟩,⟨Z2438,(R Z7807 u104 104),Z2438,Z2438⟩,Z3376⟩,⟨⟨Z751,(R Z5813 u56 56),Z751,Z751⟩,⟨(R u91 Z1598 91),(R Z7006 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2740 101),Z3696⟩,⟨⟨(R u91 Z967 91),Z6084,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1941 101),(R (R (R Z7193 u10 10) u74 74) u99 99),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2940 121),(R Z4766 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4827 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z6186 u10 10) u74 74),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z7247 u10 10) u74 74) u94 94),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2981 121)⟩,⟨⟨Z300,(R Z5189 u56 56),Z300,Z300⟩,⟨Z1241,Z6702,Z1241,Z1241⟩,⟨(R Z2350 u38 38),Z7474,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3262⟩,⟨⟨Z639,Z5449,Z639,Z639⟩,⟨Z1450,(R Z6857 u104 104),Z1450,Z1450⟩,(R u108 Z2480 108),Z3470⟩,⟨⟨Z781,Z5960,Z781,Z781⟩,⟨(R Z1654 u94 94),(R (R (R Z7045 u10 10) u74 74) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2801,Z3803⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4898 u8 8) u56 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1111,Z6270,Z1111,Z1111⟩,⟨(R u108 (R u98 Z2157 98) 108),(R (R Z7284 u10 10) u74 74),(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z381,Z5316,Z381,Z381⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6732,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2377,(R Z7664 u104 104),Z2377,Z2377⟩,Z3292⟩,⟨⟨Z671,(R Z5583 u56 56),Z671,Z671⟩,⟨Z1512,(R (R Z6902 u10 10) u74 74),Z1512,Z1512⟩,(R u52 Z2604 52),Z3564⟩,⟨⟨Z817,Z6006,Z817,Z817⟩,⟨Z1787,(R Z7109 u99 99),Z1787,Z1787⟩,Z2854,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1175 85),(R (R Z6498 u94 94) u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2259 108),(R Z7364 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3166⟩,⟨⟨(R u1 Z424 1),Z5363,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1381 91),(R (R Z6758 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,(R Z7784 u99 99),Z2418,Z2418⟩,Z3326⟩,⟨⟨(R Z719 u74 74),Z5736,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1570 27),(R Z6937 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R u52 Z2670 52) u56 56),Z3649⟩,⟨⟨(R u18 Z894 18),(R Z6058 u94 94),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 Z1889 101),Z7162,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2924 57),(R Z4299 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5111 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1199,(R Z6605 u104 104),Z1199,Z1199⟩,⟨(R u37 Z2278 37),Z7432,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u91 Z558 91),Z5401,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),Z6788,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2445,(R Z7815 u104 104),Z2445,Z2445⟩,Z3384⟩,⟨⟨Z755,(R Z5847 u56 56),Z755,Z755⟩,⟨Z1617,(R Z7011 u104 104),Z1617,Z1617⟩,Z2753,Z3716⟩,⟨⟨(R u91 Z980 91),Z6098,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),(R (R Z7199 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2944 121),(R Z4772 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4852 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1083 85),(R (R (R Z6199 u10 10) u74 74) u99 99),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u121 Z2093 121),(R (R (R Z7262 u10 10) u74 74) u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z323 u8 8),(R Z5204 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1245,Z6715,Z1245,Z1245⟩,⟨(R Z2354 u38 38),Z7480,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3267⟩,⟨⟨Z644,Z5462,Z644,Z644⟩,⟨(R u85 Z1493 85),(R Z6862 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u121 Z2519 121),Z3489⟩,⟨⟨Z793,Z5970,Z793,Z793⟩,⟨(R Z1658 u94 94),Z7056,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2805,Z3813⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4922,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1115,(R Z6313 u99 99),Z1115,Z1115⟩,⟨(R Z2193 u44 44),(R Z7298 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3117 57)⟩,⟨⟨Z387,(R Z5323 u56 56),Z387,Z387⟩,⟨(R u18 Z1325 18),(R Z6739 u99 99),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨Z2381,Z7685,Z2381,Z2381⟩,Z3298⟩,⟨⟨Z679,(R Z5604 u56 56),Z679,Z679⟩,⟨Z1518,(R (R (R Z6909 u10 10) u74 74) u104 104),Z1518,Z1518⟩,(R (R Z2645 u99 99) u116 116),Z3575⟩,⟨⟨Z821,Z6022,Z821,Z821⟩,⟨(R u52 Z1824 52),(R (R Z7137 u99 99) u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2858,Z3868⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5083,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1180,(R Z6526 u94 94),Z1180,Z1180⟩,⟨(R u108 Z2263 108),(R Z7371 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3178⟩,⟨⟨(R u27 Z515 27),Z5371,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1385 91),Z6767,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2429,(R Z7789 u99 99),Z2429,Z2429⟩,Z3351⟩,⟨⟨Z724,Z5769,Z724,Z724⟩,⟨(R u91 Z1584 91),(R Z6974 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2703 37),Z3663⟩,⟨⟨(R u18 Z905 18),(R Z6070 u104 104),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u101 Z1896 101),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2931 121),(R Z4715 u56 56)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5141,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6612 u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),(R Z7442 u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3219⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5405,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1402 27),(R Z6821 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2455,Z7836,Z2455,Z2455⟩,Z3390⟩,⟨⟨Z760,Z5854,Z760,Z760⟩,⟨Z1622,Z7022,Z1622,Z1622⟩,(R (R Z2777 u38 38) u56 56),Z3742⟩,⟨⟨(R u18 Z990 18),Z6122,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u37 Z1971 37),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2950 57),(R Z4788 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4861 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6214 u10 10) u74 74),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2117,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2117,Z2117⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z335,(R Z5218 u56 56),Z335,Z335⟩,⟨Z1250,(R Z6722 u99 99),Z1250,Z1250⟩,⟨Z2362,(R Z7640 u94 94),Z2362,Z2362⟩,Z3274⟩,⟨⟨Z654,Z5488,Z654,Z654⟩,⟨Z1504,(R (R Z6884 u10 10) u74 74),Z1504,Z1504⟩,Z2541,Z3539⟩,⟨⟨(R Z801 u8 8),(R Z5986 u94 94),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u98 Z1754 98),Z7070,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2829 u56 56),Z3818⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4949,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1137,(R Z6320 u104 104),Z1137,Z1137⟩,⟨(R Z2222 u99 99),(R Z7335 u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u121 Z3137 121)⟩,⟨⟨Z396,Z5342,Z396,Z396⟩,⟨(R (R Z1357 u74 74) u82 82),Z6745,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2392,(R (R Z7703 u94 94) u99 99),Z2392,Z2392⟩,Z3308⟩,⟨⟨Z686,(R Z5659 u56 56),Z686,Z686⟩,⟨Z1525,(R (R Z6915 u10 10) u74 74),Z1525,Z1525⟩,(R u52 Z2655 52),Z3602⟩,⟨⟨Z826,(R (R Z6035 u10 10) u74 74),Z826,Z826⟩,⟨(R (R Z1840 u34 34) u44 44),(R Z7143 u99 99),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,Z2900,Z3876⟩⟩,⟨⟨⟨Z174,Z5087,Z174,Z174⟩,⟨Z1184,(R Z6580 u99 99),Z1184,Z1184⟩,⟨(R u108 Z2268 108),(R Z7376 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3192⟩,⟨⟨(R u27 Z531 27),Z5379,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z6776,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2433,(R Z7796 u99 99),Z2433,Z2433⟩,Z3359⟩,⟨⟨Z732,(R Z5779 u56 56),Z732,Z732⟩,⟨(R u91 Z1591 91),(R Z6986 u94 94),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2732 101),Z3690⟩,⟨⟨(R u18 Z909 18),Z6078,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z7185 u10 10) u74 74),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u121 Z2935 121),(R Z4752 u8 8)⟩⟩,⟨⟨⟨Z285,(R Z5174 u56 56),Z285,Z285⟩,⟨Z1231,(R Z6622 u104 104),Z1231,Z1231⟩,⟨(R u101 Z2313 101),(R Z7458 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3240⟩,⟨⟨Z596,Z5410,Z596,Z596⟩,⟨(R u91 Z1424 91),(R Z6833 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2464,Z3436⟩,⟨⟨Z771,(R Z5865 u56 56),Z771,Z771⟩,⟨Z1640,Z7028,Z1640,Z1640⟩,Z2784,Z3749⟩,⟨⟨(R u18 Z1003 18),(R Z6140 u104 104),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1998 101),(R (R Z7236 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2973 121),(R Z4797 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4808 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,Z6162,Z1032,Z1032⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R (R Z7243 u10 10) u74 74) u94 94),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z296 u69 69),Z5184,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1238,Z6654,Z1238,Z1238⟩,⟨Z2325,(R Z7465 u104 104),Z2325,Z2325⟩,Z3258⟩,⟨⟨(R u108 Z610 108),Z5417,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1429 91),(R Z6853 u99 99),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u108 Z2473 108),Z3446⟩,⟨⟨Z776,Z5953,Z776,Z776⟩,⟨Z1651,(R (R Z7041 u10 10) u74 74),Z1651,Z1651⟩,Z2797,Z3794⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4887 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u18 Z1108 18),(R (R Z6228 u10 10) u74 74),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u98 Z2148 98),(R (R Z7280 u10 10) u74 74),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z350 u69 69),(R Z5273 u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6729,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2371,(R Z7658 u99 99),Z2371,Z2371⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z668 u69 69),(R Z5499 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1509,Z6899,Z1509,Z1509⟩,Z2594,Z3550⟩,⟨⟨Z812,(R Z5998 u104 104),Z812,Z812⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7077,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2841,Z3837⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5038 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1169 u21 21),(R Z6459 u99 99),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2255 108),(R Z7347 u94 94),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z405 u104 104),Z5357,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1378 91),(R (R (R Z6753 u10 10) u74 74) u94 94),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2406,(R (R Z7774 u99 99) u104 104),Z2406,Z2406⟩,Z3316⟩,⟨⟨Z706,Z5732,Z706,Z706⟩,⟨(R u27 Z1560 27),(R Z6924 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2663 52),Z3642⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6044,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1883 37),(R Z7150 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R (R Z2910 u104 104) u116 116),Z3888⟩⟩,⟨⟨⟨Z191,Z5095,Z191,Z191⟩,⟨(R u85 Z1190 85),(R Z6594 u99 99),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2274 108),Z7428,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3205⟩,⟨⟨(R u91 Z554 91),Z5398,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),(R Z6784 u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2439,(R Z7809 u104 104),Z2439,Z2439⟩,Z3378⟩,⟨⟨Z752,(R Z5819 u56 56),Z752,Z752⟩,⟨Z1603,(R Z7007 u99 99),Z1603,Z1603⟩,(R u101 (R u85 Z2742 85) 101),Z3708⟩,⟨⟨(R u91 Z970 91),Z6090,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1958,(R (R (R Z7194 u10 10) u74 74) u104 104),Z1958,Z1958⟩,(R u121 Z2941 121),(R Z4768 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4828 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R (R Z6190 u10 10) u74 74) u94 94),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2982 121)⟩,⟨⟨Z317,Z5193,Z317,Z317⟩,⟨Z1242,Z6704,Z1242,Z1242⟩,⟨(R Z2351 u38 38),Z7476,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3263⟩,⟨⟨Z640,Z5457,Z640,Z640⟩,⟨Z1457,(R Z6858 u104 104),Z1457,Z1457⟩,(R Z2485 u104 104),Z3472⟩,⟨⟨Z784,(R (R Z5962 u10 10) u74 74),Z784,Z784⟩,⟨(R Z1655 u94 94),(R (R Z7047 u10 10) u74 74),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2802,Z3805⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4899 u8 8) u56 56),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1112 18),Z6282,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u98 Z2160 98),(R (R Z7290 u10 10) u74 74),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R Z3100 u116 116)⟩,⟨⟨Z382,Z5320,Z382,Z382⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6733,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2378,(R Z7665 u104 104),Z2378,Z2378⟩,Z3293⟩,⟨⟨Z673,(R Z5594 u56 56),Z673,Z673⟩,⟨Z1513,(R (R Z6905 u10 10) u74 74),Z1513,Z1513⟩,(R (R Z2641 u99 99) u116 116),Z3570⟩,⟨⟨Z818,Z6008,Z818,Z818⟩,⟨Z1788,(R Z7110 u104 104),Z1788,Z1788⟩,Z2855,Z3861⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5077,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u85 Z1176 85),(R (R Z6500 u94 94) u99 99),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2260 108),(R Z7365 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3172⟩,⟨⟨(R u65 Z443 65),Z5366,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),(R (R Z6759 u10 10) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2421,(R Z7785 u99 99),Z2421,Z2421⟩,Z3337⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z5747 u56 56),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u27 Z1571 27),(R Z6938 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R u52 Z2672 52) u56 56),Z3654⟩,⟨⟨(R u18 Z898 18),(R Z6065 u99 99),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1891 101),(R (R Z7173 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2928 57),(R Z4355 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5115,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1201,(R Z6606 u104 104),Z1201,Z1201⟩,⟨(R u37 Z2281 37),(R (R Z7435 u94 94) u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3209 u94 94)⟩,⟨⟨Z560,Z5402,Z560,Z560⟩,⟨(R u27 Z1399 27),Z6790,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2449,(R Z7816 u104 104),Z2449,Z2449⟩,Z3385⟩,⟨⟨Z757,(R Z5848 u56 56),Z757,Z757⟩,⟨Z1618,(R Z7013 u104 104),Z1618,Z1618⟩,Z2762,Z3719⟩,⟨⟨(R u91 Z982 91),(R (R Z6102 u10 10) u74 74),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1962 37),(R (R Z7200 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2945 121),(R Z4773 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4855 u8 8) u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2096 121),(R (R (R Z7263 u10 10) u74 74) u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z324 u8 8),Z5205,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1246,Z6716,Z1246,Z1246⟩,⟨(R Z2355 u38 38),Z7481,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3268⟩,⟨⟨Z645,Z5468,Z645,Z645⟩,⟨(R Z1496 u94 94),Z6871,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2523 121),Z3491⟩,⟨⟨Z796,Z5972,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7059 u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2806,Z3814⟩⟩,⟨⟨⟨Z88,Z4942,Z88,Z88⟩,⟨(R u85 Z1124 85),(R Z6314 u99 99),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2194 u44 44),(R Z7299 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z390,Z5325,Z390,Z390⟩,⟨(R Z1330 u10 10),(R Z6740 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2382,(R (R Z7699 u94 94) u99 99),Z2382,Z2382⟩,Z3301⟩,⟨⟨Z680,(R Z5634 u56 56),Z680,Z680⟩,⟨Z1519,(R (R Z6911 u10 10) u74 74),Z1519,Z1519⟩,(R u52 Z2649 52),Z3579⟩,⟨⟨Z823,Z6030,Z823,Z823⟩,⟨Z1825,(R Z7139 u99 99),Z1825,Z1825⟩,Z2887,Z3873⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5084 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1181,(R (R Z6570 u99 99) u104 104),Z1181,Z1181⟩,⟨(R u108 Z2265 108),(R Z7372 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3181⟩,⟨⟨(R u27 Z518 27),Z5372,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),(R Z6768 u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,(R Z7790 u99 99),Z2430,Z2430⟩,Z3352⟩,⟨⟨Z726,(R Z5770 u56 56),Z726,Z726⟩,⟨(R u91 Z1585 91),Z6976,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2708 37),Z3665⟩,⟨⟨(R u18 Z906 18),(R Z6071 u104 104),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u101 Z1901 101),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2932 121),(R Z4741 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5144 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6617 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),(R (R Z7453 u99 99) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3233⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z5406,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1404 27),Z6823,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2460 u44 44),Z7840,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3432⟩,⟨⟨Z765,(R Z5857 u56 56),Z765,Z765⟩,⟨Z1626,Z7024,Z1626,Z1626⟩,(R Z2778 u38 38),Z3743⟩,⟨⟨Z995,(R Z6126 u94 94),Z995,Z995⟩,⟨(R u37 Z1972 37),(R (R Z7232 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2952 57),(R Z4792 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4863 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6222 u10 10) u74 74),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z2139 u10 10) u34 34) u44 44),(R (R (R Z7269 u10 10) u74 74) u104 104),(R (R (R Z2139 u10 10) u34 34) u44 44),(R (R (R Z2139 u10 10) u34 34) u44 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z336,Z5219,Z336,Z336⟩,⟨Z1251,(R Z6723 u104 104),Z1251,Z1251⟩,⟨Z2365,(R (R Z7652 u99 99) u104 104),Z2365,Z2365⟩,Z3276⟩,⟨⟨Z656,(R Z5490 u56 56),Z656,Z656⟩,⟨Z1505,(R Z6892 u99 99),Z1505,Z1505⟩,(R u52 (R u18 Z2554 18) 52),Z3540⟩,⟨⟨(R Z803 u8 8),(R Z5987 u94 94),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z7071 u94 94),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R Z2830 u56 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4962 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1147 u82 82) u94 94),Z6342,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u108 Z2251 108),Z7337,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z401 u104 104),Z5346,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u94 94),Z6746,(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨Z2394,(R Z7721 u94 94),Z2394,Z2394⟩,Z3311⟩,⟨⟨Z687,(R Z5689 u56 56),Z687,Z687⟩,⟨Z1526,(R (R Z6916 u10 10) u74 74),Z1526,Z1526⟩,(R u52 Z2656 52),Z3603⟩,⟨⟨Z827,(R (R Z6036 u10 10) u74 74),Z827,Z827⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z7144 u99 99),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,(R (R Z2906 u104 104) u116 116),Z3880⟩⟩,⟨⟨⟨Z180,Z5089,Z180,Z180⟩,⟨(R u85 Z1186 85),(R Z6582 u99 99),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2269 108),Z7386,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3195⟩,⟨⟨(R u91 Z541 91),Z5380,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z6777,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2434,(R Z7803 u104 104),Z2434,Z2434⟩,Z3372⟩,⟨⟨Z733,(R Z5783 u56 56),Z733,Z733⟩,⟨(R u91 Z1592 91),(R (R Z7001 u99 99) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2734 101),Z3691⟩,⟨⟨(R u27 Z941 27),Z6079,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R (R Z7186 u10 10) u74 74),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u121 Z2936 121),(R Z4753 u8 8)⟩⟩,⟨⟨⟨Z287,Z5176,Z287,Z287⟩,⟨Z1232,(R Z6624 u104 104),Z1232,Z1232⟩,⟨(R u101 Z2316 101),(R Z7459 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3245⟩,⟨⟨(R u108 Z598 108),(R Z5412 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1425 91),(R Z6837 u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2465,Z3437⟩,⟨⟨Z772,(R Z5869 u56 56),Z772,Z772⟩,⟨Z1641,Z7029,Z1641,Z1641⟩,Z2790,Z3750⟩,⟨⟨(R u52 (R u18 Z1004 18) 52),Z6146,(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨(R u101 Z1999 101),(R (R Z7237 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2974 121),(R Z4802 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4809 u8 8) u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1036 u82 82),(R (R Z6170 u10 10) u74 74),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z7245 u10 10) u74 74) u94 94),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z297 u69 69),(R Z5187 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1239,Z6666,Z1239,Z1239⟩,⟨Z2329,(R Z7466 u104 104),Z2329,Z2329⟩,Z3259⟩,⟨⟨(R u108 Z611 108),Z5438,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1430 91),(R Z6854 u99 99),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u108 Z2474 108),Z3460⟩,⟨⟨Z777,Z5954,Z777,Z777⟩,⟨Z1652,(R (R (R Z7042 u10 10) u74 74) u94 94),Z1652,Z1652⟩,Z2799,Z3795⟩⟩,⟨⟨⟨Z35,(R Z4892 u8 8),Z35,Z35⟩,⟨Z1109,(R Z6258 u99 99),Z1109,Z1109⟩,⟨(R u108 (R u98 Z2154 98) 108),(R (R Z7281 u10 10) u74 74),(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z352 u69 69),(R Z5294 u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6730,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2374,(R Z7661 u104 104),Z2374,Z2374⟩,(R Z3290 u56 56)⟩,⟨⟨(R Z669 u69 69),(R Z5505 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1510,Z6900,Z1510,Z1510⟩,(R u52 Z2597 52),Z3551⟩,⟨⟨Z813,(R Z5999 u104 104),Z813,Z813⟩,⟨Z1773,Z7079,Z1773,Z1773⟩,Z2850,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5053 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1170 u21 21),(R Z6460 u99 99),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2257 108),(R Z7351 u94 94),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z406,(R Z5359 u56 56),Z406,Z406⟩,⟨(R u91 Z1379 91),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2411,(R (R Z7775 u99 99) u104 104),Z2411,Z2411⟩,Z3317⟩,⟨⟨Z712,(R Z5734 u56 56),Z712,Z712⟩,⟨(R u27 Z1564 27),Z6926,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2667 52),Z3644⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6054,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 Z1885 37),(R Z7151 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2911 u104 104) u116 116),Z4195⟩⟩,⟨⟨⟨Z192,Z5097,Z192,Z192⟩,⟨Z1193,(R Z6596 u99 99),Z1193,Z1193⟩,⟨(R u108 Z2275 108),Z7429,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u91 Z555 91),(R Z5399 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),(R Z6785 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2443,(R Z7810 u104 104),Z2443,Z2443⟩,Z3380⟩,⟨⟨Z753,(R Z5834 u56 56),Z753,Z753⟩,⟨Z1606,(R Z7008 u99 99),Z1606,Z1606⟩,(R u101 (R u85 Z2745 85) 101),Z3710⟩,⟨⟨(R u91 Z971 91),Z6094,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R (R Z7196 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2942 121),(R Z4769 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4834 u8 8) u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1040 u116 116),(R (R (R Z6197 u10 10) u74 74) u99 99),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2067 57),(R (R (R Z7259 u10 10) u74 74) u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2998⟩,⟨⟨(R Z321 u8 8),Z5198,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1243,Z6713,Z1243,Z1243⟩,⟨Z2352,Z7477,Z2352,Z2352⟩,Z3264⟩,⟨⟨Z642,Z5459,Z642,Z642⟩,⟨(R u85 Z1487 85),(R Z6860 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2488,Z3473⟩,⟨⟨Z787,Z5966,Z787,Z787⟩,⟨(R Z1656 u94 94),(R (R Z7050 u10 10) u74 74),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2803,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4900 u8 8) u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1113 18),Z6284,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z2170,(R (R Z7291 u10 10) u74 74),Z2170,Z2170⟩,(R u57 Z3106 57)⟩,⟨⟨Z384,Z5321,Z384,Z384⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6736,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2379,Z7673,Z2379,Z2379⟩,Z3294⟩,⟨⟨Z674,Z5596,Z674,Z674⟩,⟨Z1514,(R (R (R Z6906 u10 10) u74 74) u94 94),Z1514,Z1514⟩,(R Z2642 u116 116),Z3572⟩,⟨⟨Z819,Z6010,Z819,Z819⟩,⟨Z1791,Z7112,Z1791,Z1791⟩,Z2856,Z3863⟩⟩,⟨⟨⟨Z141,Z5081,Z141,Z141⟩,⟨(R u85 Z1177 85),(R Z6510 u94 94),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2261 108),(R Z7367 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3173⟩,⟨⟨(R u65 Z450 65),Z5368,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),(R (R Z6761 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2424,(R Z7786 u99 99),Z2424,Z2424⟩,Z3339⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5748 u56 56),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u27 Z1572 27),Z6940,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R u52 Z2673 52) u56 56),Z3656⟩,⟨⟨(R u18 Z901 18),(R Z6066 u99 99),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u101 Z1892 101),(R (R Z7176 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2929 57),(R Z4693 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5125,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,(R Z6607 u104 104),Z1206,Z1206⟩,⟨(R u37 Z2285 37),(R Z7438 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3210 u94 94)⟩,⟨⟨Z565,Z5403,Z565,Z565⟩,⟨(R u27 Z1400 27),Z6791,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2450,(R Z7817 u104 104),Z2450,Z2450⟩,Z3386⟩,⟨⟨Z758,(R Z5849 u56 56),Z758,Z758⟩,⟨Z1620,(R Z7014 u104 104),Z1620,Z1620⟩,(R (R Z2774 u38 38) u56 56),Z3721⟩,⟨⟨Z985,Z6106,Z985,Z985⟩,⟨(R u37 Z1969 37),(R (R (R Z7227 u10 10) u74 74) u94 94),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2947 57),(R (R Z4780 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4857 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2100 121),(R (R (R Z7264 u10 10) u74 74) u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z332,Z5211,Z332,Z332⟩,⟨Z1247,Z6719,Z1247,Z1247⟩,⟨Z2358,Z7482,Z2358,Z2358⟩,Z3270⟩,⟨⟨Z647,(R Z5469 u56 56),Z647,Z647⟩,⟨Z1501,Z6872,Z1501,Z1501⟩,(R u121 Z2529 121),Z3495⟩,⟨⟨(R Z798 u8 8),Z5982,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u98 Z1750 98),(R Z7060 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2821,Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4947,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1125 85),(R Z6316 u99 99),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 Z2197 108),Z7301,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z391,Z5340,Z391,Z391⟩,⟨(R (R (R Z1354 u74 74) u82 82) u94 94),Z6742,(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨Z2388,(R (R Z7700 u94 94) u99 99),Z2388,Z2388⟩,Z3303⟩,⟨⟨Z681,(R Z5648 u56 56),Z681,Z681⟩,⟨Z1520,(R (R Z6912 u10 10) u74 74),Z1520,Z1520⟩,(R u52 Z2650 52),Z3598⟩,⟨⟨Z824,Z6032,Z824,Z824⟩,⟨(R u52 Z1828 52),(R Z7140 u99 99),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2889,Z3874⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5085,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1182,(R (R Z6572 u99 99) u104 104),Z1182,Z1182⟩,⟨(R u108 Z2266 108),(R Z7374 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3186⟩,⟨⟨(R u27 Z522 27),Z5375,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R Z6770 u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2431,(R Z7794 u99 99),Z2431,Z2431⟩,Z3353⟩,⟨⟨Z728,Z5774,Z728,Z728⟩,⟨(R u91 Z1586 91),Z6977,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2722 u21 21),Z3668⟩,⟨⟨(R u18 Z907 18),(R Z6072 u104 104),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z7182 u10 10) u74 74),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2933 121),(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5146,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6619 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2310 101),(R Z7455 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3234⟩,⟨⟨(R Z590 u44 44),(R Z5408 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1421 91),Z6827,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2461 u44 44),Z7841,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3433⟩,⟨⟨Z768,(R Z5859 u56 56),Z768,Z768⟩,⟨Z1627,Z7025,Z1627,Z1627⟩,(R (R Z2779 u38 38) u56 56),Z3746⟩,⟨⟨(R u18 Z1001 18),(R Z6134 u99 99),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1973 37),(R (R Z7233 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2953 57),(R Z4793 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4864 u8 8) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R Z6224 u10 10) u74 74),Z1095,Z1095⟩,⟨(R (R (R Z2141 u10 10) u34 34) u44 44),(R (R (R Z7270 u10 10) u74 74) u104 104),(R (R (R Z2141 u10 10) u34 34) u44 44),(R (R (R Z2141 u10 10) u34 34) u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z347 u69 69),(R Z5243 u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1252,Z6725,Z1252,Z1252⟩,⟨Z2367,(R Z7654 u99 99),Z2367,Z2367⟩,Z3277⟩,⟨⟨Z660,Z5491,Z660,Z660⟩,⟨Z1506,(R Z6893 u104 104),Z1506,Z1506⟩,(R u98 Z2573 98),Z3545⟩,⟨⟨Z805,(R Z5988 u94 94),Z805,Z805⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z7073 u99 99),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2834,Z3824⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5002,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z6450 u94 94),Z1148,Z1148⟩,⟨(R u108 Z2252 108),Z7338,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z402 u104 104),(R Z5348 u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u27 Z1363 27),(R (R Z6748 u10 10) u74 74),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2398,(R (R Z7770 u99 99) u104 104),Z2398,Z2398⟩,Z3313⟩,⟨⟨Z691,(R Z5703 u56 56),Z691,Z691⟩,⟨Z1553,Z6917,Z1553,Z1553⟩,(R u52 Z2657 52),Z3613⟩,⟨⟨Z828,Z6037,Z828,Z828⟩,⟨(R u37 Z1879 37),(R Z7146 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2907 u116 116),Z3881⟩⟩,⟨⟨⟨Z188,Z5090,Z188,Z188⟩,⟨(R u85 Z1187 85),(R Z6584 u99 99),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2270 108),Z7395,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3196⟩,⟨⟨(R u91 Z544 91),(R Z5386 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z6778,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2435,(R Z7805 u104 104),Z2435,Z2435⟩,Z3373⟩,⟨⟨Z739,(R Z5785 u56 56),Z739,Z739⟩,⟨(R u91 Z1596 91),(R Z7003 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3692⟩,⟨⟨(R u27 Z954 27),Z6080,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1939 101),(R (R Z7190 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2938 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨Z289,Z5178,Z289,Z289⟩,⟨Z1233,(R Z6625 u104 104),Z1233,Z1233⟩,⟨(R u101 Z2317 101),(R Z7460 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3246⟩,⟨⟨(R u108 Z600 108),(R Z5413 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1426 91),(R (R Z6848 u99 99) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2467 108),Z3441⟩,⟨⟨Z773,(R Z5870 u56 56),Z773,Z773⟩,⟨Z1642,Z7030,Z1642,Z1642⟩,Z2792,Z3756⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z6148,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u101 Z2000 101),(R (R (R (R Z7239 u10 10) u74 74) u94 94) u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2975 121),(R Z4803 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26186 ok26186)
