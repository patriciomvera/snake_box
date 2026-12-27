import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s40563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 122056126218266) (lf 57349)) (node (lf 1008911880453062808) (lf 16107765955) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 9298167914032467279916) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789388489) (lf 5903651732698609958920) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112161729912970) (lf 3277149) (lf 1044931877553176624) (lf 112161729912970)) (node (lf 163831125229612) (lf 116558702215196) (lf 163831125229612) (lf 163831125229612)) (node (lf 909383) (lf 806221308240166920) (lf 909383) (lf 909383)) (node (lf 132507192074417) (lf 7231817308207136849932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143619751945) (lf 1638539) (lf 8781695123058330501190) (lf 18143619751945)) (node (lf 1532083) (lf 123158187999296) (lf 1532083) (lf 1532083)) (node (lf 1567320846489067604) (lf 9933086740) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 13872528070710259515448) (lf 7305631307199385174030) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14832345237) (lf 1008898684836642856) (lf 14832345237) (lf 14832345237)) (node (lf 16980123835) (lf 8265105201110486532124) (lf 16980123835) (lf 16980123835)) (node (lf 1876069) (lf 1062958375723958342) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 720657309608706068) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597603) (lf 3195179) (lf 882793493264105504) (lf 1597603)) (node (lf 125355869667490) (lf 131956428857440) (lf 125355869667490) (lf 125355869667490)) (node (lf 125908377215173) (lf 8412724209487914467392) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 8781532959386884407304) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3244397) (lf 8191246189211708604484) (lf 10403111059)) (node (lf 1433647) (lf 136350046027806) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1112473779751305228) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023669) (lf 96766418878476) (lf 2023669) (lf 2023669))) (node (node (lf 828746454143238280) (lf 16913031292) (lf 1071978764487606352) (lf 828746454143238280)) (node (lf 1515699) (lf 16107880534) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 1112519960179884058) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980599003) (lf 882783597659455502) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014166282395) (lf 1144021519279570988) (lf 105014166282395) (lf 105014166282395)) (node (lf 864793395117523100) (lf 9372062967922403770396) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15369789637) (lf 129754385449040) (lf 15369789637) (lf 15369789637)) (node (lf 141304358969585) (lf 8707745989688981749780) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 1071944679627030560) (lf 13355786375)) (node (lf 15503581351) (lf 1144040762276560998) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 1035953272043389028) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091565) (lf 140746616209416) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516071190675) (lf 3539321) (lf 140750642741316) (lf 99516071190675)) (node (lf 855780697969049742) (lf 105564659515436) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9003002017000365523092) (lf 806229005224329230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389599349) (lf 990868890010124300) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539877081226) (lf 878300893853155356) (lf 129757942218856) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 139654889193596) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621479638) (lf 891811144321777712) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020102025498824900700) (lf 990869989521752078) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 8191210140627843104918) (lf 1116999922052169780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 8412724196293774934056) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563297027211302) (lf 15972884590) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 9482770506747171569856) (lf 122055723565076) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 92369178402950) (lf 3227973) (lf 7305793455477668479024) (lf 92369178402950)) (node (lf 128104984289447) (lf 102264782405656) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925339) (lf 1080987070233313366) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 8559928838321111941132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838675991) (lf 10470121500) (lf 1153030364848586822) (lf 5838675991)) (node (lf 132503030849705) (lf 16107552814) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 1044933529370951694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 9445732841830971326476) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805813403) (lf 878307491057238046) (lf 10805813403) (lf 10805813403)) (node (lf 12416524441) (lf 1080956280014962716) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 1112516664463523908) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 9445723835731228196878) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625756967207516209176) (lf 1008913531800387648) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11806492703664705568800) (lf 8265006130714777223212) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 57731273498665) (lf 8707493781512778776584) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195149) (lf 96767358402586) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286727) (lf 3490077) (lf 140747824168986) (lf 286727)) (node (lf 1368227) (lf 963886881576763476) (lf 1368227) (lf 1368227)) (node (lf 9445602264933327044768) (lf 1144046258291195948) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136905372803273) (lf 8117261021547782684680) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911367) (lf 3514795) (lf 122057602613296) (lf 96217938911367)) (node (lf 7315267629) (lf 126454307012636) (lf 7315267629) (lf 7315267629)) (node (lf 909327) (lf 806241099449761800) (lf 909327) (lf 909327)) (node (lf 141303419347121) (lf 8117261023746805940236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330428896601853558792) (lf 14362894422) (lf 14764703824) (lf 10330428896601853558792)) (node (lf 1387172460663054386) (lf 139650862661696) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 123709890978005) (lf 1112485875318915098) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956185273) (lf 8560009904213916385294) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18144022454287) (lf 1116999921246863400) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980074669) (lf 9150593952646429409308) (lf 16980074669) (lf 16980074669)) (node (lf 59930430971973) (lf 1153030368271532102) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841345) (lf 8707583860102396117012) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 8707745996286051516448) (lf 4630585349)) (node (lf 1368103) (lf 1135030260728823904) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 9371954901322555981888) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 200119438647396) (lf 8191246156226359771144) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 1220629) (lf 3285391) (lf 9445624786226239815748) (lf 1220629)) (node (lf 7449485359) (lf 102265856147496) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509879316) (lf 1112497969007476748) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007219) (lf 882782498147827724) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 711652313336627224) (lf 1153049056546455632) (lf 32437673631771)) (node (lf 2023609) (lf 16107962464) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 1112497970349654048) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816699) (lf 8560172033800502018062) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014166282383) (lf 954858787842981934) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135009372759752860) (lf 8264916056523206393896) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 134705812644037) (lf 140749501890640) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304224751857) (lf 8117459186528457113620) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 127554087092256) (lf 13355901063)) (node (lf 26940786663433) (lf 139654084452478) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839325892) (lf 1144039663100477540) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307497500845) (lf 8707863076682223829000) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283283) (lf 3391869) (lf 8560289157077627813956) (lf 117110136283283)) (node (lf 8781505959783715618958) (lf 123156845821996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 47834326425623) (lf 882783600276701198) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566565) (lf 1152998479011381260) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521691) (lf 954870333855924252) (lf 140753327095916) (lf 51129505521691)) (node (lf 4362543129) (lf 1080958478769815576) (lf 4362543129) (lf 4362543129)) (node (lf 1144036915530088606) (lf 12013928496) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16980599005) (lf 1071934784022380558) (lf 16980599005) (lf 16980599005))) (node (node (lf 1318945) (lf 878307492936286266) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 1080989266169593896) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 1044956067815817308) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162371) (lf 140747421515796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109962438312073) (lf 3211601) (lf 8191237171017337569328) (lf 109962438312073)) (node (lf 15637815465) (lf 123155503644696) (lf 15637815465) (lf 15637815465)) (node (lf 14832738501) (lf 1117024664016584800) (lf 14832738501) (lf 14832738501)) (node (lf 131407411994799) (lf 5682263784414951669772) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893319) (lf 11275427880) (lf 129755660517446) (lf 10268893319)) (node (lf 132504104607913) (lf 105565196386356) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853147) (lf 806241100255068180) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 7231790287708884205582) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572230805) (lf 131954482855966) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 8264916049926136627228) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 108859637760070) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711701987074490430) (lf 8781695092272004923406) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 106113677910169) (lf 131954483134528) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575601) (lf 9371810775139363586092) (lf 12953575601) (lf 12953575601)) (node (lf 1621353597059760168) (lf 639585919246123016) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3326221) (lf 107762474844186) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 9445732849527552720922) (lf 1204359)) (node (lf 15369314467) (lf 1135023667417153620) (lf 15369314467) (lf 15369314467)) (node (lf 1859779) (lf 8265006131814288850990) (lf 1859779) (lf 1859779)) (node (lf 9150666052579048063176) (lf 8117288043145546956808) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 783713206178758790) (lf 3359079) (lf 140749300564016) (lf 783713206178758790)) (node (lf 11879686285) (lf 139648446742556) (lf 11879686285) (lf 11879686285)) (node (lf 14430150867) (lf 12013600776) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837104) (lf 720652911562194956) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88520954929289) (lf 15302418532) (lf 15972810832) (lf 88520954929289)) (node (lf 12416622741) (lf 15436677222) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218709) (lf 98416626106394) (lf 139103322218709) (lf 139103322218709)) (node (lf 1121531563521933496) (lf 7305703364793423233038) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52229017165839) (lf 878297596391964716) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980123829) (lf 1080989265364287516) (lf 16980123829) (lf 16980123829)) (node (lf 13134568226422340206660) (lf 974928) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70926889590881) (lf 96766955749396) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1105927) (lf 3309873) (lf 108862389141536) (lf 1105927)) (node (lf 6912598055) (lf 1035953271707844708) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 9298276011418640646208) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399468076) (lf 990866690986868744) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 46732801155093) (lf 3506547) (lf 1062957271447371844) (lf 46732801155093)) (node (lf 91277957943850287122137102) (lf 125355600674856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 16577036300) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023603) (lf 8781532961585907662860) (lf 2023603) (lf 2023603))) (node (node (lf 1270046982634954770) (lf 954870333587488792) (lf 127558113624156) (lf 1270046982634954770)) (node (lf 1564839) (lf 16107995236) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 12013797408) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072701) (lf 108861181181966) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076311) (lf 131954482987054) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 8264979106917989695528) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 14764925020) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686273) (lf 9932767252) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 8191345248612301635616) (lf 1188963496369373188)) (node (lf 10920724719606218145800) (lf 1144050657881211000) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 127556839325832) (lf 138554572865660) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298240007368015970476) (lf 5460875833932270125068) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136348821) (lf 3383707) (lf 9445777908613570691140) (lf 117110136348821)) (node (lf 35737416622125) (lf 139649520484396) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 1112497969141694478) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 129751768203276) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888187405) (lf 131954482839580) (lf 8781650099156684619868) (lf 18143888187405)) (node (lf 8120639513) (lf 131954818351128) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051105) (lf 1044933531652653104) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249050861) (lf 127552879132686) (lf 17249050861) (lf 17249050861))) (node (node (lf 53328528793625) (lf 1116994971498381370) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325151) (lf 9372080988917983051816) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 1071978769118249054) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 9445723839029763080212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3391829) (lf 108863462883376) (lf 1155085)) (node (lf 101716705222793) (lf 86871887822876) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832738445) (lf 9372063005305799114848) (lf 14832738445) (lf 14832738445)) (node (lf 1080995317913796782) (lf 7305577262904345001996) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671546503) (lf 11678081070) (lf 8560280150977884684358) (lf 10671546503)) (node (lf 1080969475564880044) (lf 13423296570) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698569883) (lf 882786898811584532) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 8117234003248553295886) (lf 974935) (lf 974935))) (node (node (lf 88521223348365) (lf 1135014319085289502) (lf 88521223348365) (lf 88521223348365)) (node (lf 11585104751532957909018) (lf 1080959578549895196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589652128) (lf 990900775847247923) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358756543) (lf 7305604288900155785236) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863938201) (lf 1135014321366990912) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744817) (lf 1117002670294368300) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659657) (lf 5682263782215928414216) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227925) (lf 108861986488346) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335435) (lf 3424553) (lf 8117360113933724549152) (lf 1335435)) (node (lf 15369347241) (lf 1117010368419266646) (lf 15369347241) (lf 15369347241)) (node (lf 178127595151364) (lf 1026930679088971840) (lf 178127595151364) (lf 178127595151364)) (node (lf 16040960235) (lf 7305793433487435923464) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570256915) (lf 3539303) (lf 8560289146082511536176) (lf 5570256915)) (node (lf 130304007577741) (lf 117658348077086) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 1071955126732570632) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 8560009903114404757516) (lf 958563) (lf 958563))) (node (node (lf 101715631349897) (lf 1966275) (lf 1062970465587003472) (lf 101715631349897)) (node (lf 2007221) (lf 17047289982) (lf 2007221) (lf 2007221)) (node (lf 9298167940976811344076) (lf 16577151002) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389615675) (lf 8191147080333092323342) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550798358) (lf 131952939196460) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12148121757) (lf 9150620974244193681436) (lf 12148121757) (lf 12148121757)) (node (lf 128108474425541) (lf 122057803939920) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304359002361) (lf 882786896194338836) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 990879885126402080) (lf 4764803079)) (node (lf 15503532199) (lf 1144039662764933220) (lf 15503532199) (lf 15503532199)) (node (lf 963880284776317062) (lf 131956429357152) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091621) (lf 120955406614536) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840616371656237074) (lf 3408249) (lf 122058944790596) (lf 83418980840616371656237074)) (node (lf 131404458762415) (lf 138549740404776) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364932) (lf 1112518859728715788) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859795) (lf 8191246158425383026700) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 1144021517937393688) (lf 127558247841886) (lf 6862900449933387776138)) (node (lf 2023591) (lf 16913399932) (lf 2023591) (lf 2023591)) (node (lf 140202699612375) (lf 1071944679626792992) (lf 140202699612375) (lf 140202699612375)) (node (lf 68727329366109) (lf 8707754993589701623822) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218043535) (lf 109964250480692) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 1026930677478359080) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 15839158380) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 1062930883168305172) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 92919001325703) (lf 3522881) (lf 8560289137286418513952) (lf 92919001325703)) (node (lf 11879653543) (lf 92369177608216) (lf 11879653543) (lf 11879653543)) (node (lf 1925325) (lf 1080987070099095636) (lf 1925325) (lf 1925325)) (node (lf 69826438291503) (lf 7231763265011608305676) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087519248530) (lf 3506559) (lf 999907975236288582) (lf 954862087519248530)) (node (lf 1369129474381430828) (lf 13423198254) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951430) (lf 16577052686) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 8560280119092047478796) (lf 16712114389) (lf 16712114389))) (node (node (lf 10478164982626875818004) (lf 810734803673841694) (lf 8781713150650979549278) (lf 10478164982626875818004)) (node (lf 16711622837) (lf 9371657643955939688476) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 107764152664132) (lf 70925010313297) (lf 70925010313297)) (node (lf 16980549853) (lf 8191345238716696985614) (lf 16980549853) (lf 16980549853))) (node (node (lf 53330676293657) (lf 109964250579008) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953509409) (lf 9371729710346070769708) (lf 35737953509409) (lf 35737953509409)) (node (lf 9076870068535266164902) (lf 5239505895649074839560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260681) (lf 7305631313796454940698) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1206988891270258692) (lf 3490135) (lf 8781541988576371720240) (lf 1206988891270258692)) (node (lf 8560118009301034123400) (lf 98966515908636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 778321) (lf 1117024664419237990) (lf 778321) (lf 778321)) (node (lf 132507192107241) (lf 8559955859918876213260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 12483387450) (lf 8560289158177139441734) (lf 1253401)) (node (lf 483379) (lf 136351925076026) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 98416223453204) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023639) (lf 693632413309550606) (lf 2023639) (lf 2023639))) (node (node (lf 121506840682637) (lf 878297596123529256) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 1008916278163537948) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789603) (lf 999907980940656710) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106334) (lf 9445426601454356086804) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1008894837821505688) (lf 117661167542358) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17248559289) (lf 8412724198492798189612) (lf 17248559289) (lf 17248559289)) (node (lf 132506789404841) (lf 81372987424776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408153) (lf 990876586591518746) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 127553684439066) (lf 155653)) (node (lf 1335331) (lf 136352865214584) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 8486529189186280128556) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789388457) (lf 7231817306008113594376) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918828892453707914) (lf 3293533) (lf 1062946276331094064) (lf 918828892453707914)) (node (lf 163831125213218) (lf 117658213859356) (lf 163831125213218) (lf 163831125213218)) (node (lf 581647) (lf 806222407751811080) (lf 581647) (lf 581647)) (node (lf 141303419363505) (lf 7305604284502109274124) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31337759285257) (lf 1638595) (lf 9445777909713082318918) (lf 31337759285257)) (node (lf 1466531) (lf 16107700288) (lf 1466531) (lf 1466531)) (node (lf 1567305453124878364) (lf 1062947928283119636) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 13872496543863466164280) (lf 720654011073822734) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832345229) (lf 1008913530189774888) (lf 14832345229) (lf 14832345229)) (node (lf 12550840477) (lf 9371909845535072895004) (lf 12550840477) (lf 12550840477)) (node (lf 59930430972003) (lf 1112518863621029958) (lf 59930430972003) (lf 59930430972003)) (node (lf 2105473) (lf 87970862596116) (lf 2105473) (lf 2105473)))) (node (node (node (lf 873787397950750854) (lf 3244331) (lf 107762877497376) (lf 873787397950750854)) (node (lf 125356406538402) (lf 131956429316192) (lf 125356406538402) (lf 125356406538402)) (node (lf 125908377247941) (lf 1080987068756918336) (lf 125908377247941) (lf 125908377247941)) (node (lf 1126030764565946594) (lf 891787498379329544) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14161207443) (lf 3260781) (lf 8560181070686570725444) (lf 14161207443)) (node (lf 3288719399) (lf 138549069316126) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 806241099718197260) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056437) (lf 8117360102938608271372) (lf 2056437) (lf 2056437))) (node (node (lf 828750302635278472) (lf 17046790270) (lf 1153043558988234832) (lf 828750302635278472)) (node (lf 1564857) (lf 139652339056726) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 1153019921233346586) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980598971) (lf 107761669537806) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326811) (lf 878300895061114926) (lf 122606352326811) (lf 122606352326811)) (node (lf 1135012671697354924) (lf 131954818400286) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 134706081112293) (lf 135805524607056) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358969537) (lf 8781532965983954173972) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 1153009474127659040) (lf 10134610055)) (node (lf 15503515783) (lf 136355549110392) (lf 15503515783) (lf 15503515783)) (node (lf 110514274869385) (lf 131956697792612) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057627309) (lf 8191345235418162102280) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235091) (lf 3187075) (lf 8191345268403510935620) (lf 117108257235091)) (node (lf 1071961176731410598) (lf 13423181868) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1098999269653250196) (lf 806232303759261710) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131109) (lf 999876089399083020) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286173) (lf 864776899690758172) (lf 130857453863016) (lf 1286173)) (node (lf 3825639449) (lf 7822122132363240767512) (lf 3825639449) (lf 3825639449)) (node (lf 1008928926708973726) (lf 1112497971423395888) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17249050875) (lf 999877188910710798) (lf 17249050875) (lf 17249050875))) (node (node (lf 8191210140627843104910) (lf 1135014320561684532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 1080987067146305576) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777123) (lf 17181335680) (lf 131407277777123) (lf 131407277777123)) (node (lf 9482770506746634698944) (lf 127553281785876) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 109961364447366) (lf 3260741) (lf 882802289357127728) (lf 109961364447366)) (node (lf 128104447402121) (lf 105563317338136) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794187) (lf 1080989269927690336) (lf 1794187) (lf 1794187)) (node (lf 132507192058031) (lf 8707502790911056789516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838725143) (lf 13087506460) (lf 120959567364166) (lf 5838725143)) (node (lf 132504104607919) (lf 136351119769646) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967087323) (lf 1071955127135223822) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 9445777877827245113356) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682651) (lf 954870333990141982) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 9150341751067296202780) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212065) (lf 1112519962998456388) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634747998) (lf 8707863079980758712334) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 88521357631641) (lf 1026927930309902400) (lf 88521357631641) (lf 88521357631641)) (node (lf 11806492703664705503264) (lf 1080969475228434476) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 66527500754985) (lf 8781280757807751200776) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244301) (lf 8117360110635189665818) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3359007) (lf 8707854079378573721626) (lf 286739)) (node (lf 1859747) (lf 1008922877850550356) (lf 1859747) (lf 1859747)) (node (lf 1614019) (lf 9298276000423524368428) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 8781343808202534502408) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 86871016292486) (lf 3375461) (lf 127555160834096) (lf 86871016292486)) (node (lf 7315234829) (lf 16107405340) (lf 7315234829) (lf 7315234829)) (node (lf 22549364817) (lf 891811141637423112) (lf 22549364817) (lf 22549364817)) (node (lf 141303419314353) (lf 9445426597056309575692) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330428900450345598984) (lf 15033524320) (lf 14898937936) (lf 10330428900450345598984)) (node (lf 11363716797751741530132) (lf 14228717652) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103053766869) (lf 882803943590625306) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284712) (lf 8781370833098833657870) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165851) (lf 1135014319756378152) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980074653) (lf 9298167905236374257692) (lf 16980074653) (lf 16980074653)) (node (lf 64328745918533) (lf 1153057307581481030) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023808609) (lf 8781370836397368541204) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 8781532972581023940640) (lf 1409392645)) (node (lf 2751782947) (lf 1135030264486920288) (lf 2751782947) (lf 2751782947)) (node (lf 1026937276696404162) (lf 1117024661869101120) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 200118431940652) (lf 8560181037701221892104) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 46730922074131) (lf 3482023) (lf 13153992772) (lf 46730922074131)) (node (lf 26941189316623) (lf 105564391079976) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785989) (lf 98415686582284) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 107761535320076) (lf 2056439) (lf 2056439))) (node (node (lf 10404224882845128286226) (lf 878300893584719896) (lf 1071986461069115472) (lf 10404224882845128286226)) (node (lf 1564851) (lf 136354475212896) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 98417028759584) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846250171) (lf 8707745986390446866446) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606352326799) (lf 1008913530592428078) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135012671294636188) (lf 8412490009113151242280) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16443580645) (lf 140754065293392) (lf 16443580645) (lf 16443580645)) (node (lf 141304224751841) (lf 8560181044298291658772) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 129753110380576) (lf 13356032135)) (node (lf 31339370061833) (lf 1135043454868357240) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514207752328) (lf 131956832010342) (lf 110514207752328) (lf 110514207752328)) (node (lf 9298240007368016167116) (lf 8781650052977196253192) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339658901) (lf 3416479) (lf 8707863109667572662340) (lf 99516339658901)) (node (lf 1071961176664227982) (lf 16107536428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 891790796242968590) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 120955675049996) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944730714125) (lf 963877533110681628) (lf 140753461313646) (lf 15944730714125)) (node (lf 8120705081) (lf 9150359763266782461976) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 16577331248) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 1152999578523009038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18144022470681) (lf 109964250529850) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 1080990365681238056) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 1071977669606621276) (lf 128108608413863) (lf 128108608413863)) (node (lf 3252619) (lf 8191345242015231868948) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155211) (lf 3244369) (lf 8707746005082144538672) (lf 1155211)) (node (lf 12416524425) (lf 16107372568) (lf 12416524425) (lf 12416524425)) (node (lf 15906480325) (lf 1135039062526099552) (lf 15906480325) (lf 15906480325)) (node (lf 140203773485231) (lf 5903624713299868942348) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429659287) (lf 13087604776) (lf 130855172161606) (lf 14429659287)) (node (lf 864788446912544936) (lf 13423247412) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070931) (lf 1112485874916261908) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 7305577264003856629774) (lf 991351) (lf 991351))) (node (node (lf 10537361549) (lf 1116979578335592478) (lf 10537361549) (lf 10537361549)) (node (lf 4228341787) (lf 1080958479038251036) (lf 4228341787) (lf 4228341787)) (node (lf 123709958095008) (lf 135802974240838) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358985967) (lf 9445804900524521013262) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863954585) (lf 1116998270033264704) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575585) (lf 1008916279237279788) (lf 12953575585) (lf 12953575585)) (node (lf 1621361843598311464) (lf 78074452492296) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3162383) (lf 8117450182627737239578) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 7305703374689027883040) (lf 1335431)) (node (lf 15369347235) (lf 1144030866671910996) (lf 15369347235) (lf 15369347235)) (node (lf 1613893) (lf 131954818580532) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 8781370829800298774536) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1204243) (lf 3408231) (lf 8191345257408394657840) (lf 1204243)) (node (lf 15906250925) (lf 92369580261406) (lf 15906250925) (lf 15906250925)) (node (lf 14698586323) (lf 1044933528968298504) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731804336) (lf 87970325725196) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 88520954912905) (lf 15436177510) (lf 17180917840) (lf 88520954912905)) (node (lf 12416622741) (lf 1966280) (lf 12416622741) (lf 12416622741)) (node (lf 123709890928797) (lf 84670381948954) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315186360) (lf 792711605111881742) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 17044242358287) (lf 864785695783780396) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953428125) (lf 9150611967044938924060) (lf 12953428125) (lf 12953428125)) (node (lf 13134604255219359170628) (lf 2023504) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70926889590849) (lf 8117360107336654782484) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1006706695) (lf 3326257) (lf 8560181050895361425440) (lf 1006706695)) (node (lf 11342766243) (lf 131956697751652) (lf 11342766243) (lf 11342766243)) (node (lf 127007083520135) (lf 9372062987713613070400) (lf 127007083520135) (lf 127007083520135)) (node (lf 132507057873125) (lf 999873890375827464) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 46732801187861) (lf 3539315) (lf 1071964470836330564) (lf 46732801187861)) (node (lf 97318524477583) (lf 126455112319016) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330671253) (lf 990890333708189708) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056419) (lf 891789697402585100) (lf 2056419) (lf 2056419))) (node (node (lf 87421711769747) (lf 131954482806808) (lf 129757136912476) (lf 87421711769747)) (node (lf 1564823) (lf 136354743648356) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 10738393120) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889607277) (lf 8117459183229922230286) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 105014032031887) (lf 1116999921649516590) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 8265006128515753967656) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 14899634270) (lf 15906676933) (lf 15906676933)) (node (lf 141304224555201) (lf 990873288056635412) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188972292462395396) (lf 3375425) (lf 8560280130087163756576) (lf 1188972292462395396)) (node (lf 10920940896786848227366) (lf 1144052853146370172) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127556839309448) (lf 139654084493438) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298226494919463764140) (lf 5682236762817187397644) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 810733705035423890) (lf 3408255) (lf 8781713136357328388164) (lf 810733705035423890)) (node (lf 35737416622121) (lf 98967723868206) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631447) (lf 98415820800014) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852433461) (lf 130851279847436) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521685) (lf 1116999920441557020) (lf 9445732885811436437596) (lf 51129505521685)) (node (lf 12953526453) (lf 1080987066072563736) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 1062947930162167856) (lf 70925010329681) (lf 70925010329681)) (node (lf 17249050845) (lf 129751902421006) (lf 17249050845) (lf 17249050845))) (node (node (lf 53330676293663) (lf 1116999922454822970) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 900815594528817196) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 1153043562411065438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 8781650059574266019860) (lf 3383707) (lf 3383707)))) (node (node (node (lf 147336437276676) (lf 3490133) (lf 8117459201921619902512) (lf 147336437276676)) (node (lf 128105521225897) (lf 92369446043676) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906480269) (lf 9372081019704308629600) (lf 15906480269) (lf 15906480269)) (node (lf 1144046262788374702) (lf 666609716033650700) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429708439) (lf 13087653934) (lf 8707854103567829532742) (lf 14429708439)) (node (lf 1080969475564880040) (lf 123157785346106) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846119067) (lf 1112496870032703508) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 8191020979543525720078) (lf 2040055) (lf 2040055))) (node (node (lf 10805813397) (lf 1144001176099864606) (lf 10805813397) (lf 10805813397)) (node (lf 12819325083) (lf 8264952078723155656732) (lf 12819325083) (lf 12819325083)) (node (lf 6913040483) (lf 990900781685899334) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824415) (lf 693635711844433940) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123708011454621) (lf 1144019867797536832) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 1144024268058640428) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608659625) (lf 6493920521460625080328) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277077) (lf 8117459189826991996954) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597579) (lf 3457321) (lf 8191147090228696973344) (lf 1597579)) (node (lf 15369412777) (lf 1135024766928781398) (lf 15369412777) (lf 15369412777)) (node (lf 1459221260487139332) (lf 131954818678848) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15906726115) (lf 882780299124572168) (lf 15906726115) (lf 15906726115))) (node (node (lf 10134659219) (lf 3309929) (lf 891820483728162884) (lf 10134659219)) (node (lf 1417357) (lf 123155906297886) (lf 1417357) (lf 1417357)) (node (lf 14698569875) (lf 806222408020246540) (lf 14698569875) (lf 14698569875)) (node (lf 1007735) (lf 7231916387398939181068) (lf 1007735) (lf 1007735))) (node (node (lf 6789122479188201341064) (lf 16644137080) (lf 1071977664975962192) (lf 6789122479188201341064)) (node (lf 16443154581) (lf 123159530176596) (lf 16443154581) (lf 16443154581)) (node (lf 8265136760400524181660) (lf 990890334647713818) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8523833403) (lf 8560081961807954444302) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550765582) (lf 131954482970668) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980025517) (lf 1117024659453181980) (lf 16980025517) (lf 16980025517)) (node (lf 15638241507) (lf 135804584968272) (lf 15638241507) (lf 15638241507)) (node (lf 141304359002353) (lf 107762072190996) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9597689991) (lf 3473717) (lf 999887084515360800) (lf 9597689991)) (node (lf 11745419427) (lf 131956831969382) (lf 11745419427) (lf 11745419427)) (node (lf 1035937878814244998) (lf 1117015866312949856) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057823949) (lf 122054918258696) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 83418980840616371454885892) (lf 3424633) (lf 127556503011396) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 139649252048936) (lf 131403519221903) (lf 131403519221903)) (node (lf 990909030104334484) (lf 1071955127001006092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1859763) (lf 8560181039900245147660) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 878288799225069596) (lf 129757271130206) (lf 8043492070650799079562)) (node (lf 2023575) (lf 17047617662) (lf 2023575) (lf 2023575)) (node (lf 122610245099679) (lf 1071955128343183392) (lf 122610245099679) (lf 122610245099679)) (node (lf 14020102025499227619436) (lf 8781541969884674048014) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 122608365592719) (lf 954870335466537012) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 1035937876733116456) (lf 8523341871) (lf 8523341871)) (node (lf 61029942616135) (lf 16577822828) (lf 61029942616135) (lf 61029942616135)) (node (lf 141303419248833) (lf 1071938082557263892) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 8781650066171335786528) (lf 110511187370119)) (node (lf 11342766217) (lf 94568200896536) (lf 11342766217) (lf 11342766217)) (node (lf 1679499) (lf 9150593983432754987092) (lf 1679499) (lf 1679499)) (node (lf 132507192090855) (lf 639588118269378572) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 954862087519273109) (lf 3539327) (lf 1044943972181082182) (lf 954862087519273109)) (node (lf 1369129474381414440) (lf 123156980039726) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1108007568553951382) (lf 990890333842407438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 8707854071681992327180) (lf 16712114357) (lf 16712114357))) (node (node (lf 10478164982626875817996) (lf 878300893987373086) (lf 9445804944504986124382) (lf 10478164982626875817996)) (node (lf 12953526441) (lf 8264898035527627112476) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 13154803780) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980484317) (lf 8560280120191559106574) (lf 16980484317) (lf 16980484317))) (node (node (lf 10625612834976808796184) (lf 954870336271843392) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862469153) (lf 1080962878158569516) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870067985174806694) (lf 6493884492663606050824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293449) (lf 87971265249306) (lf 3293449) (lf 3293449)))) (node (node (node (lf 112711552966797) (lf 3539287) (lf 11811815472) (lf 112711552966797)) (node (lf 3959808045) (lf 102265050841116) (lf 3959808045) (lf 3959808045)) (node (lf 909393) (lf 1135043461646352504) (lf 909393) (lf 909393)) (node (lf 141303419363565) (lf 9445399575458545303564) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 18143619768341) (lf 13087752250) (lf 8707863110767084290118) (lf 18143619768341)) (node (lf 417827) (lf 138550948364346) (lf 417827) (lf 417827)) (node (lf 53332555767837) (lf 135799618797588) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 84671925010446) (lf 2039929) (lf 2039929))) (node (node (lf 14832378013) (lf 864783496760524840) (lf 14832378013) (lf 14832378013)) (node (lf 12953542837) (lf 8265096193911231774748) (lf 12953542837) (lf 12953542837)) (node (lf 15772475619) (lf 1112511167039520838) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106302) (lf 6493974571253223391252) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8265006124671624773784) (lf 123158725681248) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953460897) (lf 8486511174787770613804) (lf 12953460897) (lf 12953460897)) (node (lf 136904835915977) (lf 8117233999950018412552) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490073) (lf 1044919782925271066) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 129752707727386) (lf 286725)) (node (lf 319523) (lf 138551888470140) (lf 319523) (lf 319523)) (node (lf 141300197695649) (lf 9150611975841031946284) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899593) (lf 7305604282303086018568) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3342685) (lf 1071953475720052784) (lf 1171471)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 909407) (lf 1112467182413004808) (lf 909407) (lf 909407)) (node (lf 141303419347177) (lf 693631313797922828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31338296188937) (lf 14228217940) (lf 8781713137456840015942) (lf 31338296188937)) (node (lf 1466515) (lf 136352327729216) (lf 1466515) (lf 1466515)) (node (lf 1567320846489067548) (lf 1071955127537877012) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141303956283577) (lf 87970459942926) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117288054694580748428) (lf 1026927928699289640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980074677) (lf 8412724189696705167388) (lf 16980074677) (lf 16980074677)) (node (lf 59930162520133) (lf 1071965574978715718) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841401) (lf 8117288049742616723476) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 872488965) (lf 3260715) (lf 8117450185926272122912) (lf 872488965)) (node (lf 125356406571170) (lf 1117015862219309152) (lf 125356406571170) (lf 125356406571170)) (node (lf 8412670172896167502018) (lf 9150593972437638709312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 3309933) (lf 8707755023276515573828) (lf 14161240211)) (node (lf 4228259887) (lf 139648580960286) (lf 4228259887) (lf 4228259887)) (node (lf 51132995510293) (lf 1112485874379390988) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 8191147079233580695564) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635262088) (lf 17047249022) (lf 1062977062656868432) (lf 828750302635262088)) (node (lf 1515687) (lf 125359358771296) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 1112485875721568288) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 8117450176030667472910) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357582479) (lf 864786795295408174) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135012671697354908) (lf 1080987066475216926) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 130307766132933) (lf 130853897093200) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358904033) (lf 891794095449096212) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 120957017227296) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 136355549569144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 1117018065336205412) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 8781641045777941495816) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626131) (lf 3219847) (lf 8781641078763290329156) (lf 99516339626131)) (node (lf 1071953480082833550) (lf 116559775957036) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1761367) (lf 806241099852414990) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 1044912086343876620) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236565) (lf 109961632899100) (lf 140753058660456) (lf 18143888236565)) (node (lf 8120639541) (lf 1080956279746527256) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621479582) (lf 98418102501424) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139105067180253) (lf 1044913185855504398) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140627843072142) (lf 1144021519816441908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 9150593959243499175976) (lf 17114341567) (lf 17114341567)) (node (lf 128108608643271) (lf 17181892736) (lf 128108608643271) (lf 128108608643271)) (node (lf 9482770504547611443392) (lf 129752305074196) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 109962438189190) (lf 3293509) (lf 107763951239216) (lf 109962438189190)) (node (lf 12416589993) (lf 13423018008) (lf 12416589993) (lf 12416589993)) (node (lf 1925259) (lf 9298185957018279116896) (lf 1925259) (lf 1925259)) (node (lf 140203907735727) (lf 8781289767206029213708) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893331) (lf 10604339230) (lf 122059079008326) (lf 10268893331)) (node (lf 132503030833321) (lf 138550143057966) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832853203) (lf 1153019920428040206) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 8781713105571002810380) (lf 16443547829) (lf 16443547829))) (node (node (lf 86322065875085) (lf 1008893187278503966) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622809) (lf 6420241642551826022428) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 108857020432435) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747966) (lf 8781650056275731136526) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 106113677910173) (lf 1035935129564659776) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 9150449846254446313516) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500738601) (lf 7231763262812585050120) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260685) (lf 8191147086930162090010) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1161947396767268868) (lf 3490079) (lf 9445723842328297963546) (lf 1161947396767268868)) (node (lf 11611218083) (lf 131955624009812) (lf 11611218083) (lf 11611218083)) (node (lf 1630403) (lf 9372062976718496792620) (lf 1630403) (lf 1630403)) (node (lf 132506789159081) (lf 7231844327605877866504) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95667109314694) (lf 3391845) (lf 129754184122416) (lf 95667109314694)) (node (lf 59926672416781) (lf 136349911810076) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 1112497968739041288) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 6493974566855176880140) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88520954929301) (lf 15033983072) (lf 15570108496) (lf 88520954929301)) (node (lf 1387172460461703188) (lf 15034024032) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 121510733455517) (lf 891811142845382682) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445854497302812360888) (lf 9445453619753585475598) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18144022421519) (lf 1144021519011135528) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953493677) (lf 9371954881531346681884) (lf 12953493677) (lf 12953493677)) (node (lf 107598678076773038304280644) (lf 655411) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023808577) (lf 7305703368091958116372) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 9445615759235775758368) (lf 4630618117)) (node (lf 3154452519) (lf 1144037459983581280) (lf 3154452519) (lf 3154452519)) (node (lf 1026937276964839618) (lf 1135039060378615872) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 200119438647340) (lf 8781541966586139164680) (lf 200119438647340) (lf 200119438647340))) (node (node (lf 29139004497941) (lf 3359091) (lf 990899676335702084) (lf 29139004497941)) (node (lf 61026184060943) (lf 13423149096) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330785941) (lf 135799081926668) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023651) (lf 8117450174931155845132) (lf 2023651) (lf 2023651))) (node (node (lf 1270031589472165906) (lf 878307490654584856) (lf 1153052355081388112) (lf 1270031589472165906)) (node (lf 1466535) (lf 138553498501216) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 135800424103968) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 8781532962685419290638) (lf 16846119099) (lf 16846119099))) (node (node (lf 122608365609119) (lf 1026927929101942830) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 1080958479843557416) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 14764703795) (lf 15638241477) (lf 15638241477)) (node (lf 141304224751809) (lf 8781541973183208931348) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 130852622024736) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 1135043458626453624) (lf 57728186064937) (lf 57728186064937)) (node (lf 1044945627757707400) (lf 1117019164847833190) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167084) (lf 9445732839631948070920) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525703317) (lf 3539325) (lf 8781650085962545086532) (lf 117108525703317)) (node (lf 1450033) (lf 136350985551916) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 891811142040076302) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 122055186694156) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069845) (lf 1008892087766876188) (lf 8560289170271767347292) (lf 51129237069845)) (node (lf 3825541145) (lf 9371720692151699734552) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051153) (lf 990890336124108848) (lf 53332690051153) (lf 53332690051153)) (node (lf 17249050869) (lf 120955809267726) (lf 17249050869) (lf 17249050869))) (node (node (lf 35736342749213) (lf 1008913531397734458) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 1117024660258488360) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 1071977665580089436) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 8560280123490093989908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171595) (lf 3293521) (lf 8781532981377116962864) (lf 1171595)) (node (lf 15637881001) (lf 138548666662936) (lf 15637881001) (lf 15637881001)) (node (lf 13758931085) (lf 1144046261780856928) (lf 13758931085) (lf 13758931085)) (node (lf 140203773452463) (lf 6493920523659648335884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 11543863340) (lf 140750776959046) (lf 10671546515)) (node (lf 8855301943827497320616) (lf 123157382692916) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846151899) (lf 882786895388893204) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 666610815545278478) (lf 1040503) (lf 1040503))) (node (node (lf 121506572230797) (lf 1116999920575774750) (lf 121506572230797) (lf 121506572230797)) (node (lf 8254906427) (lf 9150359765465805717532) (lf 8254906427) (lf 8254906427)) (node (lf 1153045214564941984) (lf 13289021510) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887647) (lf 5903651739295679725588) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454623) (lf 1116999922857476160) (lf 123708011454623) (lf 123708011454623)) (node (lf 17248559295) (lf 1035937877001551916) (lf 17248559295) (lf 17248559295)) (node (lf 132506789404901) (lf 8190993954647226564616) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211535) (lf 8781532969282489057306) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3326241) (lf 792721500716531744) (lf 1597575)) (node (lf 15369412771) (lf 1008923977362178134) (lf 15369412771) (lf 15369412771)) (node (lf 178127595274309) (lf 1080987067951611956) (lf 178127595274309) (lf 178127595274309)) (node (lf 8855486620552901755048) (lf 96766150443016) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3424615) (lf 8560280138883256778800) (lf 1543675923)) (node (lf 11879686285) (lf 95668115193886) (lf 11879686285) (lf 11879686285)) (node (lf 14295916691) (lf 1112516660436992008) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597586608) (lf 8117288045344570212364) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 101715631349909) (lf 15436636262) (lf 999920069864292432) (lf 101715631349909)) (node (lf 16443187381) (lf 16644636792) (lf 16443187381) (lf 16443187381)) (node (lf 139103322218653) (lf 135800021450778) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 96766553096206) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915351) (lf 878307491996762156) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980123821) (lf 9298185919634883772444) (lf 16980123821) (lf 16980123821)) (node (lf 13134604257418583777348) (lf 120958292295760) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70926889394241) (lf 8560081965106489327636) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543577607) (lf 3375413) (lf 9445624766435030515744) (lf 1543577607)) (node (lf 11745435815) (lf 1117018065000661092) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044231) (lf 9372081002112122585152) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091627) (lf 1044909887320621064) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 1153029265336959044) (lf 83417800140907063963435012)) (node (lf 131403519221927) (lf 16107503656) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206549) (lf 1112511163147206668) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056403) (lf 108861046964236) (lf 2056403) (lf 2056403))) (node (node (lf 102815008792731) (lf 1116999920173121560) (lf 130856648556636) (lf 102815008792731)) (node (lf 2023615) (lf 16108011622) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 16577200160) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727732019293) (lf 8191246159524894654478) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218076303) (lf 1135014320159031342) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 9150449844055423057960) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 16577708126) (lf 16443547845) (lf 16443547845)) (node (lf 141303956250849) (lf 999880487445594132) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1188972293469052934) (lf 3408193) (lf 8707854082677108604960) (lf 1188972293469052934)) (node (lf 10920940896786378440712) (lf 1144052856904466556) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679555) (lf 1080981572540874836) (lf 1679555) (lf 1679555)) (node (lf 9298240007367613317292) (lf 5903597691702104670220) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954848893111279762) (lf 3441023) (lf 13288210502) (lf 954848893111279762)) (node (lf 35737416605737) (lf 102266258800686) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211661586583) (lf 135799216144398) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 140746884644876) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521677) (lf 1135014318951071772) (lf 9445777921807710224476) (lf 51129505521677)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 53332689952801) (lf 891820490371940420) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664527069) (lf 130851414065166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342732825) (lf 1135009370007896122) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356162593) (lf 7822203208151649861676) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394278) (lf 1153057309192093790) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211529) (lf 9445732846229017837588) (lf 3211529) (lf 3211529)))) (node (node (node (lf 147337511018500) (lf 3359063) (lf 8191246178216592326704) (lf 147337511018500)) (node (lf 128104984289417) (lf 94568469331996) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472097415308) (lf 1080990369707769956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1144046262788341934) (lf 81373255860236) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14429642887) (lf 12080734260) (lf 8781641079862801956934) (lf 14429642887)) (node (lf 1080969475564863656) (lf 125356808634426) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9224371956933029675162) (lf 891811142442729492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 6493947546356924235790) (lf 2089207) (lf 2089207))) (node (node (lf 121506840682645) (lf 774711504212951080) (lf 121506840682645) (lf 121506840682645)) (node (lf 16845889723) (lf 8265006121918684200988) (lf 16845889723) (lf 16845889723)) (node (lf 15504023779) (lf 990900777659367494) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824383) (lf 84672327663636) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123708011454617) (lf 1144021520621748288) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953526449) (lf 1080980470344876076) (lf 12953526449) (lf 12953526449)) (node (lf 136905372803303) (lf 7305577260705321746440) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 8191246166121964421146) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335443) (lf 3522857) (lf 8781442900588476366880) (lf 1335443)) (node (lf 15369412781) (lf 1026943873429831776) (lf 15369412781) (lf 15369412781)) (node (lf 117111747322053) (lf 1117002671636545600) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846266603) (lf 107761266884616) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3178861) (lf 108864805060676) (lf 10403094675)) (node (lf 1941677) (lf 125354929586206) (lf 1941677) (lf 1941677)) (node (lf 8043744303020015894674) (lf 806225706555179020) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 7305703363693911605260) (lf 1007715) (lf 1007715))) (node (node (lf 720660063086346376) (lf 16644595832) (lf 1153042459476590672) (lf 720660063086346376)) (node (lf 16443154581) (lf 138552693194836) (lf 16443154581) (lf 16443154581)) (node (lf 9298167940976811344028) (lf 1112511164086730778) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114833147) (lf 8707655914397899292686) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615255) (lf 1116999921515298860) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980025501) (lf 1135039057962696732) (lf 16980025501) (lf 16980025501)) (node (lf 130307497681093) (lf 127555362160720) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002337) (lf 8117450179329202356244) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10134560903) (lf 3506485) (lf 1044923081460154400) (lf 10134560903)) (node (lf 15503515811) (lf 1117019164512288870) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 1135030264822464608) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823917) (lf 129751499767816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 129755526299716) (lf 83418980840616371656237060)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 1153019920293822476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1728691) (lf 9445624755439914237964) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 756690508633669660) (lf 130856782774366) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 138555109113976) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 1071944680231256096) (lf 140202699612319) (lf 140202699612319)) (node (lf 14020102025499227619420) (lf 9445624756539425865742) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7010483411371519295630) (lf 1008905281906409524) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 131954818482216) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798886) (lf 15972810803) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9482770506747171700960) (lf 1153002877057892372) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 110512261111943) (lf 3178821) (lf 9445732852826087604256) (lf 110512261111943)) (node (lf 15637749927) (lf 95667712540696) (lf 15637749927) (lf 15637749927)) (node (lf 1794243) (lf 9298167936022699835476) (lf 1794243) (lf 1794243)) (node (lf 140203907735787) (lf 78074720927756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 10201686040) (lf 1062958370958999622) (lf 1237015)) (node (lf 132503030849709) (lf 125356003328046) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108003719927611542) (lf 999897533097164814) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 9445723834631716569100) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521223397525) (lf 837756401438113822) (lf 8781713156148537688168) (lf 88521223397525)) (node (lf 12953526425) (lf 8412471988117571960860) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313249) (lf 16577495108) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345131228) (lf 8707854072781503954958) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10625756950164884652056) (lf 963877535526600768) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806208975238511067168) (lf 900822191598682156) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 8117288053041151606810) (lf 3326217) (lf 3326217)))) (node (node (node (lf 94568470126730) (lf 3178845) (lf 990888681219424304) (lf 94568470126730)) (node (lf 3959791651) (lf 105563585773596) (lf 3959791651) (lf 3959791651)) (node (lf 663567) (lf 1144050660901109880) (lf 663567) (lf 663567)) (node (lf 132507192107185) (lf 5903651734897633214476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13745439023113) (lf 12886040640) (lf 8781650087062056714310) (lf 13745439023113)) (node (lf 417811) (lf 13423345728) (lf 417811) (lf 417811)) (node (lf 68725987057693) (lf 9932529684) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710259515496) (lf 6493974567954688507918) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537312397) (lf 878307491728326696) (lf 10537312397) (lf 10537312397)) (node (lf 12953542829) (lf 8412670146501176623132) (lf 12953542829) (lf 12953542829)) (node (lf 15504007331) (lf 1044943977214443590) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099733975230) (lf 7231844334202947633172) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1008911880453079196) (lf 125357748936804) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17248559281) (lf 1080987067414741036) (lf 17248559281) (lf 17248559281)) (node (lf 136904835915945) (lf 8191020976244990836744) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522841) (lf 1062934181703188506) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155655) (lf 3326235) (lf 130852219371546) (lf 155655)) (node (lf 811043) (lf 139651400097918) (lf 811043) (lf 811043)) (node (lf 141300197630113) (lf 1117024660526923820) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899561) (lf 84671522357256) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1215997190170861574) (lf 3318163) (lf 120958090969136) (lf 1215997190170861574)) (node (lf 3288702989) (lf 125354795368476) (lf 3288702989) (lf 3288702989)) (node (lf 778255) (lf 806232303356608520) (lf 778255) (lf 778255)) (node (lf 132507057856689) (lf 84671790792716) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330428900450345598996) (lf 14228676692) (lf 9445804931310846591046) (lf 10330428900450345598996)) (node (lf 1482805) (lf 138551351017536) (lf 1482805) (lf 1482805)) (node (lf 1567320846287667228) (lf 1153019920830693396) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 136905641238713) (lf 8191075022739054264334) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1302559) (lf 131954482937896) (lf 1302559) (lf 1302559)) (node (lf 12550774941) (lf 1080987066340999196) (lf 12550774941) (lf 12550774941)) (node (lf 64328745951333) (lf 1112519963132674118) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023841377) (lf 8560009907512451268628) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 8191237162221244547104) (lf 1409359877)) (node (lf 125356406571176) (lf 1117015865977405536) (lf 125356406571176) (lf 125356406571176)) (node (lf 954875284611965122) (lf 9298167925027583557696) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 68726792429613) (lf 8117459179931387346952) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 8781541999571487998020) (lf 7748434236364146507923)) (node (lf 3288719375) (lf 95668786282536) (lf 3288719375) (lf 3288719375)) (node (lf 12544308438262509879364) (lf 891811141905858572) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 7305793435686459179020) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 878287699444989976) (lf 1071984262045827152) (lf 1269787)) (node (lf 1515671) (lf 126458870415456) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 891811143248035872) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816731) (lf 8191237152325639897102) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326807) (lf 878307492130979886) (lf 122606352326807) (lf 122606352326807)) (node (lf 1135012671697289372) (lf 900814494748737576) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15906709733) (lf 135805658841168) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904001) (lf 108861583835156) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 122056528871456) (lf 13355835527)) (node (lf 1384489) (lf 138554572824700) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 1135032463845720164) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 9445723832432693313544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670547) (lf 3375485) (lf 9445723865418042146884) (lf 117108525670547)) (node (lf 1071961176731410574) (lf 117659287601196) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232641470535) (lf 882783596854009870) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131061) (lf 1062926485121794060) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236557) (lf 109964250284060) (lf 130857722298476) (lf 18143888236557)) (node (lf 4362543145) (lf 900814493674995736) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621446814) (lf 135801497845808) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16980599021) (lf 1062927584633421838) (lf 16980599021) (lf 16980599021))) (node (node (lf 8191210140077751713934) (lf 864793392365174842) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 9298167911833444024360) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 1044956066809086003) (lf 131407277777095) (lf 131407277777095)) (node (lf 9482761497348356702400) (lf 130851816718356) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 900812294652502150) (lf 3342661) (lf 8117450194722365145136) (lf 900812294652502150)) (node (lf 11879653513) (lf 116558433779736) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173263921290) (lf 1080990369439334496) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 140203773485287) (lf 9445372553860781031436) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671562903) (lf 13087522846) (lf 127556637229126) (lf 10671562903)) (node (lf 132504104607917) (lf 139649654702126) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846135515) (lf 1153057303823384590) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 6493920524759159963662) (lf 16443416757) (lf 16443416757))) (node (node (lf 10537361557) (lf 131951999672350) (lf 10537361557) (lf 10537361557)) (node (lf 9150449853405299277976) (lf 6641602571436743295004) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474209) (lf 108863664291910) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634616894) (lf 9445732842930482954254) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123705863954589) (lf 131954281373760) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806492703664302850080) (lf 9298023798844391161900) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1621361843598311524) (lf 7305550239107557474312) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3293453) (lf 7305793443383040573466) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3178785) (lf 8781650062872800903194) (lf 1138823)) (node (lf 12148088995) (lf 1117009268907638868) (lf 12148088995) (lf 12148088995)) (node (lf 1728707) (lf 9372080991117006307372) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 87970057289736) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95668115988618) (lf 3457381) (lf 130853695766576) (lf 95668115988618)) (node (lf 1450157) (lf 138548935098396) (lf 1450157) (lf 1450157)) (node (lf 5839167571) (lf 98415418146824) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 7231844329804901122060) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84122774184073) (lf 15301959780) (lf 15838576720) (lf 84122774184073)) (node (lf 1515701) (lf 15302459492) (lf 1515701) (lf 1515701)) (node (lf 123709890928845) (lf 1112497969947000858) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153058410315284664) (lf 7231916388498450808846) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 34636831121423) (lf 783720902490964012) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953493661) (lf 8486529180390187106332) (lf 12953493661) (lf 12953493661)) (node (lf 13134604257418583777378) (lf 1466448) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023611969) (lf 792714903646765076) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 891800692518862880) (lf 4630683653)) (node (lf 6912548903) (lf 1144037463741677664) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 1144046259633373248) (lf 1630279) (lf 1630279)) (node (lf 1639378441399468076) (lf 9127460872) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 46731190542357) (lf 3391859) (lf 999906875724660804) (lf 46731190542357)) (node (lf 7449468943) (lf 123156577386536) (lf 7449468943) (lf 7449468943)) (node (lf 117112149942421) (lf 12013633548) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 8191237151226128269324) (lf 2023635) (lf 2023635))) (node (node (lf 1270046982769180699) (lf 109964250251288) (lf 122060555403356) (lf 1270046982769180699)) (node (lf 1466519) (lf 139653010145376) (lf 1466519) (lf 1466519)) (node (lf 123710025195735) (lf 10737836064) (lf 123710025195735) (lf 123710025195735)) (node (lf 9372081034554964132026) (lf 891790796914212878) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87421577519247) (lf 1035935128356700206) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 8264925063722461151272) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079493) (lf 14765416540) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224686305) (lf 9445624759837960749076) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1122313) (lf 3506491) (lf 140748226822176) (lf 1122313)) (node (lf 57727649128457) (lf 1144050654123114616) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044945627757707400) (lf 136355549610104) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855504637150434525356) (lf 8781713103371979554824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136316053) (lf 3359103) (lf 9445732872617296904260) (lf 117110136316053)) (node (lf 26941189365801) (lf 138550008840236) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248573974) (lf 891790799531458574) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852564565) (lf 127552744914956) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069837) (lf 1008913529384468508) (lf 8707863122861712195676) (lf 51129237069837)) (node (lf 8120639529) (lf 9150395792063801491480) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329693) (lf 1112510066051481648) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653533) (lf 122055320911886) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 35736342749209) (lf 131954483085370) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325167) (lf 9298275998224501112872) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526567) (lf 1153042462899437660) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 8707854076080038838292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1269899) (lf 3342673) (lf 891809488611885104) (lf 1269899)) (node (lf 15637749897) (lf 139648178307096) (lf 15637749897) (lf 15637749897)) (node (lf 15906611405) (lf 9298276029010826690656) (lf 15906611405) (lf 15906611405)) (node (lf 1144046262788374758) (lf 7231790286609372577804) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14429642899) (lf 13087637548) (lf 8191345269503022563398) (lf 14429642899)) (node (lf 1080961229026328744) (lf 16107601972) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14967070875) (lf 882803943187972116) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 81373390077966) (lf 974951) (lf 974951))) (node (node (lf 14832345243) (lf 1134993976845107230) (lf 14832345243) (lf 14832345243)) (node (lf 8254873627) (lf 8264925057125391384604) (lf 8254873627) (lf 8254873627)) (node (lf 140752589668512) (lf 16577511494) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358887615) (lf 7231817312605183361044) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 106113677893785) (lf 1135012668542779456) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691323553) (lf 131954818514988) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835916005) (lf 8781289765007005958152) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195157) (lf 891797393983979546) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3375401) (lf 96767761055776) (lf 1204363)) (node (lf 12148121769) (lf 131955758227542) (lf 12148121769) (lf 12148121769)) (node (lf 178126521409540) (lf 8265096210403906191418) (lf 178126521409540) (lf 178126521409540)) (node (lf 9150666052578913616040) (lf 8117360100739585015816) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1812111379) (lf 3457383) (lf 9445723854422925869104) (lf 1812111379)) (node (lf 15906250925) (lf 13423067166) (lf 15906250925) (lf 15906250925)) (node (lf 14698602707) (lf 1062947927477813256) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 8191075021639542636556) (lf 1007733) (lf 1007733))) (node (node (lf 101715094446217) (lf 1966219) (lf 1044956066809086032) (lf 101715094446217)) (node (lf 1482901) (lf 16913072252) (lf 1482901) (lf 1482901)) (node (lf 139103053717661) (lf 12013748250) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523849851) (lf 8117360104038119899150) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915343) (lf 1008900883859898412) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980123805) (lf 1080990364875931676) (lf 16980123805) (lf 16980123805)) (node (lf 130307766132963) (lf 135804450734160) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926620958785) (lf 7305793440084505690132) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 10738073632) (lf 2617319431)) (node (lf 11342766215) (lf 1135032463510175844) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575462789314) (lf 131955758268502) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127639781) (lf 1071931485487497224) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 120959433146436) (lf 83418980732527781374738436)) (node (lf 105015240155279) (lf 136350717116456) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704470204565) (lf 1062947927746248716) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056371) (lf 8117459182130410602508) (lf 2056371) (lf 2056371))) (node (node (lf 102814874558611) (lf 1135014318682636312) (lf 140752253354076) (lf 102814874558611)) (node (lf 1368215) (lf 16644964472) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 1044933530578911264) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 8560181040999756775438) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592731) (lf 878307492533633076) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 9371810772940340330536) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041039229124) (lf 15570722920) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141303956250817) (lf 1044916484390387732) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1188972293469052932) (lf 3440961) (lf 9445723845626832846880) (lf 1188972293469052932)) (node (lf 89464347826477860678582280) (lf 85772107743256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794253) (lf 8412724220483030745172) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 6493893502061884063756) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813074) (lf 3473791) (lf 990900775847329862) (lf 954862087250813074)) (node (lf 1369121227842879528) (lf 105564793733166) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 122609976533143) (lf 12013649934) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 8191345237617185357836) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237020685) (lf 783713205909569566) (lf 9445777922907221852254) (lf 51129237020685)) (node (lf 12416622745) (lf 8264852999531353325596) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329633) (lf 1112497972765573188) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980549869) (lf 140747018862606) (lf 16980549869) (lf 16980549869))) (node (node (lf 53330676293661) (lf 1135014320964337722) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862583857) (lf 1080959579623637036) (lf 70922862583857) (lf 70922862583857)) (node (lf 9076843046387410583718) (lf 1153052358504087662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227913) (lf 9445777882225291624468) (lf 3227913) (lf 3227913)))) (node (node (node (lf 147337511141389) (lf 3408215) (lf 8560181059691454447664) (lf 147337511141389)) (node (lf 128105521160329) (lf 95667980976156) (lf 128105521160329) (lf 128105521160329)) (node (lf 663623) (lf 1117024664285020260) (lf 663623) (lf 663623)) (node (lf 1144045712696983726) (lf 8117234002149041668108) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7895918115861830975622) (lf 13087703092) (lf 9445723866517553774662) (lf 7895918115861830975622)) (node (lf 434227) (lf 16107651130) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 1112497969544347668) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 7305604285601620901902) (lf 2023655) (lf 2023655))) (node (node (lf 10805813389) (lf 783718703467708456) (lf 10805813389) (lf 10805813389)) (node (lf 16845856923) (lf 1080969474154692636) (lf 16845856923) (lf 16845856923)) (node (lf 15772459235) (lf 1112510067527876678) (lf 15772459235) (lf 15772459235)) (node (lf 140203773386943) (lf 8117261028144852451348) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 864779649745649816) (lf 116561655914580) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953526433) (lf 1080981569856520236) (lf 12953526433) (lf 12953526433)) (node (lf 132506789404873) (lf 666607517010395144) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375385) (lf 10335420442) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 7305793446681575456800) (lf 1597587)) (node (lf 98967590600866) (lf 1035951072684589152) (lf 98967590600866) (lf 98967590600866)) (node (lf 125907840344261) (lf 8265096213702441074752) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943843) (lf 8707745983091911983112) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161191059) (lf 3195245) (lf 8117459212916736180292) (lf 14161191059)) (node (lf 15906218125) (lf 16107421726) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 806229005090111500) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 792710505600253964) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635278484) (lf 16912572540) (lf 1044957166320730192) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 123159664394326) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 1071955127940530202) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599019) (lf 7305793436785970806798) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357615247) (lf 1135014320024813612) (lf 88521357615247) (lf 88521357615247)) (node (lf 16979959965) (lf 1144046257217454108) (lf 16979959965) (lf 16979959965)) (node (lf 15906676963) (lf 135805256138832) (lf 15906676963) (lf 15906676963)) (node (lf 141304359002305) (lf 8560172037099036901396) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 1062937480238071840) (lf 11208302727)) (node (lf 11745419399) (lf 1135033563021803622) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 1144037464077221984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091597) (lf 130851011411976) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86321931657363) (lf 3473785) (lf 130855037943876) (lf 86321931657363)) (node (lf 131404458745999) (lf 98967589650476) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098995421161226388) (lf 806225706689396750) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056518695862450) (lf 9395896332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618171440365453450) (lf 774704907143184412) (lf 140752387571806) (lf 8043618171440365453450)) (node (lf 1515577) (lf 139654620758136) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 882803945067020336) (lf 140202699579551) (lf 140202699579551)) (node (lf 14020102025499227553884) (lf 9530114062) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8191075032088930599054) (lf 131954483036212) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 1117002670025932840) (lf 12953575611) (lf 12953575611)) (node (lf 108203214755541699262988326) (lf 15973376110) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9482770506747171700928) (lf 120956211920916) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 8781695102167609573408) (lf 110512261243017)) (node (lf 97318121824393) (lf 98966247473176) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925315) (lf 9298185950421209350228) (lf 1925315) (lf 1925315)) (node (lf 132507192090799) (lf 8190993956846249820172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080579607) (lf 13087473688) (lf 1071965570347958342) (lf 2080579607)) (node (lf 106114751783081) (lf 126455514972206) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553853078) (lf 1112511163281424398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 8781650055176219508748) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521223397517) (lf 864777999202385950) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 8486258964412544385052) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 999906881429028932) (lf 70925010214945) (lf 70925010214945)) (node (lf 2089087) (lf 8781641049076476379150) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516225564) (lf 1008911878976176192) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11806492703664705568816) (lf 900825490133614636) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500755045) (lf 8190984947447971807240) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178765) (lf 8560009910810986151962) (lf 3178765) (lf 3178765)))) (node (node (node (lf 112160656171146) (lf 3195229) (lf 999895880608383024) (lf 112160656171146)) (node (lf 163830319906850) (lf 13423050780) (lf 163830319906850) (lf 163830319906850)) (node (lf 778311) (lf 1144052859924365436) (lf 778311) (lf 778311)) (node (lf 141303419363561) (lf 6493947545257412608012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18143619768329) (lf 13087801408) (lf 9445732873716808532038) (lf 18143619768329)) (node (lf 1482931) (lf 117660629778496) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 12013699092) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943288) (lf 7231844330904412749838) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572181645) (lf 109964250382376) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953542813) (lf 1080980469271134236) (lf 12953542813) (lf 12953542813)) (node (lf 8634112179769926238370) (lf 1112516664597741638) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881518900173848766) (lf 7305631310497920057364) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1008911880453079192) (lf 126457260564582) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17248559265) (lf 9150593961442522431532) (lf 17248559265) (lf 17248559265)) (node (lf 136905372803301) (lf 8781316786604770230280) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162395) (lf 120956614574106) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p40563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232c4258371252b051c0a48ea2a52701bc03680e7037a0eb40df85251246458c37687170ece214c948c8d1119d4a2e7f283d3039201bc035818707664a2c3c19269248a061405480cb019a23d448283410da64a3e185921507bd4a364658854a5173f940e485709fcb00649458fe50ac2424493487890f26245c491891b0dea0d948df870f0c1617fc36d82229fcb4a2c78cc8e51deb01bc0368ef51fca062478c4ef580de01b40c581911de94a2e0e4806f00da48e40df856121221e2449149eb838627aa944c6f306c61c32943c33308114a1604b812ca50701cc001812ca2c701bc03680e7019606f447a83c322c623f242fc8c510bd4a068ed8418a4ff0f0c2048327037949f6096927ba2f21f7a93cd27300e5474630791d0a4ef03cc93ac49109b949ce20b92718fd22144433526f879a0b0419b81bca45b01b4916485990b2216c466526d839201bc00d8019001e01b493581bf0a7e0f440de91c31216076446e526b91ca074c485526991ca073c46e5267917a20e2932c0b1061521264688848a4c70f3416052618a2a491292fc21b07414916470924511c93dbe0a78f6ea4bb17e492a4e01829e380292dc2d111e149661aa8278a4af23f448d878d1245495611c85d6a4a721541ee524d87824932900d20111c149462cb86bea49f02c47cf520b8de60d8c90548ad915a0c2a926c23505be0b02925c6f30c0e1c32924c6f3241548fe36e86390eb948de11a82c086131bac1a28308a4631bcc1b186d50c161c3290fc60b23f1290e1e7867093cf2884521879713cd473e90f91cea45f1bac36284cb0e0621d691f8874a30f094c18f9187102d487e9179230a403487c900483f879648da3e8c7d1107d0c2e17b830aa48f1bd438e8778a48b073447e521f815201bc035921f00de01ac0a8814502a63a22921c0ad12b1490637b85ed242d210618f8703108248fe46888b684af0d3c3758256a47b247c3c988fc903722ac40d523b88120c94160523980de01b429b81bea46f01bc91ac3010e520de2919c0b309f604a47bb523193e61e5c51648bb917a22ea917c78b0f1a277a916c6650589095e12b87032457206c45588bea45318f411143098e060c24910c8371171070e0e18a290f26277a0e1c7910f2e27ba0dfc1bf0666070a90fd21f02ae39f60a68e7ca40301bc03592012441489e0ee92258fc2231440852238fa22162910c06f00d64882901c14b1dad48069009202a44348047bb521f80de01ac74a8f8502963f7290ec5750b6d225e4558896a4371bcc36b9217064a1c328fcc6f30db60d6438648ada432041a3fcc8cb0ff11f4e3e988ad0d3d1fde8fc87f6a43320dc3fc52178aea175a90ac855106f232c41b52138e521df2908c7d310820c7a40cc857117a2062448c8d11121483e083831f230e1fda906c2410cc61762905c6d50e193db60aa8f6ca4131adc19e52078dea0f3c3be877f0d6e0ad419e520581ee0cf2901cf6d02aa39a2900c7fb1cd6052473b47fb829e051c7c247cf8f9e1fea8b8c30122e1419e18086f50e521afa527d06b0e6e419a525ca4b149e1e244f551718e5245c28ffc795149547f61c68222a3f70a2c31651f991a221d2163c71d0ef50b161628331058d47d68fa80b6a3ef082412251f590c61fce45487f2a3e7124425f51f189d204ea8f7c6f901d6124426d51ed8de61b5c8e251e98de647a28f5c31f230e214a8dec6f323792ede37b823d0afa1752092c6a30d6a12f208ec125064e04725dacbb717661e2c5da51e986c61b6438851e7985631ec3c48c7ca3cb05d4259851a80ff05e403f51e38dc616da8f0c36104f1477e0b8889b80d601fa201c123035a0cf21f8c40307e20cf22f4c8650bd21f363e6889aa3bb01ac14f84730101476e4508861916a2182267c6f1099d4766238817f00fd475e1af87128877103421d51d58de647428e9c06b08da02028e8c3630e25473e5278a250f1e27aa46bc35b06c207fa261c6f90cba119c24b85390e4e136c199877c897712ec35384c290531a8c35a84b88ed30a4404042b18dda0eec3b482b111ae22ac41451cd86c2472e0758122a3930c140769172a38f08e42ec51c586c61c428e1c0e701ca150c2318022a383033c25f51bf86ca1c4a8dec3650e2146ee036808ca37309042ba85d4a36f1b5c38551b581e614fc1e884db0d6a1df28d9c07523630b5c8d7c7e1118a20b28d6c06d01160234032806301e60f341b09172903f230c40f51ab8b1200a420c51a98b1218aa8d3c505234b1f948d1c8a91101209e3e68826a3431864233519f8226034a8cec4190f971f2c430519b89d61afa410c8c5104146662778466a32f00e40295195855209fa8c9c6d50e1d464613a8064a31f0d74204518d919622ba3e5c7cb0fc601d28c5c01300c9462618f8835230f2344420518584ce01928c1c10103b9460640f88c30fbd45fe1378064a2fb00b403a517587a21c748ba47eb91861faa8bdc111067945e646187fea2ef229444387e68997123c26551758dea14dc3ce877c817f02fc01151738dee08e419e517187960de28b7c211004545b6236842883df0d740f7811e98f31bd433685db8482176a5e6cc790bc22f328b5c2390ba945a61a0916785ee0c228b2c0eb09b5098613982610679458e1a083dea2c315cc2de515f841a008a37ec6eb0df92d3e1a08349169d) (q (ReplayFast.packedGroup 6 0x4a6e14691b2a53346ec3318b129b6711a423c8db3252b44bc2ad90469b6711e42368ecd24de49a49468047247244e422d91bb01160a8415d82bd211236d46d9913b13a20a348d98e3b08864a3e08c8062a51b11e493cc47d1e9d49be23b926b88f24392934c479248711ec89e51b3804a093c8d952398b8e110421d52238b260f84946888ca03f1f1c33287c0a037407c80d846b242619ec589501f88de11ac85b85592181406e2358479203642e2418c8871061406e237846b08ee11f42a5845908ae406c909867b0eda151433784311e3e427c0d5855b203d484e23d90bea3ff1db43de50c588f242e280dc46f08d611ec23e854b08ae150c2a0876d218a3cb42ad81ab205540660d585429fc722142814ea5805a49e2652d1372226153489f4a53a2e610ea525c277022e019a4f9c4690966109a4f5c02b02a201ca4eac06500c60d8408f49d1834a06a419e49c7845e45824b7c55b091525ae015807912cf45dc3154965910e22924afc46d010525661b08122925311842a1465d8cba119a41cc0ef09b51df637a83cb24251c3e37a877c87cf0d8c13c401b875a006c231845b00d6005c0a18fe312520f9c18883a501a620fc08a83651a4a49fc4f7851f212227cc47243e7994a1c3c1f3883912d625643da896692b3329441c896f0286118c22d851f13d6259241cc70f194a3f8c0a183ad0036118c22d806b13e6147c0fe8d2487cf1c3c6528fe3075a1bec4ac83e712be04a44f98839138d25663878ca51fc60eb44b7812913e6275441cc83f0f810f9e387878300360d2c1f38857117a20e437d8ca5125202a47f183ad0d820c2c4e8883f0f8227cc18b895893e7006c035806d13e63bf469281970ac2406a4f9c06d0aca159c4f9814f1e2e065c84949f380d601b472b81971d4927464948143075a4742387cca51fc60eb4848870f248604a44f7883f138e27543c989d093df292c52989ef0f0a27ca387c9290286005c379870f06361b6406c4a538f1a1e4c5294ca59fc632940359087029e3a824f5c4fd210d070e4f581c323fe2892692ce8d029e4062652c92902860eb400d846308b6147c29084b5194a158c2b085371a4a488c8484ca588b6118c0a18521125212d428f83ad00de01b40df8567212232940e3833507a2488a652d091075a0cec387924492533f8c0a183ad0036118c22d806b00da48e47468ca51cae39b40a68ea30a3e14842b185671d4a42440cb8929248949861938323038d24a6037806d0db21c3c193832306b2071c1b28928a48b48f448d524392be25bc3c9896aa4733f8c0a58f90a45b158c28f52238e1e495a8e8c31707493f8e0378fe09f27217c43449738fd2214443748db8de61c3a1d6c3ad00de25cc848891f11b607cc0f688e111ca0fdc1f58f9311f20c0441f837912461aac35187850e1e246a7c9c06f02523f8246dc91f12e642441d6846308b601bc035801712161e1c4918917107e48b447c88f123a2147c47084fd1d463f8c0a5827b11b63e4c47681e9071a034a8e8c39304f623b2494d2431251470e37991d0a32701d43f180530faf22d43eb516392361e4448547138de60d7c30487129e331bcc389497387fe0eb24aec2c1048219ba46dc8e511e223e4094827b11c20e4c47643ada02e006e00d891f11b60e5c1d648dba5320eb40e4916312ba25cc1d681c90f3e236c78c5163a38625ce00d891f25320eb40e487b312bb257447248db88c6151494a8540875b006c1d6891e8f57231444f43ada47207243d5927f12e6464c0e4806f00da118c0df854101e606f41e483ad0a4a49fc48588fd124623e40eb81d90dda1c6c47088dd0ece047c46d922322c5464e3c18ef5239d25ce00d891f0f5607244b9927f247211948c990910f5e19cc94d88f0a3271e0c92b8ef58de6464a4b9c06f00da49ba3d5d2390f5623f4848801b08c625cc77a854912461e3437c926912364a7c48f497392e625bc3c6896b0de64a7c93447aba472118c94e88fd24d21e0c00d81c900de01ac78c88e5248a247c2b083b3030a1eac05480cd0196246c48288f506961b149475239803607249359239123e1e740e492610ae14a7e1b29192a53701b494d529d8a8a3c6294dcf15055e423a94ac06f00da0f0c949c0f3037949b63059288a4d749b447e484b878a1e9c204401b9096242c935929500364a6c46e401b9e324a54935884b0392006c9494f19839201bc03681bf1e314a6e03681c900de074447283c3037a0e4c1bf833711da23e4160827b11e1006e1ae801b019a047a94ac84b0e62470e231845b11c2147c94a401b8036006400780eb23854a4e425890b0e62118c22d8519120a13e4843526b9096072448588fd0f2a49b493581d903ae49fc46e88e101ce4a4c08f484b90964a66037806d1e2a06247f0484b9096239291dc06d078248ea94ac06f00d64a5473f929782aa3f8a1b8c2f902520dc2945c2f906e1212e425928b11fa1eec48b528b8392212c4ae88fca4ff01bc0368fe5864e0c8c0de495d80de01b493f484b8392212c848878912ba48e4491495da5162392467c3af076a257441f897290971e0c9458fe5039201bc03688e5247206fc29289230dda1c5c42583b50ece2374467834911a2214c1ef484b92461c5c376806f039201b40df852500d6039c0de8323075a0f2408f88f925261d9c17c88e111a6) (ReplayFast.packedGroup 6 0x1c2a213c40b084d1dfe37a877e814f0c1405345d78dee175a2edc6f70bb5174e37b85d2a2d31b448b4516b8dee45aa2eac6f70ba9176637b85d8887b103421e4439881a10e22bfc4110afd10962058424885b102c216442b881610aa045c06d011502060358080a2cb1be48b244d98df21362270c6f909c1136e37c84da89bf1be426f52bd88164d8a358c6b1257927ce20589f2a4631ea491848cf8766233a8f6c60723d9476603591d8a2db102c8b6527d8296025c93e8078848b17441225369867a04549b3c31301a54d9642f87d4a6c711a425885b508594d1e2739346a6c30acc8fb45a985660cf22ccc5990b521afa9afc4690853102c2288428a6bb0a2c4b5501989c6158c80c535b857619c29a9c11326a54d662009355807a4d529abc3ef05720bca9aac03f06794d4e9a980d4a30f4ae4028834d230d4d4e0088060a6a310648ed862a80ff01ac238807e8fbb21443ee534f88d201ac03f534d80724ae28c6c31f0d3e4634421534b84da0cf2046c06d008a0af40465349835e0cf29a3c4e50d7d43f687e847f09024482462d3030cdd21fe43f88c51022077a13bc2770679211e18f885b108d20064628800a68b007406b534384de089a98dc06d09de06d498d53418faa1f8646287e0a67f103c233533d881610a28cbc025232d4b2e03792ca915327844fa878b13d9220644088a910c54c6e98d813aa6771c9c38751af804a093c03a8ca5a35e0b6a5e8c02519492f3e5e78bc70f162f4299cc32305854cde2c08222a66b00ec03053338d6618842eb8676a6632c24580878b16094cbe2ae8504a5270f34949532d8d7e4c0c2088466a657047c994c32505854c9e00e82209067214441953258262002c141532389221afa990c26b022e01828cbc24f232d22be457869ea63f004c110531d8026087a98dc01101152036444880ca63316043155317805a4c562c4919ca627039c4ea489f913e2314434527785420b623f7c46924ed015e05b87d500ab23143f7400180ae000402a531181f207fa940d1a90b124a0293bc40b24ee1462987c4b109564c0a93bc4b109564c1245ad2d90eda150437c92768fe322d43f8530d812e04c23ffc7ff11862172985c2350585203e3ff88c3101d48b6271922ca61300ec032530790de20564288814a60b4c0c23352758df249d2981c6210c3e1afa980c1ab2035023e036808ea5ff0fcc19e87090f8d4bf61118313067943f643890df090a4362438c47b08f243f23fcc7f910e14bee1278052a5f3007c233501b8aca406a97bc7770a894bd63b68672a3cb11a48f252f388221afa978c54f0a094bbe40f889ca5db045c19e52eb8226018a974c03b23754b9e24f80d68fd321443f452e58abe122a409c8a910254b8e41682d8a5c3231443f4895912a22f446a52df89d6137637c84dca5bb21a424552db89c6151296cc4e30eda15842a252d788fa3cc2966c06b25994b56205846d0b5a10a2969c06f013a47c2968c06d25994b3e01290c4a59b00ec04552cb813a13bc09d52c988e201b403f52c7804a01d2962c48b05b620c443652c38df21bd42a452c188ae4afe37c86f50a814af619686bb0ba94aa622c85c70d0219c294cc26b00cd17a62f484189b67190c31f83aa994b01cc3ef87e1118623143ff87d5025a001c02948a5914a329494c84691b66157c89b4db3a53211a4652847d1e9a36cc94c8469194a4af422d80472552411294ccca5257a11e423e92bf0abe42e494c80471e454a6622d902325524a6295fc8a521811c1e38386be994b4af4452847d0ab2156c27b8f57209e3294023845b25514af64528477257a156487652bd88ee4af484e52b9804a014a452cdb3114a4ae423b847b08fa4af42ad90eb08ae152c3b685451e6206ac81852bd88d24aee23b90e2a56b051c95a52b9914a4ade23b909ca56b27ac04b927c900b22a440252838ab644d2452c8a525054ace3418672a5074a0c23484711d554a0e6d9847d0a96115c941846d24263c8c3b68545035642dc958c55b20454a0e23d847d1cba3b2c2a584570ab63a4c76981ab20371db42a248a59b66406c23e88a525064a623a1c7430e9a1afa957c041088610ea956c2c10ced4a667a684691e454a0e2a58db320362294038845908ae011c941876d0a8a15040dc81bb25564a6423a913122664ab421d867708860a8415d8e392536421a94cc6f9008e11a43a992991ab64aac0238459087619dc22982bd067a0fe43e0836306ca0182956c047253310c494c52ab88b219fc2e3866ea50711ec6d9901b114a484c2349134914b01c423d847d0a9613dc2ad8475114a1cc427e845b2506011c045804708b2115c22a845b030e06ac0dc81bb036a34c469a904d20963f6c3b6828b110e150403b862b09a21f7c2c088c30ffe04bc09683690126025c39780231f06082c10483170d7e0cf425b87050dd14a0e22b8f551e0a3d4c3b683ff0a8a1f0c0c381a30d063bec78a828d00ee1f7c46187ff025e04b41b480971dde05cc8e848a588ae4aac3b68545030e4ab47828f5303463bec0a791fb110f227445288c3110e1ffc3f39282a55b06ac0da904b1fb6053c952c28b25494aae22d904d1eaa011c954c1ab0115431694e80749b67406c6d990c4a54f0a3c17552a58c5a45dc03b43f387e6101419e52a388aa116c950c3050606008a94ed1770c59))) (q (ReplayFast.packedGroup 6 0x167627684eb0b3952ce3d58810a9631a0c8ff5419888e5062a57c45113e552b696683cd25d152ae0dd92cca9530a2413f54a7854e09fa464c0410876232421c54a5801609fa0b6c47102da226aa51c4a527b252864409464a93f0d1437f549d866e0b0aa4dc86310ce1fcc3ee9497a92e02daa4cc51f0a361b7c38f86bea92f001c0285453812e514aa4ac72907961deaa49c3c9027d4f6601793d8a92306d4966548f911a1cea14cc299010152360c381dca917124425e459d8b3a16bc35f5313a626018aa44c5ad0445521e22189f2a90b218420b5481807616a412f9480a9070cf4a40c117266909de1318276a8ff1f844f5487da8a615448bc887ca8d700eca3594708b53022c2d491baa8fb127435f547b8fea2212a3cc307016951de15e82bf067951d62569408a8e700248ca547180764e0aa37c1b928db06ec19e546b811646ec08b810f0b530f342d4546980764612a33c49909b951962a88502a8c70a848dd546182d2027409f545f89a61272a2ec1870121516e04f945989a21272a2bc21500455156104833ca8a7062c09653e982a24fa4a1254518086011419e542f88d650baa27c45709e613c4a26d39108594d260d99348908712a44398842a8970a4c1135449a812119aa23c80f03b9511608b9354a887004c111544185160a0c8c08076a87f15242a1943d8eda15c2a1dc4d5093950e620691a0a86f043c19e543580960cf2a19c097016d50c608e8a64a33318640379198a85f16cc9e7542d8b664deaa15c4430966035406c80e728530d5c0915427a81601caa12c10100a10dbe1b5836f2319508e239829f0105508623982990105507e938938aa83b01cc3f987e490071fc440153fb8db64feaa0dc1971165506623585a52679505e037809d01a6083c011541581a61b9c06a541383564b42a08c08d281f2744968540d8b7210faa05d2710831502630e94078c361afaa00c46f280150169a386bf0c3a119a99fc06d0cf218642d3933ea807102c2358466a803193c329874f0d254ffe2ea86b909b54ff61238052a7b711ac9ed53718c3219e49b853fb86b2236a9fcc09f09394cfe2cd933ea7ef4b1c9a092b8a7eb067c04853f388d616742d78421268e148431b8466a7e313c435f53efa6d60aec04681a9034a2744130840105e54fb644988450b1d4cfe237864b0eaa1d149a3933f0d7d4f9e9f39196a7d7052c94253e9a68201ca9e7c61905264f3a9f3d341258d4f960ab84a51d494f8e3f187d700a14f8625280b6a737061c9cd474b8e961afa9efc74f0c954f76235844327b716cc99e53d9894a105a9abc29326ad4f5e2d9842c8f030f2c3948780a4a3168c92853d58aea17529e9c08b00860cf29e8c49109b54f3e33e864ea6b3186433c864ea6af19f413382ef26ae0bd415a935922f704648bd53cd89ae03da9e5c7e900e54f2634393c78b4e193a9e2c46b0b5e194c36f842ca7634ec49dc53c38eda4aaa9e0c29100f94efe1378060a77b110c0208062a73f19fc80d876d273d4eee3b68540a773025c0a6812ca76f03b40788022a76b1cc431753b38e6e18c29d8c7ff27154ebe2e38436a75b010401153ab8e6e18b29d4d1ef08714c461e99310a74f4d9420c487d90fa140a9d2d35500c14e8e13482f4a74311b444d539f88c219ba2cdc20b0b354e76023939b854202429ccc20900454e5e25786bea72b101c34182f2a727055c0158078a4fb057493e53918b4216d435f538f8ba247da9c6c4ef203547ae8f583e0a717129420d53898eda1f0a9c3c11104bd4e16020844300c94e0e1338060a703027409d537f804a01ca9bec60105e94dee23484b308594de615d91baa6ef09841795375834e0cf29b9c44113e54dc62e38670a6b34d64030536f851a4b1a9b6c10d022a0cf22cdc59b0b8615fa9b5c2bb011d4cce0238090a4fb027406a51c1854e0a028d6c01d01a5461e2b192daa2c3171c21d50fd808e48e212fc25f04e20cf24e3c04701152346234933c919700948c3440381ce100a464c03b2359230e3559332917b00b48ce48b3805649f2458c28d259d0c26363830891571bbc4e347fb82961fea444c6e723811da603587688ecf1bbc8b045bf8dde16fa2e0c6ef0b8116f637785bc89971bc426547018dd61c0237fc6eb0dfd1c0e3758702899b1bc426646ed8dda1d9a3b1c6ed0ec51d96376876490e3177c627430d85ee0c3242dd0fd10a311dc438481d90b620723fec85b0ff90c7e45e831e900f214440347f590a21fd243cc88910f121ce444887290132224404488f9156223a457c8cb115d223646588c8908b232c446480b91a2202a006c8c300191a7e459869e908722c434f431f908a0c7a3e4c843063d00363e4800ca6c701bc03681bea53f16240149350a4bb1bcc94f495f80d6257a389c7b70e25495637b9254a4971bdc92e4839893220e2163c6f5058d486e1b1924aa41b1bdc90645ef8bde486a90bc6f7242d47c603791f0a36b1bd48da51bf8de646fa8dbc6f3236d475e37991d6a38b1bcc8e251b98dee46e28e3c6f7238d04f6037813c827301bc09c413f80de04fa0a0c06f028110fe206843e886f103421b409180da02423bcc6f50ef12d3e1a58b4e86f30c041bc47818dea1e023bdc6f50ef504ee037813a893b103c24e408380d6020a03ec06b00f91c4637987108e1b1bcc386470b8de6) (q (ReplayFast.packedGroup 6 0x495c8045665a4ae3f229f1c03327c601d2a0ec3172839598e0a5814f1f7d598614388ecacaf595c782818b1e9d595e0cb8189208d507618380f92cae01aca0e965f88fa3afab2ec39d11c1507618380f92cae01bca0e847d1fed596e3ad8650acb3236c922541d860e03e4b2b941d08fa3ec2b2bc06f00d601b47778e5d1df6507601580970296507405a5655851601e2b29c14d1d0d56de206840f2b6d5946486890b0045553e008808aa6270f3403180652a9e4c4c08b82350679593e032954f04ed593636c91bcac971dc40d68544ac930ccc26d5647962a46fc8ea8068ac8b0d8419e5643a38646fc030564182aa01dab1fc30f04d6087ab1ec2d7068e0b62b1dc183113556ce2c695b30dfd58e6031860d00c158de2e591f6ac6b1d6435f563389d61502adfc0352b7d58c60238022ac5f46f4100562d82ca226ab15c2a705ad58a614d8080ac4f117c33b518382a6460ab12c2d7105a208413f50d3a14a434cb11c2bb2a3d5886a0a84b901a9587e04694d0983b1e3c60e561d80262edc21d561b808210eab0cc5750ba5585e07c854b03fd46c68d88076ac2b05dc9e056138142067409d561182ee01f2b07c317043d58360239160ac17059c965560982e60ffc1d5560784b6082410f56058136043c06b560384ce0bd2b00c5b10b3e1afaaffc1e7138d57f6452848aabf70ffc1fd8692abf311ec866c4792199541622b9504abef0d5c0678120abeb08bcaf9c5730b7d4be603784f306ee4be2af8c28700e957be2d38473053e4d62af6c221044e082c18c86beabd7052409655e98052105a31ac46f08c218d429055e7850e0a9c8d955e5851a01d2af1c28d2189578604581ff008601141f955df81e6136aaeec5a70c99576e2f691b8a79710e407589d4910b14149e58884abb313bc26895d7814a1272aeac6df0979574e0d589c6aba3218420a55cf8ea21932ae6c3f504ca0bd2a6dc4e30ac2536aae5c155234b469403b55c988824cf25ddc3431775132e07184ca8ec71c5c3b155c7868a1c02a1ac049286957162368426ab8706d40a055c181ce150aadfc037242156f69a28224a457094c91587028953123c25455bb881a119a420c5e5049221028c6c57323195386a708000ab73011c21c55b781d61372adac7032b67211445c52f9a5f204faad8c0d72b5f007411155ada8860182ad5c4690859503e35486a1281d56a63ad87590b6d569e0c080daab4b144436f875cab4714dc1e8877eab4311c40c18082863f1bac1a880df063d567e0618022ab3b017c3068450ab370a4ca8a5583812e00acac18130ab33136c21f558f86020bfcac7559782f60e9a9d3c029274e5652072c0e901ca008aacac02900a1564e0bd95918ea61472ac7c17b07fe1d4c1d2558d805e562e2c48418ab1319eca8a5427805a509aac3c0ef004556162e6843eab0720143f28078ab031184abfc6f70dea19daabec0ed004555ee0198086aaf31c5ca8e873d2aef2234469549f8d8e527aabac7d111992e5e2f18b96aae721244635571805a1f2c20b556f88c255b637b86f50cdd55ae0198052aad3012421d55678136034aab2cf1b1cae4c5c787556381b6035417f94c0aac34c5c886555fa6aa019aaaecbbd1886179462752b38eda4acaaadc1b525a15566146862caaaf053c096555582ae54fc8d2d1a50a05148e02084388a3b147422b8522aaa70f341615551828e0a3403b554f81e2039c031554d805a53e2aa5c183052a020a94ed29d00f155260b191f0aa8f110c4644807900e2212aa2c8810a05550e0cf92d0aa83045c9b3553f8056055c039553d805a01ca14cc473053154ee11785e104a954e610f82210bfe47e28e2c77f0ef20c8c35188da8dfb183c8e246558d861bf2326c64d08b21952a9bc6632a6b09042ea481989de04f2390c023254208ec19e43e590320f9238fc71f0e42119aa99c36502450eee1dd8764aa63004c112552f857e06a4047552d85520a02a95c44500824582a94c40b08d2119aa93c47102f2146aa92d1ed23d210aaa91c7c50f861b548e255218d8e1c0aa8fc0472375547638b8764aa37409439b9028aa331e6c1e78665058d545e3c483b507c1313635186a70a66136c199870e988b19843bf4c418cba1dea5dfc0df177702c40834bb998822efc5dd85df1771310662285e50bc63102622cc4d0bc23112a8ac6190ca1544e38e870eaa23138c233550f8cfa19c2a86c76d0ce9542e3988518aa1324a42a083d10ef5524ea499380aa0f06ac0ff53ef8d024fbaa82c4610c9d540e0b184e90a355406230851a87e3010c1f853bb8ac24eeaa12c02728494e5e25b9396a9ff13bca7ec165270153ee01294f982aa01caa7bc4e9027d53d60ae81a3270153ce3798612a80f1954327871f280d53c613494ef85260bd2a76c1ab011553ae0d581fca9d31ae431154e78b5a10b2a72c61d0c3612c4a71c4ab0d7d53863ee886ea9bf1db42a354dd80724fa601293e8a9b71d3c28c54d98b66512aa6bc5b326bd53560d5936aa9a706ac2a254d1a6d60aec4e8840104ca0baaa67c02b00e953362ba843aa533045c94c54cb881a4c12a64c5cb0679531e1ab811ea98b186433952cb836a4b2aa61c26b04b6457ca60c09b067952fe22092d4a97b03e406b54bb8046031411251a9851246a2a5cc7dd00a552de0dc808aa96b200441094a50259) (ReplayFast.packedGroup 6 0x9a4a79822705fe5d7231ac46f0c9a18d43295545894a55149ec5765892212e2939d27300f15d8e15b81a901211ffe9ec87ff2771454623d847922a1097ea8f82b70566574c023825f088a10ec21c80690dee459435e917aaec315342ac8e4caebb5d7415982b727a65d7e200827305e95d768dd808f05de010c0d48260aeb736bc2528cfeaeb3044c99a575788ee11e471440f185765c74a9786190cfa19cc07882f10d6e101c3875755852e5d4e3ad864cad8b5b149ec505d8a9a156482e57519f064f64822574fa0a6055c7c3548184be547c15b82b3138e103401d806d2e124cd4950811729025c4c138c6f7087d097e13882752a3e0adc15989c7081a21d401d806d25425c4c21f86f7176e097aba6c03b2e9711240325749852e596aa02c46f28095d1e0aa9464ae8b089ca9882e1237502d60809425000e02d2ba1c6872bb95d061329718ae7f0bfc18083a8ae7b0c14180813eae7711ec7e3573981da039c06957378aaa157c8a95735836a022a8f8c163033e553c8f8573384d60182b98c379078e46eab73c09d02ce5b9ab97c09d2dcd4fc627993f0ae5b00ec975572b805a502cb925729882e3e4e7c9848aae4f127c1439570ae4b00b4af8572388ae5c86230865292e725ccaf8571f88a610eab8ec1ab011d5c6e010821eae330c3c1135717813a0502a3fd47f09155c561d1816106f15be6b89843ea7a727449e940f185761864b7c937905de0bc404780f106b60fa48b957138df203cc19e5711874604d41d5570f8ea2544aa79c6f729e55bee2d396fb04d21934b86c391044d5c2e237875b2afb05ec916425f807601b4abe825eae13043c99a57078ec22ceab82c54b09155c0e2249468ae03039c08f56ff862e089ab10c0ef2c4121663c48858acbf1e1cb2f53b1805e4ec2a15d42b13e5133e36384cead37491cb4d56958d925a52b34c14f2cd15a263c99688ab07052cac14bbf86862efa43ec14910f95b5e01396d6ad470d14b51566fa36e59bab25c5652c955bf6144929eadf71a1ca7856f98576543a9e6c04927994f2614993c8adef0a248e0538b805e4e2a184c2f706115a161a296848e370ee438d55f58bc257d2ac9c5672b25552e238954aaa430d14a90553381d654ca9c6c1a327194c360a6930c9157178445556f588e258eab79c46d0859486e07592748b37187c2cd48398df220e25a0c6d724352c2659f8b090f262d02b2dc46f2cb55bc61fd82f4addf4fec30956ed89d2058c28f56eb87b60b62b74c75b2da1588607584d52c415b9e18b80d89487290c33756e5a6aa018ab71c5750be645aab70c4e32dbf158c28d541f805a507ca9f56dd862e4e649b680d2adb716b421556d988da1da2b6bc2fd05ee5b5608080b4a5a705a496956d388864cf2b68c4e902de1482a51c15329455b3e0b08373034204e29c3d6cf00c64e1c03256cf807e00f48bd825f00d15b360d184ef2d97058409d56c9a5a2554c97456c78b4e0882b62d27127255b0e1b288daa323111c8c856c1ac260cf2ad0c2852b415afe0a29284ad7b030401156bb81de10fab5cd3fb0c2d5ade3e988c70e795ad61469316a5e7103c97954b9849e52e48d556b3830e022aa29c14528a55ac614f86528feb156c01484a50202054c7f187dd0fea525ab57c165259550ce0a29432a60b1b643854509881612ac2849304a68300948cb93412bc95ab6338867507a21884b55c5370e1d53d627794f4a7af11ac9eb56a98886109ab53c821295152e6a5c8866ab8f124426c487580764de2267c0e12b8e21d426756a58a1e107425d56a3ad0a4884a4f56a1813a04e29ccc40d00964e62b4fc4230b6e11bc260569d81d6047ab4dc77f0efa0f141d355178cd6119a42cc71710b2545ab4cc7190e795a5e0a5814d1db55a56313873aad271b0c2f29691869e1bfa482c3b912092576232806d12ba0b12b47c0f3038d5a361e382c08dfb1b6437e568b8d9a0c2ab44c34b0d821c641f0885990b21ceab43c60b23a95a163639166ad071eb41af8ef4a4ff49fc0738122ad032124945567f82f65992b3ec6c72b8d59ee1338220acf31b5438556778e324a2ab3ac3cf0efd59ce38b86ecace30f1c1bc5215a2ce48541f0566f80324fec8ea8222acdb0c94388565f8e2e0ed441a88370fa24a4442a88cd0dda0f842a8873c92af20dc8b34197832e255a9d1c68b2745006e00d806b00da597c72e566b8e861f02b34d55724f601dab32c7530a3d51fea3f88688e371c6c376566383224002b2cc6e723e5566e33e959aa83b1604a1349058e3614ac37643df8db60f7a46ec7e7104e09fa1f2c34707ca094a1efc3590e21006e00d88e12cc60a1c145801b11c2507446e830f062e0e741c783830632247c47e88f90e320d241d7965907be2154446873f0e7613dc36086c90d96246c48789050e2216b425d56598f065962b31c39911d9006e037801b2cc63ffc0ab83171ee9598e00d83172cc55986b308fdb029e4112b30c14702aa3ffa00dc3172cca1b9ca0e806f2cce59a41c8838d07f6598400d566980de599c0a1806d040207dc28885630ace498446d9669029649148045669a48a3f22b32c143283a118c22d806f002e035429086e107225994b33d667028e052c7c156679eea05447ed56658286116c23185210a36005c06a806f00da07dc2b1856722ea498446d96650296)))) (q (q (ReplayFast.packedGroup 6 0x8d411d8061023e5d3420680bf293b0a6c03e5321a9fa5274bf0803b2642043c9df57e1a93a53f497482a1259a00ec13793bf01ce047c1ab97f502da5f8443297b7af6e3ec2bf0c289104e5f8abdbd3d92211527697482a1293a568481e549da5d20a84a7e97a125d20a84a4e94ad011a4b3401d806d26425edc07697e702fa5ce2bd0d7a12b42447ca5196f5222d53f697494ad011a4b34a7e97e1295a0234966826f2f520c0cbca57e185425274bd457a1ab423edaa7ed2cd2922061c7d88ff70ffe5bd4884549dab423672a36c0c11d7d4caea3b809123ee51b27c3c399044534de88780c19f0e5e84bf997e1202e5f8401d8413300634dc97480c126724c4c08f8165807652b4bfa82c302ca0cb4a7e889aa6270ccca4e40c1854200ec03694ab296e4cac98580c10586581c196828530225ffa69bc4130076600c97492cd0542039c69b826f26264c84bfa811f02da0d5c1449806a62734dc13792cd082600ecc0180e725d20a840469313023e5fe42c08289301d4c4e13792e9082600ecc01806d022e0d5c1b282a13026020410f847104064c4ca54581385420a14c03847109c6602cc08c581301d18c64b28630b01f5e7c9a8980d913a001440f94a8b017088c01084670cd2197c3095807a6265f8ea54800504064cdc9a8531390462184ba84d37a5d20a8420984492626568469b5321a59a023499097f4afc35f84bf19074a6730c9499c57e3afc25f8c1379807301311ec8475807811a4b340c394ab29223f846a497b71f221ffcb7a9086afff4ba496694b7295600ec036932b2ffe5ea2995d2e9296e52ac99557f9a5d24b34a5b94ab007601b4bd480c12ff16016101827eb007018c9df8448b003028401157fd88ee4392bf0d7fd2fc2039c96657e188265f84137930901965ff2bffc0c10476088abfec4132fc200ec9df40cb8bba0a6c03e817d023e07bc1ab8365044e180459b8aef16060f6cb5140c1822e032c060889b08aa1c82bfdc2ff2ff30c0c111507588ee11e483a57f785365efabfad4ad03824b32bf9cf872fd55fc645f888f0b1d4c8601d932102ca4a8c44d57ef88f611dc88257ed84765e52bf5c47721d15fa69ec9132afcf083c10b80232fcb115404057e388265f86224803b00da4c4c48192a0afbf0bfc18186a90d7616dc11157dd821e026c06a57db84d6096c19e52e781264b9abecc5812f9d1f2615182a50f915f5e25a86beafab059c09f57d385125e7c8ca97d18b02080cbe7c31704455edebd493212f6d5f2e2c0979e975f0b541688baeaf8b039c19e57c38b76312abe0c10f013603dabd0c4771f0e3ad2b3ec3172c0956862c482892f8a00149a85053a44259f27c3d7a11f0e42347c3840d1fba4b34a5695a120a64b347c395a12f8210347ee806d2f8556869668187081a3f7498984452f9252448458f911fc2162401787ff26a2568484357c988f242227c3d2cd030e10347ee94ad1f0e5f24a48905320965f2c42e91791f8a5f36b5f9004af973f149ec96f522655f267c397b4af6f5c240e057b588f244ea7c3c40d1fba4b34a5697b71f0e414ebd4825b04125e527efc9652f3d3e1ea4892e905424b340c3840d1fba4c4c22297b52b1a21944b291a91f0e3f7c3ff96f520a55ed6bda886510ba25948bc91a92f8f3f0cb5f9002af6b5ed4ac580052f8b46a497794a8af6b3f0c9ec97b4af6f4b342068fdd2626111403697b72f825f0e04e939926415f06a5692cd081a3f7401d806d03825c24a6197bf82fa01f2bdec0f303815eee2aa9294af7346a4824489f913e46a2ac6d0492b1a3e0abdbd7b710ca259423c91a922715edebdb84791f815ede01793d92b165ed6b7a9130a993127c20a4a4b888a292ca64843aaf433a84bd08ed0af670f1c16157af8406088abd4c03b03725ea2990c03b26424d22bd0d7a110ca5ebca9597b0af5f3b3cac580052f5d5ec623d8ed2af5f46a444e881f2f3a52a2bd1c4791d995e862068fdd0076259441397a32f42111413780672f5e10e4075843b0b96103403682892f3e18b42c087312f62047c19e81bb26660a84a5482030046030411157b186460d941ae82c30c2e4ccc34885350a7e1f02bd7c03b2f421114bd1882700da103421c88390046080c14491951da55e461359790af5b061c9ce57ab803a087aad3c3172b4d5ea6990833caf4f06ecbd2c2bf26655e8ea9597a192ca46a476753e1829200a4080809727c1553e0da954f02815e7e144862aaf3b0a84a8f579b85360c5c0be83a8af33052428154fd813a01b422a8457004653f41049348af2f0afc0dd8090af2b0a6cb07534b84ba4d2abc9c0a1028147de2e491f6af230c4c10f578f8f5620b2bc6c09d02ce034abc5c29b2e315e26274813cae2f13bcb8b5787862e047aa4cd49908cd554e4e395532a3d5e160c39332a62700ec966931325d15e0e1ed82daa8c313a4a304fdd80da00ec9504f6d856e023c1e182f08ff71fec7b6815102ae3f727b6c7fb1eda3ddabc0c2ff060608929fec03127fa4c7abbfc06d081a011c4e3951f08ce46e429d843ea96f010ca5b577d829e1412bbdc09100220502bbcc6f50df206ac2a45777862e05ccbb95775881a1134481577387f60eaabb8c45708c21942bb7c0450b515db615b808eaed7011c4e381a50b515da637b86f9008e10fabb3c19f02795d7614986870b4e) (q (ReplayFast.packedGroup 6 0x10fa6d6c03b10fa600c030840d2ed2271c12d8fdd13a121f608c9732824f504c23b8eb8817f00ecbac811304b609acc0189d1138d01ee05f807b024e36b2317c41923b618ba093d037024e38bcaf4802902fa5bd474393651136219c018800708aa1f747ca849f221621f4b4080f92082505c7fb5681a6ca00a474388670fba3e54018803922160004123904123de104c86a8b4b2c4b1214888487d90fa4422a5ec49122ca034a093c127206d4d960148e8726ca014c028824701f24102093ce2f024e57a4b578ff6824f38bcb1281268be317c421f4127abd252f442e886310ce468c3ee81272211589671791d92bd35bd48848fc11f6156fe150827eab4f04047d8549b8072472ea128fb0a12b06d42a14127829245e4093829b02fa0c5c7ca889b093e115c28185070a961cc4bcd83ab06d20efc0978379030e1ca42a2504182fa0c5c8d697949f8300a408093d9094a054ca4d4f95862e05f406d80d901f2007400082472f293a1e20c84170b02127c7434df180120a0a6e6cb03167637261e2877e9b8f014402980f9048e56c26d6c07b1d7d2016060932a8feb014c028824701f256c4189932b00265f3a03dc0bf100a01ecc04807b0fea5f226b8c86912dd1fd66d68d7100f6371c80b804708262d2c26b96f51b9a122c023806d081a4a84bd39769005221a4410885f1b9210643fa934b0b024cac7c88313044e088c14282032f3a09fa6e6c55b210d1fd63fa90869b9300a442f95e92356106424f90950b021fd47438f949b8f01ec6d8c47720e136b603d8e149ae301ec8464b4b887210fc2e384528497174421f407b9696092c6f88d011ae211ec826847909165bd4023806d081a4a8494a97a72ed200a414496fd26a2160403d95e910ca2594bdc85c7087e135c9a5978b265501eebd3804700da10349509769093e41242e3843f09ae4d2c9958d751f060c4cad88223044e54cc00e80d900f646ec045853b301535d625290449ae337c412588692dea217caf480290832160424f8e872ea1340623b903099fb02740e04b4ba096092e6f8824b2ed236ecb7a8b4b08ee25bc6bb4b4baed235c2367c83901b203541ab91ca849737c482086cf2dea092c23d896f2269092e014828926a21604434885f2bd2127c1258e872e75092e434885f2bd21eaca7e886b0fae2084014828926a216142c587f5020250942518001001200d412594a90506465417c87191b9a22bc3e44b478b024d42420c20b0afd1d8e28f849f0e6257a48ed94fc8d9f41046f880292dea1b3c23b8479091625bc897855f21c636bcbd39137008e0a24b7e876d26a244c42c085c70cfe10fc33a84d7057a4d2cad0833c8d9f5bd443487ab29fa0a24014885f083216142c095e90d9e127c8d5865705363a1c08e88410fea128423c93ab0e6a3f0c7e08cfd1a023f24457876d0cfe234c3b18c0890833efc144802910d2217c20c95e90d9e21ac3eb8821020250946ba8001168e2d246d68db1001200d4125860929522d2c15288409ae321a4014885f08321604af4849f1ae23a1c23b8fa69aeb21a43d594fd051200a442f84190b0a57a436791ab10d61f5c41087f5020250942518dc91b8e000400480352b4d35c643487ab29fa0a24014885f08321614af486cf10d61f5c41087f50202509425184771ae2000400480351aea569e12594a905061f2438c88aeab431c2430954fd851218b2a5ed5e9093e00a420c85811d0d52ae2dc843aa08337c4b7a9040a8db4aac44d5041a0824fb64b79132a08300a4434885f2bd2106424f858120823a1c7e2504190d2217cbf44df19be2383a6fec5c7087d37ee23d8e3e9be337c44b790409be338f423c847710d2217c41087ab25c20a24bcf862d0b021cc4b7a93ed28da105c00294a905060a841b4979b1bf637d46fe855b0a064ccc0a481b51be151b624f8e871bf14fb69ec8e38a673158428c53218ee61cba743c29b1d0d4106b7a8e38a07b19b421f4e8782fa0c5c6a7c0d91a6f00741124d3581560032463c5e10b7b15cc9f685bc900b20147504897912e22fa415c47b1bc520164028e92904b22bc44988aa900b02fc7688d350542377468489c71a6e122c2af896f030e00a4144980f0b16231c6a7903d0012001ca548825103e201441582d903ae04b474381b52f4540f6144980f0b0200a4aca805303b2091c16c97cf105a080cb534d4f8512157c6a7800929525894411881f04961fc444e882b0c5a0b641ea81d71cea1a6eb6b80b522ce20d43e895bf119a1a6c39e48c785121f543ed87ab10022084418862d29520a0416c969900161c641ea81d7118e04b4b404d4fa84a39d269bc02910d2217c20c858110da20c443587d710420a24a5482d70012080c12394252f9e39d269ad51f1a1311dc75a4ceb846a554a065c093297903060c08317082e106424f85812b4e03641b095ae817f02fc6c980bf0182032c96681872dea0a6c6a7807d02fa05ac67587ff1a11032e0658dba82cb047c03040cb9a6a4ba41509769067600ec23b829b051256845658ac31afe58e430680ca818332c405fc0c120f6030469b946d017e4c84974931300764efc99c811f02ca4c4c01d93bf04de4ce408f94ab2fda0b0a05fd321017e410481e82a92b4102fe05f932125d20a84bd09313295a4ca40b240bfa5d252dca5593210076104c03682c3064a) (ReplayFast.packedGroup 6 0x2016242910a8feb44248898731093e0a346c68d910ac214740b78ff72d6e1c64ac140fb85525baa055c07b0132443c14688bd0b024c5c886802d2bca1f9c4188d8f1b26104c05580fb011a1fd433f8b130896011c2e389c72a3e2d2c15f971301e64d2cad047f5a21640dc209856f22265bac2ab82a1161a547c22540fb813202ac885807b221e0a3498b910d2a5611fc86a40ab80f6026481b910f051a55c424f88bd0b024c5c886802d2bca1f8c3eb87e7106225946c78d93082602ac717808d296e03ec86a80472f4e271ca8f8b4b067a0a8429a96eb05b247ec88983d30e621c2480f40fba93600e43fa40ab80f60264887828d2ae2127c45e8581262e44346c78d9301564f947d8831704de00ecad89605022e4caa055c09900f640dc887828d262e443401d802d2bca1f8c43087e71062363c6c9910901563ec4402911328c65baa055d037051a22f4ab8802d2bca1f9440987df22f21f9c41881511b86128c2c2858b1b1a364481b96eb07b60a8416d808f045a061c0da81db1fee03ec1a680ab06de04aa6e1d10922264b640c381b52d7e3fda6ddc03b22fd210e6b78d6d1b790266421809900f636ec143802d00ea55c43f0847b093e21a48a3848b2bc6152c27c8731095244d26ddc02d082636ec14695e52ae211dc3f387e108f2578c24f883110d2122c27c8dc2a08f19fc3b683ff0f85370e2a58731208e4aac0238b4b1b8612a48974dc38b8e152c0d594172f4e4ccc9cf82a1057a0b643ca8dc30e0e44da955c4a921c5411ea09952b21c936ee01684131b7236ec6de847721d2011c5a597b50b8e011c6dd8db903565e9cb9d939f057a452438395f122661f842ac92dc9087210c03d9047051a4c5c93bc47b2285411e4218dc188f6451a421c099108601ea6dec03b10fa5042421c02d0826210c14695e5262e55c423b87e108f2578c87388692272011c245941303565cec2a584f908a644c421d84e30cda1512421d1412f6a504c0d58e3d08ee43a499982a101830a1c8d9409980f65644016828d2bc61cc4ab895e50fc221a424584f90a96127c23c847b08ee1f9c418958d082602648189045208e4134023952b09c614645a589c72a3e14fc15092ab05b21e54827409980f65644016828d2bc655c4af287e110d2122c45e85850b1611ec23b87df22f21f9c41880c101311a6e9e1851881331cc427c854b093e36f489a90eb1b82147493b814302de401cb5f812d025e026438c8842818301ec01695912bca1f84434848b0abe0a34af1957109f222f42c5858108f61f8c43087e710625634209869b008e54ac5a589c72a3e03cc15082d705b2091c1ea81d92af2030433296fd2a6629aa060cb3b14de19fc08e8123018244da34dc07b2b1a564434d802d2bca1f84434848b0abe0a34af1957109f211dc3f1886124de35bc6b68fa721da2014871469b805a57943f088690916157c14695e32ae213e445e858b08ee1f8c3f887d70fbe45e43f3883101525f1ca95811d2a3e0a84b1e82d907aa076434d8a6b0cfe3902be3d26f21da438c96c8187036a5afc7f85277830e074c93b9332900b00b420c858125b206e40dd934b2f9e004c402558d80f6564401695e50fc62184ac587e110d21f7c8bc828d2ae211ec24595e3093e13e4ac6848b0e62152c7e1913103021472ac6c479005a562c054958d228644e4898855f228a4b640c381b52f8d5f360b492caab2301ec143807b2f9a55c401680750fc221a4ac8580f848e0c1c1135591893e122c7e2854b20964fb42af81812b224522be6c28727ca00b403a87df0fc2412c899917910d211ec23c848b228e44ec2af914925b2061c0da97ccb01712147da578982c65e2234dc151005a4fa4b62869a99fb026c67e580782ea1472bb3c16309d25d9ab99c8bd2e664ae2c01c157253b1cdc94e4d359a6a0142bffc4110416008a381c3510e055fe617f80d6afeb05440a38fb5036a3dcabf9c30f06792e462f28b90afdb1cc48fd57e9861e0d9a3fcc55b02aa1412254c17b0a39041e08387f909515f9e1a9833cafc717e434757e188f24562becc58111795ee6023843b024f547c120955280f701ecaa481271d7d5e8604f84b8af37158c27192f68e0f171c2cd856309c6135c26885450ee6199435f85ab0e0d5d461b4873107495cee0d58090ae67091cbec56fd8cca19b43094807ad4e201c9dc56d790520de2b57d3d911025a9e252814d0a055a0618980da824f01ecaa48126abd345ec13b8060aa930a6cb0854178df21bd42a351db842e036a629c27722f601a2093cea108f63b4c093847700f611e47688c531d6a3b3476581ab2dfa3b3c8ed85c712ca4e7c4368ed526cb15642454c5388f63b4c03d812708ee11e47688eb5009e104c0238b4b2ed23b340d597a70ac6138c26884d72666151415082bd0cca19b43b9843b0512603c229858118a5476e7668ecf1d9606ac2e3939f1daa410639b94fc8e0f0cf49a5870698a732bc19e934b0b361c1e3838612824f049c6ee42c78f3e0b1a61bc19f2a91049e03d9413007621f4658812704de01942228851195e50425d1c22104460c641cd851d097e103c24a8022824f32c4657807b082636b4088803b10fa504ca08868f0e42137c224812700ca30dc12d97db13a202445d183cf0a5a314a390c06d081a547c4e381a913a21c841208e879072))) (q (ReplayFast.packedGroup 6 0x1604ba2974105fe5daabe3c15d302d5ae68fc8be318121e34603425f84be18bc20997b704be5ae414597c70c5e00b4940808d1b3e367414794d0af8f097cb5c828b0f061894346862f005a104c9a885892f8e6096226828f17dd5f1e6ce8d9f2ed609946c656b984be18bc20996b92e0618bcbabc9c7034a1c82b5cc62f04be0a2cb5c847b1c7e0aeca8f971d2ead5ae60168413009e5ae422990c500ea2b0c17387e115fa21a43ca848aaf6f51a46d6cdad0892044439056b9809e526a915c28f2e8118561a7922a84bf1e0c317802d08260a2c134825f05764dac43a86812a5e547c17981a50802112c5a3861484bf0a2c01693510c5e5ae4a09825f10b55cce15992a6ad7309a46c6862f04d20a2c2c084130f065ae4b99844b2f6e4a9e1fd92a6af6f1e0c16e82b705c6089c3bf8bdf27f62fcc3c68bf0ae6718bcbb489c72a3e06a416e82b3044e0bfcba093d2ad7309a4a7695d32e3a004c98f844b05ba5ae4111525385765c74a97956d0ce64fbc35b870e9c6b4e4c938938a9a6b20dc9294d21829e37e4a7a8e06992b347c690833c96db4514720952b21d9208e14782ec8c2b185430b94f30b92236c354833c8e6b218c3f980bc8c6318c43f3462f85164c5c411828f051618bcbe38735059a189420997b7304a5b1464a8d3516da05ec23e9116992b0a3c1fd826705d60ad415c847d192a367c6ce97329a6b11f471a4b6d805a00cc96393e3117a55c43ef87e30b02162c3eb8053048e0d3411391f9304a02bc69a8b6d045648aac12c47d1f6d5ede23e8489224d5cce8bd801327053256133967b043e0bfc18c97b704ce5cca649cc9519260cf2a42d43509ae10fa317c28b0c5d208ebe38f508c5f00b41fd828f02e60c5cbb983a10e620da43178581044a007410180d90506127ca428822b0471bd433a582180820182c0fcef902963bb2bbec5592ef9607618b9814b0370e1409f5819803a0362c0bc09d26d160568d6960eb0271cdc8844f6b88f63daac03c5812fa55f3e1478ac2af8f5f3cc0397c70d02352ac08c48922595bbe45e95710b02127cb7795b0b00f5f3c79f57d3851e5bfa6c6c3fb1b195f3e23e97c70d022dcabe3c3fb04d236328cec581233946160209184af1b1bcc37a87c4ab234a848bd47358e6a5644145978caf6f1ab42db578d805a4a04bbbc47d22195cceb1f8dc2ad6f219c3f495bf85164b1aad0d5a104014e3e15a938eab43039c0fe559185161cd4ac6d3171ea1562e1479776ab071fa44e8549b88a62c4aa39d109094a3ec26bbd61304c12e8e9f881408e6b2e8c39a8d76a73f0c941654d778d16101c6bb847d1c5d4cbe2c0932bb00a088a955c68b080e36326e1d17b2749363614782f49aef0a3cb0147359aee2e8c1458033005a4b1c3f187d710c255c424f88bd0b0211f439a97b697470a2c5d18d771e7e00b403a84770fce209cab882690d163634150827f04060a3cb078eef094a3d326c6c4791e623d3c2e3950c97472e8c23e8d4a9aef0a2c61b4d4b8912444261bd571093e564a5d1cf3f16e711ec7aa49d1851601d2402c737265d1fd601685190a3e127c0a192728e0f13a40b7851e8d3f0c5cbc640bfaed235da04cc14b00e501ee04c908d00f60a2c03d8099017e3e4434f907b2d8a421c3fa8e15253e11ec84597c9211e352c6a490190e0e36c23fac09900f602fc7c8869f1a963524a098dbd21121214847469f805a41ec80b89eb0fc62184ac5908b0fce209c1868e1527d200240188b72861b11ec847952b1b6102fe04c807b005a41ec03a87e310c2562c84587e7104e11ec847830d20e2011ca958e15237602fcadf430d8132065623b907a817f00b403a87e30fae2742055c0790b02502a04cc099221e01ec14680bf015602640168413061a364c6c88d8f1b1a38bc96388bd2ae24c5c3f387e30b16161488688270fae21843fa8fb12f6e128c34f804716961c1c8858839186e3fdc4598187032a560c99982a104fe0024102805102060dba383c04703565e9c383973a8d3f38bc86a869f08fe442a34fc28d258e1f8c43097b70ac61a7a3fac28d1c5e4b1c3f38827262e4434ab8849f117a16046c78d93082601b43fa840d008e2d2c40288390046080c5b9d5bf2375201602397a709ae5ceca3b934b06260454ad847f5851a4b1c3f187d72ae2127c45e8581005a435401c8735862e371a383c2bd0e0d1a7e01695e50fc62184bdb84a9851a55c424f95e30e6212a2186c07b017e02ac04c8e2f22220a3496387e712ca556431585850b161f8c4309571093e0c34bdb88050e62158c254430d900a02a424f87311b1a3644a7a87f51fee4424250814f09f21cdc39a91130d3e05cc18b85650fa20c345b949d18012080cb9947f58ac6601a05fc099221e01ec016828d26a202640558d8f1b2601ec14684130b02162488680bf1f625b1488492d1007621f49df826f00da078c0f589d104122e8a390c03b10fa504c20697691fba1c8207dd52b222102ae03d802d013240dc88795e50fc61f5c3f38827051a22f4ab88581093e02ac88880fb1c5e1fd47d8831728e6371a3fad5e50fc61f5c3f38827051a51cca1240fb813202ac888807b221e0a3445e9317221a55c401695e50fce209c4b2826f0fea3ec49f280fa8feb5f4c88740fba06e0a3401695e50fce20c44b2955901f616142c584a30fea) (q (ReplayFast.packedGroup 6 0xa841588f569acb359412f847d206d359612f8f049a7b059c9c04d3b889215e6a3889c72a3e039c15b811f2c7e0c3c1fa97410af216dc35186dd2e2234e61bc83a299275204ba64c8585fe0c0c10f4bf385720cf2251c0430786128a130c26105dd128ea7984a297e33bd446d86d90a412fb6bfd801300864bf25a5c3f505e5128e11183e385fe5f9a1b6c04704b217449b0418d831a0a2c209828f07c50b7618b97d32c1e007410591e301b102d60168151020227aca1387e30b021f5c3f88001301e02d20c6c2dd1c5e063416e84a305160db404784a305160b741508269005a01d43f187d70fce209c45e85812fa609fc00491ca86db09a40168075117a16045f68bf104d21f8c3f887d7005a0a3cbe98227060e0db47da980b08fe3eec7d286810b8e2d2c3094bf1805a22f42c082bb054201d43f388272fa609fc00493e930163eea5f6c269005a01d43f187f10fae22f42c08bf105760d345f64bf1805a22f42c080750fc61f5c3f88bf10a4a09a414797d317da4ff411397f52c6e0c1c05a8fbb09023e925f8c02d117a160403a87e30fae1fc413482b317db149414797d32456089cbfa82ff060e51bc05a8cfa97bf0da46f848dd8b0248aa158c68b0561128e16e825f206d0b7616e84a3119711dc71244a385ba063402393791bf50b760c6847705ba128c2c582bb11ba232c048803127d23e9a465c18d051622f42c0802d00ea11dc16e87e110d2128c97282690b160aec340834d04d253cc209844b0c2e35b44654b4b851e089c17683fd27f5237614588bd0b0209a4be948cb88f243b4872870928dd162e23d858588ee43aa251c2dd08ee097c818434d808a47da16ec28b117a16040c684132ed2011c16e8269069a58dc99984a30d02171c5a586750c2603cc1e8853f236a1c2426d86bd0679128e45e858108f609a401680750fc61fc43eb828f2fa6089c1838fc706db054405a434d805a01d40239769081a1f8c3eb87e7104e55c424f88bd0b0211ec03682a105660aec15b827f0012080c9f48fc71b8e4a8401182fb8626530216ec18d008e5da414588bd0b02177412f841304d20b74b1b933305f61a042e38b4b0cea184c07983d10a7e46d40e084db0e121af49a442fb88f6097c82642dd805a01d43f187d70fce209c45e85850b161604ab8847b04be0b3415082b305760adc13f8281001208140299595069a094c40b8d3d1a7634e4166828f2e825f4c19e8f8b01ba128c465836d0fa50ac61fe82ec831b0ac471782b1031a3cfc145802d00664b1c3f187d700a6091c6a5868105f50ac623e818d04be0b340168413051611ec03a87e108ee21a416e8f011e7609a423c92e51e6a3cf43b6844b155a2b6458c822d05610b7614588bd0b0211ec13482dd0d160bcc7aa85c70cea1e8c30942dd851609a4016825f1e0a0b7417dc28f05dd0b7603a87e110d21a04245855f1ed5063616e82fb031a37a42418e22831f1f844e8418d8542177412f82cd1e7e00cc14592c70fbe1f8c3f587d7090655ec8178d691aca06340c788cb040a237217dcbdd05ba0a8412f802d08fa0a2c45e80750b021f9c23b88271e0209a413f800927d25f4c77542dd85ba38bc16e82a10bba00b479f803305164f8c96387e70fbe1f8c41387eb0fae55ec06f82a1059a09fc14082fb040a0edc6c888ca85bb0b745ef847d0d163214641826917da11ec45e8def0b020ae415a85c70c261c2423c833d290a37b25f6c28507fa4e8a5efc2dd05421a2c2ee82cd005a0a2c23d88bd00ea1f9c3f188270fae18bc2e3827f001208140289193069a094c40b88910ece2cd25d3c47d1ea90b7616e828b2f9d0b7616e8ba71c5e09a412f802d05163cfc9f180f9091244442e396ef11752f7623e8dea974f09a416e862f0b8e0a2c45e85810c264fec14782268c5f11f45b942dd8d020b7417186090c5e2e9c5e9d8111e952e9e5d38de9091238da5d3c28b259e2b043c98acc9177569c81b462f8c5e215e23e8f568c5f00b41458ac1159a1e4c86245d98ebe4cc43c6878f16550ed6133974a84bf097c31783b507cb104cbdb425f8c5e0ed4974825f076a09d46c6425f8c5e0acc1da827500765d8c12f868b1b764efc43e860102225fec6e2833c876b0f9431783b526f200c49b581a5057654bc04685d9272a0a2c1238265005a464c9408c928bb30f9431783b505765c7412f828b005a4d442c4912908f2455a1f2c62f076a0aec1f2826927290f9631783b50d020aecb8e952f04be494c310870f0cea1bdc9f78da908f2374a1dac28f05160ed420983e388a62b0a1dac3b504be18bc13492ab225a11dc88395d308f2456a1dac3e50c5e0ed4a8f802d05164a0412f81c9059a104cc14844d080e0a3c95382f117be2f4c8e383b107c62fb49a888570cb2162c45d8bf30f422fc41a586fe87cb0ed413492a6876b609c1458413076a60941da825f0516609cc14862f00da18940388413081a574cbb489c7033e0a3cae6976b0d7a1adc35d958f0c4611d427a8466876b097c14598273052101c31782b303920b34016841305ba0b849a885810b124c7ca7698170bb211345f68ba717be08bc1f283af076a2f743c08bf2b02f605c3175829805a4d442c4847b2251609e134828b255609a46c6826904be18bc01682dd26a2160498f94ed08f612148915817805a5da41478d8d26a2) (ReplayFast.packedGroup 6 0x27ac3ef848521b250c4045803127d150c68bc96be831b3afc0c6810102a250c44e381ef023a06d40c28a56a86304040f7811d0ad629a4346d6df2215063675f810102a227ac3f28813031a57a20edc57b0ba906362a589c7031a50c4b9b84e30cae1894080815113d61f9440987e30fe21f5c2348027030e076c1e98001292e091c24f85190a361d4c1cf868d05e95cde32b810102a227ac3f288130fc61fc43eb87e712ca011cbb48027292e127cb9b843f0d6257a42a59338ae6f271c312865700da03cc26d86b50d72125c3119528a86307bc71794311f615cce2b587c2ae131ad43115431890250c486a56bf830e06d4b5f8feea8630634220810103de50c2b81cd8f0d7d5bee88e855122455bc62d688d0adbf154488455e9abd207720c6c47b031958d60a98eac831b3afc85581ef031957a60c389c68b570c542d58226a9931604a64496792ce01daaccc28f04d20c5c06c801d2c1d5646012831700724d34028824701f26052a85c2690b5a5f4aa40c9f326f616b4228547187220bb2a35c58126b951a60da8090a7031604145862aa12b13bc84a53098d124c227e1d4dd1f854df63ad8634a67311a495e95ab0b02168431493472a154cae22893daa6131d3c3264d3b89c64ce2650c7312da121d62d28424900b062c459463383de38ba2bcc4ef036a04ea1f2c149100907be2bc81ef28d221d41f2844321d515e623b85788b5311e489e457983de21d488843e5a61207be0f7847b1b2507be0f783e528e200ecbb1826700da102cb99959087cb07bc1f28d5b28e2044401d887d0b5107be23d8d3b03de15e41f293810c6642c20f7c1ef1a7615e6b6c8ebe83df189469d826707ca4e040f7932b26fa328484d82910af14e061f28d5928d54cae69d81ef085e5c0a0f7c3e503de3aa269dc47b28d2120469d844321a934ee240826728e20f946ac909b2042271ca8f94812e020a8469d863306ae00ac0a890b12caa0a2c9ae87e70b02209c995537d990a0a4cbef5335a81237c2983d30703b94c261f28875217d3b7e20592a09a773e64aa38fa49963052c7fb4ca19d52551c7594c9f80c20c94b8048dd81d6137a1f2c3e52fee23746578cb128d60f92649c2952f7d0f96a388c9327820f940f192cc992721d4649803b193e32849e0947103c6022a650cc9f28e20444390826700765d8c46e84132e9632846578cb12bd13286133947128d200ec9b082b30bee4cd264fcc9f07cb07bc1f2841328d20a4469d41ef84ea4c2401d806127824b34073970103de0d5c148937d044d327e46e847b1d7d324e46e8ed287cb4efc1f28c92980b328464f833c8c674efc14994690892547c15982b70c65300e23c8ede9757300c5d585e3180936b61d597110309237646e8dad2701237646e94131b5a02acbda4dad91ba51a420993bf1b594e8e35e86b12b314cd601d809103d20bca46ed335192651a420988dd050a34ec64980ab221e51a446e828528e2324c05597b5296e047cba086012b992376a388c9325d20adc15980ab005a443c9d18075081a5da44e387e31fba039c430833d11ba1062a41d70929054cd6a408c9325d20adc15994690156104c22482752e124cd408b93a31b42368c19e53a3992602ac43a97ee8c674e8c1338c8528e2112431996348c6b00b43f0885f00e6106420b81430c69324e97494690826099c64996df052618cab6fc26725d251c4a3482932746321415b82b308265b7ab77c14702aa3fe2319d4b7274651c443a8449023e5d04ae686330c765dfab6fc4492c6b5da44e380e703820cf4ba0830f2b9a0d7431c971099270a4c6429471056e0acc6499709022e169c34394f3067935d66ba8f828e931d24b1a56a78ab65cda88ac55d22293dfe7bf8151028e3dc27ecc1551f653dfe7ec814b1efd48263559208ad0705cc18b83a09c1312b404f80d49a9f0c5c6a74dc59b8a05540a38e089897313c62585e3177958de0199424ac2f114c53f55a1ab420482acac0ab2095563e1139327303556361928120aac3099412c833c9a9f106420b8581093e353aa60c37f028150769ec886323461fcc25287ff012e5a9c0c39617016d4f8ea0e93e32eed18d62c0849f0c6951160bd83fb052e1d6c1d5975504365bc2a0ed3e31ea14ff619b8325023d4f8e7b593bf85264e8e34396faa70302ac887535181563f1297ec47d254d4aae2af90eca4bb4974b418200a54f120c86a5281aec2390c2a98e46a4a7138c0ba96dea39714148c9c73122af0a4c326512d83620cf2668cccd19a21afa883c4610a413e4e23d8f649ed738dc7b54f8b828650727b5c0ab1ea53c0627585489c2309a47084d698b4e35a2775c38501b138de055847d221d388e22284389c23169cbe94e019f2610626f8c75b08de194a6e9c6af097137167008e109ad31a1cba94d6588fa3d425f9c3132f5d2d1e032944500d122f69fd88db0dae088a15ac3c50ce50ac615a8bf281f70c14bfc40ab851622f4312825f031a0a3c07d82b10516099c05594710b025d04b8092d085630a2c0168b47031a03ec12f828f28e209d401d97412fa6047c073808a81f70a2c07d956108fa0ac2055c28f005a104c16e97d3028602aa158c0fb0516563207dc18d056211f4241848901f64352158c28b2fb23cfc145818d04ce0a3c6b28221040600b403a87e7104e1f8443492e504fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9ebbb8cae95cb1aa435e85ad097a5bca2d2c5a52b91235605a830105fe0a5c1fd87a507460e8466d87310ea20584672977d19811e9618082ff0eb605ec1d446079fba1034280c4771aa902d605a847719ea35b20ebc06d2ddd02d666b80b5054e140430380b503ae0a243b2c287196d075e05a82cd065a0cac16082ff15a62b843b288d50f06075c56d87b50f5e2b8c57286c1068a5a1441b88b90e01075e3d280b5059a2af41808ad505fe2b4c190855b0aaa075c56b839510962b9457395832aee1c6a0ebc7a5105a1f8430381d700ee2a5623e8c9a91ab02d4166832d06560b04190840911aa2b5a3b2c0b505b21d9446ac0b52efe0f6c3d2c47d19851d9605a82cd0a020cb419582c105fe2b4c570963d05b2338c32b830115aa0ebc16b88f10f0619fc670824f190e2a5456d87a50f6a1ebc5738ae315ca1c5c3b2968524ce2352643cc8708ee4eb46934a958f06195c05a830115aa0b641d78abd05fe2b4c195832f03ae156c54a8a77038a0e7c3b68ae515ce1b34abc4ce188fa3382671c68f0d2217743c196a315c61ea43d087b515ca2b9c56d86cd0ff3597c8b34501816a5efc2808d230ff232f414e8abc997b0aa46714a9585b2074c54a47f99a465f5428097bf016a0b34195832106020bfcbf784090ff20e9465e94bb030211ec23b8fc71b0a347cbc288b2997b5fbc6e747f99bae32f43f291a31a465f5469880b50e621d6c3fc972e9baf02d465e87e71062348cbdf8d312dd611ec6eb57ef8ea2348c18082ff053a0e8c1e98dbf197a1f9c41880b52f7e0aa416c572f8552372a691cd230cf65efc14e8aca9a4702d4166832b06420c0417f84091b9e1d6c1d281432e5e348cbbfc47d19c9348e6e797d52f7e02d4166832b0642102418082ff0eb60e940a180772e5e060468394bb1a461f7c8bc8501011e061c942572faf7e5f5403b87e110d24b946984dcf9a6232f43f088692e5e25bc6e7572f8fc221a4972405980b2008a65ed7d52f7e5dfc05a4501af7e34c430380b5065a0cac190832f05425fbc398875b197a157cb75882d25c25fd465985050a02050c0a98149093e3274b978c04afeb02d469897bf054232f4b75882d0fc25dfe166807702860a74bbf4cbdafde1d6c3a887312f7e34c43038cbd1b9e156c0aa91a72c815fbebea97bf06020bfcbf7807702860a741d457ef816a0a84bdf830105fe1f9c41882d907a65f9e14e83a2afbf0a74b2d57d988d616943254ce3854e338abdfd7bf2fab181c65757cf8ab65512bdfc28701695ede14e8d88a6870a742d393428c0f4774b1486072f5f1aec354830305fe0a6c112821f04de16dabbfc32b06420c0417f83a107521d44204460785fe0c0c14d821f044a0cb419080b5059a09e42ee86070c060bfc59b830915dd58a6236962894b3040452c5777853e3622bb0c6bb0d520c0c17f82912db234342db8224aeab01ac9d6575380d63b7a686c2911a195d361498d88ae831d441d140b5816a5c5e23e8cd6ac631aec35b86a90d7a11f4668548988ee33326c4c30305fe16cc1124d81830e5c5a6b9c293192d34361348c849a070c0c17f9488992f099c64240b59a6202d4205806d06060c14b188c9490eb11ac2208874992b11dc6b640b5992a35246868d5b1ae602d40558cae816b07bc65b8c971a060a3c05a4d7383de0a4c6488caf016a33fa686cc9508f235246ad83011ae6518467a8caf1a1a11dc6bc4d0d81563604271974108ee34340a3937f1d4a1f8424f8869091611bc2a5855f0a321d3c6c45741ae825d1633e86192e91360623b8d809b5f11bca1c4d73995e356c6d78d71aa9a34163f08d7099eb01b418183051a09325623c8d49192a0aeca8f8d73192611dc67a4d739a9211e4b6c81ef065e0c84054811b192a0aeca8f8d731ba311dc6454d738202112c5324c9580da0c0c1808305192a553c6e884811a0a35e264ac06d06060c14ba28187192a34162069630992b11ec196832b06420cbc64a8c932e82361401c8d05284a1f5440093b92a9635caba2c9c708f611dc6c24d739b9612046b9574183de32642408c8aaa1f0aec30c950ea75b0c0c182840d2759553e277954eaddf00ec76f54bb82de52eaac1c6cd2d3152ee274973ca883062c5ab540781aa0d5c06c53b5852e09a42d39743073a089a9c0c46f280e1d543264d69851e35a22d1c5a328094b2e2428ecc831b11ec0c646338b024ed428c418d831a120486a418d831a18ca3e1c0472ed2096413294408aef12cc9bd84690302138ca2d95290a4215dc3a446cf813a0ddcbea418d9d7e063401287c32b061b3c9659381004a5bbc03987e712ca0a2c147840d00da011c95097690c562dac2c094bb24560824a20d46f01154e0601296ef00e61f9c4b29380a597011c206806d013a06d496597170046050c1b4820328811dc63a18770ae6f011cb9a46cf831a00943e195830ad65cdc36796ef00e61f9c4b2868d2e824e06147831727025d12ba0c28f05162ff2367c1ef008e195c206806d013a008c5db843f02ce1b3c8f7869eae6f0634a8587c2ab075cdcac188a6ae6f4e049bd47c3815642aa3b8c7c70f861c243b8833cae130a2c39890c4adbf11442135431a86254a2b5fc4791c7557a622096f0ab7f21a43f095be831f063c43454e9ae12029aa18c4db0d6a53a20c6c47b1f6218cc240818d1d66) (q (ReplayFast.packedGroup 6 0x178c63a4ad5875e0ec456a54b982fa508aa24c02929711676205859d289160c60d381ad2fb560be339866f0482175ac16c46b2d5160ae9818d06b0530afc048574f8a86151c276977e8e8308b416782528e7f08d4ba746978e7e1a5c3a0582785fe0d5419e57c1864a0cdc091525388d2494aa23c4430082019a9b0c18b288d309e3c68c2684b309649b0434d84ba0d328fbc25d23ed5eee0e497baa0bb156c82e55cd851e5732bb5d7692ed55a261d79688919333d446455278ac6549a693c59f1a4d1ede1af87b6a9270274a495761a3ba5d826c4c6d31b1116ae13685aaa8b713aca2d554783ae551abcdc1ad2f355d0e01e97c0a8cf0a4cba1541d81e650726d0c0ef28cd34ae05a8d2a8a1f01746d045098a1e1422b6ec1732db90dbe17c836ea7e7102c9f94a53a86a294aa4bc027292d57b6bfd95ecb04b1c94233581b8cc21502c0bc19f138d49f637184bca3cb13a425992d323ca07ac93e552789c6549ac08c08d2a5e4f4aa23d4530aaa051408094469497010452552dd8fc24b72a08c2b907de0baa002c005294d4a3e01d928f28214ea6221804104de16b403393a90855168e020917e8b2f165c2d14d2784161734693580f82e24f02130d37900860aec3408f6d04c10fc69bc808d07e1602e52182c0aff319bc521933aafeb1ae435284bcabb7198caed57ef89b610e2ab4d56927a15f560fc81fd06ba0482a0ec53527a14bc6017941c91074bc4441896529f95efe089817303ed469e0ab91a727255ece9fd80d2af0b4f947e24fdf9fbe1f9a7c3cf8704415dfe33283cf0ef55df60088064aeef340c16142e185c24c2abadc3c1079a07fa8f3ceab051642f263fcb0923ce5d6c3c68c7eaeb71e146164c7f8f2631faba7c3cd2e255d363c38c24984f1e143c58c26ae83419484384a51f214fae19786bd09b5498693088d6a4f719a412081da8d9f13cc367409980564fac93d8098ae5f0274a15572582a2489c4f54dd19ba25b42b77c5812de54e5615d9394ad4719dc338876d0d29597ea729528ab1b010421d96e300c9494e2599252ab0705ac98d557782fa226aa6dd735036a553c02297b3011d522e0da8544a71315949c4546b80d65714987d30f1a0d4c963a89588a4cf0a34b2087e712ca4eaa81ec289054e4eacbc796ea8a7314e481e5185829e4dfa775c16b11353b7e23794da9baf00ec048457d847a15f42eb4dd38c6201da6e8c181013a3baca304dcf8db2522a6e5c30b02b2202441e47b78f6e17fc38647b986be1b5c3dc88da9b731e4cb514d89868649926c2c5ff236d20963778573104935f63508dd29adb2e7c5cd878b170d35562a98d309aa30c5c11240e981ce03a40454d419a8244dc2a69112960f1e145834d4d8bb22cba6a0c54f0aa64422698d13f221615648974d278c3615fa691c3372b19347e13d8af0916b138c45a4d07881611a4a884d03a3760f340454cff99fe5d3c74c4cff99fe3b640a88fcc99ff054c0aa8e7899d3510c0334ce58a62119a671c5b30441338611083552fb64d54c004cdb88de1d3cac44ccd829e01ca660c49901de029a65fc6d911b532f61439640996f20044109324994f110c8c246fd80ba189405a86b70d520c0417f83fb0dfa0a3c0bd875d0745326605a805d06060bfc23e86fd051e050c0b9822528d632fa644c2691a05244e023843a91ab11b48ef40fb85fe0a7c573405d80ba03ec6ad47a5800a465207dcdb901f6322401680b51932050c03987e5234605cc14b830105fe0fec1d187310f4a244c653847b08fa372c07888d4994f00b403987e523464f9428285591a0d326618082ff07f60a5c1d047a5852e1e92644d1dd196e02d48ee829301e22a5214fc29304d2169c11340fb81f636e414f8cdb0b4e3384640ccf508ee35f214fc32d06420c0c17f97fb044a091c13c8285053e329c6448c81005a01d43f3883105ae0a841548c9926e23742653c0b5005211dc23e8cbd199a329c6a0847927ee33046bc803105425cea65ec47d065a0cac67a82c1198a4dc465e8cc099b70cb419085dd04f20c0c17f829d043d330e14e87a499830b5c416882f10421f5c029800904fd32de23d8cba993b47746574c9b82ee508a4d4c4771a81078e30c846f2a2103ee02e80b51352335c35486bd05fe0c14036803b254203ec48381e3097e12e40ba80d283c71aa435e8113097d03ee036803b25424b4422e92a3093e03ec64d81e303d6146cbad4c9b85fe23dc46f80b119fd03ee08980fa9353017405a86a90d7a0bfc18289a90226034c07d8175097126a602e8db923ba02d435483030d7a0bfc14e87a5044a13042c08c9b065a021419582c1194632746438cb3054e4eb425289a8993700b420c88670fd25c9467493e51a99321e23b8ca6921f07bc03d46fd86020bfc1fd828f074101766dc890f00ba321cba6832d010a0cac160840b065e5ddc9ed8ae70dfa328a643cc910066326a573c32d06423624643829304f11bf622082a7009a23c4950405d921e1bf402e491386020bfc14b974080bb5064042832d065635cc9ed8c870582354402e82a711e23b7a487cae719ad1bf6a0c86bb065a16cc9eb93db190e4f7402e86fd0bae3b7c48d89130bbe243a2d2c46b0b492b9e2058303060a01b40eb8023006236e45738c911937326c9fb8247190d326e1428d88990f0c0c17f85b30445) (ReplayFast.packedGroup 6 0x2b9428085c7008e4fac21f4ae591aa4d3c5724aa5816a1af419795d303565c7433284dd0a92115c0bb889a9537143c54d97171a8a32ac6d48c8f19a64b1c3f387df12ca20c43f58487275636646ca86e52dd60b64abd8d2b07a6061c2b18aa182f607f254dc07b153658342208d5a953732546c7473584de5fec3008dbb2a561cd46b3848319a51cd623b96308dcb0a9c66945af8a7e0f44079870f0d6a13822cec441275e11643108427267a12442cc451d8b5e16721f6c5590aba40821f1cb2b165a1e14597405b80b6329209cce171bb6055c6f9405b96fa0fb41c7837b07220d5cbc381e907d60ffc089821b07c6147402d81388a3b147410d86e500ca108425f840f09ca125428f845b28ad0f8e1f697870226086c37282ff07c62ccc735803f00c90f8e1c7978702260fb45be83fb07fe0e34b08839107c6160407c8307210e3e4475081570e6a41949eb85ad0d2a2a821f1c3e316fa5e1c1ff838d2c220e3c1c88aa515f20a1c765413985fe0194bbe803f26aa04e45e48a9a9cd7108425d4e6985120a2c74d47cb805a1f2c20d4d1d881e102c22a851f09812aee3c28aba973b0f04171840895a31e145684b7f878a1c3a3d1c3c50f46102239ac02f2716129439a4aa196fe2e1c27c8b9c8db71b6c74796351cdd1fee3fd8aa11d1239dc0a28e94972b1c9c8cd4b479d023ab40a68e6e87c70fb4c2983e287db0fb4afb838d07da033c3738d1d06ae0bfca14811f16670fac8bd8af58d5e12f2562c05f2bed0fb618b835707da047a550caa11cfa39aa550c153029239a21f6c38f072207d457c83ec94ff053473f43ed87f629fc1f68d1d154255241448ea295432e541c68ac294ff0fb468e8aa1298e07d41c783912a922be476d46db8db63e740a890248db705540ab8f7c87db0e441c7838d0db62b141f681f5172a2a8457a831714fe05540ab8f7b051a3e22562cacf14ea13fc5624af583ea347454ec3fd0ae11b6e1f681f5172a0e341c78ac30db62bd454346db871a2e541f68ac303ea0e3c1c88b1714fe189c54e43ed972a0e34561838f07222be41f68b951a3a2a841c78391161a29fc58b86db03d22bd61458a9d9a3a2a8482a8151062e3f3a36dc38f06f62a7431386db2d4220647e7914f02a2415488c83fb07fe154c14390968db701c418b86da953b2ccc57a8a9d0f221b0438c83712ae65a6236dcfcf2d2e402a1f6cb9507c71b6c379835705fe0f7c46d83ff07da047c09183e304c62d1a835c07b20d52df61ab948e96b32d645be4b9586ae2e54bc383eb03d207d4c2b838d071e0dec1c8805f264e613409c8bc915360f8a552cacf159a2be45528ac8af0f0d5cbc3585786ae0ffcbc3576f89d213940534d1d86ae3474a47c1f52f0d34761c783910a3a57dc1c68d1d2853096cc264d1d871e0e441bd82ff179234740f483eb22f60ffcbc48a9ba82e2a6a68ec38f072250a428e4aa185fe0d5c1c8837b071e0e34c2b8bc915423474bc3542986ae033c08f4fd9a63e019268ed72303ea07a41f5917b07fe04f4b908a9a9543615c5e48391071a5c8c1c7837b285207d40f483eb07fe04f4b9083e315371bcc37c85291a3a375454d8aa0963b0ce4bb74afb9fb23e0257ccb1d291d2a8e551814f029a39ea551cedd02963f4254dca9b154604a45428791151d2a8e57d879115e52a6e54d879115452a865468af902522a82b29c45b08ca194a73ace752ca63b2ac2dc45508be194ac2bc38d30ae6132c2cc46b08595c8654c97210a89615e12d8ca586ae2e5618b8120972700b4af8828719492e3e0fa87bb08112df65ca8b7d09f22e125b1c45b08aa08ca5afc40b2ee90dc61db8370928f14ac1de9672928b25144a3802296bb2d745b18b9296bb2e3c5ae85df16bd2e3e2f185e5171d613e54086c515193196632984f171161565478a910f0a2a32c29c60507bd612e1a7822d04a91d061a78740b08b0b3cc254c658f221e1c5d04a71950a29c42958a9098bf2e245c285e516b5315ebdd904496b32d6427d84fd18bd2d6662b84ff18c92c8e10586be963b050c5ac8b1c954b1e4489b4a9988ae1512294d8450a522a942938a988a5314a42958b229a83022c160423f878208fc1f14d319a8234c2c28cb891716613e3c28b8c8497012c125584d84120882c25c22d0c29612656d984795e609ec564510788b2441a265c52d099561165978b1f0a5a2a6ac21c6f30dea1ef2a8ec5a70c2d31de9cc85d4972f2e6c5cb8b60979b1cbc35f4bc98dea0f141f14b998786023a438cc4310e22c425b1cb990bc22d8a5c1cbc9179a31da505c4ff09fa282a5acc4ff09fa2c6a5aacb5516b22e042968b8c96b314ac2948b8296ab2d5c5aa852716b10ace02282b30121523e58e8a8509f22a0258eca8f163a13ec596423788621372119c2370465234e38c83b92a3a234c144948eb0831994161583f8c42119aa15ccfd2855502e014940b258d60f638591b70daa192ab22c03b011a018c0328d0301d25912c1dc4472db508ce11980228e4b1c943bc583988de138c3a78edf0a3e127c0a18ea4b06f1294aaa42c9846a0b22c1ad391289a1afc3738224a34301b48d052f1829a4bc2b31c5670e9e1472a80c4592a01595eb2b8fdb2cc63beac19c35f17e1113e206840b089d1ace35c86b309e931d60738bcb8a6e07025e4cc751792177c5e54c758bca))) (q (ReplayFast.packedGroup 6 0x401414695e50fce11e423b95e312ca18ac3988581245a5b4c7fa5003a36e4c14ad5500187fe4e22639c14b02a23f6c63995c29fc3052c7f04c7198e232c268cc4ab1a2f4d1ca4c44378df21bdc21b4c71ab8605440a58fdb18e2400c639900520023f841478d171a3211ec23b847d200e3fc477d836d29a1400623e828d08ee46cc77d979d1fe131c60a58c712de2110423b8ff0884b11a427284e70b3210942588461268e17142bf8013087531c60a8814b1fb631c4639d70b08f24002638cc71029631ccb18c47d1df531ce03d8fe898e305440a58fdb18e23fa4055900498e311bc14b875b2e1658d423d9630985331c46398793185158d633e9514ac6311e4807560d8b9a2102afbd2bd0b5a166cad595dfa68e12ac9819528ab87052c0ab8ffe981f3efc0a78f74838b0c9c19181c4981b10848f94c0b81660c2a31bc6370c8a119a5f3c323064e079c09a81c097cb302c5f3878517c9302e3c6878918152fa66078be90f2630326e8c4690966374245ac4e30ac222d428c5587a98e1942ab9c29d1aa153de36f84b8a98f1d1c3ab92f2a91f0cc41918278a33b00b43ad965b0c960a148ce528b8a76577a406c2310cb21d9a0ccc3b725160664406884ea9130f0c0e24253845a0b4c129546389c659fa9d1c4ef02754b6e96e9640a4530104222806689471864251521982a24d728cfc71906e1453e0b794f6a12f126421f505581365f6a7c4c09f1f11402e268843e9f13060418b84ad01b12e867c48ba10f1e2e227c4c78d0f2e2e3274dc561307139f668181c09cef00cca244e6b97de08645de4e178096174421d4df38dbe124c25e40e581ca047a6edc4472de1371e289850d0a2e1fba284c4b10a111e9614387a52be11476235985928b614726ddc4532b7136de3a386be9af311445864d538c3215ac2b884a38cf64bd2179c2bb069a1a041349379011e0bcc00984a29a8b46ec02182ef1eda558269fc2f707662efe8c48cba820f03842b78569039213dc08347998f32544a0e7c34b0d8a073c5df921924c9346e1af870c9a1b0f1499d4cc5879a5f1265dc6cd22cd236636c96c290f3362490c8bba899713b42a0410b81c2042a1dec52d077a132cb39887911b103d607a95868fef039402d410981c2123c05884cd0fee0422659c725248e1942657c49f2ddd314e18b80d684c7098c01f803d18a5098e031806504c645ea652c47d08f63992203c4072711328e55287651ab5327628884b8954b2a9464b4c05865a0cac190832f180a05246594c9982aa051c68d4c958ff62a2a552cd8f192a2a946a44c95aec23522641cc951905325e02e8d8e992b35240f78d732ec2143c64a8c99195d32563b28d491ab2097c6554c8999565d546b347659a921d9437ecd8f03de326437e47659a921d946448db69917067c9b54c8786020c1427795c28ecb35243b28c870df91d966a485dd0eca17740028bce8ecb011c3b294ed190702d46c74bcf88a22c4a3b2c32f008e4de49d146fdadb232ba35dc7d70b02127c6e346b183da022a07dc32d064209e46424005800a1ac414386fd01f6189435d46fd8d6203ec00286fd0516354a37ec6b100e2001414687648d63327428780fb000a0a141448ca32c2202d46a240fb800a03ec34586871a1a143c37e8bce81f7320c33e86b101f5320e6418c8b0d061bf2645c50f192a5d846458cba992b11ec6414c8b85160012641c50f000a5d845e7c28b195503ee0028285192e189433e80fb00ba36942408d6708a63694196832b1226334c16582af15b12f26023971e976b01746b34b338ac606ac96d40059b1e11ec0024aa5816a097c65749a9976a2f3c3c487930f2a31c2002c0051b7d2306360984b0f0a207446096908e6b15cc44988450b25140617f8305233d0016280976100091406190832d0a021cd413c800506060bfc303c29b043d140600297550a02181c312805d1351181eb1497ae8a0300142808606952b24943c6891c8c0f334c8ee8b7c8a035d5402e86251792075c4878500800b181c66b847d000a26a62418d66800b2ccc39a8607135232bc23e832d06560b341608d9d00820a9c9d692a3131e0a7428780050b021624b698d589353181c4d48a95195526a659986070e6a26a402e8aa51b3a1b948d949a98e6a181c5998321065a0b3413c8c8b190626a40024c8ba6de1f9c4d489650c552cce3038b33195e181c643cc991b1d2cce6a2847d19890016bcf889d114e207c3f480052bc92ace153979f2f1e0b5a4d4c5812ff5181e3038ab31666181c6438c8b19ea26a2645c0b505765354a8f847708f235e2643c6071566143c6478cab1a8a009403a87e712ca18ac14785812f012ace312867d0d7701746a246078e6a181c312805d1b3a32ac35d8aa5004a2acc0238d67232e1f543f095f09567189402e8cab28c646ca35dc62500ba00ec0eb8d59005a57c43f388310d76518c16b46bb86060bfc1239229043d181e166873500f61aec0eb860716f91aee03686bb0d522acc64a85b7081633d495080311916321c6554c8b994a322c23b8c8e994b093c9fb4c9586420cb416682792ff53206bce91b2956732046ce4ab1956e2acc2ef8ab0966707bc5994bc9aeaa52225bec90f03ae3562599c90f03ae34fa552c05d191d2a6e0bb93a08e6b1a0433c87350cfe2a6c6c79717016a19e4340807b154a) (q (ReplayFast.packedGroup 6 0x1e5c3c68983131a261c8ba8679319b024478758cb8f261e3452a864114916326c3e98a50f261e24ad18a50a0db61f44f889ed0f0a1e444fa95a313c13c3e83682af05523c3ac63ca311232183448158c58b4e117c22a864b0c16629ac2dc79312394f1e51888eb278e0a7422f84550ca2180cc2d53c7946200841c88395278e18e411253c788be4f1a6acc05d1ab16306030844ab17b1e444f058a58f261e54513583d926a1e4c4964a3d802a46ea518c985081642ea4c2c5dd130a2464c1e98a50c8218e451884110042103451e9255044128c648c98a5000a26142ee8a310bca62f437a94c68ba719842e958bd8c721904c3e98bd0f1a62ec0108391044962f6208840d148249544c658bb882210344f2925512f928c631c800514621bdca6358a5881a17742088985123260f4c5d98bd0ba61984c3e840b08926292c5ec40b081a28f42f28a312dde27fac5dd83d123226142ee987d122a104420685d30822103492a86611312262c3c2898cb07b1774208840d307a175c1928f18b10f262c3c4898cb07b261448a4d638a6613624c2c985307a62ecc5e85dd130a358cc1e98bb310e102c51998c13187356ca6358c188be115410c86509ac7117cab68d62b10f621c52258bb8bba561c1af89e8b07b26142ee845f08aa60f4c5d58bf8bc2261ac5dc985317662f62ef8a44b17729141e9987d0816103c37d878d312e28cc52486f50e3a356cb0058b98dea62de38e92f2b14727b42ef89e299770d0465d4985b146261448885df123962d622f98b3911a0d6c5ce8676930b5a1cc5185dd004226142f085e3146a62368fc8222930b177400a89850bbe25fcc468988b14718f4c5198a1311d62c62f18a02b15f4184c55c2871d4d628e2d898a3168218e431e85b90822103cc55962720ce23bc47998ad84f623eac55d87d0cca249449098a98f0a2472c53c921123a1e4c47f58a5940628143c28a06b147177430a8692934f26cc4d3589fb13e262ac47d88f11d5628601095389ac7103420885d30816355c6b08d630b7628eac4ecb41043d621e2f18986ab0f117c22a92490e1a1b5c325461588be102c30a95871ac619f4ab65587881610342408d56a793627451f4615852e117c22a93c92b0e0014a6386530cfa0084c4d9539081a10442e982cd310e1852c4fc97d0f262622c4eca3d0f262792c43c40b081a621a30ac40b081a11344bf8a0313fe281411786c10bc61852c4dd87d081610341338b4105d21134c4cc9d914061e4c5025587859a328cac343ed87da42b42af9024b12f291c522879313d162565118a470f222912c49ca490f1a2912c48ca490f12291a9e3c455278d0b7e1ad82deb11f178c48e55b788ba56dc2a4588da37e0184227588ba23a528c89152ad8dee0cd419c86f52559622622a80810726226ac43c0150769561e22f8455052e561ac42c6e7097d620e3008902a793117c22a93c8b103091c07c8060b0ff102c206844b120561f6889840d08ee43b2c3dc903081a102c224586f8042005400f9650ac870054b21583f801645e4c3757bb80da13b4c1f468daf761a32943c327250d388e0208e22a4fb115c275933d24fa109ac3cce851ce60534760587780de13a46d7587582c261ce0d1881881a31464068851eaf43036cbd080d2b02b0c5c14e8173302961c65a095388eeb1dd4a62586f831204b2c36c305014a5802c35c19d2f2561a67de854f1f693f2e7e885531f95570e1438f8e9edf570c7b78f9cb0cf5a6490b866eb0cb1eb468d5473a8e642aac31c4eb2c0161862769600a0db41b41538f2cb0bf301c604878b17f938d61438e34b0bb18e45895859850e502ac2bc7770ce5614e02082430bad4ebe22093ae94ff570c53f8ea2ad2b02c4bc3488d86b60ba442547418bca1d0234ec6270d921794b4988bf1172223c446858f0d3a5a52784c47d1e11613673681531d45612e1458fb8b0730a2c81f49b3936a1e4c4d95791af220074aa0580184d601a48c58357043d5f16037803d3001522e277948aaf5f42347a981ef1c7933161ae83c1198a0cf40758548af1f111c22185d6acef0f0c1e0808e981b1b8c60642df87820b7c20448ad868602b436688ac8d2f1a5caba9166977703845dd47b78dae1eda2dfc3470ae608bc3689167106a224445584810b7d414e271851e9eef1b1c3c5830ba0a60c2a0acd67702b220244274e89a86a10fa73acf7702963a220adc1590296056a607ce750296303a0ccc12903315146a288090af0f0d0cb45577d89fe3ddabb0c0b3015e24aabaad0370aba444ab33d6671d55372e05686cd1b955c5e37b824106795bbe3008448ad3319bc1208672ad2f11ac2d9864eacff15f42eb8411004559ce39b95e2a65b186433c866e8d3312b425a932c8b2b11b4abb45918b221a642ca4f25a5d208d4b644be989063c925f2cbe517d158263a88317053a5822b32c29d0c994cd614e9334ac6b4dec7c49390ac63139c38f8520a9a30c5cc0c957298e71d1c3ab93d70b6612bc591957298e331a463587931845052e638814b18e6381a658c5672cc931ce6398cb0a00b0a2c8624c73829631cc0f796309fc32cb45958793160131ce0a58c731fc201ecb184fe19fc231ccae1815102963f6c01581432009533623496a9095612c4b6980410886118c2738437275a533435f54998cc21f02802cfe908d2) (ReplayFast.packedGroup 6 0x1d22129c5dd123a1e4c18489c284a317fc0588a3505c2238c2fa83d730fa104420582e50b6e1a8c36e989710e62704526898d068232ec2e9977f10764f244d9881b04a2627c10c899d04f6274c1e5816f06f10946118840b081a0b4c12982513162013c226487387ae102cc3e82e5082216dc36e8a3c85cb17fc010822511c60e7c2ff8021044602c411285f507ae61f4c4b82e50d2917fe51a80b11a39129e208840b0dae17fc2db40b1946a61f45f484a701625a1cc4844a7b0fa238c5f485f507ae104420580211f0e1b5c26485b68163238c4f28b41146a61f44718be927f602c43ca82e109ee26fc5118a330da232ec2898985107a283450b8873091e129a6b1c021313a089268ec8e330fa24743c9839d124133be8f3899c94a31e5c5224a2f94a228bc3c68a2694a31e5c3c78a5097d31bcc1708411081e1d241908ef4968f102c2068609089128f651a8a318f2624824f2ca3123a9164e4f18411004210344db82232d0a492c41d89e5111e177c2b9859285c30b8451ac5f511fd28c601085ff0c163e1a4c4c60f04450b8648c88e3081661f41eb8a3105c20e644cd828f149e0f6ca8d8173053626240108015217a1cdc7568f9d17d24d748dd858104460d8c305926d046a503c13c499bb0b661f24c4c40b081a429439b909e930b103c2068d6285c361f41eb87310bea00841708f8709922622170c40b30fa0f5c01082e1168208948fc921f04d2266c5198a4f130a189c1ed817720510b86c3e87930e6217d41eb840b312e26744c690bd05c2189c4d98a3505a2180cc4d8a4e9463238c49083d7073e102c51891e711dd28c61cf97e485c30f3c33282e0943f005404591bb0cca568a50ad1c31409255636c84b881630f5c208840b01621b5c2db85ff148d02c62058021003e4fec4e1822306c632fc5088955126e035c0584955a37e182c52340b181623e6a4a9d87d08ba1154205840f003e2554290879312a623649fd86d912f9280e36f84be939b117436c8d1c932333bc3a4494fb0fa007c06980d903ea2364c4a45f58bea246215ac3c105691e8e22a889a8beb62244a783d70bea1e8cc3e845d003e28541c989cc8f470b9c17182e911de23ccb8d837b315917d650180210c1617d417395388beb253cc44801506be2e748dd8a030c1617d42ff83d7081642f401087a32c4e39a478791fd1321253e50f894f0042280c2ff860b23f9287e501894f0c1662824a7c3d7129e5f941fd8a1591de102c4c2499f87820b024a7c2e703920f5c20590bd140661f41c6839306fa0e54348894f03da07d448e88e3124223ec47b88df11ce1cdc1a281291b95253e00f839308ba0df409f8395071a0fac0028455081600544cf851f129e1bd433298891306034c8fb936c94070f5c48c8a0307f61a524a7c95512a61e444a74a0387ae102c48c90bd3112280c1c98a1507260e3c174971a94070f5c48c802114060b9c17489890441280e1eb840b123242f48eb988930fa280c50ace6911dd280ec44845d003e27361c6837d072a04fc205801f123a248447187852cce2494069835d109526ae29b877c8ba7104420685d29313104420580210b6e0c6410f49859cd242f24c1cf6f168d25f606984be87af0f5c5184615881600542068605ae965dd21ebc3d7130619e430a898487af18144be89830cf20f5c30a8989147a0f049948b9c931361f44c486b1133f267c4d58a2f0f0a28aa4d5c78b0f2229524cfca4d14a21e1c51346b1802a1ac24c4c01529da37224c2c40b130925f61eb835f12fa091c01088bc930b0b1478788f29307117c22a86050b4e192a302c97d048e18141ca83d692731b7c260460580425b1a2edc411081a198c2ed43d787ae23fa264c4c9312e181450044c98c0217fcc4c43d788161854832898330fa0f5c264458d8b1a29543c78a2a8b1b1e543c48a2e899324843c4892487af246449c897d30fa260c4c289890bea17fc1eb8795147e28dc2df93fb13850f5e4c18921127225f44c189890bfe17d4c3e83d705a60d1c4c28625081e10344cf89ab143e2874bbf86ef045e1b242b987150e5216344e6888b05f2224490887d32bea037426484dd1429267e49c897d0cf20b4c30a95a3002a022c16288f2931361f4c2d8920927361f44be82d313060f4c30a89391312269cc4b86650d25262ec528a4d0f2e28aa4c4d1f9237e23dc8fc9305130a102c00f80d71f3e241c05888de92732614c3e840b12fa0b544c1801f131226348fc898b0f12271498291bf01ae284c927893893170a744cf49898f1a632c4d049838816630c2058d5c92fb262c4be86f31dea0c84a63497d92fa262c4c1898530fa102c20789892a320f3ca898525148a0d2c3cb8a2322ea14cc4b48a1701c648bc64e8a0c931361f43128985146225f492893c70822260c20686790bb656d44c4860d140556d61a5878d1472290436185732b6a16329e3c45f08aa193cc658a44a4a325f44c5987d0c72624c4c58a310c4a102c20786f50e3a3564928497da78e28c44be89e90c1a276264ec6df1939262e9e38a3130fa63144c5498d94a21e24526498ba78e28c4c3e989f130e18244bf4983a78e28c430a987d08160054c63897d12f226344c598870f2a261c4c186792b4663324c6d8c7130e61f430a8a31278e631c4c680210c8254e24c6c97912fa102c00a989f1312)))) (q (q (ReplayFast.packedGroup 6 0x2b49fd8143070a056c27d8515089f590c2274515b0fa1e544fd89b913ee281c8df83412d162614497883d13f207543e78bba89f702b40a1838502b613ec27f8a0d0c1227da27dc143070a3efa056c0ad27f6266a13dc14308ba1154205840f134102b60a1987d0f260f4c22e84550822102c207840d04f6147c2908385312e26344e08a5105ee0d04056983d2436286425f86f10d465dfc4d383b107ae627c9258361279208c45df84c781ba038c08f81eb12d90f5e1d886f106820bdc11682d3197620d441b921110aa037407183dd12da07241e88bca84f761f4010827b02b6072c128836505cb5a1c45e427b8f26102c4e080b30976283a128d761137602b449841cb941a02cc4df415b881612ea058d87d08160f5c058814302b609440e582e504f60e1485e84c714aa1cdc7ce84bb1321131e0ad987d04f628d420580b102860b941c281cb08ba007c20687891386131c49b81d5015a3df47cb89c50276067c2418ee8898f056c13d802106ca285445e427b84f6056c37980b10286117422a8411081e2fc4190874884f7056c36a82e50162050c1eb845f08aa102c3ae92f904f50b960e5815b0162050c00f82e084a3072c0ad80b10286007c12882e181b2236406942518bea0b9417089b713e2056c05881430822102c2078385074a419c36c89db09fe0942172c15b0162050c1eb845d08aa1b5438e98b90eba0c845f842e182b602c40a183d708ba1154205801f03960b8446c852101b20b9405881430396007c0ad82e111b2036422a845d0a42102c4e18a1101663e7427d8a2b14a22712170c2e10162050c0ad81cb003e034c1c283d708160b9617290bc870b117422a840b081e148436c84be85cb61f439b80b10396050c2fa83d70816284c1d586db204a0a541ed8a4e85c302c40a181cb003e034c2fa8455081624dc4e181d5015a3df41d2877d2d9a48b44e24253948e1e5451141cba7f6056e48e815b05c2072c172899d05fe1b84c5c41cb82b628c4c3e415b85c2007c058814308ba072c09f82530bea0f5cc3e8411081610344f689c90dd60be41c2989713e242f42e986c10e661cdc3c893c913c2056c4b0906d07a216bc29b86570cca277438789a70d4608c42db89e3314615cc3b390a32192224c26388ae870b17d44f682e104a6280cc5c86dd0dc2278c49c85e50bbe62ea172c2e10162050c205801f132a036436f8d5b31710b8600f80b1028611740e5813f0bea61f420582e113da27d43c289f105ca0e1428a8a3d130514562fa82e1070a26dc4f6987d13ea1e144f8851b0162050c00f851101b227921c2d87d0bea0b844f689f50f0a26544f842e58f4602c2170d87d04a62634170878d1492001417284110816103c3a495a90dee358451c85df14810b964ca8a3d13390b86c3e898d0bea146c058814303960f5c522800505ca1454205840f29ee0b82172c0b102861044205840f003e21cc28887491382036450780b319e5072e05881430bea0f5cc3e801f0396146c2c9898d0e460e14ad280d9133a283c4e08a45016617fc1724593b0fa17d40e5851b0162050c1eb801f13da27a44fa878513e21c8c1c295a5136e036436389e5247e164a28dca2f1151072e2fa987d0822103c833877d0396146c4c589ed317a27c228dc0b10286117422a840b003e0e1436f80d90a360e2404189832d9a1b6a0e5c0b1028629448b8415b9392050c22e84550816103c09483711fd6213c1d285211012056c0e588891259094ec3e82530bea629a18dc411081e0c6c8334a5188ba007c09f89ab027526364c687930f1a29524d0d8850a41094e2ee8253132a24e23d1c1430f4526561eb80b1028617d4c3e845508160e6c4d0808323ce1e344ca49a185fe1b84c5c845508160e6c04191e7134124e605881430bea61f400f893901b21b7c51e851114a21e5c5178a2317d31bd438e800525e5294620589e10f16356c6ae98b713e928f60588143003e036436f8a278816103c25c4939816217d4205840f133a26dc1a286c713ca548445c8837181624e44ed49e5b0fa17d40588a0313ca27d43c589e10a22276c05985fe940700144f449e58dea10442078748933b61f4205840f0f1a280c058814308aa102c4ce89e51322284c44d86da942702c40a1845d003e271409f96cd0ef92796058814308aa102c13d83d708163e84058814308ba115400f813f06e60e2404186db1cde5b34145951313412716205814308aa09ea4cec99d016126ce4ad80b312c5267622e84550286146c208840b081e007c3ac85ff13221bd48ba90670e9204ec0028d0b12d204a44e74991942602cc4e245ff8822102c207899084a702c40a185f530fa1044205840f003e27b412985ff0a22283c43989c101b202cc4c8ccf3132121ce05883d70286145622a840b0a2917fe205840f29ee29141eb80b10286115420582e50e460b8428ac39b010633ba170c143003e036417042e587ae02c40a18021003e1d7491f86e101b20b841c4822485c3102c0a1845d08aa007c09f827b9136260a129c14308ba1154205801f145e289c37a871d14a2001497986df0dc2146c06c8a0f138213ec128c0b31f3902c6c3e8411081e238c1708a35016217fc12882530a2a28bc37a82e5144e09ec52842e5b0fa238c1708a35016217fc12882530a2a28bc37a8411081e1e5c511827b800a) (q (ReplayFast.packedGroup 6 0x23ecb2883b90caa22dc4489291101a1bb417388f30a4e239c39f8908880f00548dd8d03261619fc03d80b0815b182c2ee80ad042e23fc49088f71b722472056c6030c161774208840d249602b43c18921122a247448888ff11de1b041a586270ae65fc437f4275880e113c13a987e889f2d7c1338407881600542068921015e24643458604845f1044206822d045e23cc63c891487bb039ca4443d788c254220e5c32f03950ede1e798408767051cc1f438583de3c921a6c17b19610d1e64c8c0486871a0c203431f8ac2518a18dc6f517290be623996b085ef1e0c6aa42e78f0e251a172c5ad2b910966022825885c30af41a642c78daa6192155c4972515094e1e282c6815f1cc4057425185fe3382114c1bb2f5107a60159802839b01145f641cb864e52120ccc1532f9d063601396d482b707240c641598dc65a7a071cd7326ad037e49080afb0fa038c0578021002a007c48e87912ca102be05680af1232037c1ae856f02b20b9c4258b8f078656da0acc91901be240c206959d0042102cb77822081bf240c48c80ad015e102c00a840d01be2234c6040e382b62462057c0ad0332117422a835f0396038c0f9852101be073405740df82b22492057c3eb03e6007c07181f508ba07b409d835f0de600544c280f7067a08a491a88fb27f6007c06a845d0276037c4ad892b128226ec09480af2ef9037e17c801f01aa115444d845d0276094c12882ab09fe24c44b18a090686037cbc383b703d10aae73a812911cd094e17c89491276249c4a583b70686037cb4a81e98de246220e5c3eb03320d7c0e581cd8d52236a0e5c199003e072c0e68393071a0b84c4483930332273400f837d08ba04fc1298021002a61bc0f48713128907a620684fd1cea1c4c155825103d226cc09489ca85573ea423b8fb284a7117422a817b0a3d07360cc81cd071e358a0e6c199039a4fec1d441cd86f6358a0e5c199039a066422e845506fa0e4c1c6851f129e27340e5825305ca007c22e813f144626fc4e782ab12a10b96379801503d2593c307806083970d7c0588d1b2b0e1b5c4a881cb1466282c7e685891f9d0aae506923312d1094e205840d089628020e6d3fb1ac502b605688fe833302b447f987d123a1e440ac8021002a007cb28987d0f22094c0a181c908ba007c0f681f50276239c49288df0332073447d419981be0f1448c82f90e320edc1b88199109a149418f8dc9188a199448a823111e5094ec3781f311c507361e2923482b3056449098a930f905669fd987d02b607340ac80210f7228048e18222839b291c3c38a2282b705641af802105c9056605689e9168e2762056d87d015a1d7c3c4898d31222d1c50240ad815a2482071c40b081e007c46c86d9197e05641ac897c815b61f43ca899b01c602b42c682532efe1a8c936831a815b038c056899b0556056c0e68b470bb6281c4c2977f0d461c5439496c324da25fc4fb89fd125e27e44e589ff068e08bc36580e10de2123c17c83af231907360ad987d08221034c488a0d1466261463c86cb1402285c51d91c30de2123cc5f857327f626fc17b8cbb106a20ec3e9888f0e66163a0add87d07a61044207840d16821b5c2f796c3039a62445068987126628ec4c290670d960d1c377822f142e273c07082f9075e484441a9265137e13248fc40e3815a266cc3e80e3070a0aac1d9815b31222d1c503415b88be10344c289ab2b46056c38a83dd07ae17bc0e6867087bb113c5a385fb2d590f5e32b8a0112fe27dc4fe89f913961984365848f05f220944ff43b3a386281c0ad86a324da28021c2d87d0f2a0e1218dc3b30635038e4cd987d0f2a038c1c2c2532d0e0f5c18dc385143a07360e6831a87af61f412983b38c1227ea1c2c58100426232155c40b081e1b640ac89530971038e15580e286372d04c5040e3933661f4c4889b112d2261450b86f101c628048e1898727f60d1c1168d3f137d0aae4cd827b968e240a0e6c63d094d0566205840f0a262552056d87d0f260f4c00f8143015a02a425f9897131626340e680d3126a505406a831b03aa274c1d7815912da0f4429b8c4504f50566205840f0252056427b84b8839b050cc3e84bf1316263452883d3312e02a43c9840d070a25b40e684c70766033c90d89c107ae286417b83412d16274c37880e3106a20dc394877d2422202c42a977f0a4a066c1ee82ab134d131e0e680a90286007c06c8a0f063613fc4e983af0252056225fc143003e12fc46c93fb01b112fe0a1801f2f6509ee9e4827b0dde050cc3e898b131a29441e9989701521e4c208840f09ee12d483389d305f20ebc1eb80cf126a0d240ea8159025225b4c64941d0cca28644d380e10462483a1ebc0a90286007c4e080d306825a2c41a8849233e25b41c2c3d103d631d213dc6ef30fa26344c583d3312e1e4c205840f097220a43738c4d2efe270450c89a705ee0d04b4583b1046220d490880e312da056e1e896aa815b02b41c284fb30fa1e4c0ad83d704f627021ebc14330fa262c4c68a5107a6625c3c984110816103c20682f706825a2c41a8515307a486c50c84bf0de21a8cbbf89a707620f5cc4f924b06c24f24263823124211456c3e879313162634205840f03aa12fc6268a1901c222b227dc14330fa262c4c683d3312e1e4c22e8455081a148450784ff1f52120c50f8ef0870b) (ReplayFast.packedGroup 6 0x1ec78a484d89da119a41ec6832a1908fe14e96fe807b004c01e823f043d1f3e437881510da20c43e7458d82fa163241dc4ed0c42119a412c29104c11636134858c903b07bc722481b86760cd40de92c28d330404777412f900204ba0bfc4e3257e11c4035860d0c4205fc34c9500901b18649ef480980f63d4a3fbc33b066a06f4a0b47d381ea15223e7c03b25d24b34150818705ae62040ee47bb852a05ac03e47b98576145a3d9c49f2f311eb6ab792be8f470aa4a544767afba0cf408b96808ebf0b7c5cc84088e8355b439fd19b08cd1cee96e80768e3f19f414b87472a291c6e23e8f048e2b0a7463986528dff183c27a4015802a5f12378c0152f7518de00a86368ddf0054b1846ed802a345a375c015276d1b7600a87f681eb005407a40e5802a039202cc01500b108ce00a82328db70054b5e46cb802a4682363c01523311ac600a8ce484a3005412841e3802a078a2cbc0150b2d1aa600a94568d1700547ee465d802a501232cc0152a2d195600a959e8c2b0054950460f802a1c7a306c0152a21182e00a8c408c130054a614605802a1972261c015098517fe00a916e88cf005423345f7802a457a011c015004517d60a78fda8a1314243f745f38eda15aa2f7c53d05d1178627794c12745176e27284e72c025c8a2e9d05d20ad16fe14e95dc8b770c5c9a145af814658022c9c5710a85163e2be86768b1b5f4ca6495988a071294281452b89365802139c2731695149e00a92bd08d201b499e84270b42371c2848d188a371d4c45a45178dee608a130c68104c2020422c956c8a2b50f42a445138f3e544a179c5ad05e5115622a904c89ff1db4c3344fda8de514227dd04b01563a4a270c293053e519c3438269057651c2264c29105763512263c6830ae112fe27193ba89731cdc96744a7830e06d49dc8fda891f55cc208960e854b00dc15291ea88bb082c1124455890240c2227c221044e082c37386be82bb0574b504411847217cc90b440f9c3a07bc791440d8e221f1a205c7110f790eee24b8499287231da1dcc6e326450d1e23e8e5c8487612c73940bd8f121e3459e40b9817a000c05c423d802a08f4121802285d3005499d98250e1d0b8eaae9217189509ee13d8147252d09ee6928fda84eb52643e3425797f62fe42f08ba884a708d4338422f99fe509c76c8e991d8a066473c40df8d8a6112058d04b02023f12056c6cd197655d439d4021a49a19ca00fc2d11a6a45a200ac91904f6005400f8902802b113c00a401f9232102c20684490896013c30685dd003e2474483802111d61b14056822f05a6095a056c0ad12320014c5c86e12a32102c20684490bee18342ee96ef003e268c4d789ad0b7e25e2010c01f00422a54c3e4021815a00543d78918803f02c447f4015802a001448c40158042007c00a965101be094cc3e80ad08ba1044207874331724afc49282751b69094e05888ff015a1e3c48c8be91249037e05888ff015a1d3436a987d0f2e2472058c0b1015a037c48386df0822102c010839107fe0e5447b8a270eb6358c112891d0b6e177418440b1815a037c48386df04a6238c05884110816103c17182e9068e102419a86bf0e9220a21a3c39507220d6cb8d42e9815a037c48386df04a6238c17198b9124a0e4447b840b0042103c00a801f0f661eb43a99651123a13041a280a91eed0b8e129801f08ba02b41c0813f0162115444d8321065610243a983471a5502c605682e9059a02b40588aa505c61b7cc5c892507760ee4486444f815a102c2078c9c877302b4205840f193a0b8e06f890684a702b406f840b081e241c36f85170971037e06f80ad05c6094c48c8657015a1c7437a82470822103c00286610d7e245436e86d50dc2623c488891d11ee22ac44b952085c7249448c80ad0822102c17186dd0c72620c2db42e387720eec486827b123a037c205840d1222240c2f282e311e6113c40689150bee1122227c2e311e609ec48e80df122202b444c881d0e820e5447742e3877209ec48e80df1222179436280ad05c60f041c8840711ee237c6c492210e050eeec3e80ad0f16247448c82c70c12240a1dcc0ad05d31ec448c427584ea0ee206fc8eb01be246405682e90f62240c306869281bf23ac0568411081a2464002924b0f6248c4c5a987d123a0eec06f98b887772494b13878b249a1ac448640df815a1b8436e8021072a0892056c0df123202b400a987f00ca0eec304891c869f0f7c11140df815a0054c3f80651232102c20696ef089217742fb844f01be1e0c49086c12d2222fc40d834f30fe013c488953b1229117e840906f0b76421213ac5250a4e09d4484444f815a23aa203c1f5231d0b2636382c8877702b430a43b98a56239a185c6f30dea1efa157c2a9055e3c4a056c0ad12310b9e193833704f10b261a2830a84eb103c20680f309c102be1a88700815b61ec056892104ea02bc3d3892484eb02b449080af0cfe1e0c17383bf0c061774208840d249609d438b83b90592245448888f3101a196444a83ba87732484057868504ea101a173c0ad06b6180c30585dd08221034925800501be1e0c3dd87a7124a0b9c51f8a4d146e275c5158655116e2244948880d0e3624144da852712e21cfc50d42e78bba182c30180ad06b6037c3dd87a7124a1e0c38b8411081a492c0028021002a007c48a891d1222))) (q (ReplayFast.packedGroup 6 0x5314507c3d12a2528363c1856894174fc4a1c4a09af3a0b5a503c453120114f633e853c8b8317042f5453d85761b2c999853d2989281629f8dba940714cc2b64a018a7e10fa4ffc56d155d27f673e808a93f7156c4ec49f98ab63d324fbcf31090e4392440d38b1102140a4f8c48721312796125833c93c73fbca0d8fa493bb485c33a43b588f211f479a403d84ce00f41da410d862e05cc086956687df0ae41f782f093b7153caa249cdaeb60b024e2c6c910b1270eb8a977293571bac19e49a3a6aa028c011493787fe15a23a2c67b0ea240022ddc29d2e3113864f889e4891f1e345cf4191a3ba064433e84770c325d244ee8483285e17742708e5b27c63c820c8d1dd134611dc0c8819589063cfa0c8c191091e11dc34589cc8323123c2dd81910c32278c2d9892e8323123c2dd84771386065481b861908de10bc20984491202183423b89ab126e06fc54b818b03223be20cac195091e16ec23b803b0d161d124e1c48f0b7624ce30c85a7125d1d1623786cb09ce139430c875b053a24bc66d86512c0227144e1448f88ee41ec23b8e2f091e276c23b8745126644348cb93e70faa0a149be493388de186433c919c8e8b123c4ed842f13c6535c23b86190cf25f643a287551242166c49949cf99f633e435f49339b265c0a247c4771c5e13dc4e784f7091e169c01295f10fc61f5c499934c93eb0a744b8801d1aa105760cf815c93db06b497b45bb93ba16ec4f649f188d65f649eb860f272d27b623b9109139f120c23b89cf1e7e277423b806d0cf218644f290aa93c711dc85549cf93c64f944e7474190761d024f4c54f1d912796a0197d91be64f5a4f1c9dd08ee57bc75f49dd891e276e23b910893933334a7c8fda935711dc8854969889a19f458946bb82ee5082247c483091e50bc4b4448f9392276c35d84771e8a4204217950f0afa0a5c247496988ee272483d46bb93b618944d589c9032a0a5c33e8477085e0c5c4b489e12a1e3c846f4802d00721aec4ee8f0293c315f4247496988ee10bc0f7826712d23c847c597d293bb05ccac887dd10ce353a35dc02d02aa553475294270d761f8a4edc9c90c4a26ac4ed8477052e3ec423b93e51e4203c40f7902129ba386a4edc4771f1e4f9483149cf88ee3ec24e4c4831391272ea479236939327244e5899a939311dc88684771e7e18944d589c9050e11dc4e749c988ee4424345842f0892272c30c956d251e11dc4e490ab0c4a26acb958581122127262b89113139230e24ecc1552c821f9c3f28831102627624ebc29d13ad27661ed82d92736077a4ebc3172b79272e23b89cb2219274e2b48b0c939718944d584771e7e19ec0028477085e272c23593db08a21aac14391092eaa4f5c24f9555234a055457d8d2d0e29272e23b89cb050e273e9f38e2e939719ec0028477050e273488484771396444a4e6cd931b79272e21784490ae2272414e8bea9393157481b49c58cca46ea4e1c3290de636acac08b9d13830a1c5f249bf8cca14f46eb49bb97ca0b54618974d186526e604f809d09e91ace3598466936f01bc04e80228f3b1e74a8949b5b01619c24d9c99d267526c67798f271f8237b24d5c9ab08ee443a401d43310064ee24d7c44d155926b6105806d039a5ffc11186db018a032444449aba3ba268a4d3c49b014d268e23b8ebe93431b2c3789862933b0cc490b8a4292ab4f5c2358619278a25524cdc619053a5a5a4cac29d26b12636037898c93234e44214498d813a0b343b2828f062e1b3cbff85a12a61253e2d9894e931755b46a249878b0235424c2c31b0a8d25fe3a486bf067a0dd41d442dd851e0b724bed1e3303125e6142981c92e30c5c0b980d292db0c1c05c496985265e4413397d3062e16c4b0384490e220b8a367c6cf272e5b9a38ad3d7096e12bca04846b0b661c524add77723751aae6de86ab12b5258e0b99573062e044c8d6496197422dd24adcdbd0d96504c357954309e9255625e84930d9523ce08988f292a711f478e49519e2e4f94773494f8eb659924a5c46f2dd1252625a9474928f0aec34082e104d2208c1fa83e90a2e13f24a2cf892dce1b3cbeb48e780da11a4473494189661bbcb1a493b89c612fc2b087530df21fba49cc0190036087a49bc61908de24d603784e908cd24ce123823e92635804497c29d1be1230e3b988c287b31ce42c38628849b09341ec82da92230a74488492d8cfa1864ab680e2901b11bc33d880c92574af4ad5884129c5249e7318de1197236f2492c29d0ca5248625593d6923b138cb2f484d8c3a213248cc61b108108f611e967e922b125c26c490392063d32488c67b2b9d207640e8f5e921b061c04c490987a260a247dc46911f5241e2b48b28920b45ec902490383de38e247bc68111ed23fe02797ae91f713a41a648f78576145c9f748f3897e4b640ba8e09034e1372131c03b04c51e963f088210f49098e681826291df1b9c25e48eb86d20a0a473c527117e1142471c56d1619237e32f846691b708f4bc748bfa57a166c2d695df085922f627192bf261d22d69879526915f41ac78e48ada606119a455c0a32fb522a62ad8d00912f186441d865308ce0e743ab84eb1646089244ad31f2e9505fe2b1817e9127044c8ed93528f9f226c0408143050a1f3a447c47d1eb52226b40956290e715347a7485588ae1ddc0d68548909f) (q (ReplayFast.packedGroup 6 0xf1c1d580f12bfe0b02078c29d0756050c326858101e134d66368c6b0f12308a4ebc28713d11ca6a13906280430a7432686192ada0314239845b059a328c4eb82651a6a288c51a9561286a1dd405180ed030a580404583a907561ca40104d3593ae099414e864d04220b3465186192ada11ac22d83cb0ce62e8e2298b7887970fec1d183cb0e52270a5bcc2b9056250d407a8438960f2cec3c38b3893870fec4e149d788d6114c14e97ab144e0b34651864d0b621864ab680c508e6349c6c682f50ad60fd41fe8a051a6207145a387fb16f107160c2837f174503c669891b718e228da062c46b08ae116c14e8619062e071406280050cfa18ec31f823f1aa2302c173948f04120cf48f0835b2b7a5b5c1d140c581e205cc18b846b053a349c30c956d018a1d5c3a38645047e5e04a9886bf142a12448e689d6818b11ac229829d0c9a1864ab683171c2e28fc07d80c5056a33ccb07801308722c1c9a2835d01d60cf2583c29d0c3211ac3268a3f01f60314679960f002610e42d89764818b03c40b9845b08ae11ac0e2829d0c9a28fc70b831707460314173948f07ce07045838011013e5fba583c45b0c3217fc2b587c70efa2c1c33740c5862e0a741d180f102e6116c22b846b038a193451f8e170c320314b07801308722944a9980eb13fa15ac3e3877d2d1a19ca528c5b108d65d946294a3f9c2e16c430c956d08d6116c14e82cd1446328c1228a352c1e004c21c82f507ea281419e80eb152a314a078c45b08ae11ac0e28317053a28fc1d483ab077e03c433e863b047e35441bc82e706b6082490440f1853a0c5c51f83a908b6115c23581c51a4e186432680f10b625a649cc809f20cd28fe18b846b053a1d5c3228d51147e007451d40f18c3255b418b829d2e7e19341d585b101e233cc67f40f1853a0c5c1d583a9077e5cfc52883f501e206fc52041c5862e1a7c04e81671a7a5b9ca49939908a65cf4b9c91ef086e28149b495b9038934962e98a83a0863ef4c4590b4950329e45468a5715022a0c1a281089a3b46f402091ed00c114ae0208271275a008c2959438934f1aa44d394389a33010413880670872084407a97da8be71f1c2f987be9a2f0104138806f275a282a685c8ed075a23a416788f099ff5eac51dc0d908a6034c70b91e1043e004c51d4cf989aa03da062c0c52f5528de51b8b5e99e7523c1ad82528c6f027c06c84530926240431b4cef8f0a31b2505c06f1415339602f91650a4530160458d031809130e0208661098610fa670cb03166e1e3459d4cbf96722cdc3c98b02960f10d455cc529160d2aa65548ab895832b043c98ace99730f348e44a059c2e2812658c46b29352b9e3128ae700ba35646558cf927ca365264ec01904413006660802297ff15642a98be188fa3d625b8c3cd2f492d865bb8b6105a62dc25e3ccc10bed14be33d804700da18648dd8663122610fc22985690a5e500a584cfd721a23b8cb629154960f34c41f1913e955708c42de4aa995525a2455540bd961202f45838b04978b09c400281f719320dec63786be95772ae455d8ab6976730045ff879317c12ec65d88bb3178a5a245e34a11942246ea5b7c041193923065ad8b8b17122e3462f88c116dd327633091b5087d326626884eb087e19842a44c778d6a136a4dec9bd015a28a263ac02d24e531be276932098cb34c41f14c57a79a15a2626c6611401311658b8b150f0a2c62620cc65151d30ce037809d27325f1a618c1b3305130a66148c2718de1e2461242718df209c2605d769255927fe2b689ff16020b545644c05800a547c04686632df12fee2ec8b0897e32c0456d82d115912fb68a2855922612fae67a8dbc97d3284c5944bcb88622c4a5dfd7132d1e14fcb4c4bbb811a4f4a5d4d699058219ca3a5c7c70ed61d2a4f8c9f11e352e8610782170046116c3274b9f92ba19ca5ccc33d172b114c70b425385ce094c13c4b7580822dd25c8d7fb0446007410480d32a8250da5c7c3cd0eee29121e6c3d1079a19ca129d17304a52dd604d9621021e5ce407b4b5f9d9244747de941f21692d2e0f282f4882b509c20a8ec11d86528474849e99d8227a47614b47a7e204ea59ec26730412c8e1ae8060952b5d9407b4a558032087a528c2cd1946091406984531c2e4db23e2c76d0aca1f12527c4d5142929366368c690f1a308a524d0111c9a46147704a4796c22e445cd4a3f9a6e28fa522c66f08621522122c011003a026cab0821f06260cf4158824494470a4c5114a41867a50d4b1084392e86114a51fc0d32a62089c06c826723de285251eca3505e928eebb28438946f28dca138479219d28e677193e321a128de23c8ee0946b0994a1a85fe946728cc2a9854d218e509c76e4a3394663b5ca1390c28eeb186433e956d0526007405080a5043e0894b0082652ac20ac43ba4a338ab23f54770941f219d289e33e82b9144d28c69a2960525d928be23c8a2b03be204440a885f1fc610548614a2b9d2e509c8134a27a98a0f141764a238cfa0ae4a6283c505e12816b898513a86a10e2078c2bb266619f4a62829301e207bc036942f140a0f4414981c10dd65ce410a820f0c9a144c17645d3ad4e174a50fc7570ca528763c288d294375abc70c4a198eae1afa50bc1ad0eee151a50ac4530871284e94a854d18ad28463318bc88a7b19f415d853d2666) (ReplayFast.packedGroup 6 0x186407d864f0ca600143ab8747140614f4a1c804989ea1abc24b849327ae114c02445d9a66217646a68797167d012621c953100924c7c187948f14a514f600c91cf0442523ca8940fb85720a7401093250c3216cc4d887470c7203ecab6853d2c0250e424b97f91b7629922abc5570a9e40e2532c639053a18645329249064629eeb878ba894cb3384a89866d291e101c0778b28936316cc22986bb962e2c343ca8afc8a7b59bc4f341c3803261c40e142b9853a008499285691a4e186433e956d059a328c01093cf0b62282cacd829d264a14f4a1782b929721aec5478a831362415c8068fd122a64d8472349b188fa11e44d88f0c949f157c82e855320a10ae669386190cfa55b41668ca300424f3c2d88a0b2b361c7c14e932514ca293c0a18a910ce60ae41bc8a7b07420c5c4f24a7b8c3219f49e7956d059a328c53d4a91853a544c3be925f144d293e30c867d2ada0b346518021279e160438f9601053a4c94a178a8f146e027c30c867d2ada0b34651942f053a288c17a8a3d2ac2003c5274a8f94ca0b3465186190cfa55b401093cf14f71c7cb0089e72872126c51ec6190cfa55b41668ca3053a288c51e4a6580424f3c2d8829d264a1c2a524ce1b1c6638c44ed8df693d3447c2438f44804300843a8856913d1284622b9327263e1274b528438940747e4944822693d3008431f87510a5b34c459441cf8ab2154c1438ed682b331846368c6916a6305429684ce818b0314c3c814b30d23eca062c9e50ab2154c73a92031f950086235829d0c320084002867b0cfa18ec0ac830f039e302c0628661078a2dfc4f48e890d6a0b9c26d40c58c32008433e8159039e0dec1c7867b23f20c3c31d8005018a11cc22b829d046a4c9c09f85690cae319484889e514ea2a3c5488a8714f61b2446941cf804219ec0ac91f9061e18ec33e8005018a11ac239829d039e1bd433286610efa0e9c4f4948f04f23a245b18cc102c2547c5088a033091284669280ef17fe275c502cac1159927a698f971e839f008433d8569039d1036b6796c0839f008414e8619000a19f40ac830f046a19ec8fc80c508d614bc84881cf1a4a27fa0e7c29d004219f433d815923f21864002830f046a18ec98f8271018a11ac23981cf081927965518e8b02963de24ddcbf918420b545e049a9970a2d6c5b48b890d3a2e2a394c3c92f4914be5f28c29135203bc4dd82d5184e1e4461a440dab4208020e7c005028660445fd8a37081a073c43487e106c64a049bf8edd0a9a3b821b1caaf15922cb434e8b2a82b3008431d867d08d60a74113815906b62e5413c4309964a2bb45958b270bbe0c220acc0210c760a74113867b07560e8c3be836302b215b21b1c6190042001433e863b053a089c33d83a30efa08d419283ab23aa523ca9880c508d611cc1b1818517f65c448488d411a4a2fc211ad48f05ce09e48b982350ced05660b080210cf64754239854b0a5e02f4206848b10d21f840ac8f61090e454a206d123090e3d2a1b1c29d07560584010863b044e54c42358a1124c1073eafe84791faa454c9f28ee082b311e452441358fc220040398edd1d164c3473d40ef86c6153c2ac907e80430314235847308ae116c14e8d270c3255b4326858100420bfc187821b042a04d41bd838f056a50d401181cf01de102c5bf84090d6a05642b4840c827304e453f80291c023e3a206ca15198204f40cf8af9081a2d7c23e8f60881b2ca41b1840d13d20a1c565440d8aa64a0455a824f22990d8e849855320f903beab682b5286a0ff45bf86b5142a03bc26d41cf8c3255b4b4c872f0b5e0cf209ac29d0c9a008410a821b061e0bfc2c086192ada0314235847308ae116c0e7813506c6102e3b5876f2c0250d401180a3093227921b1c619053a115c239846b018a19342c08021061e086c0e781350efa47e41d381430ad20d8a203cab5081a2b2a1b1c581146e34c46384135aada5a6433981352e6647e463f909116be174c4ff4135826a0d861ef87be826b0bfc8fc8c7f026a050c55183a716be0f1c19e961308f240420e7c29d0c9a008410a821b061e0bfc30c956d08d6116c5d1882281e328dc4c18aa31cea3a2ca0f8f7880430a7432685810c320314235847300422b9c0788cf3291e094c1d583a306c60d840a181350efa1f1c5f381ce87db0b4457041cf88a612ec54b8afd15d62c5453281cf161504d63df8d3681e311cc0628ae7053a193430c956d08d65eac0788135056a101c1f683f90ed65804229840a881b0b3c570440ba86a385c502833d023a33e21f6c5810ada1df41d48143165228dc51983ed284e27a2203c13501e2031423584070ad60fe414e864d0b62102a203c56d160e3494594413588e60084078829d2f560314573864d0b621864ab6846b08ae0eac1d1818506e604d41bb89c72c022ea43be84070ad61032203c9c7064a26d425d8bcb093903c614e97ab08e603140108ae70c9a160430c846b01e20fac1fb83ff080e1df41d4814303e62ca451989e91596275c3944407aada5a6419e8d5503da101c62b4d5588a63512583cb0716512cee59b8b3b0f0a2ce26a2cd31187103c62358453053a0eac0b083a30c9a16c431280f122e207243df8711067e2c5c58c8afd15d61b3442c40f19c2e0a741d18473018a008430c846b0efa03c43394d3798fe28da078c29d0746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296c5668ac7099e2afa21acaff160a2ba42678a6284a7191414e830f07560e8c31d845708b616c42d981b10042349c30c874502c207c40f38173236e114c1b384bb04a6152421c906700221272129c533198219bc21a85fe83630124010829d1a4e18640d882530c9e194c00287570e8e1fdc4e2cc0b0d7d1fde26884eb0a8656ec2a0800f1899094e14e81b1264a012401091dd0a7a094c3fb89c513d2102419a83c313564bda4f4c021009206c48ee853d04a61fdc4e286191415271631c89ff0d8e0a7430c832907ee0d6c7f289ab0a8a56ec3328d0a8fef16c414e8d270c3233cc328874107222952129ca15004206c4363829d264a012429e89c504a627fc3fb863913fe16cc30c89ab2b7627a40e188ed11fa0cc497b909124c6496a50acc9b053a06c499280490042186429e89c504a6282e60585b3135627b44f449ffaed22682129cd2704a52716693861906520c9419189a104a618e448589ab89d66182485d5bb038623b447e86378582496c84842538b6218640dec9170e8106c6024802108ae18dc48889ab036206dc20483c325ed06de1ad85ba836326ac31b804908e614f401092c108d6115c14e81b10c7e06f44f4948f25ee08fc0db83c9030a0e9a0dec32706460c3ca98971f0cc61984a8f8a992e2206f20d8c473009226ac14e86370a7a008496084571a4e186432687570e8e1afc268824b0a860f344858253067a08fc0d8877492170084960804908e614f431b829d0c9a1d5c69387470d7e1344235890a9357012431b84730a7a0084960846b08ae26ac31f89ed13d20fdc4e249e9a86a272c2a18c4d0a81272e26b8b98938b072414e8625067e16ec18788d72a6231342298b19162e2c3c4e28afc936347e48ea8226935718dc02484730a7a0084960846b08ae0a74693864d0eae1d1c35f84d10496150c50b81a7067a242e1879531142923865948b370f2e2c0a3bac7fb030a2a2a31bc63b196113ce187821513550bbe31d84570c325a6454c867329a6498a024c0211a4e1864166867d285e328cab684f300420b3465186370092186433e956d285e0a7469382ef1222193491587570e8e1afc26885710e532154289c4530a250bbe22d8021059a328c31b80490c8a0bbc54e8a230c3219f4ab682cd19460a7417a8a3d043609141d5877503090bbe1668ca3285e19f414e84530e525314177821b07951ca61fd86190cfa55b414e82f52b9a08445bc46378c3219f4ab6806b08e650e441d9863279d012601086190cfa55b41668ca3285e349c02484f38e3e4f3cb0085b109a21d040078a14809300841668ca31446186433e956d285e0a7469380490c9a48ac3ab8747286a031635f84d11429012601082cd1946288c22d86190cfa55b414e8d270b6203141fa804909e61dcc35f986d09a228d4744866d05dd13ceab69699225a2a62024c0210cfa0b346518049285e13cc2298a3e89e71fec0c29616818b0b346518a2308ae116c30c867d2ada0a7417a8a3d0422558407680f50a85012622b86190cfa55b414e8d270092193491587570e8e1afc268824b0a86285c9ba40498c3219f4ab6829d1a4e16c4322804930ea5b341bb986c8093115cab680492d322a642a083cd2b9a5c4a024c3fb0eee1dcc1e583790d7e086c1d384d11696150a010c29d00424c942b491dd0c6e012414e8021264a186429e80c50ca61d1c1c88b7f1372089a062c6370a7a012414e8021264a349c30c85b30b6203143a3863907222dfcab68cf3043e19bc35f801300320eec50a40c58c6e14f401084f300920a7499280c5008e1ca494389fc8e535da41fb9810818b0a740109325009216c468d85b30c6e14f42798619018a06fc39488e12872343448589b10ff60c5c67f89b986b608d24d8cc4114e2174c891490b9a1a346c32b8a8511a61fec1bd872d137228ea394c0c50c6e0a740109325009216c468d84f30cae0dfc1c7818501521ca4a1c8d0d1a62234e5978b2b15922bcc59683e30d82234c848472992361abc16488f4818b18dc14e8021264a01242d88d1b0b66160429e84f30c320fac1fb872911c20ba411a890b01e2310406283e292170c5c67f48e1802e242c47080c5062e28ea394c04907ee0fac31b829d00424c942d88d1b0b66160429e8619028605cc51b86af05d20f8c11a80ef14662aec4f4824f14911abe8b1891e8c6f01240108d270c320b3433e942f0e3e4f3cacd83fb194655b42d883970722282c35f94230c6e3252024c29d00424c942b480488ba30b541678ad6892f2aa455b40fb81f6418c15cc47920d103eea138ea3284e5514736404980420ae4279829d0c3203ec24b864f0ca600143a3804909eb186414e8653264a56ec00c806b2ae608944f2965c892f0ae414e8021264a13cc07d86190b0216cc2d886af092e1d1c31c84f52ff2126c24985d123ba424407883171476035c0b991e113fe14a62e996fb2085125e8ee829d00420ae427980fb0d5e4c942d98581092e03c418b83a30e5a1ca41bc449781e20c5c1d583a3028605cc396877d037e13d424b85291456448c8a98ee11ae2433a357c29d00424c942d985810572424427986192b761b2c00c806b01e223f4476960f1396496a279c29d1a4e18640378eeb2872302c27884f30a7a4fc4b008a1e8a7b0a741818321065a2b9c13c960e81f70ae414e8021264a) (q (ReplayFast.packedGroup 6 0x3ec00281370c72584432b88d31a4e16c468b829d264a4f741bf81352f4228a45128a2d129a1e144f241eb87d60104138829d190a04dc03040fb853a186453d865080070a7402493250ad203ec14e8049264a008469885b1018a1c3431286390006086c10883a30efa30a409a89df145228b438b89bc826b50e4396852a800718e414e8049264a008469885b1018a1c3449696111a4e345c2c0804127ba070c2618c2903d60ccc0018131862e269a001cd3107460eac1b4814302e62d7c2458869100204d40018131201107ae14e93252c22349c2d88d1727ba056418b8fc91daa44dcc1b90c08387265c4ef89810386144a0acc29d043e0e8c00c83790e5a50e208cc04104e2385c8bd806681f70a740249325004234c430c86510e8e03ec1088a210a5503ee0248619053a19443a39325004234c42d880c50e1a24b4b08858127ba04644f38a4d0a561df410a96830742050c09080fa823306c484840c5a36e043a024c5b100420104138861908b6115c31d86452546012406281191aa615c43b6969902b21c442f982b507fa331468c8a4528de498a0acc0490042031422d84570c76191402092a3023215c42d883f91a3a17ca08cc5b1008209c414e8d270c32046415a813703da018c0308a450bfe5f6c3b985ae823301041388119043617fc1d183ab03e2079c0318a45171e22ac8334119808209c40328061171e07ac8bd8a450a66092a087c26b061e0fdc08c8366818b008402486450c7616c430c80c502b21c4408782b5048a47fc20442458c3218ec0108049018a056402092a308ae0a741338244821f010495186450c7611cc22b845b0b6209c49ee829d1a4e1864122821b0bfe0e8c087809f0136094eb0083752fb50916020827100ca01845c781c5023e0cf4104960e838b135cae041598042012406280412546191423985b104e24f7414e8d27064a0c8c135963f061e2c8c1d183ab021e28c40b396d6821f0eac1d184bb1b5a061454c95d920cd031602092a308ae116c1388745125a27b417791b70ee65804268824b0a8645ec27981a72fb60cf41fb83668093012406289370ad503162d880c500421c4430c863b00920ad41e9804125461914239845708b6160413893dd02b2043c20487bd08161dac00e8209042a580419e84d5093a127c25d8b752e86050c0c381c5142610543469020838b28bc20a9021215a42bc43f9464821f056406286190c76012415a802100824a8c2d8827127ba0a740f78267038a0c5c122960f2c0e0cf4518810f152a1a7c0df41c58042031402483fd1a6207bc0ac85b10e22010495186450c7611cc22b845b04e24f7414e8d270976094c1ee80e5023e007410a80eb038a0ea409d877d0ff635b45c08b8d16f62d5c1de8b8a84a72cf4010422fa06e3ec488490ab2946442a0acc63b00920ffc29641378222016cb03917a818b186431d8049056a19142d8802100824f74027829d03220c9c19f826b2c7e0c3c1af83f907ee0d742b68d3100ce031434f934503825d944148b7f021205645d2410998d233bc63540c59a6215b431d8473018a12ec62c8c6917862d4c60a85e30212319c2188c608093008402092a30c8a18ec22b845b0b6209c49ee80490e2204dc2b4856b0f7e5824205876b0ede12ec00e82092c0250ec19e41378b620124010871100824a8c322863b08e6116c138829d0c321f1c117825304ce086c12d85ff07460eac09b877d030a19cc04d94772d19094e2d880490e2218ec32287c71a6231c414e825302424242129c63b29dd08be2d8804900421c4431d86450f8e34c4638845b008218644969091036217fc41c8439087e017c65c81fe83630a74090404980420104024887d0ad5012601086450c7616c40248d1d0f8d04866118bfd05aa2f0a024c02100920a74322830f074609ac191863b08e6010413886190efa46dc5d4836717d6045c6d689c6818b160411790ba809318ecae64021853a349c30c8021009206c41298911136203143278653000a1d5c3a384f5036e048227ac9c509a213ac12595bb04f23272090c619053a194c3a387570c9e00143638d2706520c3c35f953109d63264add84f50a6e495a062c253122206c406281b702410316129891103620314090c5711a4e0a74129804908e614f401081b11396284431f846b0c32114c70b843704f21ca4113823f263e135c29a831902422f1435f8a15870631ba508c6192ada19343ab8db693970a74268824b04f208fc50840c584a624440d88571053a0c3c062863f074636cc129953100920c942dd91e108d624444d881b10042349c4fa81e708a612ec64c843b0dd2419c33180bd21222b0c57e82d115b10316129829d061e54c4024832908e614f423580211a4e19343ab87470189094e024802104a6477429e85b308a610dc48089ab2871144e16a909084a716cc0d8804900421864239863b0c8a14f4ab68253056a28544e58512942b06c41fb83f90ae1094e30c863b2ada0124239853d0c8a115c2d981b10042094c4e5851314170f343bb854893971864ab685b30a6613444e586732c020f1c63742538c8a18ec0248021053a1864191830f14161db41299711138e2ea2129c29d061e0124192864504a60084505876d0c7617cc1f397ab0b66114c2d891bd07560c8c30c8473030a2944adc8ba89417094c2b881b093d3) (ReplayFast.packedGroup 6 0x6762789505180a06fa07dc64d01f6198c5f8909081d7010407580f300c610c46a08b2716562c9456d82310bbe1b0c2de40e781be000c4888049026a15b4010829d2f0250a402082711a4e16ec113823f264e0cf418c91dd00c2039c075843f033a0e745a387fb1509067632680fb0cfa42441b189ba81bf0a74001891113610126010829d00065e04a148911008209c49ee8d270c32258c02484bb1362043c090819d22f60cf406f81a7279a0074051822514220e441c78bc4833b1ddc0d681170d7e134478041178c321d1c1ba8c6e81bf0a74bc09429008209c4693861922f60cf40d393cd003a028c11286bf03ee1d1c50a40498042000c14e97812852244402082711a4e012406f83eb22f65f6c2b481a1044a045c00e8161033a584c5a387572e450686107838f00361bac0fc41178006244408b80df00920084020827100060a749ee8963285209acbc083eb097624448eb917b2c22013c0c881c3072e06846078a808387089400e94292f0234c42b4804104e219340d0843f120a19840f28c0f30a10686020827128525e048bd80631a6215a4218830881bf000c488856901bd048618c87570dd1037e6938021008209c400180490242258c4888d3101bd048614e978100de05840908319041e4fc41288373034204f2090c161053a5e0411283ab074200743ab8373168e0674bed40df8006244406f8117a27e11e488940df81be0124001891100420a7409081c300be07fc100839d022d070e10780410c32586c21c8cc100462e8433091ce8243037c024802100820a740018d27044a0064090805f2c3610e467280fb0776056631f8b2882430084001829d01be01041388beb125a0724a148911139a07fc100811707160482098c6192a0a0f345df849c82432c045648aed164a2b6c5a78ad5003d045e3268b6f185103ee32686611851037e024800312224752062c1cf13ad0126010804104e20a740019781285203141f58048818b0084001823f122234c42b4829d0442006411391f9063258446938619018a193c3298d1709860e74607896118be4512062c003053a4c9c2dd80212f0250a4020827108ae03140b0840c818b115c01093dd000608fc25d89111a6215a414e822723f20c64993804104e22fac49697811a4e186406280df0e8e18fc35f8a43093a10c4aae812113e1037e062802127ba000c11f89111a6215a414e822723f224b4b0881c90c4a195c32680fb0efa19841e780de81f734c42b491f92c2214bc4f289a90706234a062c021053a000c06240df81be2ecc12b8b0881bf2ec425d80df175e5d0462e8c5b2d12305a06fcc21184a307c60885e501bd0316020827128525e04024d17b00c1000e010804104e20a740249325000603142b880fb04ce086c135825b022e102419583c5078626ac2a24117853a4c942d8804104e2349c30c811713fe26ac0de86390fee0e8c177890a818b000c01085b100920a7499286190cae15b40628d1b026a04c4133826b02b21022098c29d00924c9400181350b62031468d856d0c32195c09883e902b30efc1e282b50c72234a09ac529149e155c88a903a82630a740108049264a0314001804102622c8c2044131853a01249928021190a34c42d880c5000615b46938d17008209c49ee86190cfa0a640f783f50e3e566c0df8b7f072e5a6452087fb170d031614e8049264a000c2b680210082031410d8211168204c409a852b002e4d8cb2888e511fa246c0e987970ba6410a09ac74706ea0e8a098c29d04ce0844992856d0c3234c409887470c725c3c5cf852a82630a749928b410422096c10d826707461df409a89ef00da277c31b8996822f001448b93ac818b0a740249325000615b40108619236e34c406281170c720f345b88d270b62345cb2b8ba4822f0a74010804900064c9469385b11a2e46dc0628a27066634c42b680412a2a070c08b81310745045e14e8049264a0084a8a84c3236e3214001856d008209c46938619078e0dd41e486772c020eec55c40c59a4e16c468b80c5053a321402082710c32045c3a386392e1e5804b4c8673067a028c1bc808105ea2ea44ae86cb0d52124c1d096050309045e69385b11a2e0a749928d310ada4f74acd951502b2070c26183170a5e08bc8279137218206647e440c5853a0c8c187836702b2045c3a38379074247740c24003804216c4024829d264a1894062870d0006079c1f581eb192e01041388619026e26acbed95bb034e005c9e641e7925a0a74b088d270b62345c2c0804104e24f740c88625048a092c0f383010d7a1adc02e8c83191235646ca96831c6a273a0f3c25b008209c45f58619135656ec00b81e70e8e18e4b0084d11416241429b8ba883cf18640208271135656ec00b821b053a54541d583a303e2079c9e68c9904a50bbe1ba960084970a749928619190a26acadd80170032087cb0784bb28b258043a38c6f0ee60e0c4f7909113ca24f449f82d51285091614e8d270b620104138861901f6086c12d8245000a18e43fb89ab074658044f690670996135c9044245808209c414e80fb042218643288747122e14aa07dc29d0c3232144d589392b75000e14e8049264a16c401080c50e1a000c2b4892d008209c45f583eb01f60a7499281eb042234c412284c3002e5942122c29d264a34c4108821b008209c41f5892d17d6))) (q (ReplayFast.packedGroup 6 0x12400186190c4a195c071846f29ae11348ee81cf0c96194c0e186610cca2c3c58b822f0d92085c0e3422f889a2c3c4808aeb0da20ba4a4781c68387064400180e329ae11340738c4501c647e48eb800329ae11340e141cf8b62167c00180e329ae113423780490322186431281cf120208b437a934708cd08b60f591f91a3602b20e7c5b10b3e160423786cb268e32a46468d5730b2350a071c00308a2038a07dd0db0ab243c2071c0e301f61df414e864d0cca2b6468f8ac281f703ec0e780e3000601240c881eb053a07e630c81f906b60d4c11341f9acee08d42048bbb0dee2ee46bf41eb988a079e87081e588fa3cf20dfc3c50dea1934332809128a20d6c98f40fb839e189407d81be83ab02343268665237654c492c931e837f0a740c880030092038c9ed81bf039e18640e181d3162e2c546228ac30d3a26ba0e9c3550469073e071829d1361071e58789af15b208b44638b1083871894056cb1715d62c6457e87170f1202b20dfcc471832039c3c48c48833b2c640df8c271839038e0c880030b66039c071844d033a18ec0e181c59202311468686048387038c00185b3089a18940e180fb8efa03ec0e480ea8387064400180e701c602f20dfcc3f187a1e1461d41a19ad611e46bd419d8006065e2d98117889a2c4a071c0e30c7a16c4386833f1a3647e400185b3089a189458b8afd15d603ac1d186cd03921df442c8b1881c70a742d88d1b23f2000c30c98670efa0e8a024c0030322186433e942f0526566c326846f2ada167c2d898670efa012413380e30ada04d406f8117007a19c42be85d730a6087c19b844900b6018a01ec293285e000c01e411798e2039e870847921fd037e8fc8d1b0745012633e80032b3611bca17844d0ad23512010cebb27c6428a001c6250006008464b85c7265a1c7433c8619148655b42d38d270092072c3b6934b0c264fec36a944320161afa024c6790c32171c521932d2ada169c9b88d272a261e743cc879f2dfa1d2c136934b09aa3a22010c0030cf216fa001c0030eb6189464b80030042078c03698770092037c96c84bf2526128a06fc0030042078c237959b0092247c30c80e72cde23f448d87930d820d2c84884f70c4a0a74497869711da23d416a821b11d10126001970b0043008400198770c4a045c024832f06560cb402e8c830d164eb46cc8d1119a61b940e382c1032d0126001875b0092045c00180df01ce0a7466d40e78042010413880031a4e186432b829d125e596c2d88d85268e36bc00c83ad2c7e247c48d88ed0812212c36083bf1246287447c40df8042010413880030092186406f8daf002e11bc14e892f02f60fac290851f026e07b44b8806100c6303407b97da81bf008402082710006186427384e51261034628c80d12cb1012608b8021008209c49ee800330ee11bc27b8d270c32195c14e892f0eb64c94b2d85b11b0a4d1c6d786cb009206fc47e88ed1236247c467923d0d824244abc925b0cca248a024cd85008205ecacb83ab0a421df418b821b23e627bc21f90910cc6012406f897505a225da06fc2d505a6263a024c99312f60b3c4d24021800600840f18619125e16cc50340218006186401080052fbd00860018d270c32008433d880d2ada037a010c00300420124ba28619053a596c0b280e706522e74abf40e78c325d1449785b1053a596c3ad8d27268e039c6d78b9d1a150596943948f06b645ccc5940498042000cc3b8625022e0124197832106560cb402e8ca3191e36646888d2b038209e46ce824f03162a4a024c0031a4e012433d880d0e9e0c2c06fc5b101bd05660238c048093000c6938619125e1d6c2d985b100921bcc37a9769017a37542438ce6822f5d14001402180061864010892e82170ad45d440fb95e22bf458b96891629039e693832106a64d1c52a8dae81bf4d1c48b8dae80934d1c5038dae804316c42d9800308de349c30c8cc308a610dc48093472b75000e6938619053a00849ee804104e2000c48897810092037c2b889b101ce06dc07d826708120f141e182b5022e5c8464c8a1881f70a7430c8227047e4c9c1c8837b09765c8c63794592bd9039e4888571053a5e0402082711a4e039c3bb811701f61afc268963281f70a7418c875707460f24b9040e7922215c4073826b04ce149414e97812852010413893dd1a4e064419e84d7039652dc21c805f01f61d5c3a386bf09d6028c67c94590a82498c25d8b6f062e2384848843507da27a207dd72330361932073c29d2f02010469385bb044e08fc18c8061023e5c0426b89850389037e024800312220084027829d0ada04d406f81b701c2099c16f840915b60efcc2340e1836e244414e822701c20e445ce864c81c306dc488829d0c32089c11f932723f20e441bd838f05f25c8c326813f0cfa212c3fd88c081bf000c4888049026a15b4010829d2f020104138804f1a4e064406f80e704ce2c04595834b02b2017c5348165087e2c7c07d80e10eae1d1c35f848d099a21dc43d88370ffa5a140858aed03aa0e745424165886220e4b28820f061105660018911009203ae09a88e281cf039c19183330092000c0108041047e0592073c0df0006244402481350ada008414e9781285201041388d270c32189432b80e704ce09acbed80eb087210fc02f80fb0eae1d1c35f80a319f24d8c0ce81592b75) (q (ReplayFast.packedGroup 6 0x95a0cec251042a1b7412b40bd88b600fc00181c30eee1bd405687732c02094400f863b0c92167c2358619007a19c42be9853043e1b742248062815b18640ce8925033a00fc05680bc833b000c22893db003e475c01f819108e611bc0ce81eb045a091432181bf038e075462241bf845a06ac0df81f8848b0674b32422d8cfa455a0f5c19d0006114400f91d70322189432b8b13162a2c3c0f586c30cca198456c830b16210676001863b179d02b603681e3000606442c085b3015902f600185b3089a0b7a00fc03f0006186400f80498cf61db4c338910803f18641168925003e092c12d826b007e02f403681e3282615c401d9797048a186411682f90006064423592c10092199427e40498ae211240e38049033902f630c822d124a02f4001846b089102f630c822d017a24920e9c26b26aa182205ed3db049606440018619045a0be4122801f007e11bc05e8363038d04860e986be817b190c4d8846f27b6096c33e861902420d2c199877710aa137435c80bd2c8e175c5878b110bbe440a1a5d2ad3062096c13582c1067a074c461834b0d7d04864b184bb02410d2e22b845b1082082c33087d284971864116824b08d62492064d5af019223ba125c24b045a0d2c1a943638ae21aea1a9c61912490d2e00f822d048a190c7ec432b9d7641dc81990f101f62762122d665045b000c2d98449003e00fc0018191048a07bc116863b0c7a268404086f30dea350c6c589c1195109160018191045a18ec0f380c5048a2d0410d89ef107e5f9a122c22d0c76007c062800f00c903162d8859f007e000c0c8861908ce20ec27580c5135508b600f803f00061864ab69867133a1dccb00822d0432094422d9514845b000c30c899d2ada007c14e80e283a709ac12d97db30624d548bd84d3014603da00fc00308a200fc00f806d03c6000c0c8861927b608b417c8b130cfa074c0e38afd048a0f6c180cd01205d074e5898301045a007c14e803f035619f4a4786192e465de419581d306aa1994a28432baa6253b2180cb13045a007c14e867d0c320be40018191044e4c7c8fc91bb241a19945dc8ebb2206270483b422da7b600fc00f806d03c6000c0c88581162618ec056c9a1191a355c6b580bf1b1600a42ac8e00803f000c228861906022c4c11682f9161e007c14e8ac2803f00fc001890103c62c5c57e867d27b6064430c8625065602b400f866503922b641688244865747e40e98b150cca1e4c56c82d12121007e57e8aeb015a0d043328ad90762007a116c63b0b62167c001803f032218941164301a7b6000c01f81910c320b7c589867d135e2bf458b890105aa190c0f384670d761e242988b1885ab2c3c1138ac323f20b5458a85e520ed0b7e001803f032218942cf85b1162618ec116c22d06362404302403f853a00fa169d5af0dd25ffca3e425386620f141e089dc838b4d54ba540e1ac0e094a01fc03f0cf61934ac4845b0c3255b4001899d03861dacb0080e1038a0946135821113465f6a0e2c03f0cf6186400196970892038401f867b0c3255b43268003133a038e032980126a9038601f867b0c32000cb4b8116807f477401f40df8076022c681806d064e0cec07486eb041a4e9201fc29d007d01268fc844923aa46fc674403f807e11bc02480030322186432985810b3e16cc2d880df0d964d1c6548d572e56350a06fc03f08de064400181e701be186432995150f6e16cc00184490389037e30c8191000600fc237865303ce16c42cf9515236e02f437a9347248a1812062ccd108fa35aa01fd1dd053a00fa02dd5af01a500fe01f80e30006064430c865308d6016c0d082d280b700fc30c865308d61934071804f0092000c0c8865700b61df4332866104a203142b6813531660382062c77d04a22dfc3518a030d6a0f141e986f52e46189406f8895048e5f6c4b1986b0982031416f838f06020cac4c18b93067d0cae5438a77151a2a24c27830b8bbe2aaa16fc3a903e60c22128d7e723f209442b681351fc2071a128d7e723f2037c5028963074e050c18098ab050e3ae475b89db1ce1016e0c880030c32194c23594292ca60cac16f82ef23f2083c956805b23f2594c06f82cf07d6258c1c7825130aa0c2c143833f9d6e39c40a68e828657064400186190ca611ac195856d026a071c5808b2f0f122cb2195c19100061864329846b01be26c405e430b94fe3e32062c0ef018a2ffc75990d913c63cba180d07520dd0bbe30c8225249a163a16fc619264e4c7c11e899f0ced037e87090f71d7a42a487f854d306e258c7d7403f853a16cc0718003007e037c37a82d38892591206fc0e3007e16cc001819103861aac8db805b8ada04d41f181c6807f16c407180490006064416986f50efa037c01f8d0d078a016c12982c12a2a079c3028d0b0d5e223410d82de80b70cdc192825b2c0e016c9d2403f8322000c2d8877d01be189401f951503ce08c43328a05018a3f842b697e70392086c2e88496807f000c2d9859f007e094c12d974a85a7064400185b3236e0b4a16fc1f307510b4e0f3844918890b3e5668ad1159d095e224825684a7485c1294257aabe019c1a9931c807f00fcc2982538c3218ec4da424b80061122122d06f1d3a41cc8308d71202508c6837822f88fa3c420e7c4113165071e87090f71d7a42a46b890348387186431d986681c7) (ReplayFast.packedGroup 6 0xcaf780bd29e618945da829d0b7e4d0c3a385bb2bda08fc1ce9505264e12ecac78131181e03ec056833d25ee152c5b58c0f315e048475b8e832d5e39c2090cea5050e5d0207dcd310ad22e1a070c0bd003e169c33c802104de18649fd9443044608244da85fb22fd02f6010801f052619e4b014049866a0b0428b4021803e00840c880030b36169c33c8625176a186414e85bf125e24443a395052ada284422581eb007e547412e80bd009215c447090ec80935a0ca7a8048817b007c001844b0cf254743128191176a12ec056934b0eee338487640ad8146517a024c3792d1a615a01fd3fb1dea09b4113403d867e053c0a58f708043007c33c94f0803f18940c88003176a007c3a891dd004218940c88003176a007c30c803d08d650bc9eb85b300921b2c285899b03ce19041c8803f044a1aac2be98b2809300f40248619285e11ac95685b3004218940c88003176a007c4cd864105aa00fc1c88121111a0bba024c6250322000c5da801f0eb60644001803d004218945da801f133615a469886410b660b1c1c882250afa0c2201fc5b30722089c112835b04ae0b9ca479454807b18940c88003176a007c3ad80210c4a06440018bb5003e00f4036803f009202b40df86250322000c5da801f007a01b402480ad004200fc1638619089a03ec05e86410c7e079c36586f104ae0b9ca4781650eae13ac12540498c4a06440018bb5003e008401e803f009203840ce863f03ce1aac1ad875e833b186415a956d1b7a0672070c0030c4a06445da801f007a0124010803f058e186422680fb017a18fc3658d0d1372079a05eccf32ab9012631c8645009100fe30c867d05260aec4c5403d804218940c88003176a007c01f803d01c2070c05e825b037a19041c882ef0dea2234090c7570e8e0e441f5845d024102f60e180bd0c8218fc16a41c38c32167c2d886470c72094c056956d00320e44b1f821f03861022070c191000600f401f8625176a007c01082c70c32113458a8901015a2c3c0708aad06b60b9ca478cf3046a1d5c3a391730c7e182c420831a81c3179487340ad8c32167c2d886390c8a1d0201ec0210c4a06440018bb5003e186433e82932ada0854133803d072219c42be821e807f18940c88003176a007c01080ad01c200fc0fb825b037a19043a3839116fe0bba0dec29d072206f20fbc03f0322000c3128bb5003e008405680e1017a079e320970c81c30b1c3128bb5089a2c540708b0f03ce26bc1ad82e7291e45cc58885df01f5079e2f290db038f11f479b40e1889a6172056c0210c4a06440018bb5003e0a4c10a82672e1a099c149867d004218940c88003176a007c12995130722087c2be8675034200f2010d1dd03d618940c88003176a007c010846b27ae4c14056806d0d96078c4cd864103f22554a0989bf0e2a15c42ec8d8a815b18940c88003176a007c3ad8619004250bc0f592ad0322000c0568625176a007c4cd8641038e00849ed86250322000c5da801f015a07aca17846b1336190416a80e100be186495681e7046208b4639920083cf60c40fb41c7838e00641ce8224838f11ac44b40e183f20086312819100062ed400f875b03d602b4312819100062ed400f802101c2079c0369413007609140e3979705a20be4a5b97db1aae35ac05f8ca91ae234a217cc2f90c8218fc11393270d8e08fc1ce823d0ff62d7217ccb830afa0b7e14e822085a341dc75d82870655079e001844903cd08b631f861908ce13ac42686c70c821d5c44b86bf108248344f087fb14ea29f41688a7683cf18940c88003176a007c05681eb0042079c320863f05aa482c30c8afd162a08b487642d58c32089c11086e1255a0064105884d0e7d079e00184491625038601081eb015a18940c88003176a007c30c844d03ce01b458986410c7e213423384eb01c20b9ca4782570eae1afc42085cf241a609ca9891ba84af0ca419c827884971afc42085cf241a609ca98973a81f7436c715910320ee3aec07d848b004a25ca122d249241616ea0f3c44d15fa079c08b86410c7e0384116920b162908b648087970f1a2c343588b18804302b40c880030cfa0a4c10a81ef04ce59ec113857d23f22e0c0104215800625a20f5c191000607aa0fcd3db000611420f5d26b21a907560c8800313ed073e2b4852c837b1864112857d136903862268aad05aa2bf2062c47921f102f614e86190c9e4c9c98f845b285208f44da40ad8c3218940c88003176a007c31c86450b3e16c40de803f8322000c3128bb5003e18e430c899d0c72186401f40498c321b2c4d99866807f544cc33401f8006186401f80490c3202f449280bd2b3602b400f803f018a00eca0989a12f2e0ca420440c5817a566c056801f007e000c30c80e10c7a031495681d52476073c68541d5801e16c42d9859f00061864ba581c384b6104492688c30cee1ddc09040e18c320a7432840bd815a007c01f80bd045a03840dfc03b28265e5c0cec1b70811038623580030892000c01f801f015a02f4b328643045a475c0c8847308de11ac30c80e1038e06dc7ec8409109662cc1df83c305de27841c7985510321fea070c0bd015a000c01f801f2cca190ca1491d703223f6413590ed188a1bd43bb917b2dc902f6235845b015a007c01f80030386192437a87770ee6580412880bd033a0384a09840906ba)))) (q (q (ReplayFast.packedGroup 6 0x37b2184c4410b8e55a49d742f9a21649e4184833505f20d742208f4f091244f41b1c5c7275e385c21b93eb0b3a26d21aec44121fa56e4bb493eb0b5a10ac24884db064e0ccc0d28353a62651421a5c48922790cfe757807b1cbd0cd6bfe910a86571114464432381c25aa217cd10b05f20c6e1849278861711f4793430980f642e217cd10b05f211dcaf490e485f3442c177c56b17d10b8e3a992bd08d20ffc1a695930ace139c27293470f8e4e4410583df23d2088a16ad2cd010252b40b680df03810b462348d9b1b32245c24190d9299a1424b5442cf805a0a3431895e485970a34a7e82a7301a4312163c0fb2cbe21d2160c46b2da60384c1641a983520b1c16081c4858f071416597d900061e0c163862500ba06a459d85690de653949eb42cb8006154c01e8783141a0b441678b3a807b1e0c635803d05961e148eb8c6885830b0450642d1838a1e0c801403d8f0631b46e4924700790b3e6e48cbe85971e0c69a803d807a31c2163c725248e5f62160c51127ad0ad615482870f4a4b8a0e2c1c52216000c0e29242853f0524281947b27c109b609a856d165107160e28485027109460018485216508c6bb48d8684231c943bc872708cd071600f87830ade06a20dbc4450b4506a62a98b28803f007c885801f0006490a0cbd76b052e5d7a00fc01f0f06000c0cb877f1b92491cb3a81b103524ccc8e2844b189e31443c98c1a832f5c1c0cb41b18efe59d40d48dd683431e0c4834197800611e4888401f832e06843c1848919a6007a0d0c1970f06000c6d2801e832f1e0c312805d003d06461628ae0827b000c7aa41398006444209bc78d17c5042e526810b0f2e1e3c63e410b949a30bc3c58c2a803f007c3ad81ce81e3348c8f040ef9a6215a452640e79736123c5bb401f8b7e007a071d0df09063d2201fc2ad15c100f63bf877906461a8c386401f803e00f40d084770906335201ec01f053a19342d885b3000600f4237965b02f6441c659846528124c14224803f07d603bc12880e2807f0a7432685b30892000cb0c83ab18fe086c085403d803e326c14e864d0b66160407780f107d604dc09c97db007e00f4073403f813625c201ec0f107d60a7464d801f007e03bc09c97db0c9a084400a85b11a36000c6e4813d059e615401e847730f2052cae1413d83e62c1a09cc0f107ee0a7400f80ef07d64d5432685b32e9503c614e8c9b003e19342d885b30b02000c078928904360e8c1d5949502e631fc07340f1853a326c00f80ef0c9a16c42d9858101e20c8c386813d197e039e09c80e6827b05cc089981c81e30a7400f80ef0c9a16cc078810f038904e623b8b5e81e30a7432685b10e1503be0cb864c807f0a7432680032c32326c2d885b30b02562c1fd9603089a03c43bf80ef2512086c63f803f075503be3bf83fb01de31fc6258a3881df0fec411939f0e19007e64d829d0c9a16cc00f843704e20104229401f853a19342d897710006007c237965b02f6441c65984652812187428f8495260a511416280ef07ee0fac0f696cb286a0de435483a881df0eac63f821b080e424200fc29d0c9a16c42cf800302721194a04801f058a06441fb83eb286a04f407781372749064600f800302721c9414e864d0b625024232859f0b661c2c698856918fe06dc8488041036204f68b590970bfd007e09c861d053a19342d8940908ca167c2d980032b160fec078801f1386208c1879535059650d421f8499273104e614e864d0b3e16cc001865108b606441fb83eb286a34c42b481b7026e01848b585ff2d765f6a077c0031b920a7432685b11a3616cc2c09771080e424458380ef03da07cc0fa9855302a04e409d813d06f65eaa09cc139130506460c8829d0ca2116c32685b10b3e16cc001870b1a6215a46389091036e01040d8916b1d0e17fa0dbc4531619064614e865108b619342d8859f0b66000cac583fb2c0603c43bf801f10461c2c229953518fe042e625914481e30fec326858106461c3408582ed04360f2c1d18c7f06e603c2085c32306660fec1e39207074e31fc01fc16101e1007e108826522d6558407a8e888007007c2d389110005008686a909d21c606647d340038c32007c33c802103d60754001862503222ed4ab6933f05c2166c2d38231053a284401f810b08ae06da0eac2bf30ad06de0dc84d30b25042e2d3833d269616ea01fc01f0462115c2d3859b000618940c88bb50cf20a740108a110b7e07ac30c806d2ada4cfc27082e1282606ac225803f2a3a1844136810b0eee19b427e410ba98a152415f84d32e2d02b6036934b008617da01ec33f007a052c7d44021803e19e430c81d50042064400180ad0c4a2ed4085876d0cf21864ab682b50b36169c118829d0b7e06dc50884570722102411395312696134c05181a70a8607d407b427ba976251212ec1ef2d91094e2ee82e2849701c413d42458356129a11fc4e324f908d6292868c8463169c4ca422daf6e1c52114c6f9077102f619680bc842b1a2c6de41f989d651620fbc62118dd079e23b83b48387167c48c41bfb0864bfa0dec28915650676345822882cb0d0469f4131803e5a8a090c01f280103ee220842481c31084ac640bd866e2c72056c021003e519c1c8829e80930ce40244021803e19e44cd801f1266007c2d38911003e169c010826f0cf2038430985c90322) (q (ReplayFast.packedGroup 6 0x104138941319ae129a0f2c47728263cc20dfc5cb04ee45eca2341a7859e07ac0d394130795069e16781eb2826215c0f582cf034e504c1a341a7859e07ac0d381e5051a504cb5a917d0fce259411784e307c6592c23e80410aca504c66b8f51088a388c21d84d70b9606fa117c4d3257654ac0d6cf4d091244d20d3c1a7035a42f4bc28ed0835b0b3c0f59413035a3b548608477009e5ad45b683ed1ead06b60f582cf28260d1c1ff81eb0aca0b3ca0981ad03cb504c20641ad87c606b42228e232a56586c26b84d10b9617140f28cd7091236fa0f2d78d0ee106b6b5a8d64834f0b3c0f584c503ca4244089856507fe05cc0fd81ad034e5e346a4941308e611dc11744c583d6079484882cf282613144a981130aca05cc1ff81fb035a069cbc684d528263524525811308fa5594bed8978898b13dc089856502e60ffc0fd81ad2f1a35246d884c50f8e1d3418b97a089ab11dc83988f308f641e20f2c2cf03d6079426a941310ad0fde1fb83eb06791356089856502e60ffc0fd81ad034e5e34280941307c611ce0208443288e292c21c853f2a450f8e23b92d683cb0b3c0f584732292504c2398477022607941f1847d1ccd11ce2b2847287c74304b5a83e32289134eb5a9130899b11f477b44cb8872587460042cfaa920b3a262c11303f6069c52583df01b61b64bd042cf83d60b3ca098f3f0987000c6a544c1891242ca25ac00301c50b3e167907a895b11a431995aa894f159422184a71c2e044c8bd823f13d90b3e1678ebe8647110c19144a7aa561db402085650886511c21c8e172a46135c1f9447387fe11ca167d11303d6504c79f82cf1a95128e0d1816103f90b3e0f5876d0aca128ca9583ff0f8a4e24a9187310e9a46f4a23910f221a42ac2c482ce89474a9ca098f3e88e7044c2394499a1ae120c7a0434b88ee439a0f5c0af069607ac9ee885a869702bc1a581eb2eae216a24bc47908fa3e4a1a5c0af03d6125c1a58f4e892f11e424b80af22261d442df4497815e125c24c81eb00764434bab974b089243548e397c2892f125c057449983d6444224bcf3f03d6352a247c2132de51236407918285c70604a1540af85c611e4057447382e60802232d66901265b7222ed0171c2a04047c8443d8dee10f2057c0af20f50f4602385c7266610fc33a83d12f79112e0808a5a886b408caa88fe8884b5da46ab4415851a533a08cd7db0231103623e8f2288171554811427b813a5ffc13d440780f637aa1f6c48922950f8e1379228809b0cbc196804d0c290f7603f8ebe879b3afcb5a910c879711f47a943c788fa3c7a1e1c47d1e990bbe23e8f32815f0bbc05783c3215503662e380d9087d0f0e03d8f3f090e0b8a1cec4771d4d031e02080c7019a0e721e0c0472aa6049c7439398877b0a1c76843bb8a9a44ca1a0c6a115e90cfeb9792d2837f556439881be866b153471c40af815e0bbe23c82e2842f124429140af815e443a07ac2872c5502be1778a9b05c60cd417780f5015e0a248868e2f049e07241dd8acb156a085c10c8aef1662161c19f91af23660d041d89214877738bc8868c811d7d036641c94bd01b102be19a80f5221a1144717824f177a54941448c4f177a2fbc7358217188621c4609858704725a148f0883716a222e405740f581ea110c0208289077610acb69845b087220e48f794470bee2fba1ddc443008210e4020883907724e1207ac2e305de43546c982f90902085488840dd89be037446e88392b8e131407a86a904260a241de8bdb10f22d221dcc5ff04320a244cc43ad84320a245f7433f890e396a177c33f05c64e840c182ee867f0cd417183ad07763afc1dc82ef09660cfa1dcc28d122e2b2c17792bd08d256ac1e085a104262ad41e1910d049e0ee21e1d769008e46ec67a8023268e20e4233927b087d0eee1d6837507750f0610c842c877b2fd462a82131072008a1ddc2e305df15ac1778b2886c705542a891a4866b0eb41718441077612141b18334877743f4b1243b9890e37a21d6d0d508fe0b8a1cbd5a71c5d0cfe08e8a6b117638ba19ac4871e910c6e6a58f3e85f3121c79f42ef846a40da171d089063644ec1778a9b067e442c17782f9072e0cd4171847d1cbd0b8e23e83831ece337c66e887305c63d621cbcecd22160be4177833f072e11dc1d68cf52ed20eec1de828d19ea5da4127936f070646bc8d987e70a960f4c15088b112ca1f349998731267244fc0d283b90f8d0ef61718e4c87770a342098e3b049e4dbc1c191af23661f9c2a588a507a60a8445889650f9a4ccc398862b034a160421683b90f8e34c21dcc0470df617ac9e8940c875b104c75c8e2908a20a3412783831cd6229499e437babbe0dce981960c867f0bbcaa4837322160cfc1bd90ca867f0dcc88582ef05f211dc1d69139067e0a34b5a8d5f06160ed639080df15950eb687c8eb92d6a42821b9d10b24f211dcaa390e486370c6c88542efa2160dccb7a82ee873b17fca23439785f244e21bdc07b08fa3d8a1b9d13b06e6442c17c833f22725ad485c433f88fa0cfa1b9d10b06e60be41bd4383a5ba4dba1bdcecd24f22f3ca8f82a1051a38ec8d9913886e7442c23b837321ca110c177832388d20c8c468437388fa0dca1bac04108864ef4a4393ca86e711dc05a8f4f1b6a439422185270ad6284c61c435d896a12b4376433588fa) (ReplayFast.packedGroup 6 0x104b0d82752c9a47a4033403daa920374bab803c81cf11e4850403d807a0374073941301df11e423b90a081cf0374bab803d01ba01ec001941310a1037606e8f2308fa00f206ec0dd1d96039c06e81ac81cf039c01e847701ba54ac17740e781ba06b406e800322625ad489940dd81ba0d1c01e40dd807a037423e93e51ddd03760b98113003e00144b88317002e007406d97a11afa1b7c3718d512b5e074c1f583a507925efa01fc3f30f8100f6aa4803d01ba42b4754803f282642bc128801f0f0601240708f9921620a340f4403f81ba3c8401f80dd1e423aa4856803d21621cdc16540dd803e00f43c1804901ba03843c194130ad234c425d94731635038601d81132c71037675f80dd003e00f43c1804901ce000c16285a7050e0382073c003055e0a9c7a440e1853a258c25d947317a9037600f803d0f060124348952b0932443c01e828d005a02ce39b90c480931a540018692807b00f4855403f8006130201ec01f007a00fc024807a807f007c01e803f063501263429112807f19fc889403d807a3afc143803f28e655c201fc07b00065cb4bac844919d6547a01ec31b00060f34887401f807a01249ee81a7007a007ca09803f045e41ec01fc03f00924f7401e403f807a47740d380b3007a007ca09800301ba0b14070803f1cb90386059803d0006069c00f9413058a037414382a9053a2f5a06ed413174d02ce01e81a7003e504c05984891e7d02ce09c803c80930124838847720f6012601e80490166504c0d381a928265ff2059c0b3059e0122059c03d00060214024847721d60ab406e4049807a01244a780b3034e1e0c79f9413039d037600181908167130c01e4049807a000c0d3801f0092504c23b82c515c20a9c1548f3a809300f40d3801f28263cfc01e81a7003e504c24484b4807b03d4059803d2a8e3d4c23e80488167012401e97ea8093443c01ec03d153603d201ec0f5007a01246a480b308d25aa4b69844300824ef49c280e104b610e437c91ef2f3645ea059c0b3009236c2059d07b009303d401e846901661cc4024804108864ef4b5484392afa47ba024c0b30e62069c07a803d0f06376c8018049282606c459d4049834e02cc398804901ea00f43c18ddb200611a40bd922d01de0eb40bd878308ee2cec65f8a8b0efa07b457b8a9f2f120372059c049034e03d401e87831bb6400c0599547282606c4684828d09a62ce2059c0f5007a11a405993852da608641448aca81bb04a426640b3845601260d380f5007a1e0c6ed900308d20124398817b245a03bc1d680b3007606c463f83eb03ea07b40308dd704b63502059c4690e6205ec91687831bb6400c59b87930f0a3cfc6e682f905a101260d380f5007a1e0c6ed9003257a11a40bd810f01660104aa393bd270a5b4cb54811104b6086c10c83b90b4212ac0708305009225fa059c1a701ea00f426284e11d7e1e0ca0981b1007601b46ed9003167205ec0e4828d072211cc28895ab01ba2cdc073839503ea2dac5fa8bdb17ee2d2436280b3068a041a073c783282606c40bd80e7026e05ec1c488932ece052c7d844d395960e54670447388e62ff2262c1a7007a03d46ed878320062ce42a584e1282606c408583950512617a0d8c6f5042a06c21d6c7830a3e31c4686810881df1cc43c1854b0f221e543c3851f1856343463e403d834e00f41d681a70f0603d459c80ef0082110c9c292eb09a903be01e8db101dd0eb639b908681df41ec01ec0f5034e1e0c07783ad098a1cc439b84f5007a551c1e1403d834e1e0c1d684d30a02504c2b4803d02121bd410a450188ee0bba262c1a70f0603d4262804108864e1497584d5167113160d3878301de134c262822b88ee08aa26ac44300821354b54842b08b616d42ff84390eba20e4660872330e9135636f81250eb90eb622384d484573cc41658eb481df069cc0981a701ea1e0c59c83ad088e59e414484e10076504c698856917fa0e541cf80ef045624240d843ad834e03d459c878305121384036803b28265cb40328d310ad22ff41d685f708561254aea44f5a37e4fec8ea91b72b59138675f82cb1e7d135613785ad2db6185c9fd88d919d1134e2ac92ba898b504c48344a788fa11e472f4473872a042a07ad54901e908ae3c1925d072a544c08540f584564194115890f045e03d2222c5891c0108ae11590bd045603d41b8c90f079508ae1b88eab01ea11dc1468371034e111411587831aae3c7ca098215214206c4b8390a686e30dc44878e5d088b11f407a4371921e03d41b883b5836e0f8a1b8c0f52d6a09564878d648457356c1da8f2281eb41ecaa4910f01ea42ac4878f3e81eb3afc0d38783051a0b2c3988737088a03d48568f9902f6533c3f38831104e0a9cb7b82d9090e0da41e98795215e0e942b193fb18e103d63998737051a1e0c027917d0fce1f7c4b28831104e1fac884817b054e5e7c8d480f52dee09fc16c963d0b02091c11582550012080c3c98223102e021c9fd884906e22e6a222c2cb0e6242ac0b9828d22fa1f9c4188827054e5bdc16c836907a6474202dc31700b50fb6241909a87231e0c1cd83912d7104de09b8c08834f55240d342cf88ee3cc20f5c0030b15069e0f581a7059e000ca09862e834f069c16781eb282608be23e8f14834f0b3c0f5941308fa3d5c0f582cf034e11f4a0981e516e6))) (q (ReplayFast.packedGroup 6 0x6b600190e8834f3cec0018f38832b000c82541679eaa04fe0018f5281b311ec06c40e78e62519a041c1a309de4b0c0af868107f60a5404182f507de115c6bb40d999460364073840c8097116413486810b8e166c954956d0096290c337843f03961dcc26882b10b561afa025c4ef0022004c025931f274604fc10f83c909e5039eaa481670522039c0ca8261217d06568ee847721a61da422c8291032a429c9b582bb256625bc0da90a910d23f9c97083e4832b588ca8f87c317922edc8dc822082cf40acb118d0081cf11dc07396232bf104deb0f82bb2afd038e34085c7140219d206cc0e3194603640d481a70329036665180e3035a036423d8eb081b311dc7538047026e072418b82bb0362251c34083d102ce03620d8c4771d4e011c15d8091030e000c09b855b03920c5c4b780cb1d021a7c0b381af12b20b72065c86f102a21a440092e102925e64af581dd093e032a0d6cca301c611ec09b81550ab611dc18b81a71c32388402380030576024470f8187051601dc3ef87e522f2204c8d181dd01f21a7c701979925ce555a0d3c191026f11dc14781371d1e3a9cac583fb2d061c8c0d381a988fa396209bc137035211f477f41a9832a11ecac587310232000c23e8025200a3caa09bc477051e04dc7068e192b160fecb418723034d04de23d8136834f605cb38951e826f11dc09b8d012056000c15d9029051612e481683fd0d06208c3e18479204d04de212828f2b160fec09b96832c3e1c8cb38951f214d038e75580e31f363414a9f41919a0a53ea071ceab1946038c23d8477051e10340c88f972c463e8a0c8c1911a0240ac7ed80470576517404c419188ee1094b0f8477214e3fb448689c681c7038c23b828f0322069c8118161302e42947cb828b02ae29d20d3c4891e45065623e8de48323408c23b840d026f605c0cf936b214d046623e8f2c81c711ec07141138e5a119a071c003217d038604b802f029222049c593b103a247d206ec04904d9031e3c1867f015d00f601e80c71bb6007a02dc17b09c648b42b192bf0e91007e00f80c701c600f454d8d09007a031c00f80e12826038c54d8eb30906396a00fc05b018e007c070941301c60644837405b803e031c0718db0803f038406380e30232007c06380e321a9007e0709413018e007c02d867f0635016e01e80c7283209bc2d6828701c2504c02d848301b9038600f803d018e038407181e7007a031c00f80e101c606544fb405b82e6016a070c447000a00ec07040dd9dda3d1c7a081e91e95031e00f80c70d1e00f49ee80dd0232216c063c0dd003e012401e80050226551c9578661018e4a32089c0dd08ee210c06e8113023311f40f2411383ce0372083c47921f5037600f803d1536044c06e8eb3020e037401e8a9b02263accaa38e5b003e012400292af0cc2031c2438ec281bb044c01e80dd2a8e435206ed07b0226007c01e80dd0d1e4f7486f84891e5d0376089801f009200f406e8469069a04dca6689f681bb000c089801f00920ffc01e8005023215949c6876d034e031e06380dc834f0a1c79790dd21ae3fbc165814f054e1cc403b91b10f821f9c12383df12ca209c997979e82330be48854113832a044c00f868f007a16cc08c419189063c4a09bc469063d044e0ca941308fe366c10a40e181c20194301842b0682098a071c03d283254ac0714107a7ba1a3a071c03d0886007c002868f0d22038ca238111255e1bdc2f681bf2da610ac22b8e232c9647ba063c0410886044c03382710872385c2b2983109ae406c54c83f308c65b4cb5480c703f5038e2fc92ae81bb110c020843909ae08fcb258106807b038cbab80dd01c6504c01e9074821f5f6c03040e381ba038c01e830c81c7038c01e95491d41038e071803d20c9038e00f8049007a043c0c880e3000604dcb04847d12a1038e01e810f0322038c23e828b115d064600f80490322000c09b960920fa4f947c74191805a420c1459314821f00f484540e388fa4c5c45740dda0f600f601e97572826038c07780e3215500f6071803d01ba03d623b81b7078d03760718f210982038c790803d2a560fb201ec03d01c6103201ec0e31e42130407a80e31e4200f400f80490ace05ecac983ff0ea603740fe8487215e0c7c25f876d08b210c43e081310db259b493140f581c60fb479040e3807a01fc071810f282601ec00180f4821f038c01e8191021e06dc03f8d08821f0644071803d00fe007c002804f0092564c087849f0d1e11f44938e610b1246a4ae888a08323038c1ee803c821f000c09b40e381c601ec001810f0b4e046614e942904b9043e071807b00065d5c01d83852e95038e071810f023206440db847708f63cea0c8c10f01c600f400f80490d1e3a6c934413985523da209bc46f0e9e159c002829d2e1657ec1a695970f02139c27297230f821bccb00410f81c600f41438137021e007a09bd52b07c5046623e80e2820f0104138811881c700f400f8107058a038c7a48287055e04dc09c846f0d0a2f4c14e970b131e3d0c108876117b104e600f86912e4e564a09bc0490d1e159c3a7846f2dda05ec14e9609303e2d92071c107007a038c0db8041003e0014024868f0e9e11bc14e834d04e2176a071c1070912038a083c03d050e007c083952b021f30dc0244107a54e3cfa02dc11300b503d69658ed281bb) (q (ReplayFast.packedGroup 6 0xcd472140d9800644ca04cc83b04a1016e02d80cb2db2552c85b405b813211dc84e82592c46016a04cc25900b60be40658ca301b206549378477063634040368477257611a441d82f50132050c0a38f7f1a1e27cc259937b039e0c442284099830e11dc9bf87df1ade3fc48bc930f013204b47d380930302073a18dc1b505ea438a188c09f0b310bd627192c311cd065665180cb04b20be402d80d90576000c99982f52f6a061cbb4806d000606548998469261e20eca26819109a202c425f82af0abe452217ac25900b60aec9999769008e328c06582f901b201b417a8311257a0c141559585268d0c4650995bf09150bd6bb4806d05ea138c182c0250516274496787e10e6221a4b8287ee85eb0aec99981b5030e5da4036802505ea59847ff8887256a1f0c145862b300e3efa17acfdb013227447c287e1032221a4afe883b0495036623b80032c4623dc22880d921e6360c29340d9a6d6067c04688f72c4611dc95d846913e6109c99e84b10956160490b82f5260633dc0a5935c80b71034065825905f20f8c0018ca300b60f0c23e8f53004a3c1466c828b13a243143f0873108f221a47a7848b25ca138c2a58f570fde1a0c48b405b99460f0c182800300b60362182c3c3060a4a32186c4791e9d0c16234802505164314398957c85f309641a396231a110bd6a97936b08d20aec036952926b619dc34185ee80b711a427192530ac64afc0bd922d2dc21d64255930f00b64c0c00780190b9a56142bf8c0d08750346237806d09c6134442684670c3649eca04916b26661d5429a82c701a208a4a2542d188a60b42177c04700da165c26885f12b710b46bb589132b720c9c19293fe84df05ec1fd856329d50966909858b0c5e032c651825d04b209bc16882ddaed20b2a168c47b2fc10b2e95e89210b664cd2137c26f05963702163c4e3058d0b2e234806d09c654a4bb494e50c36138cbb4804700da547c4e3927b087e0b1e26885350cba1d5428c42afa0965c947e2426f80da5da41638dc084b3097465195e904de096493442ad88f2416a12cc6252ed2011c03695d309c654a423d89c7037206d482682ad0996096421f8bb70af653a4011425989c65da403684d10a6a10c41578259084248aca3742ad89c611a40c884b3289a0abc377856102864dfc3f0886925ca452a137c2ad1da6189413782b1aed2011c036976b2ec6547c4e38327064a0994158843f176e49eca9a91b9004654a44d6976e85630aaca1842af88d251343078518855b3b4cae9826f82b63a4a07dc44112261714036976901f654a4adc95d32ed60c9c63b862284bb11ec89a41ed89a207b40fc423f8df210f210dc7812d361d441d340d99ea6121c89d40cb81b2032c70a41dba4ea5132065c0d91b62032c06c90648197036410d825d03b6032c11f826f08ba0ab40c3848b10d221bc40088152742050c0ee82451ef50ab612e826f08ba032c2369809047e1bc40ed976900da328c999848b10d61f5c000829b048e0ab427584d10cb21522156d3912bd909bec048ca32ed2032c236823f0de209460c8824ba89a4e4425b8373272d08fe12e84f70ad6032c0ed8595047d032e12e81db3012011cbb484f71946271c04681872f925cd4a3782510622122c27b88690fc2032c125937e81973a340658e7e84db10fc3318b2884c720e426d80230922123a12ed5d32f9109460c287fb023a117452b423f823a117453440dd8d1e02bc3c180dc84630324bff422ba91e4c2a10dc0d9045d076e2ad90168343171c2ce867f0cde1db40574167834202ba06cc16711960364b6c816717ba588c0ed42158e0a17ca0edc0d902ce2f7410a81db138e061c23d8de31c1602646ff41db97ba076cbb4847b1bc6384c2ad822d1c9e0a2c96d421582ce2f74b9b96be8423056c70741dbaba6074e23d84791c95045608a85a5064a0c9c23581db03a507f60018e3c83f711f46f741f58ab6383a0dfc22d062e16cc0df41ed802210fa0f3c54d1c75079614b87510d120d841d5416788f6059a089c72b0225076e41c84db004612bc189934483a710fc2ea81db0d65073e06a94072f82100a0dfd53104e10646257945a831f4db4af0416781b2059c0e781bf031e064482641cf82ce588c06c81cf2db234220e7c0d902ce063c0c88d008363588c0d6c4770359063e651818f036206feb6c8ed2832f1a1c0cb41b180da11dc11881b10b0a011cae989c7302e5d8c0c38479201e026414584651fa506c60d895d32ed611e48ac85b3245506c623b9105277e4caa0c7cca329aa041cb6c8479196a0a3cb0f4107a6d6067c9bc804329aa54bcb1182bb020e063c34193950a2e55820c7c477004a11e487f81bf1fe9041e23b94d52c46000c083416788fa03640d896d902ce3d540c78e5c837f053c0df418f804a073c439818f0915073e01281cf004a3bbcb84958a839f055ca9f81bf0fce3d5c4b297ed068506fe2ac8737110906c60d8847d02cd06c623e96d9037e06c47328f0b1a0a46120d8d6d9037e06c40e791850fc221a44b78f04839f394472a855b09ee073c1478ac9098e2b2a0e7c1490ab6542c18b896f10d2032c970818b07ca141472f8e670e62189c34183fd0eda2cc4ae687bf0b6a1c420d8d6d9036106fe0d881bf1ca606447ed41bf9dde33644c641b1851e02a40d88f05023a112a0d8c28b1cb9) (ReplayFast.packedGroup 6 0x158c271847102f21d8ca934241818a012c166807b1cba012c10881770ac600a4254417782ee012c062822f859a01ec1864177818a012c166807b1e9a11ec014804b018a0b3403d82111eaa08bc23b8f3102ee09441208eef094a5ca42ac8f570eda51b2128c02908263d4422994490b12093c01894ab0bd10906062804b059a01ec014822f02ee11dc798847b1eaa0a6c44d8d4f10be21a49b293c31ead08be10880c500960b3403d821b805239747a6936f051a1f84af1957110d213e42454211818a012c166880883fb0b3420341f583ea38e2062c003018a37ea0f3c1012099031606280bf88f6477405f413780064132062c1eb018a012c143804b258e1f844349571093e011c0f3846f059a000c09b951f0916152c3ad894b0fea4c4c27189fc826f012c23d976903ce0b34312805d0006104c09b85a883cf000c0f3847b226a11ec6b8904c83cf11ec02582870006502cab88581093e079c0b994d083f346cc8a141e7a26a4f947e341e580b6012c0658dfb1bba02ac0fe41978d024dda0b0c04b02c2232a0cac1e703290586aa480cb0096016c0cb8161000607920b0c16103cb605c0fc4161b02e08446ee981702c208bc14b83fb04364f8c2ee841308a6079494089d2845f53d471c93e51bf1065e651805b0096032c11782410006065c0fc4241832e08447b5847d1bb10846b858496832f104cae9962305a2065c108422f8196012c02d822f2c46000c0fc422f8196012c02d822f04820846ae98479042108be065804b00b6328c12c8e07045e05cc6528297005a11ec7228ccd24e2353a120cf6b105508be23d8de31c8a4f946ff41fb88f607ea108cddf04be39220fccf6b1bb904de5998137203106c626885c71189049e271846f00da119c30d9769138e011c0938949058e10fa09bc4e308de01b4233861b109a000ca8f84d1079e50243bd930b05863b7c12086d904522f24342861281c7405c0cc8f9081a31db433f866e8097012c065c05b08fa6024001884e8097012caa580cb0096016c65180e301a211ec00185a8820f000c42d40d183d6000c209976901a21a1cbb482ef08de01b42718467109a0a4c3e1946726124e0499384d103f214441eb40e380b6032c07181072fd602acbd14107af6a02ac023847b26f2300a071c05b08ee038c11790e881c7032c025805b1946038c23d84132ed2451c147813681c7032c65181070096016c055815b1da6038c055976908263b3c94f8285026d041e065804b00b6328c08384fa826f011c15d836d01c65e5c99984fd179206d4915830f07ea48742ba95a90d4634e2083c4e30356158cbbc971d29da52dc15982b7002600c4ab0833d0802541c07c8357266e4e9a065c0cb2dea012a065c05b068e3dac062c47d00062dca05fc0031da5012e02580bf0362041a05fc4770196012c02d8ca3020e588c05f8211026e22a4128829104c2031209bc7690522116409b4211817e588c23b847921dd02fe9bc804326d6588c23b94d50376340405f88a9033209441088c931f55084604682bb0d02145c139833c817f4de40218013057602fc9e082912ac2087c1c782ea820f032c025805b04220ab48a88c93278205ac23d810705f2271c2a68187200e201c7e342f9a0b606647e942ad8422032c025805b04ba324cac1847b020e271c80381870ffe3f1a083c4771a0206647d6404b8c5e11f409f805b01960f0c23e804b2a92041a025c47d078618bc065805b1946012c02d980f1e0a156c7a8825180521112025c30d08ee3cc4c07806b05223c142ad957702fa1634025959910c63bec24f91a32f310846aa480ca820f3c14073c1991ddd036623e847b1ebd032e02d8ca30196000c0738f6b01b2041c6b880032b29036605580d881cf016c065834701ce588c23b84791d71039e0018ed101ce0844a6a80291d9e3a4c2c4855b1c01084668480e38576011c071933281cf535423b82bb000600a42098edb1d2a3adc023933301c63b645e491ab0b1216e44328e0112ca1f342a5855f0c52179c76e87310df652c2065c62f0196016c65197b104ba3704073847b04220c4412882f902aa0ab217cd53d284e1f943f08581234621a423c82f920b61a242ad91ca862335c4680425188262f245db973727ca3f1c01489c90fc621841288418842311ec23b821121d50be623c936522b5084610880e780525d7417c8d0111520554073888485f311ec2d4847b2eba1a1cb9b802913921f8c43084190b024134b30855b23262212108c4130421096620995d32eba0b42128c5812ae508be0558d088197016c23d80ab1da5016e02d8e1500b64194128825900b608bc06582f91b610c16234894085f3000c846976900da3a8414592bd19464b1c3f389650c561604182846109ce4d1c2e6892a85eb4b1c3f3896526324dea16ed769008e11a4036860d2a3e60ac334900a85635da402392bd00da50b49eb892129ca1974a9497ff2ede0c9c19980ed06a5096602d980884a35bd4065400f88d248e49d78441001e1be4213930f061108be02d822e81f705ecb7040cb80b6032c843405b81f6016c70e40d19792114c06895b88423574c16841cf8b024d7a07dc05b11965b6402d80fb2c462f7207dcca30196016c71c847d01f60b746f540fb9c7a03ec6f582111c7d03ee07d8deb2ba60ac207dc0fb1bd505a60b4833e832b))))) (q (q (q (ReplayFast.packedGroup 6 0x12f4249854881e33424068c0f100e203441f140f181e201c4068926e81e3012c02d80b1051a009403a87e110d201c406c80d108ee03c408a8301016a35bc473896f21c50456078807101b216b403680d1035604542b192bd2032341cad5941724ea12441979302822b03c4038804b00b602c4146802500ea1f8443480d108ee122c862854b0e62411c871804b00b602c4b3990ec81e301c42c580d181b2110407880d108f65b6c184847d08f23d92068c04b00b603c405880d908f657a40128ba708fa171c220843719ae3d342ce967301a23d5a078c0d901e211ec87e85a881e3036422095b9008e01b4058804b00b64dbc3f3882710620a34a8f84d105420b5c12395e90b5a5b6c06498050045036602592b7009610340258eab08f6012c02d80b126de0a343f388312a3e0a8416c80d9138e547c023806d26de1f9c418828d05420b5c12487e110d225942ee84772bfa22c431586c901e242fc2e38dfd166a14ec46f40f18e6a57ca06cd36f0fc221a431282cd091611e4afc88b1018e1e5486740cba19a031c698848a816302c4bf580b103d5031693d84668163032c06280b1000607ea065c0b11c79031602e80b11c7a08440368047018a000c23582e527ae16cc025805b059a0ac4a8f884d045606c4bfa9535087e134406493992aa50316001804b08f63882060c06b116902c606080b10795030623e8161018257a4025805b059a02c400182c500ba031412780f1285a57a49ed93d70b66012c02d82cd11e22a9c12b82e723d253941188121086654a4bb785f6818b11ec7b440c18096016c16680b100060b1406580c10ad6284c08a8ada8183058423582e50096016c05880cb085e000c2d980c50182036408ac2a701e30aa47aa40d982c211ac17293d723d216cc025805b059a02c400182c515c21a4c3c180d92fea07e4078820e81b3012c02d82cd0162000c16288f102c211ac172948f05ce095c9ed93d70b66017461980d9041e4784061823281b310cc08a91728183000c23582e527b64f5c2d982cd058a23a455a8aa70d26030415380d910e62abc3da8ab1176e10cc0e18023095e0322065c04b00b60b340588003058a0584235842f00ba032c2d993d705ca031409c82e712b247a40c881d30d261e0c10782a716e5083e56e8ae315be08c452e86c306a215ccad941d3859a0b145708b31166e2cd42ef80c0832311ac17293d70096016c1668257000645ac11697f4827311ac17282cd00060b1455381910181032e025805b059a02c40b0846b000610bc02e85b327ae4f6c17280c502721a4c3c1856503a6064412b948f053a58243a895fb2fea0494251916b06f25f9c1aa820f01963a22118cadd15c6177c56f419188d60b949eb85b311d2070c0c886f70de62ac20e1d7f503f22ac41ef8dcf288610fa0c8c46b109a4f6c9eb85b303224e5c0e184330461074e025805b059a0b140608add154e164417391e9108a2b8c45c86c3293e1c0c5698ac514b904e6025805b059a000c1628ab515c22cc48f48b37054e04e42ef8b35047245ac8f089f52fe9031616682c5048e093c0628add15c21644349888b108a1e0c44888b92bea5a4c56f8ae3176e0d3a062c24f01830a9c09c40b181825bd4025805b02c2074c060824b04a211b402e80c5091621ac3eb825904c2093c058426182c203040e9846d05ca450212cc0472ed201b4c0893a12a3e474c19395ff04c609b2128c2cd03f9092e0e98161018211b417295d30096016c8a0824f049621ac3eb80b1800255dc058424ba7da412a120c5390cb1086e95e80472ed201b4331865f087e54a441c97ff268d02a6bb4804b00b60b34a8f82bd008e022ca3794b72f4e48e4292806d015208bc189821b12b20f9c1ad8241122610fc29a853f0bb2092c32f80492b761f0420f841d2b7a0e7c444424b95de0b2459b4241885e19b43318ce116262bbc5358b37099e10c4590421b808e01b455a8aad0cc6197c21f95bb083e107455895332b6103060e98161008e030491c804b00b6547c1509141077a086a117c19108ae13b4125421ba3663b42060c04b00b6547c0b081d305420b34bdc844108f63b94060915c83cf079c7e341d383a60846025805b059a000c0fec06d078107e65db916b05bd074e8ee81d283cb25bc82641d380da0584235884d0006011cbb4804b00b60174166951f05420ac42d993d705ca08ac0d897f52a6a10fc268844f050a11ec0fc8ed28363011cbb4806d032208c49cb41798d7e1dcc0d84177881642e20b0c04b217a000c075c04b2425032e2689834818b0eec89d407d854246c2025c47d018a012c0fe80cb03ca552c0bb804b0826032c0b08ca303ca05e46f582952c464de49b582610086113403e816b03823db434180ea82f305dc02581d282ef032c0f2954b0096032c0f2847702c2104c0bb8de71c4e560c4548c931c0a286c6fa41778096032c23d81e508ee05dcb11804b1bd505de7168def008e560c0458c932a96382c0c38dff0ffe2072073c1011f59012e23e80c5009608bc062804b059a01ec10882cf04a2039c23d80c500960b3403d817704223d54b7a84e31e0a39749b7828d0fc222c4ab888690e62127c972848b1eae152c34d40e780960314166807b02ee05e478280e71e9905e602580c5059a01ec10897f7043505de02580c5045e05dc108804b0482) (q (ReplayFast.packedGroup 6 0x332c01a834903b21e540c840ff81a202a40268477038d03f627681da81a302a4025805b0162034412780c1051a46cc9fb80d3854200c48dd40c18152021468440a9818202a494640c18096016c05480c1049e02c407e846901a60a34012936f05ea11f41c187e3218a152c3eb87310002414c34c817b1e0903f6025805b0152030412780b101a60a349b791af08fa0e0c3f183d30a961f5c00080f901e207fc10081870346050c5e88efa81e327e478240d3815202141a340a98182012c02d80b10152547c150929b010a5e8a054c0a908d2011c03680c1009a012c02d80b12a3e034c1208b3301d74af405a82dc81a70b34a8f824f0c4a1a3c1158ab481530304025805b016202a41468c808153021405480d3091621b4418804b00b602c414480c10096016c1278a0881530214765804b00b602c414480a9010a012c02d951f0542032c67a80c1049e02c416b882d0f5618b49d5873101d63b52054c0cb010a012c02d951f19ea011c03680c1049e02c405497370ff606143ba8a730cc60a2421f8bc714e9034e765854d1d99032e04297b08183034c026804b00b602c40369769018211a4065828d26de11ec3f389650c56160495e842d19ea12ac1bd9142818302c4025805b009a032c146802508f64dbc3f088692286122c5f68cf5218a1cc423c80c1227203ae1ff80d9aed2011ca8f81ab27121db42b29301203e326454c8547045e13b46e7944c81830304069c04d1ac9030606080b500da547c15080d301824af405a804d08f611e482f82dd20b1034e026804b00b602c4065828d26de11ec3f3847910625bac8a29143127644e2065c085009a3b3a060c0cb010a0134025805b01623c2406088690fc24dbc23e8e608197547c15089c7030e0134824804b00b602c4069896f019621b4123883105120b5a069c04d2261032e042804d0096016c058855b12de21a443787e10f56208440a94fb230639e4144979f2fa209fa042c04b08ee021406580d32dea427a069d5490096016c0268477010a032c851824f060222a44b7811710d221ac07c810125c21f5c7cb8f950d3e03c2065d6f515360364025805b08ee0214180824f0162032c23693a12aee3bac0a18fa91fe6040404b800100ae1f5424f87ab2f965bca065c04b00b611dc042830108da0134058896f10d21eacbcf85810851021623e80852c5203aa060c04d12de223a042d6f52a920304042804b20450306065808501b2012c02d824f0182195c23b80b101a621a4436886b0f5620c43e687d7000203fc08081051f3a33c4676855b05125e7c962978305ae0f642c183d50546484442388b711321c042e040d3810a25bc0b040cb82fa021406c804b00b6093c060804d0162189414d9577062e57f443587d700023e5407c8bc901a6173400e91e31aa10216b7a80cb0272411409c846d1dd63f6c44d81432aee012c02d80d9049e02c46978d331f060a24042886910da200441893b92f5a0b5a042c097004e02c4025805b0512093c042848b08f24d9450981790c5a0f6427c8057020603f40c88055100232dc05d928506d6459c0cd880b10690646058804b00b60a2412787d5105a4bec16b82a505b5015e0138057000105e644e88a722f220cc122939d05ad04e623680d9053655dc44d8eeb0286012c02d824f0182013405882cd023a04e47df8fff0512040423c809700022d2489787d50fb61f5c024876d0f560154418886b169a5e7ca7e818d049a0b6c24585870ff104e6025805b049e02c44b7855b022e21a408092e10f563dd4bcf8caf2f31046602690ba822f53844b740e785365e540be8317041625f411340d9ac52013402590ba81975da406080472ea6604419391d32a3e574c035804d0096016c05882cd0c4a096413182f72b0a10fca9b80ae818303040588625009a012c02d82cd0d1e045cb7a80ca81a301341a540cb88f60304026804b00b611dc88090f5049e032c54d8d00819711dc4b7886b0fae4e840be80e700010306b7a80c12c5211ec0258118818302c4312804d0096016c166868f2936012c02d82cd03fa0974ae9846d018211ec0f2886b0fae0004abb81e681830134025805b049e49da026c04d018203441a340c181a2013423b8eb501b20136026962902f10136b7a804d0182012c02d82cd0162189409c80c70cae032c43487ab216e41048604139818243f4026926e8183012c23b80c10272012c026806b00b60b341e040c1809a52fc428404d818203441a3804d0182036606c80d121fa5ec2060c47d01820134a5f80ea82f311f4075c04b1e45030602680472ba65da405a80c10b8e4584bd38dfd03960b849a5833d0b36134414d978b0b5618040bc40c1818203aa0b0c04b216d0306a5f804d81a23424b7a804d009611dc060813988f6429a078c7b31fcd030654d847702c1013606884771d6a04e4078804b08ee0f1c03584e3009a06442b192bf01810646271847100d605b440d88be8273034423b8eb5009611dc84e80f1259202d423b8d6f11cd03c60688d0901e2012c23b9629078d03c6078804b256d03c609c847701e2058687188a908ee0c040b0896510da25ba0b0c46d0096016c23b80b12f3e1604b79849f12de21a497097991dd63fc209cc0f1009611dc84e952f296e06ac04794ed11aa2b942d696f324ea0d04a3b934b28860d6437396fd022b) (ReplayFast.packedGroup 6 0x664bfb8ef281a300d401e847d1e0d01a6b0a8035121e11e43b48471192601a45f0406b806a00dc4878021094d012e00f80ee806f008400f803500960b3401e80b5006e01ac23b80d11426039401d842502ce1a3cb2292e90892198c0ac843f064e09ac41c84db2ffe1a9c2db978a81a300d4166803d016a11c416a80e4815300d416680d08097008400f82b9006a07bc00f84790615008601080f10152012c03d83b50069012e01a803d016a007c08c811701b200ec0718477084a012c19594ad29224b347f394b7030e052413b806112de03e498340e3806a0cac68040d9806a007c07a404b806a06dc02540a98042036403d80f1025e02a407e807b01c6359444f896e81c700d401e97f701c503f601080fd01b102a6078802101b201ec843888f006a00f4054412f825e00d401e8f09015302a409c40d9804203c4072801f01b211dc2128035007600f408c8117016a122c4378815006e52b496694b7030e043c07c81dd0286527209cc89f091504be01a811f807a405a072c01f0819036601a80d1807a0342010c0f101b2047c0729615192600d40db8d01003e11dc01040e5825e58546498069806a07bc034819908fa3bba034c035003e01a42248041270603e49e081431aea3e0c01793d910c61fcc05b80970f763f6a034c29104ce01acc0080692316324c07240e1894a0382097c035009e11f4481411f803e00d4027847d081d046600f90b6822f007c95840f1adea03c2081c01f1e4503c6078803701fb01ec1a340f1aa96036601a81ef068d034e00f90be81a3007c81140b180820b34641826710fa4e3c6e1404b803e0e7201bceab003f11e400f8003009600dc89d404b806e00d4069803d016a007c001804b01e2036422180412a56385c21c823f255e135c2e680fd0ab6040c08b9797067a5f6c0689299288e03e41578187050e4ccc4fd866d0162452208bc01f006e11f409f40b189a21d0c1fc87c10f7e14d40584103806a007c01b847d000623fa07ec01f000600d40698037007a412a025c037006a034c01e80b5003e000c06c80fd009644ca07ec03708fa00d4069803d003e000c1ba8f5c81e300d423b80f12a8e036601b80d881e300dc23e803501a600f405a801f0006195c73180fd034d037613a804881a3110ca9280d0816354dc9994037806a02c4aa3803680970104221823f0a4d00de01a80b101a600f423e83750096037407880371e9903c601a80d3007a1c6a06ec0350162034c01e80b5003e03f41a3404b806a02c400f80d3007a02d407e837508fa395c77e804b1e2d02c6081803501a600f468080dd006e11dc87183e300da034c0818477006a00f468080b51ade02c4a3f81051f4d02c60698477006a00f4680801f016203c4955410583020c12081c03501a600f46808d0908da037423b83e30206156c3e7896e82074e840c190e281ff06d428a909481fb4abc2e68041088610e4035846d22da57141148217107647bcb248d1881e311a428d40eb9532030206ec47701a641c206cc1ad003d034e01a8ca708fa00d40f782ce81a30d94a2340cf825e204200fc01f0b15013623494872da6511c2d0804c819700ec04581bb23764c2c64f82c281631554872404d8886148cb4e83250baa4aba00fc0350646007a01bc28d0161007e23d8585003e00dc0268dc0810b3544b71960e809b0b0401a401f806a110c020823f003e464437e938725d64e1419892af27aa45acbfa842a806f013401b849680970a2c058403788f644d401b847b006a110c020843909ae4abc025862500c6021480e93852b1a27540aa97e308560334545408588f641340428285006e02c62ad92da806f00d401b97b0815311f40784085806a110c020843909ae4abc05a826700c602142ba85ad2c3a175410f8325023e033c36d845b2d51021622180410872134411f842b089e089c06781248097012c1668625006a4ea406e405b8f0602ba026d5470069012e01a8443008210e426b92af059a189414493bd270a56344ea97e30856030c48b85f7159500de221804108721344957806b22da571437196e3097a019c06686550426257a01ac037009600d470e4037806a11dc7128479006a38ec02d804d08d211f401b80cb0109016e23c80351c7611f4042804d01d600da026c0351c7200d402d8195009a11f404281ab0a96011c02588a5006e01b4a8f82410a8e135c2a284eb057a5da43788559192239041fb822f289a575406c405b88f200d471d80d1006a38e4025805b015202c406992dd0829034e05480351a42012c02d80a901620a3439d40d188f200d471d847d006a37ac054804b00b602c41468035008e5cd46e2873a819701b40d584e3230e1964a8f403788f600da060c5450a8e13ac07e40a9806a58a46ee4085806a37aa026c03503e900de71f80358162012c02d8477009a021405480351d4e428c146824f08fa46cc9fb80d31e3d00d6054804b00b602c4060828d004a4dbc3f187d70196034412791af08fa0e0c8d992fb00020d248628cc9198e0ec401a803703b248443ca885307c1034602580cb0152013423e8f28819702c4025805b01820a34640804b01520462060c0a9010a012c0d480cb01520134a8f8bc90cc6526a054c04b00b611dc05880a901a20304146802526de1f8c3f087d701fe093c8d7847d07064bec00090c5199e))) (q (ReplayFast.packedGroup 6 0x84b14802e810f034407a804101c9020e0a48160805f071c017805d80060802017c05d0106097c01b803d019600b4af287df0fd61f9c4138831051a058c01782a7294e07a4abd820529ea095c094819302e60c5c80282d902ca29e2041c05d005a00bc01a8083006e57943f387df104e1fac14682a72dee529c243836900120ecc0f280871b02095a041c05d0c4a38da02ed2fd025a0174166803d019639dc097802f004205c412581e929ea05fc12b804b0106059c9e191de81070a2415381630e6e4eac058889d1146229c18b87eb103e04a48d188330536529cabd8b670a0e58f4102820703261b4c250836e80bb04b4010803500ba032c73b81e9025e00bc8ec804b25fa0a9c144903d02ce4f0cb16889b04ae050c041405da5fa00bca95812f0b12189402e81bc825b008401b8c93005d039e0aa85f481070624158957a80bb091c073402f8006071c100819b01060174017830b025d020e02e802f004204bc8d588670fba58dcaa4803480bb00bc04181e9029a01749f2804a80bb00a412f80372bca1f7c8bc87e710620a34027856300ba052c12b8097025a061c182414d805e020c01993e90069020e04181e9005e00a40198303004200dcb7a804b003e105c432885d10c6219c41387f30fba55ac123815f04ae025c0a6800d0176080c183860682bf057cc3983692ded02c614480b123810c0e0278021006e00d408e827b05120a6c52d408386060b3455281e9005e0c34010808304ae0fec978430d894a13dc02780350976047413d8a6686175adc8d54309aa920082182c2a705b20f4c55041e9890e0792020c28b03d100be97e802f0082032c0e3952b040204bcb5a8036805f0104065952b060a13dc100812f0336071c01b801f0b1200bc20d886512ca46a2182c04b2dea0082020c041019654ac100812f0336071c2c4825f243200d2020c303019654ac0208035040204bc0cd81c70042162407087bb04ad010602080208607012caa5802085ff619c4ce82e884e34fec4c44267a60a46dcb7940b1a5de53f2020c04104e20a441339411016104a640f87eb054e5bdc094957a85f300f40ed40b3851602ca037c46900de540c49a861f05850bde0b9936685eb1bfc23342ef8fe250ca175c82d05ad016604e806f0d9e0c5c34f85a104160164111416982d25202173d27f11c90b9622c86210c3e4e5c21642df8c3e495216ed22700ed0b5627b815530990b4e0a4815504890b460a882a2859f5fec169421b800a086a164c003018d06fe14e81be82d347940b440bd864a02f2163c4f12bad0b1617f84f2858712c4aef42c1860628c215cc6ad1359032624a80c881bf0cbc06f42b78c1e1d72159d305236e10b2158d4b50fd9072e0e5833c803f007ca3942af803e0e5a121c01f04850ab600f845e854b007cc1c42a3803e2bea14bc01f16f909ee00f95a684ef007c6894275803e44aa139c01f224d09b600f8d9c84d7007c68a4263803e368a130c01f1b2d097600f8caa84b3007c7634257803e3fda12ac01f1acd094600f8da88497007c6c74249803e3a42122c01f1d09090600f8fb6847f007c6d34239803e364a119c01f1a5908c600f9124845f007c86e4217803e40fa108c01f1f71083e00f90828403007c88741ff803e41f20fec01f1a8d07ee00f8ec083f3007c88c41f5803e36520f5c01f222d079e00f8ec283cb007c88541db803e38ca0ecc01f2135074e00f90ac838f007c85541c3803e3ed20dcc01f1f7506de00f8fb28363007c73941ad803e3ef20d4c01f19f5069e00f8f808347007c7c7419b803e3ec20ccc01f2221065600f91208323007c88d4183803e40520bec01f1ff505e600f904282ef007c81c4167803e444a0b1c01f1b21058600f8f7282b3007c7fe413f803e344209ec01f1ff104e600f8fee826f007c840412f803e4432093c01f223d046600f9128822f007c6cf4103803e437a07ec01f21b103d600f8fa481e3007c86d40ef803e3aca072c01f21ad038e00f90d481b3007c83740d3803e35aa068c01f21c1032e00f8e2e817f007c74f40b5803e3b12054c01f195901ae00f8f3e80d34dcca40405d8ac6138c0b1961303465f52025c01f221100de00f907a806b007c81b40219d7e007e23d8069015200dc02e801f000600d40f78021005a012c847897309150176054806b006a07bc02e4021806a00f401040a988f611f409e801e80bb01b401a803d003e000c02e80cb07810176036801f0c4a01740018127078101ae0f5801e80d302fc00f4037803e11ec01b404b803e000c94140378006034a010c137003f00d401083710042007c85e4021806a00840db803708ee00d448792d68043012c01080372d6a095401a404b804200dc01a890f08fa02ac78a4037804200dc23e81030152007c23b8425006a00ec036847b009601a47cd92dd006a0b3401e828d003e590421a827b216d01a6054801f08ee109401a803b059a00f405a81170abe42dc0bb8f9b217e4304be692d92f2e10d40dc87e72fb625940c083172f962e42025c035003e02a4166803d13d61f844348479217242fc245801f0a96045c2af90b721821db496c948b030e4ad47f44037803e11f401a810303de4192010c035004200dc025952b0656125a025c47d006a0084025890f059d00de010803700d611e401a890f00d2034423e96f51eb2) (q (ReplayFast.packedGroup 6 0xccc035803b03de03cc26c80910d6a199402d870e817701ac0f7803d007603dc01a804b025e06bc1698b5d18a6061205bc06b03ae028c19d841f2c8902869eb806b03de00f405184573076026405b81af01425e4c09d838b06fe1f0409a804918e202ba05bc06b03de00f4051846d013202dcb3e8085030a01ac0f7803d013200dc01a868d00ba0a245b440b781be01aa051c06b30764f5c19d833706660c9c04c81d703de00f403696a9085a485c2da856b0e22028c230944f122a02ec3c180af016e1ec43d3867701aa036c1c9821305361d9c37580d681b701ac0f7803d085a02642b581d70102036c0c2838f2c09036e19d8337066601ac0f7803d00da0ea43b382c501af02145aa81e481ab1cb4b3840b7b0765aa4216806b03ae4f5c2da809903de00f42b583270e22028c23080bb01aa407c05b40d583ae0ceca278461085a0ccc01d806d0c1e0bd41bc849b00461aa41099605074202040c240bb80d607bc036804905fd028e035833b06660c9c0f7803d007601b423393030146127407980910cbe196405787830812042a05bd2e900d502d615f92e881631d4cb688d3b0381026603584692c7607bc010803700d607bcad580090b02000c100806b03ae01b411c979f114e1fa408284150335021604282490296069a042c085048a05140d840858296051c0b04083972e02d4118813704820a344b5406b801e01aa037c08d03561594a97818e80a7003c0018006803f007c09e8145036d013614282cd00f607e40e9828d23a607ea019c0d505f6036a017c28b041d003e244800f033100b60ca848101f9007e0a980828037015441094a5016d005e3eb87f1292d001e03581990012005c0038201003600d4aa5815a803709bc00d4007802e092c11c82cb002e00240cc802d03de1204071846f0ed200846b4875b019600d40128293038e114c31a89132c3a1f54042819b055e0544a1289eb0002509c00387e3048e16043f89479044d00662a588132919005e00481ef019606640258017006a120407180190402056c9e096d9138e071c0c380292fee05ac0cd801f055e200c12b40198012006414c8020803300241498199002e12040718035009607bc065815529f61f8c3eb87f10032071c01784531f82509cb0e8987033500be70893b50976007c08e82af1685006606593d7037e127c0cd82af292d005e184800900960664016820100320a3c14581ef01960094125976b302e09941878257043e080c00b402d801207bc12581992eba1204071976b005a099418794d908a500b6bb5951f1226573413295db0b75005e0a796550fce209c240827f2f3a038a004c00b0012008403d9629038d002e00491dd0041002601b819900121894146807b038e00bc005802d006a005c6ed82a90f4a20b416b8481048e0134071402d88d200dc146803d0ac6032c01290c50e6205ec829400b8012189403d81c7006e0a340cc806d009600b401a81552c821f9c3f189651062209c3f8862b0b02002c01d82a90f460b5c10182470046032421584430031002e01a803701960aa43d182d70016080c1238223060e0c5c0c6819a805b012c312807b006e0a340e4803d019600949b790c50fce1ce439b89651062209c31582a90f460ad4a96963d2366081c1d79222802f0a34065936f0fce1f8c4b287d70fe218ac2c0937b2b56066c157849f02a2525a004c1990402005c017800927ba006624080e2801308e41258037050e01b49eb891d0096006401a96410fce209c8ca800901964fa4116819a803300dc01e80cb004a0a1c3d295f10faa1f9c41391950012080c0298247053a338a00bc201006e06640e38019006a00bc00b802d0f4a20b414382a905b20f6c74d8166805b0a1c0cc8035038e00b4af887e7104e4654101800b0fc61fc402581550066007c0cd87cb01761604183829d044900ce01d828703324654101800b136e095cb599668802f066401b8287006a071c01695f10fce209ca9683692a9e095c0a3829d14ea005c0c0811d055e296a00bc037006a095c0a38071050e071c01695f10fce209c0cc829d14ea0aa455e91950406005c0c2822b2c1d00be00d8198803306641008019003712140f24019ae16066401b81c7007a06ac025801908a612049f280e303364ccc5e4961d237255ca00cc1c7005a0a1caf887e7104e54b41b4801730ea095a00bc287038e00b4af887e7104e465410185a70096053c14e8d51003e31d2007c05d0162006400780170516189401782390496032c0258037258e120c3f380e312ca4eac0964017803200f400b400f802e006401e80b1005e092c06580370906038c00780d6803302c414580190252005c065804b004a4b1c3f38965090e07948fd80b30e620d0c0b34019825200bc1668765002e02c411c80cb05164b1c3f387df12ca45e424381e50ac6494c271806f095a066c12b814b095622f494280190036061c8c3877327220a3c1124017816218940178239049600d41458033006e0a9c24180e30132032c00b804b207a04b60b381a101af579c0974099806a0dd49c2804b048e05548d84033816204a4065801700960a2c01280b302ce1a0c1478aca802f00d405880cb0066121c0f2824b047200bc234812d29023744259809904ae005c00d818905ce035a096c0cb006a4fa40cd4129805e120c65380e28163) (ReplayFast.packedGroup 6 0x12cc25784b701065e5cb058099062e02740ff81f9027a55440a387e712ca209c03386f1272e5ffc82a806080cf0054259806b007601b430a8423083a4a6403e8067019a2e4203ec06b03de07fc123825b00fa13f204ec015093e572a04cd5cb04c1020e0658015093e01ac001890f038e12cc025836303c901e634082bb05c209a441183f507d213f203bd76901a5018630a862b23f6160439880c900b1017e03c9641005606da005c1c7121e000c005405baaaa1f8c0e882ee80b35ffc01186bf040623ac0fb401d8aa2514c0c5848c802b01ac00780070006243c0e3400fac52003cc1d812e801f008403581ef007a00d40358007016a08e402d800f0b0210ac221800730764f5c00a809900d6075cbed805904020184145806b03de00dc03581d7002a5f6c0aa842b088610b422c8457000e60ec9eb809903de00f401d806d24ce01dc3f38965104e017c7c3801d0416082419e830f044e0e4c1cf8387028206d4057856b09be012416380830f421c145e64083859e1dac3e0405fafb601ac0f7803d007601b402f8023044608846d083df07360e3407f8b5d148e15ac06e406180d607bc01e8185006e0a24bed815500ee1f9c3ef8965104e45e402f806b007601b4011822301260c3ca3b8091030e555c12b405f840608242be833d16ba0c3c1af94fd2ea20a0a02dc0990095016618b822304120b02007d3d7013201ac0eb81ef007a003c0bb81fb03fe098402681f92f3e229c3f480772aa20b4402c813c801f4f5c03581ef0042003c08f820f02aa0a2c4b3400fa7ae08040108289001e01ac0f7803d01ce0a2406d400fa7ae001c02d80cf00d607bcc1d8049001e035400a809903ae00f401d806d1862513cbed805f0ad6137c163808300c21e84330879b0ed62eac5ac8399059d0186a2782c701065f6cc1d80612b5e4c9c1ef839b071a1f02041c5b5083e22b2030c2c7289e008cbff8209067a01843d4870526061afc1bb872e80c35ffc1fc966a80bf556c035405b801e0354035800730764f5c00a809903ae07bc01e803b00da020c3c180af2f2e1db402d956d013a60bc33796992fb610b435c97ff046e0ae422b80ff014d016e003808327ae01ac0f78783015e1db400780d53076005404c803d08b2118430f842d0b6a028c2a580c100c2582c035803b000e5e5c9eb809903ae07bc01e805f18a6024c6d0809f287e016c0c38263015209ac145966880bf01ac0f7803d007603e402f808d0116520c0c38263046602a414582d305b9018603581ef0f0602bc01e803b00c2017c9fe97350bae03a2030c06b03de1e0c057876d00765e5c0eb80610f7e1cc4b9a806b03de00f40c287fb016e02a405f97db16c203a4bf49716816f08046e9824300562212030c06b03de00f41e9806101263684a1f80ff030e1fec05b824301ae0a94a9f922503bd035e05f828904b102de06b81df10221f844008077016d018601d806d0bfe0182060c06b03de0054c1d800727ae020c3c180af08b210b42da803b2f2e075c37991bd021d028e22c803b2f2e075c03687ad2916037c06097db0cea0af40ce810f237a03a2041c00f01aa01ac003983b27ae02640f7803d00da15c404180af026a318c2da841f236e0adc17f8c71021218845bf408380d607bc01e8099001e15c406a800730764f5c00a81d7007601b4bcb87ad2fb6028c22c8621085a0acca2680df0106008c3548209058203a4a34866b291503a60c287fb172d020e03581ef007a027c05281850ff6020a06fc61f08c2199c46d8da10a81028e03581ef007a02640078571000e1eb40eb801500765e5cbed806d0146037c10588410b9e5fcc11140df80d601b40eb8007001e028c216845703de00f404c85710f5a005401d97972fb60354c1d982f0ee6037c35384dd01fe03a446d84f5170503a635395af063a029a06fd83b27ae1c2c3ae8b8316b215f47c340a38b6a168420f8740813b1e0c27f80ae801f109c22c842b01aa01ac003983b27ae00540eb81ef007a00ec0518049013a033c0078091026219dc26f89090ed607041639390801f4f5c003806b03de00f400a80cf0076075c04c94772532003c1008289004202ec06dcfdf00ed033e03581ef007a098c11981fd01525e7c8bb8cbc813b01ac0f7983b009210ac2d0842708b2115c003803d03ae00ec03686f7082215f411e92412a6e198403380931b420cc49fe809101f24fe404e86db19fa061c9c896070a820a142a587af0e5e0da406b82d305ba0774067824481af0924b348fda814700ec05185a103ae01b4ab6982f133a5f6c0338c4b04a631e411e93fd0122027c67e877327210356aa3806a8177055c151400f80d607bc08f820f017e068c16a935c800f003c00340b7abd60912051d5250dae46f403340a180d607bc01b4015801e001c00a8085a96e01aa02dc41f0de24e4200ac06b01d200549eb806b03de00f4051846d08b260ec19b8327013200ec1ef87111e32581435386a30d4a16d43c1842b015e110cbc787130f42136433b805b01ee06bc0c2967101be0e8202dc03b01da022a00ac0a308da026403581ef007a00ec036856b00b6008c37580150136095c0428185006a1a34a2081e480b7026403581ef007a028c2b580a127ae11b4c1d8337003a082c05b842b08865e3c074805b017600dc01a868d00ba08341448ac880b7)))) (q (q (ReplayFast.packedGroup 6 0x1a02ec05d00d5028603580c1017e0b3465182bb0d02145c05080c30cea17241fa82cd19460fa419e40c380da000c05183c505d211d4179806a818301ac1668ca3104a001a05fc0c100d602241668ca3000e0aec05080be81831a0400340bfa6d606cc0cb40b180d607bc1b28089059a328c0508122814701ac05f80b1000e1a0c15d8003014602740f780cb040207940108035009608d401281550156071c442873107fa17cc23f80e321fa4ccc1ef828f2e2102fe03582cd1946001c34182bb0a2e0fc414a82f08163001c036806b017e11a40f780a3059a328c34182bb0a2e018405088e700d6011c9998c31016102fe0b680b7804202b605681c6816b000c27d40ad81560162051c06b033e4dac00340a180d60c9c19981af28a1027e035934928a102460c8848101c90226035807709021ee411f405d80ee120411f405980ba001a021c011030a027400794db00d5003e035800f02de4c6a007c06b00220274001807b038e13bc07f800f008643f46d0816b0af1010e035800f2922004427780ff013a000c03d81c7036a016404893330086114493a95c480b301ac04e800300f6071c0078059050a05ac4af4059802200d4035800f292206d4a7f82af00d601b400884ef013a000c03d81c7001e11b432c948b0ae2119c32f927b057a0afca4881b529fe047407f92c3190e2d245a8816b08a2206426881cb29960e241be8214801f0084035801109de03fc001809d036a4b0c6438071011e0a8415f802f0112003caa789c7263611441c38ac2801f01ac038802f00f6071c027800f0012124410b8177030634f409284bd034e4e4418c939323020162044c06b0006027400881b5011e13bc07f807b038e4b0c64390fd1b4215e40a1809f011201ac38494b728ed027e0358011013a06d427780ff000601ec0e390fd1b4215e40a0838b013e522c2b8867f0bc21efa04fc06b002213bc07f809d000601ec0e390fd1b4215e40a1876d011102760358007036a4daa036c06d00d5026608683f6812752cca7e408385164a72040c11306f1011614382a90f4a0baa008c01100d5004e9a082728023001ca0981ab29da011c0218083008a11b40379275013e092c022809d01062354a0994ed008e11b4037834130225fd402192752e3a06ac036801111ae5d3c49487410dc61b9ca214011808a020c9d081f103e653b40218047282611b40379275013a23541a0952f2e3a020400980110356604404992d5015a16b413883672dfa0c5408a409388da099c228933d043a08641b3406fa9ce5b7a022c09d29da0044022806f2d9a024a037d4ed0086011c0d5901b25be027a022d413013a020c03780cb08ae5de4980846b29ea53b402194d5005e0114a9785ad039a4d2c12e802501450116041806f08d6535401794130196115cbbc930108b253b40218045008e004402481d501320cf49b682f680df01b403784670c3e000ca6a802f2ef2504c378808329da011c05080b704ba02d205bd41329da011c04e80830de2000c037977929aa00bc03684670c3e028498080cb29ea009405180b58b5a0b92051c13f0a1e07d4128814f253902860658451084e4e5c04ccca304ba09549f3826c80df13ac378808329da011c00994d5282601bc65181fd013101bea0984eb0de2020ca768047002601bc054825d013326442758461013101bea09809d0196000c27584610de2020ca76804700260284037826103ea07e40729341013207aa050c00309d61184a7a813f027205641359341013205f2037d41301960094a768031199a1f8c3eb806f049e4ae2037c00309d61184378808329da004ca09806f04c6143c04c823080df504c0658025199a1f9c4b284eb08c21bc404194ed00260a340378239049602662cc842d267a4e5c04c857e813f1594a6f406f810653b4023941304da10a408b8581276601bc08c4051804a4b1c3f387e310621f5c16c931100a10276a6a806d03c601ec0e3901929da010c023846924ea03ea04dc0210096053c12b40998b9a170c2284093981e02260b3805d0042012c39b92a481075354001807b038d00be01780d680fb001432d81ed260500f60dd976c8017002c01e402d805a154422a406785f2002c0ed405f809e047202dd313011227f44ad81330476008a026c3cf05d1002e0f7806a8013032c035806d002a002c00480070006243c14b81c700b6013411c8060809b066c025800301420724168804d0fca468c3f38827002a016c24f82012e8e0a3400a8341024a5fd4035803b1862000c14b81e509de06d407f9469092208a415084bd0dce016202dc015093e08e4033804b0336095ca9f92b50056016a026c06b00be54fc026406780d6000c48781c701420a5c0368015261e066c02e81e504ae0a344024061858611a430f89348013032c03581ef0012032c0358003121e071cb14802080b30a04a54836904065e4cbed82228017032c035800b000e000c48781c70b2a0082005c0cb00d607bc0058007000600be143802e8017032c03581ef001601842a580cb00d6005424f81ef0966001c02580370d1a01740aa964124ce1f9c3f28167104e468c3b685070e6201acb0582570076005425980072f2e08e402584b7095e01b430a80590126030c04d96692fb6061ca2380ea80c3001c065806b007601b430a8015093e07bc001890f038e) (q (ReplayFast.packedGroup 6 0xb4045808926da00cc20e800d0d3e0202006c01300ee002c06b800d000e00b4044808b26da05cc01984af004a107425b9303002203e4087809923a100b6059800a804b002c06b80070022004c03b80cd016620e404580b480175fdc029802f0052002c0658025002603c4043822f049e57c48d790050fce1f8c1e98731104e1f5c0b9831725722f7c1d24029afee0082006d7f7002601dc0068ca3010e00f4014809f00f611bc0168039021a00440ba80450ace598c24f894901fa55c4229828501b215d40524045813e01ec02481c501b500b60068029013e01ec0098069010d00a60068013010e01dc035400d80520024027800d295e00a40048013001a03c412797f701de076403d8003008a040a006c02903920024027807508de00b400180b30156004c03b937b13e612cc06b80a301fe003203ac0290392010406980ab002601dc03d81c701ae034417140698012013c001942d08a60312014c02900260c04008800b08a227cc0ec810700f500a6034802880d7035c082406981ae004c03b8104805301a4229805b08de00a2034c00b0069004e03585950042045c01a8009009e10bc03a8013000601eca4081c6802701ac03a8117006a0024027842f26f650b403496190122004c0758b3480271204009827480eb001c01b8117006a00240128071023201d43f38827000601ec0e393e7000601641258239009604bc93385ad02ce0b94063867f010a4bd407d82a101924d2c5f994a88233000c0174117802211fc0f2406d80164b3c065406b800e000c02dc07b038d0036006806b00da016a089c06d02250206036808080ef01dc035404d80da013208ad73100d500be006802e818f0034063410f80da0bd2086c00d023d041603681048217086c0354109801a0b2207fc06d0a3903f6036835c815f003405740fb83aa01aa07cc15d00d503de036930e81eb01b416140f380da57da076c52700d503ae00682ac81d300341db40e78de201aa070d0fd00d5037e036823c81bb59dc03540db801a424206cc91300d5035e67a806a81ab4fd403540d39a0601aa068c06d0aed033e03697fe819b56e403540c9a8ee01aa062c00d2f7201aa03dc06b001a01ea061d76900d503069e9806a817f4ccc03540bda3e201aa05bc06d0cb102d603696dc8167547c03540b180da1852056c06d2a5102ae4e3806a814b003409040a380da4fca046c08d00d5028603685fe809300340244037801a00da04fc00d20c90276036846681230034347408f801a1a42045c2bf00d5022615e806a810f003406c4079801a09e201dc03b00d5008e036802280e7023c0354061811601aa02ed1bb00d501460cf806a808f06940354041808e01aa01ec00d1d4100e60069016806301ac14688b3030e4b44045808f019600c41508050805b114c014c06b00da56e4489951f138e0aac062400d805a003400881e4801b00d4003806b001a01640f780cb004a00a40a380730fce259401c8077005a0b3465182bb01c60794999828b06da51bc98c922a8073010412b806b00b2003405581c7085e00b41668ca303de032c012800703ca00d411c82bb028e01cc3f291a311ce012c1f281670d0620f495983fd00f20b7c411402d88fe028407140298082095a006c06100a60084035804103de032caa593c12db2050c0e380291926028401680e5012207e40db813d00721a049b5809703d6061c8d5929f10ba45e4006827d025500b6aa4804104ae01ac3b4845900ba028464996d9038e552c0f780cb007a022422a802d053e021a044c06b0d064dac09a8187100e070c23f80f480bb01ac37b86f500ba0aec33b403d80d600f4a5b8c932db2071c05e8291059a328cab0833d2f160c3c2c0931d26f2115407080878372120407a40618042001c0358089059a328c26440418f76008403580071916001c0508041010e027c030408780d6000c03882cd194607bc11984fb11ce071a030c06b00da01040508007000607bc0658025013a0b346518087014606a41089351038e401423480611941028e00180cb13d653743f1822f10c246ac90c81cf038d021e03581ef019602747e180f0808301ac0508007000607bc06580a3014a01040568087004a53740db80b30421021e043822e815b0344a6e81ac808305e40bb81a70082085a052c06b0142027405181ef2c1615b409a8d78814301acb118006813f01ac0f7816901590276035809d059a328c47b8006813b001c03580a305761a0404e80470b8e4ccc6fe91b50ce9027603580a102da07bc065809d28c200d4071819b29ba008204ec06b014a1a0415d80a3014213a404e809f01620e042b7810b02cd029603586810576028c05084e9013a027c058867308b219d428b82cd19461b542fe9303014a05bc8a7983307120bb2058c77d141e030204fc06b013a0aec34080a102da028c0f780b7013e02c405f845908d219cc9ad81c70efa17eca3080b5055e2d4205fc09d0142030c38340b78146059a04fc06b013a0aec34085170142028c1668ca3017e02dc49a862116fe19d42e480c9077e0fd404f40c980d61a0415d80a3013a02fc05080b7126a18845bf86750b9213a41668ca30a2e03041fa9348816f02840b68469016d030e051856e817f1a04051856f017d0306bbd806a817f31c405f87950f2230aa05fcc2d0f2e31ea050c09d0142) (ReplayFast.packedGroup 5 0x1cf43c187890f2a29ac5378a69011e004c2b74019801a00d40178005001a005c005805f002a295c0a88020802f014c000401580d600d2006c05300b6001c00a80410019005600680b1269e046400a92bd08d200440028053018657a408580af0f060acc02680171072033c01180f5085a02841098c0718122eb40108785005201b41184017818600940228669268e02b200ac0b3001b0014003824b047203cc02780ec800b014c02d8017007602c4006807f00a611a401b8015085a12c400c80490122159c47d808d00c2017407480470cbe02b4286850b003600fc002962e803702a4131802d006209aa00cc019001a02142348015085a12c42558011002e014c033800b007602c40578783000e02f4030805d009a011c05380df0cde4c0c23f8076802b006404284690842005200cc01708d2109c99e806500c612ac00c821901322fba00cc00d00fa002c01d804911f6029c050401780a6016c04396f0800b037420280c0800301ec0e38001153600d2000c0590012026403d81c7013e001c01780a308da001408480010052049cb7a8eeb03d600740be400188da002401b829b2dea3bac00f80010faa1f6c3d5805510620b6c1e9979f29fa160439896f30116127c4b6400580f607240e38009001602942ee8029000a0cec1948339011201e452c40058016072400485dd0052001423680e70eda003c00b86b909d6027402f801b00ae5714a3582290031015e353804f084201bc5a482191689006e27580092de603dc24880198002007c2a0854900321f6200bc00b039200242ee8037005200140738027289a127c07b801f0002005c02b87d5114220bc17e8097012a015400d824d04ee04f43e480b907b2255a002c32f06420cb4002808900f22d12052c12f03920024005867f00be0a6c5a440a380d6002204fc07b038e00dc04f83db02cd027e8e993a1072600240e4800b00be01ac5314099806e0a2402c408b874654c4089811480e719fc118822f00e60962027c04f08a10226027811a80f3013c03c406380c6032a032c0650195021e22380ca810b110c065407d8222032a01dc03b019501be061807c802b00540374081a36600da03ac4f7017501ce9f38036803f002c00f406b801609ea034d341006d018e01d806280cb00ec03240678022019a022c0412b0900f600581b68073002c0d840338016069a017c00b033500b600581a88053093c01b4025808210fa009c5310a6e02dc039400b8026038c029807b038e002c07080068017004c071805300525fdc00580b3054200bc01b91b3025d002e005800d801200d2005c05300f6071c003801300ee002c06b802502e6))) (q (ReplayFast.packedGroup 3 0x3401a8007002e004400180af009201c400a8073025e01a4071401780e2046200ac041006a4b1c3ef9179005e04bc04082a1017e03540c393b904ad004e00b8020801b014c002804b00b2000401b8737001a00e4146926700da00ca006c001001600340098249005601d404140138e6e00dc0a9855d00120f6c080809303c1003600287370002004404c80130a9e469c006809b00a211fc05580ee8027004403381e7004e4012006c03704b2220c0f34005801a0014005805f002a004c04c8a5a80270014006801500a601ec0e384690016017c27b8019073e0e4c1c3839914da298c5308a5f0d9a1c6465d87d1119a) (q (ReplayFast.packedGroup 2 0x724003806b00be0034021800f0136295a006c00500060724005800900be01ac2b5868d14d1000e009800d006a004400180070212059a001c005006a001c0018017002a07e40f5801901560394034803b00c10066002803d030e0144459813c802b001c01a8015007601840c38051005e005c4598256802b) (ReplayFast.packedGroup 0 0x530002001400180090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40563 : (runProg 6 (evenMask 217) (s40563,get4 s40563 0) p40563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h39 h44 h56 h66 h72 h82 h85 h94 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,(R (R Z7378 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R Z829 u72 72),(R (R Z4576 u36 36) u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1649,Z5492,Z1649,Z1649⟩,⟨Z2685,Z6764,Z2685,Z2685⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z3746,(R Z7663 u104 104),(R (R Z296 u66 66) u72 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R Z4759 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u39 (R u37 Z1970 37) 39),Z5954,(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨Z2892,Z6922,Z2892,Z2892⟩⟩,⟨⟨Z576,(R (R (R Z4010 u8 8) u36 36) u72 72),Z7792,Z576⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4852 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2350 u38 38) u45 45),(R (R Z6207 u44 44) u108 108),(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,⟨(R Z3075 u44 44),Z7073,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u94 Z716 94),Z4286,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1530 94),Z5165,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2541,Z6590,Z2541,Z2541⟩,⟨Z3263,(R Z7194 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R Z7445 u104 104),(R u65 Z33 65)⟩,⟨(R u82 (R Z932 u66 66) 82),(R Z4658 u56 56),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1752,Z5732,Z1752,Z1752⟩,⟨(R u101 Z2740 101),Z6846,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3813,Z7736,(R u65 Z443 65)⟩,⟨Z1148,(R (R Z4781 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2122,Z6040,Z2122,Z2122⟩,⟨(R u121 Z2930 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4044 u8 8) u72 72),(R Z7810 u104 104),(R Z615 u108 108)⟩,⟨(R u91 Z1378 91),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,Z6288,Z2380,Z2380⟩,⟨(R u121 Z3137 121),(R Z7129 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z753,Z4368,Z753,Z753⟩,⟨(R u94 Z1547 94),Z5191,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u82 Z2577 82),(R Z6618 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3295,Z7254,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z7466 u104 104),(R u65 Z118 65)⟩,⟨(R u91 Z980 91),Z4708,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1847,(R Z5774 u36 36),Z1847,Z1847⟩,⟨Z2794,(R (R Z6868 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z488,Z3864,(R (R Z7753 u44 44) u108 108),Z488⟩,⟨(R Z1195 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2168,Z6106,Z2168,Z2168⟩,⟨(R u57 Z2947 57),(R Z7010 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z670,Z4140,(R (R Z7827 u44 44) u108 108),Z670⟩,⟨(R u27 Z1395 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2429 u103 103),Z6458,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3184 u30 30),(R Z7146 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z773,Z4460,Z773,Z773⟩,⟨(R u91 Z1584 91),Z5397,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2620,(R (R Z6647 u44 44) u108 108),Z2620,Z2620⟩,⟨Z3313,(R (R Z7273 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3635,Z7643,(R (R Z188 u66 66) u72 72)⟩,⟨Z1022,(R (R Z4739 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1901 101),(R Z5819 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,Z6897,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3978 u8 8) u72 72),(R Z7775 u104 104),(R u27 Z522 27)⟩,⟨Z1234,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1234,Z1234⟩,⟨Z2222,Z6154,Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z7030,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4212,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1428 91),(R Z5084 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,Z6556,Z2464,Z2464⟩,⟨Z3219,Z7162,Z3219,Z3219⟩⟩,⟨⟨(R Z803 u8 8),Z4528,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1629 u30 30),Z5457,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2651,Z6728,Z2651,Z2651⟩,⟨Z3373,(R (R Z7336 u44 44) u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3456,(R (R Z7382 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z4592,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1657,(R Z5505 u56 56),Z1657,Z1657⟩,⟨Z2690,Z6773,Z2690,Z2690⟩⟩,⟨⟨Z343,Z3763,(R (R Z7668 u44 44) u108 108),Z343⟩,⟨(R u21 Z1099 21),(R (R Z4763 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u39 (R u37 Z1974 37) 39),Z5982,(R u39 (R u37 Z1974 37) 39),(R u39 (R u37 Z1974 37) 39)⟩,⟨Z2900,Z6926,Z2900,Z2900⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4020 u8 8) u72 72),(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z589 u44 44)⟩,⟨(R (R Z1329 u18 18) u30 30),(R (R Z4858 u8 8) u72 72),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨Z2356,Z6248,Z2356,Z2356⟩,⟨Z3096,Z7078,Z3096,Z3096⟩⟩,⟨⟨Z726,Z4304,Z726,Z726⟩,⟨(R u94 Z1535 94),Z5175,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2553,Z6598,Z2553,Z2553⟩,⟨Z3268,Z7199,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,Z7450,(R u1 Z39 1)⟩,⟨Z936,Z4666,Z936,Z936⟩,⟨(R Z1761 u66 66),Z5737,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R (R Z2774 u38 38) u53 53) u56 56),Z6851,(R (R (R Z2774 u38 38) u53 53) u56 56),(R (R (R Z2774 u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z459,Z3823,Z7740,Z459⟩,⟨(R u21 Z1152 21),(R (R Z4787 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2140 u44 44),Z6068,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2934 121),(R Z6993 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,Z4054,(R Z7814 u104 104),Z621⟩,⟨(R u91 Z1382 91),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z6316,Z2389,Z2389⟩,⟨(R u121 Z3144 121),Z7133,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z758,Z4386,Z758,Z758⟩,⟨(R u94 Z1551 94),Z5320,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2581,(R Z6626 u104 104),Z2581,Z2581⟩,⟨Z3301,Z7259,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R (R Z7470 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z995,(R Z4720 u56 56),Z995,Z995⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5778 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2798,Z6875,Z2798,Z2798⟩⟩,⟨⟨Z495,Z3874,Z7759,Z495⟩,⟨Z1199,(R (R Z4806 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2185,Z6131,Z2185,Z2185⟩,⟨(R u57 Z2951 57),(R Z7015 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z675,Z4156,(R (R Z7831 u44 44) u108 108),Z675⟩,⟨(R u27 Z1400 27),(R Z4962 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2434 u103 103),(R (R Z6466 u44 44) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u94 Z3194 94),(R Z7150 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z777,Z4472,Z777,Z777⟩,⟨(R u91 Z1591 91),(R Z5404 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2627,Z6659,Z2627,Z2627⟩,⟨Z3317,(R (R Z7277 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3690,Z7647,(R (R Z193 u66 66) u72 72)⟩,⟨(R u82 Z1028 82),(R (R Z4744 u8 8) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1936 101),(R Z5847 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2845,Z6901,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3986 u8 8) u72 72),(R (R Z7779 u44 44) u108 108),(R u91 Z546 91)⟩,⟨Z1245,(R (R Z4827 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u101 Z2311 101),Z6186,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,Z7043,Z2998,Z2998⟩⟩,⟨⟨Z704,(R Z4240 u56 56),Z704,Z704⟩,⟨Z1447,Z5095,Z1447,Z1447⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6571 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3236,Z7168,Z3236,Z3236⟩⟩,⟨⟨Z809,(R Z4540 u56 56),Z809,Z809⟩,⟨(R u94 Z1634 94),Z5463,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6740 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3380,(R (R Z7355 u44 44) u108 108),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,Z7391,(R u65 Z25 65)⟩,⟨(R u82 Z913 82),Z4616,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5535,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2694,Z6787,Z2694,Z2694⟩⟩,⟨⟨(R Z352 u103 103),Z3784,(R (R Z7672 u44 44) u108 108),(R Z352 u103 103)⟩,⟨(R u82 Z1133 82),(R (R Z4767 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u121 Z2093 121),(R (R Z6002 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2909 u104 104),(R Z6938 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z596,(R (R Z4028 u8 8) u72 72),(R (R (R Z7801 u44 44) u104 104) u108 108),Z596⟩,⟨(R u94 Z1345 94),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2367,(R Z6262 u104 104),Z2367,Z2367⟩,⟨(R Z3102 u108 108),Z7109,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z733,Z4316,Z733,Z733⟩,⟨(R u94 Z1539 94),(R Z5179 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2564 u18 18),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3276,(R (R Z7231 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z88,Z3550,(R (R Z7454 u44 44) u108 108),Z88⟩,⟨(R u27 Z954 27),Z4676,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z5750,Z1799,Z1799⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6857 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z475,Z3840,(R Z7745 u104 104),Z475⟩,⟨Z1173,(R (R Z4793 u8 8) u72 72),Z1173,Z1173⟩,⟨Z2160,(R (R Z6076 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u121 Z2938 121),Z6999,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4088,(R (R Z7819 u44 44) u108 108),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1387 91),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,(R (R Z6322 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3158,(R (R Z7138 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z763,(R Z4408 u56 56),Z763,Z763⟩,⟨(R u27 Z1558 27),Z5356,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2585 82),(R (R Z6631 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3305,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3613,Z7474,(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1010 u18 18),Z4728,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5784 u36 36) u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2803,Z6884,Z2803,Z2803⟩⟩,⟨⟨Z504,Z3881,Z7765,Z504⟩,⟨Z1203,(R (R Z4812 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2207,Z6136,Z2207,Z2207⟩,⟨(R u57 Z2955 57),(R (R Z7019 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z682,(R Z4176 u56 56),Z7835,Z682⟩,⟨(R u27 Z1404 27),(R (R Z5017 u36 36) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2439,Z6478,Z2439,Z2439⟩,⟨(R u94 Z3199 94),(R (R Z7154 u44 44) u108 108),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z784,Z4502,Z784,Z784⟩,⟨(R u91 Z1598 91),Z5417,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,Z6682,Z2639,Z2639⟩,⟨Z3339,Z7282,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z247,Z3708,(R (R Z7653 u44 44) u108 108),Z247⟩,⟨Z1032,(R (R Z4751 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1940 101),Z5851,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2855 u103 103),Z6908,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3994 u8 8) u72 72),Z7783,(R u91 Z555 91)⟩,⟨(R Z1251 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2320 101),Z6195,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7047,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z708,Z4248,Z708,Z708⟩,⟨(R Z1470 u30 30),(R Z5111 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6577,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3247,Z7179,Z3247,Z3247⟩⟩,⟨⟨Z816,Z4548,Z816,Z816⟩,⟨Z1641,(R Z5470 u36 36),Z1641,Z1641⟩,⟨Z2676,Z6748,Z2676,Z2676⟩,⟨Z3415,(R (R Z7363 u44 44) u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3510,Z7428,(R u65 Z29 65)⟩,⟨(R u82 Z922 82),Z4640,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z5711 u36 36),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u101 Z2729 101),Z6839,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3792,Z7678,(R u1 Z424 1)⟩,⟨Z1137,(R (R Z4776 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u121 Z2106 121),Z6022,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2916 57),Z6942,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z608,(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z7805 u104 104),Z608⟩,⟨(R u94 (R u82 Z1351 82) 94),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨Z2376,(R (R Z6268 u44 44) u108 108),Z2376,Z2376⟩,⟨(R u57 Z3112 57),Z7113,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z747,(R Z4354 u56 56),Z747,Z747⟩,⟨(R u94 Z1543 94),Z5184,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2570,(R Z6610 u104 104),Z2570,Z2570⟩,⟨Z3291,(R Z7249 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R Z7462 u104 104),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z4692,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1813 u103 103),(R (R Z5770 u36 36) u56 56),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2790,(R (R Z6863 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z482,Z3859,(R (R Z7749 u44 44) u108 108),Z482⟩,⟨Z1183,(R (R Z4797 u8 8) u72 72),Z1183,Z1183⟩,⟨(R Z2164 u108 108),Z6092,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2942 121),Z7004,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z665,Z4120,(R (R Z7823 u44 44) u108 108),Z665⟩,⟨(R u91 Z1391 91),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2420,Z6341,Z2420,Z2420⟩,⟨Z3175,Z7142,Z3175,Z3175⟩⟩,⟨⟨Z768,(R Z4432 u36 36),Z768,Z768⟩,⟨(R u27 Z1566 27),(R Z5376 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R (R Z6642 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3309,(R Z7269 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z175,Z3619,Z7479,Z175⟩,⟨(R u82 Z1016 82),(R (R Z4735 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1892 101),(R Z5798 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2824,Z6891,Z2824,Z2824⟩⟩,⟨⟨(R Z510 u66 66),Z3885,(R Z7771 u104 104),(R Z510 u66 66)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2217 u108 108),(R (R Z6144 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),Z7023,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z694 u30 30),Z4202,Z7846,(R Z694 u30 30)⟩,⟨(R u91 Z1424 91),Z5072,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,(R Z6538 u104 104),Z2449,Z2449⟩,⟨(R u94 Z3203 94),Z7158,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z796,(R Z4516 u36 36),Z796,Z796⟩,⟨Z1623,Z5430,Z1623,Z1623⟩,⟨Z2645,Z6713,Z2645,Z2645⟩,⟨Z3355,Z7298,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3722,Z7658,(R (R Z272 u5 5) u38 38)⟩,⟨Z1040,(R (R Z4755 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u39 (R u37 Z1960 37) 39),(R Z5863 u56 56),(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨Z2886,Z6913,Z2886,Z2886⟩⟩,⟨⟨Z565,(R (R Z4002 u8 8) u72 72),Z7787,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4846 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,(R Z6202 u104 104),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7060 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z712,Z4260,Z712,Z712⟩,⟨(R Z1499 u85 85),(R Z5150 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2523 121),Z6582,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3258,Z7187,Z3258,Z3258⟩⟩,⟨⟨(R Z825 u72 72),(R Z4560 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u94 Z1645 94),Z5488,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2680,(R (R Z6757 u44 44) u108 108),Z2680,Z2680⟩,⟨Z3433,(R Z7371 u104 104),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R (R Z7379 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z830,(R Z4580 u36 36),Z830,Z830⟩,⟨Z1650,Z5494,Z1650,Z1650⟩,⟨Z2686,Z6769,Z2686,Z2686⟩⟩,⟨⟨(R Z298 u66 66),Z3747,(R Z7664 u104 104),(R Z298 u66 66)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R Z4760 u8 8) u72 72),(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u39 (R u37 Z1971 37) 39),Z5958,(R u39 (R u37 Z1971 37) 39),(R u39 (R u37 Z1971 37) 39)⟩,⟨Z2894,Z6923,Z2894,Z2894⟩⟩,⟨⟨Z579,(R (R (R Z4012 u8 8) u36 36) u72 72),Z7793,Z579⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2351 u38 38) u45 45),Z6222,(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,⟨(R Z3076 u44 44),(R Z7074 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u94 Z717 94),Z4288,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1532 94),Z5171,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2542,Z6592,Z2542,Z2542⟩,⟨Z3264,(R (R Z7195 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3521,(R (R Z7446 u44 44) u108 108),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 (R Z933 u66 66) 82),(R Z4660 u56 56),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1755,(R Z5734 u56 56),Z1755,Z1755⟩,⟨(R Z2748 u85 85),(R Z6848 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z447 65),Z3814,Z7737,(R u65 Z447 65)⟩,⟨(R u21 Z1149 21),(R (R Z4782 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2126,Z6054,Z2126,Z2126⟩,⟨(R u121 Z2931 121),Z6976,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4046 u8 8) u72 72),(R Z7811 u104 104),(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,Z6290,Z2381,Z2381⟩,⟨(R u121 Z3138 121),(R (R Z7130 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z754,Z4372,Z754,Z754⟩,⟨(R u94 Z1548 94),(R (R Z5273 u36 36) u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2578,(R Z6620 u104 104),Z2578,Z2578⟩,⟨Z3297,Z7255,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R Z7467 u104 104),(R u65 Z125 65)⟩,⟨(R u91 Z982 91),(R Z4710 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1848,(R (R Z5775 u36 36) u56 56),Z1848,Z1848⟩,⟨Z2795,Z6869,Z2795,Z2795⟩⟩,⟨⟨Z489,Z3866,Z7754,Z489⟩,⟨(R Z1196 u85 85),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2169 u108 108),Z6110,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2948 57),(R Z7011 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z671,Z4146,(R (R Z7828 u44 44) u108 108),Z671⟩,⟨(R u27 Z1397 27),Z4912,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2430 u103 103),Z6460,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u94 Z3188 94),(R Z7147 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z774,Z4464,Z774,Z774⟩,⟨(R u91 Z1585 91),(R Z5399 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2621,(R (R Z6650 u44 44) u108 108),Z2621,Z2621⟩,⟨Z3314,(R (R Z7274 u44 44) u108 108),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3637,(R Z7644 u104 104),(R (R Z189 u66 66) u72 72)⟩,⟨Z1025,(R (R Z4740 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1902 101),(R Z5839 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2839,Z6898,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3980 u8 8) u72 72),(R (R Z7776 u44 44) u108 108),(R u27 Z531 27)⟩,⟨Z1236,(R (R Z4823 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u101 Z2304 101),Z6162,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),Z7033,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z701,Z4220,Z701,Z701⟩,⟨(R u91 Z1429 91),Z5085,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2465,Z6564,Z2465,Z2465⟩,⟨Z3232,Z7164,Z3232,Z3232⟩⟩,⟨⟨Z804,Z4532,Z804,Z804⟩,⟨(R Z1630 u30 30),(R Z5460 u56 56),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2656,Z6729,Z2656,Z2656⟩,⟨Z3375,Z7337,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,Z7385,(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4596,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5506,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2691,Z6777,Z2691,Z2691⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3775,(R (R Z7669 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨(R u21 Z1105 21),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5994,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2903,Z6931,Z2903,Z2903⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4022 u8 8) u72 72),(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z590 u44 44)⟩,⟨(R Z1330 u30 30),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2361,Z6254,Z2361,Z2361⟩,⟨(R Z3099 u108 108),Z7080,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z728,Z4308,Z728,Z728⟩,⟨(R u94 Z1536 94),Z5176,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2558,Z6600,Z2558,Z2558⟩,⟨Z3270,Z7200,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,Z7451,(R u1 Z40 1)⟩,⟨(R u27 Z938 27),Z4668,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1762 u66 66),(R Z5747 u56 56),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R (R Z2776 u38 38) u53 53) u56 56),Z6852,(R (R (R Z2776 u38 38) u53 53) u56 56),(R (R (R Z2776 u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z463,Z3830,(R (R (R Z7741 u44 44) u104 104) u108 108),Z463⟩,⟨Z1154,(R (R Z4788 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2148,(R Z6070 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2935 121),(R (R Z6994 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4072,(R Z7815 u104 104),(R Z639 u5 5)⟩,⟨(R u91 Z1383 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,(R Z6318 u104 104),Z2392,Z2392⟩,⟨(R u121 Z3149 121),Z7134,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z759,Z4396,Z759,Z759⟩,⟨(R u94 Z1552 94),Z5321,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u82 Z2582 82),(R Z6628 u104 104),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3302,Z7261,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R (R Z7471 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1006,Z4722,Z1006,Z1006⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5779 u36 36) u56 56),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2800,Z6876,Z2800,Z2800⟩⟩,⟨⟨Z497,Z3875,Z7760,Z497⟩,⟨(R Z1200 u85 85),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2193 u44 44),Z6133,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z7016 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z676,Z4160,(R (R Z7832 u44 44) u108 108),Z676⟩,⟨(R u27 Z1401 27),Z4963,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R (R Z6468 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3195,(R Z7151 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z778,(R Z4476 u36 36),Z778,Z778⟩,⟨(R u91 Z1592 91),(R Z5408 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2630,Z6666,Z2630,Z2630⟩,⟨Z3322,Z7278,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3691,Z7649,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 Z1029 82),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1937 101),(R Z5848 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2847,Z6902,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3988 u8 8) u72 72),(R (R Z7780 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2313 101),Z6188,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7044,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u94 Z705 94),Z4242,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u21 Z1461 21),(R Z5098 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6572 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3239,Z7172,Z3239,Z3239⟩⟩,⟨⟨Z810,Z4542,Z810,Z810⟩,⟨(R u94 Z1635 94),(R Z5466 u36 36),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6741 u44 44) u108 108),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3382,Z7356,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,Z7425,(R u65 Z26 65)⟩,⟨(R u82 Z916 82),Z4620,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1712,(R (R Z5613 u36 36) u56 56),Z1712,Z1712⟩,⟨Z2695,Z6791,Z2695,Z2695⟩⟩,⟨⟨Z406,Z3786,Z7673,Z406⟩,⟨(R u82 Z1134 82),(R (R Z4768 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u121 Z2096 121),Z6014,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2910 u104 104),(R (R Z6939 u44 44) u108 108),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z602,(R (R Z4030 u8 8) u72 72),(R (R (R Z7802 u44 44) u104 104) u108 108),Z602⟩,⟨(R u82 Z1347 82),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2368,(R Z6263 u104 104),Z2368,Z2368⟩,⟨(R Z3103 u108 108),(R Z7110 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z735,Z4326,Z735,Z735⟩,⟨(R u94 Z1540 94),Z5180,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R Z2565 u18 18),(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3277,Z7232,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3551,Z7457,(R u1 Z89 1)⟩,⟨(R u91 Z964 91),(R Z4680 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1801,Z5751,Z1801,Z1801⟩,⟨Z2780,(R Z6858 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z478,Z3841,(R Z7746 u104 104),Z478⟩,⟨Z1180,(R (R Z4794 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2161,Z6078,Z2161,Z2161⟩,⟨(R u121 Z2939 121),(R Z7001 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z645,(R Z4108 u56 56),(R (R Z7820 u44 44) u108 108),Z645⟩,⟨(R u91 Z1388 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,(R (R Z6323 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3160,Z7139,Z3160,Z3160⟩⟩,⟨⟨Z764,Z4412,Z764,Z764⟩,⟨(R u27 Z1559 27),Z5366,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2586 82),(R (R Z6634 u44 44) u108 108),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3306,(R Z7266 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3614,Z7475,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1011 u18 18),Z4730,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5785 u36 36) u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2804,Z6885,Z2804,Z2804⟩⟩,⟨⟨(R Z506 u66 66),Z3882,Z7766,(R Z506 u66 66)⟩,⟨Z1206,(R (R Z4813 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2209,(R Z6138 u104 104),Z2209,Z2209⟩,⟨(R u57 Z2956 57),(R (R Z7020 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z684,Z4180,Z7836,Z684⟩,⟨(R u91 Z1421 91),(R Z5038 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,Z6482,Z2443,Z2443⟩,⟨(R u94 Z3200 94),(R (R Z7155 u44 44) u108 108),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z787,Z4504,Z787,Z787⟩,⟨Z1606,(R Z5421 u36 36),Z1606,Z1606⟩,⟨Z2641,Z6686,Z2641,Z2641⟩,⟨Z3341,Z7285,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3713,Z7654,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1033,(R (R Z4752 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1941 101),Z5852,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2856 u103 103),(R Z6909 u104 104),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3996 u8 8) u72 72),Z7784,(R u91 Z557 91)⟩,⟨(R Z1252 u72 72),(R (R Z4842 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2322 101),Z6196,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7048,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u94 Z709 94),Z4250,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1476 94),Z5120,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2490 57),Z6578,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3251,(R Z7180 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z819,Z4550,Z819,Z819⟩,⟨Z1642,(R Z5472 u36 36),Z1642,Z1642⟩,⟨Z2677,Z6752,Z2677,Z2677⟩,⟨Z3417,Z7364,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3512,Z7429,(R u65 Z30 65)⟩,⟨(R u82 Z924 82),Z4644,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z5713 u36 36) u56 56),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u101 Z2732 101),(R Z6840 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R Z7733 u104 104),(R u65 Z434 65)⟩,⟨(R u94 (R u82 Z1138 82) 94),(R (R Z4777 u8 8) u72 72),(R u94 (R u82 Z1138 82) 94),(R u94 (R u82 Z1138 82) 94)⟩,⟨(R u121 Z2109 121),Z6030,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2919 57),Z6972,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z612,(R (R Z4038 u8 8) u72 72),(R Z7806 u104 104),Z612⟩,⟨(R u94 Z1352 94),(R (R Z4869 u8 8) u72 72),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2377,Z6270,Z2377,Z2377⟩,⟨(R u57 Z3118 57),Z7114,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z749,(R Z4356 u56 56),Z749,Z749⟩,⟨(R u94 Z1544 94),(R Z5187 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u82 Z2571 82),(R Z6612 u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3292,(R (R Z7250 u44 44) u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,(R Z7463 u104 104),(R u65 Z115 65)⟩,⟨(R u91 Z973 91),(R Z4696 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1814 u103 103),(R Z5771 u36 36),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2791,(R (R Z6864 u44 44) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z484,Z3860,(R (R Z7750 u44 44) u108 108),Z484⟩,⟨Z1184,(R (R Z4798 u8 8) u72 72),Z1184,Z1184⟩,⟨(R Z2165 u108 108),Z6094,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2943 121),Z7005,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z666,Z4124,(R (R Z7824 u44 44) u108 108),Z666⟩,⟨(R u91 Z1392 91),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2421,Z6342,Z2421,Z2421⟩,⟨(R Z3180 u30 30),Z7143,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z770,Z4436,Z770,Z770⟩,⟨(R u27 Z1571 27),(R Z5377 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2600,(R (R Z6644 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3310,(R Z7270 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z176,Z3620,Z7481,Z176⟩,⟨(R u82 Z1018 82),(R (R Z4736 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1893 101),Z5799,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2833,(R Z6893 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R Z511 u66 66),Z3886,(R Z7772 u104 104),(R Z511 u66 66)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4819 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),Z6146,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),Z7024,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z695 u30 30),Z4204,Z7848,(R Z695 u30 30)⟩,⟨(R u91 Z1425 91),Z5081,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2450,(R (R Z6542 u44 44) u108 108),Z2450,Z2450⟩,⟨(R u94 Z3204 94),Z7159,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R Z798 u8 8),Z4520,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1626,(R Z5439 u56 56),Z1626,Z1626⟩,⟨Z2646,Z6719,Z2646,Z2646⟩,⟨Z3357,(R (R Z7300 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z293,Z3724,(R (R (R Z7660 u44 44) u104 104) u108 108),Z293⟩,⟨(R u21 Z1044 21),(R (R Z4756 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u39 (R u37 Z1961 37) 39),(R Z5869 u56 56),(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨Z2887,Z6916,Z2887,Z2887⟩⟩,⟨⟨Z566,(R (R Z4004 u8 8) u72 72),Z7788,Z566⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4847 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2342,(R Z6204 u104 104),Z2342,Z2342⟩,⟨Z3052,(R (R Z7061 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u94 Z713 94),Z4270,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1527 94),Z5158,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u121 Z2525 121),Z6584,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3259,Z7190,Z3259,Z3259⟩⟩,⟨⟨Z826,(R Z4564 u36 36),Z826,Z826⟩,⟨(R u94 Z1646 94),Z5489,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2681,Z6758,Z2681,Z2681⟩,⟨Z3437,(R Z7373 u104 104),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R (R Z7380 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4584 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1651,Z5496,Z1651,Z1651⟩,⟨Z2687,Z6770,Z2687,Z2687⟩⟩,⟨⟨Z300,Z3749,(R Z7665 u104 104),Z300⟩,⟨Z1095,(R (R Z4761 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u39 (R u37 Z1972 37) 39),Z5960,(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨Z2896,(R Z6924 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z582,(R (R Z4014 u8 8) u72 72),Z7794,Z582⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4856 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2353 u38 38) u45 45),Z6226,(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,⟨Z3091,(R (R Z7075 u44 44) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z719,Z4292,Z719,Z719⟩,⟨(R u94 Z1533 94),Z5172,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2547,Z6594,Z2547,Z2547⟩,⟨Z3265,Z7196,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,Z7447,(R u1 Z36 1)⟩,⟨(R u82 (R Z934 u66 66) 82),Z4662,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1759,Z5735,Z1759,Z1759⟩,⟨Z2753,(R (R Z6849 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z450 65),Z3816,Z7738,(R u65 Z450 65)⟩,⟨(R u21 Z1150 21),(R (R Z4783 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2135,Z6056,Z2135,Z2135⟩,⟨(R u121 Z2932 121),Z6977,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4048 u8 8) u72 72),(R Z7812 u104 104),(R Z617 u108 108)⟩,⟨(R u91 Z1380 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z6304,Z2382,Z2382⟩,⟨(R u121 Z3142 121),Z7131,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z755,Z4378,Z755,Z755⟩,⟨(R u94 Z1549 94),(R Z5294 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2579,(R Z6622 u104 104),Z2579,Z2579⟩,⟨Z3298,(R Z7257 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R (R Z7468 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z985,(R Z4712 u56 56),Z985,Z985⟩,⟨Z1854,(R Z5776 u36 36),Z1854,Z1854⟩,⟨Z2796,Z6872,Z2796,Z2796⟩⟩,⟨⟨Z491,Z3868,Z7757,Z491⟩,⟨(R Z1197 u85 85),(R (R Z4804 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2170,Z6122,Z2170,Z2170⟩,⟨(R u57 Z2949 57),(R Z7012 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z672,(R Z4150 u36 36),(R (R Z7829 u44 44) u108 108),Z672⟩,⟨(R u27 Z1398 27),(R Z4948 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2432 u103 103),(R Z6462 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3192,(R Z7148 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z775,Z4468,Z775,Z775⟩,⟨(R u91 Z1586 91),Z5400,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2623,(R (R Z6652 u44 44) u108 108),Z2623,Z2623⟩,⟨Z3315,(R (R Z7275 u44 44) u108 108),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3639,(R (R Z7645 u44 44) u108 108),(R (R Z190 u66 66) u72 72)⟩,⟨(R u82 Z1026 82),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1903 101),Z5841,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2841,Z6899,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3982 u8 8) u72 72),(R (R Z7777 u44 44) u108 108),(R u91 Z541 91)⟩,⟨Z1240,(R (R Z4824 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u101 Z2307 101),Z6166,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),Z7034,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z702,Z4226,Z702,Z702⟩,⟨(R u91 Z1430 91),Z5088,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,(R Z6569 u104 104),Z2471,Z2471⟩,⟨Z3233,Z7165,Z3233,Z3233⟩⟩,⟨⟨Z806,Z4536,Z806,Z806⟩,⟨Z1631,Z5461,Z1631,Z1631⟩,⟨Z2662,Z6738,Z2662,Z2662⟩,⟨Z3376,Z7338,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3465,Z7387,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u82 Z910 82),(R Z4608 u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5507,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2692,Z6783,Z2692,Z2692⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3776,(R (R Z7670 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1111,(R (R Z4765 u8 8) u72 72),Z1111,Z1111⟩,⟨Z2064,Z5996,Z2064,Z2064⟩,⟨(R Z2906 u104 104),Z6934,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z592,(R (R Z4024 u8 8) u72 72),(R (R (R Z7799 u44 44) u104 104) u108 108),Z592⟩,⟨(R (R Z1332 u18 18) u30 30),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z1332 u18 18) u30 30),(R (R Z1332 u18 18) u30 30)⟩,⟨Z2362,Z6258,Z2362,Z2362⟩,⟨Z3100,Z7081,Z3100,Z3100⟩⟩,⟨⟨Z729,Z4312,Z729,Z729⟩,⟨(R u94 Z1537 94),Z5177,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2562,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2562,Z2562⟩,⟨Z3271,Z7229,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,Z7452,(R u1 Z42 1)⟩,⟨(R u27 Z941 27),Z4670,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1763 u66 66),(R Z5748 u56 56),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R (R Z2777 u38 38) u53 53) u56 56),Z6854,(R (R (R Z2777 u38 38) u53 53) u56 56),(R (R (R Z2777 u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z471,Z3833,(R Z7742 u104 104),Z471⟩,⟨Z1158,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1158,Z1158⟩,⟨Z2150,(R Z6072 u104 104),Z2150,Z2150⟩,⟨(R u121 Z2936 121),Z6995,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4080,(R Z7817 u104 104),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1384 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z6320 u104 104),Z2401,Z2401⟩,⟨(R u121 Z3150 121),Z7135,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z760,Z4400,Z760,Z760⟩,⟨Z1553,(R Z5323 u56 56),Z1553,Z1553⟩,⟨(R u82 Z2583 82),(R (R Z6629 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3303,Z7263,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z139,Z3593,(R (R Z7472 u44 44) u108 108),Z139⟩,⟨Z1007,Z4724,Z1007,Z1007⟩,⟨(R Z1867 u104 104),(R Z5780 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2801,Z6877,Z2801,Z2801⟩⟩,⟨⟨Z498,Z3879,Z7761,Z498⟩,⟨Z1201,(R (R Z4810 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2194 u44 44),Z6134,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2953 57),(R (R Z7017 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z678,Z4162,Z7833,Z678⟩,⟨(R u27 Z1402 27),Z4965,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2437,Z6470,Z2437,Z2437⟩,⟨(R u94 Z3197 94),(R (R Z7152 u44 44) u108 108),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z780,Z4488,Z780,Z780⟩,⟨(R u91 Z1596 91),(R Z5412 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,Z6667,Z2632,Z2632⟩,⟨Z3326,Z7279,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3694,Z7650,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1030 82),(R (R Z4749 u8 8) u72 72),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1938 101),(R Z5849 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2850,Z6905,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3990 u8 8) u72 72),(R (R Z7781 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1249,(R (R Z4831 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u101 Z2316 101),Z6193,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7045 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z706,Z4244,Z706,Z706⟩,⟨(R u21 Z1462 21),Z5099,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R Z2485 u104 104),(R (R Z6574 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3245,Z7173,Z3245,Z3245⟩⟩,⟨⟨Z813,Z4544,Z813,Z813⟩,⟨(R u94 Z1636 94),(R Z5468 u36 36),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2674,Z6743,Z2674,Z2674⟩,⟨Z3384,Z7360,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3475,(R Z7426 u104 104),(R u65 Z27 65)⟩,⟨(R u82 Z918 82),Z4624,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z5634 u56 56),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2696,(R (R Z6822 u44 44) u108 108),Z2696,Z2696⟩⟩,⟨⟨(R u1 Z408 1),Z3787,Z7674,(R u1 Z408 1)⟩,⟨(R u94 Z1135 94),(R (R Z4770 u8 8) u72 72),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u121 Z2100 121),Z6016,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2911 u104 104),Z6940,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z603,(R (R Z4032 u8 8) u72 72),(R Z7803 u104 104),Z603⟩,⟨(R u82 Z1348 82),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2371,(R Z6264 u104 104),Z2371,Z2371⟩,⟨Z3105,(R (R Z7111 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z737,Z4328,Z737,Z737⟩,⟨(R u94 Z1541 94),Z5181,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R Z2567 u18 18),(R Z6606 u104 104),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3280,Z7234,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,Z7460,(R u1 Z90 1)⟩,⟨(R u91 Z967 91),Z4684,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1811,Z5752,Z1811,Z1811⟩,⟨Z2781,(R Z6859 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z480,Z3854,(R Z7747 u104 104),Z480⟩,⟨Z1181,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1181,Z1181⟩,⟨Z2162,Z6084,Z2162,Z2162⟩,⟨(R u121 Z2940 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z647,Z4112,(R (R Z7821 u44 44) u108 108),Z647⟩,⟨(R u91 Z1389 91),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,(R (R Z6324 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3166,Z7140,Z3166,Z3166⟩⟩,⟨⟨Z765,Z4416,Z765,Z765⟩,⟨(R u27 Z1560 27),Z5370,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2587 82),(R (R Z6636 u44 44) u108 108),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3307,(R Z7267 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3615,Z7476,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1013 u18 18),Z4732,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1890 101),(R Z5792 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2805,Z6886,Z2805,Z2805⟩⟩,⟨⟨(R Z507 u66 66),Z3883,(R (R (R Z7769 u44 44) u104 104) u108 108),(R Z507 u66 66)⟩,⟨Z1212,(R (R Z4814 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2211,(R Z6140 u104 104),Z2211,Z2211⟩,⟨(R u121 Z2973 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z686,Z4184,Z7839,Z686⟩,⟨(R u91 Z1422 91),Z5065,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2444,Z6534,Z2444,Z2444⟩,⟨Z3201,(R (R Z7156 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z789,Z4506,Z789,Z789⟩,⟨Z1614,Z5422,Z1614,Z1614⟩,⟨Z2642,Z6688,Z2642,Z2642⟩,⟨Z3352,Z7286,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3716,Z7655,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1034,(R (R Z4753 u8 8) u72 72),Z1034,Z1034⟩,⟨(R Z1957 u104 104),(R Z5853 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2857 u103 103),(R (R Z6910 u44 44) u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3998 u8 8) u72 72),Z7785,(R u91 Z558 91)⟩,⟨(R Z1253 u72 72),(R (R Z4843 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2325,Z6198,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7056,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z710,Z4254,Z710,Z710⟩,⟨(R u94 Z1477 94),Z5141,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u121 Z2516 121),Z6579,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3252,(R (R Z7181 u44 44) u108 108),Z3252,Z3252⟩⟩,⟨⟨Z822,Z4552,Z822,Z822⟩,⟨(R u94 Z1643 94),(R Z5477 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2678,Z6755,Z2678,Z2678⟩,⟨Z3420,Z7365,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3515,Z7432,(R u65 Z31 65)⟩,⟨(R u82 Z927 82),Z4652,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1749,(R Z5714 u36 36),Z1749,Z1749⟩,⟨(R u101 Z2734 101),(R (R Z6841 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R (R Z7734 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u94 (R u82 Z1139 82) 94),(R (R Z4778 u8 8) u72 72),(R u94 (R u82 Z1139 82) 94),(R u94 (R u82 Z1139 82) 94)⟩,⟨Z2112,Z6034,Z2112,Z2112⟩,⟨(R u57 Z2923 57),Z6973,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4040 u8 8) u72 72),(R Z7807 u104 104),(R Z613 u108 108)⟩,⟨(R u82 Z1353 82),(R (R Z4874 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2378,Z6276,Z2378,Z2378⟩,⟨(R u121 Z3132 121),Z7115,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z751,Z4360,Z751,Z751⟩,⟨(R u94 Z1545 94),(R Z5188 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2573,(R Z6614 u104 104),Z2573,Z2573⟩,⟨Z3293,Z7251,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R Z7464 u104 104),(R u65 Z116 65)⟩,⟨(R u91 Z977 91),Z4700,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,(R Z5772 u36 36),Z1815,Z1815⟩,⟨Z2792,(R (R Z6866 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨Z485,Z3861,(R (R Z7751 u44 44) u108 108),Z485⟩,⟨Z1193,(R (R Z4799 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z2166 u108 108),Z6098,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2944 121),Z7008,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z668,Z4126,(R (R Z7825 u44 44) u108 108),Z668⟩,⟨(R u91 Z1393 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,Z6343,Z2424,Z2424⟩,⟨(R Z3181 u30 30),Z7144,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z771,Z4442,Z771,Z771⟩,⟨(R u27 Z1572 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2616,(R (R Z6645 u44 44) u108 108),Z2616,Z2616⟩,⟨Z3311,(R Z7271 u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z177,Z3632,Z7482,Z177⟩,⟨(R u82 Z1019 82),(R (R Z4737 u8 8) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1898 101),Z5800,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2834,(R (R Z6894 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z512,(R (R Z3974 u8 8) u72 72),(R Z7773 u104 104),Z512⟩,⟨Z1231,(R (R Z4820 u8 8) u72 72),Z1231,Z1231⟩,⟨(R Z2220 u108 108),Z6150,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),Z7026,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z698,Z4206,Z7849,Z698⟩,⟨(R u91 Z1426 91),Z5082,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2451,(R (R Z6544 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3205,Z7160,Z3205,Z3205⟩⟩,⟨⟨(R Z799 u8 8),Z4524,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1627 u30 30),(R Z5444 u36 36),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2647,(R (R Z6724 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3359,Z7301,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3742,(R Z7661 u104 104),(R (R Z294 u66 66) u72 72)⟩,⟨(R u21 Z1047 21),(R (R Z4757 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u39 (R u37 Z1962 37) 39),(R Z5870 u56 56),(R u39 (R u37 Z1962 37) 39),(R u39 (R u37 Z1962 37) 39)⟩,⟨Z2889,Z6917,Z2889,Z2889⟩⟩,⟨⟨Z567,(R (R Z4006 u8 8) u72 72),Z7789,Z567⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2345,(R (R Z6205 u44 44) u108 108),Z2345,Z2345⟩,⟨(R Z3073 u44 44),Z7070,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u94 Z714 94),Z4272,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1528 94),Z5159,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u121 Z2529 121),Z6586,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3260,Z7192,Z3260,Z3260⟩⟩,⟨⟨(R Z827 u72 72),(R Z4568 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u94 Z1647 94),(R Z5490 u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2682,Z6759,Z2682,Z2682⟩,⟨Z3439,(R Z7374 u104 104),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3449,(R (R Z7381 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4588 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1652,(R Z5503 u56 56),Z1652,Z1652⟩,⟨Z2688,(R (R Z6772 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3756,(R (R Z7667 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1098 21),(R (R Z4762 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u39 (R u37 Z1973 37) 39),Z5970,(R u39 (R u37 Z1973 37) 39),(R u39 (R u37 Z1973 37) 39)⟩,⟨Z2898,(R (R Z6925 u44 44) u108 108),Z2898,Z2898⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4016 u8 8) u72 72),Z7796,(R Z588 u44 44)⟩,⟨Z1307,(R (R Z4857 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R Z2354 u38 38) u45 45),Z6230,(R (R Z2354 u38 38) u45 45),(R (R Z2354 u38 38) u45 45)⟩,⟨Z3093,Z7077,Z3093,Z3093⟩⟩,⟨⟨Z724,(R Z4300 u56 56),Z724,Z724⟩,⟨(R u94 Z1534 94),(R Z5174 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2552,Z6596,Z2552,Z2552⟩,⟨Z3267,Z7198,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,Z7448,(R u1 Z37 1)⟩,⟨(R u82 (R Z935 u66 66) 82),Z4664,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R Z1760 u66 66),Z5736,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2771,Z6850,Z2771,Z2771⟩⟩,⟨⟨Z455,Z3817,Z7739,Z455⟩,⟨(R u21 Z1151 21),(R (R Z4785 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2138 u44 44),Z6066,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),Z6992,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,Z4052,(R Z7813 u104 104),Z618⟩,⟨(R u91 Z1381 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z6314,Z2388,Z2388⟩,⟨(R u121 Z3143 121),Z7132,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z757,Z4380,Z757,Z757⟩,⟨(R u94 Z1550 94),(R Z5317 u36 36),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u82 Z2580 82),(R Z6624 u104 104),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3299,(R (R Z7258 u44 44) u108 108),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R (R Z7469 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z989,(R Z4716 u56 56),Z989,Z989⟩,⟨Z1860,(R Z5777 u36 36),Z1860,Z1860⟩,⟨Z2797,Z6873,Z2797,Z2797⟩⟩,⟨⟨Z492,Z3873,Z7758,Z492⟩,⟨(R Z1198 u85 85),(R (R Z4805 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2181,Z6129,Z2181,Z2181⟩,⟨(R u57 Z2950 57),(R Z7013 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z673,(R Z4152 u36 36),(R (R Z7830 u44 44) u108 108),Z673⟩,⟨(R u27 Z1399 27),(R Z4956 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2433 u103 103),(R Z6464 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u94 Z3193 94),(R Z7149 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z776,Z4470,Z776,Z776⟩,⟨(R u91 Z1590 91),Z5401,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2626,Z6657,Z2626,Z2626⟩,⟨Z3316,(R (R Z7276 u44 44) u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3641,Z7646,(R Z191 u66 66)⟩,⟨(R u82 Z1027 82),(R (R Z4742 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5843 u56 56),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2843,Z6900,Z2843,Z2843⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3984 u8 8) u72 72),(R (R Z7778 u44 44) u108 108),(R u91 Z544 91)⟩,⟨Z1242,(R (R Z4825 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u101 Z2310 101),Z6168,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),Z7041,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4238 u56 56),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1446,Z5089,Z1446,Z1446⟩,⟨Z2477,(R Z6570 u104 104),Z2477,Z2477⟩,⟨Z3234,Z7166,Z3234,Z3234⟩⟩,⟨⟨Z807,(R Z4538 u56 56),Z807,Z807⟩,⟨(R Z1632 u30 30),Z5462,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6739,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3378,Z7353,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3469,Z7390,(R u65 Z24 65)⟩,⟨(R u82 Z911 82),Z4612,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5508,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2693,(R (R Z6786 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3780,(R (R Z7671 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨(R u94 (R u82 Z1132 82) 94),(R (R Z4766 u8 8) u72 72),(R u94 (R u82 Z1132 82) 94),(R u94 (R u82 Z1132 82) 94)⟩,⟨(R u57 Z2067 57),(R Z5998 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2908 u104 104),Z6936,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z593,(R (R Z4026 u8 8) u72 72),(R (R (R Z7800 u44 44) u104 104) u108 108),Z593⟩,⟨(R u94 (R u82 Z1344 82) 94),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨Z2366,Z6260,Z2366,Z2366⟩,⟨(R Z3101 u108 108),Z7108,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z732,Z4314,Z732,Z732⟩,⟨(R u94 Z1538 94),Z5178,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2563 u18 18),(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3274,(R Z7230 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R Z7453 u104 104),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),Z4672,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,(R Z5749 u56 56),Z1765,Z1765⟩,⟨(R (R Z2778 u38 38) u53 53),(R (R (R Z6856 u44 44) u104 104) u108 108),(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩⟩,⟨⟨Z472,Z3835,(R Z7743 u104 104),Z472⟩,⟨(R u21 Z1164 21),(R (R Z4792 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2152,(R (R Z6074 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u121 Z2937 121),Z6996,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4084 u36 36),(R (R Z7818 u44 44) u108 108),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1385 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2409,(R (R Z6321 u44 44) u108 108),Z2409,Z2409⟩,⟨Z3155,(R Z7137 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z761,Z4404,Z761,Z761⟩,⟨(R u27 Z1554 27),Z5333,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2584,(R (R Z6630 u44 44) u108 108),Z2584,Z2584⟩,⟨Z3304,Z7264,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z141,Z3595,(R (R Z7473 u44 44) u108 108),Z141⟩,⟨Z1008,Z4726,Z1008,Z1008⟩,⟨(R Z1868 u108 108),(R (R Z5783 u36 36) u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2802,Z6881,Z2802,Z2802⟩⟩,⟨⟨Z501,Z3880,Z7762,Z501⟩,⟨Z1202,(R (R Z4811 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2195 u44 44),Z6135,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2954 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z680,Z4164,Z7834,Z680⟩,⟨(R u27 Z1403 27),Z4988,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2438,Z6472,Z2438,Z2438⟩,⟨Z3198,(R (R Z7153 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z783,(R Z4500 u56 56),Z783,Z783⟩,⟨(R u91 Z1597 91),Z5415,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2633,Z6670,Z2633,Z2633⟩,⟨Z3337,Z7280,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3696,(R Z7652 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1031 82),(R (R Z4750 u8 8) u72 72),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1939 101),Z5850,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2853 u103 103),Z6907,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3992 u8 8) u72 72),Z7782,(R u91 Z554 91)⟩,⟨(R Z1250 u72 72),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2317 101),Z6194,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7046 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4246,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u21 Z1467 21),Z5108,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6576 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3246,Z7178,Z3246,Z3246⟩⟩,⟨⟨Z815,Z4546,Z815,Z815⟩,⟨Z1640,(R (R Z5469 u36 36) u56 56),Z1640,Z1640⟩,⟨Z2675,Z6746,Z2675,Z2675⟩,⟨Z3413,(R Z7362 u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3508,(R (R Z7427 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u82 Z920 82),(R Z4636 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5673,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2699,Z6823,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z411 1),Z3789,Z7677,(R u1 Z411 1)⟩,⟨(R u94 Z1136 94),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u121 Z2102 121),Z6018,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),Z6941,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z605,(R (R (R Z4034 u8 8) u56 56) u72 72),(R Z7804 u104 104),Z605⟩,⟨(R u94 (R u82 Z1350 82) 94),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨Z2374,(R (R Z6266 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u57 Z3106 57),Z7112,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z739,Z4342,Z739,Z739⟩,⟨(R u94 Z1542 94),(R Z5183 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2568,(R Z6608 u104 104),Z2568,Z2568⟩,⟨Z3283,Z7248,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u1 Z91 1)⟩,⟨(R u91 Z970 91),Z4688,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1812 u103 103),(R (R Z5764 u36 36) u56 56),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2784,(R Z6861 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z481,Z3858,(R (R Z7748 u44 44) u108 108),Z481⟩,⟨Z1182,(R (R Z4796 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2163,Z6090,Z2163,Z2163⟩,⟨(R u121 Z2941 121),Z7003,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z650,Z4116,(R (R Z7822 u44 44) u108 108),Z650⟩,⟨(R u91 Z1390 91),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z6334,Z2418,Z2418⟩,⟨Z3172,Z7141,Z3172,Z3172⟩⟩,⟨⟨Z766,Z4428,Z766,Z766⟩,⟨(R u27 Z1565 27),Z5372,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2588,(R (R Z6638 u44 44) u108 108),Z2588,Z2588⟩,⟨Z3308,(R Z7268 u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3616,Z7478,(R (R Z167 u8 8) u36 36)⟩,⟨Z1014,(R (R Z4733 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u101 Z1891 101),Z5796,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,Z6889,Z2806,Z2806⟩⟩,⟨⟨(R Z509 u66 66),Z3884,(R Z7770 u104 104),(R Z509 u66 66)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4815 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2214,(R (R Z6142 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u121 Z2974 121),Z7022,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z689,Z4198,Z7845,Z689⟩,⟨(R u91 Z1423 91),Z5066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2445,Z6536,Z2445,Z2445⟩,⟨(R u94 Z3202 94),(R (R Z7157 u44 44) u108 108),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z793,Z4508,Z793,Z793⟩,⟨Z1615,(R Z5427 u56 56),Z1615,Z1615⟩,⟨Z2644,Z6710,Z2644,Z2644⟩,⟨Z3353,Z7289,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3718,Z7656,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1035,(R (R Z4754 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u39 (R u37 Z1959 37) 39),(R Z5857 u56 56),(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R Z2858 u103 103),Z6911,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z560,(R (R Z4000 u8 8) u72 72),Z7786,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,Z6200,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7059,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 Z711 94),Z4258,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1483 94),(R Z5144 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2519 121),Z6580,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3257,Z7182,Z3257,Z3257⟩⟩,⟨⟨(R Z824 u72 72),(R Z4556 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1644 94),(R Z5484 u56 56),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2679,(R Z6756 u104 104),Z2679,Z2679⟩,⟨Z3432,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,Z7444,(R u65 Z32 65)⟩,⟨(R u82 (R Z930 u66 66) 82),Z4656,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1750,Z5718,Z1750,Z1750⟩,⟨(R u101 Z2738 101),Z6845,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3811,Z7735,(R u65 Z441 65)⟩,⟨(R u82 Z1140 82),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2117,Z6038,Z2117,Z2117⟩,⟨(R u57 Z2929 57),(R Z6974 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4042 u8 8) u72 72),(R Z7808 u104 104),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,Z6286,Z2379,Z2379⟩,⟨(R u121 Z3136 121),Z7128,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z752,Z4364,Z752,Z752⟩,⟨(R u94 Z1546 94),(R Z5189 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u82 Z2574 82),(R Z6616 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3294,Z7253,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R Z7465 u104 104),(R u65 Z117 65)⟩,⟨(R u91 Z979 91),Z4704,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1817 u103 103),(R Z5773 u36 36),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2793,(R (R Z6867 u44 44) u108 108),Z2793,Z2793⟩⟩,⟨⟨Z486,Z3862,(R (R Z7752 u44 44) u108 108),Z486⟩,⟨Z1194,(R (R Z4800 u8 8) u72 72),Z1194,Z1194⟩,⟨(R Z2167 u108 108),Z6102,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2945 121),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z669,Z4130,(R (R Z7826 u44 44) u108 108),Z669⟩,⟨Z1394,(R (R Z4902 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2427,Z6454,Z2427,Z2427⟩,⟨(R Z3182 u30 30),(R (R (R Z7145 u44 44) u104 104) u108 108),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z772,(R Z4456 u56 56),Z772,Z772⟩,⟨(R u91 Z1580 91),(R Z5379 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2618,(R (R Z6646 u44 44) u108 108),Z2618,Z2618⟩,⟨Z3312,(R (R Z7272 u44 44) u108 108),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z187,Z3633,Z7484,Z187⟩,⟨Z1021,(R (R Z4738 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1899 101),Z5805,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2836,Z6896,Z2836,Z2836⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3976 u8 8) u72 72),(R Z7774 u104 104),(R u27 Z518 27)⟩,⟨Z1232,(R (R Z4821 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2221 u108 108),Z6152,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),Z7029,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z699,Z4210,Z699,Z699⟩,⟨(R u91 Z1427 91),Z5083,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,Z6550,Z2455,Z2455⟩,⟨Z3211,Z7161,Z3211,Z3211⟩⟩,⟨⟨(R Z801 u8 8),Z4526,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1628 u30 30),(R Z5454 u36 36),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2649,Z6726,Z2649,Z2649⟩,⟨Z3372,Z7303,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3743,(R Z7662 u104 104),(R (R Z295 u66 66) u72 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u39 (R u37 Z1969 37) 39),(R Z5871 u56 56),(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨Z2890,Z6920,Z2890,Z2890⟩⟩,⟨⟨Z570,(R (R Z4008 u8 8) u72 72),Z7790,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4851 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,(R (R Z6206 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3074,Z7072,Z3074,Z3074⟩⟩,⟨⟨Z715,(R Z4276 u36 36),Z715,Z715⟩,⟨(R u94 Z1529 94),(R Z5161 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2537,Z6588,Z2537,Z2537⟩,⟨Z3262,Z7193,Z3262,Z3262⟩⟩,⟨⟨(R Z828 u72 72),(R Z4572 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u94 Z1648 94),Z5491,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2684,Z6762,Z2684,Z2684⟩,⟨Z3441,(R (R Z7377 u44 44) u108 108),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40563 ok40563)
