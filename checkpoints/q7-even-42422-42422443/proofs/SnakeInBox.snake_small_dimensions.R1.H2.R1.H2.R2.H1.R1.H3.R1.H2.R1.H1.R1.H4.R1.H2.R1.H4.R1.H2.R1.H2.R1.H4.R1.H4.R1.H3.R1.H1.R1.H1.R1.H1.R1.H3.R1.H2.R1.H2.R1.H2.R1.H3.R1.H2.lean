import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s23446 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 7084387489496965791790) (lf 155655) (lf 155655)) (node (lf 104465417232526) (lf 6936714436824497684488) (lf 104465417232526) (lf 104465417232526)) (node (lf 9445746397716005126304) (lf 7305757426680649449520) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539321)) (node (node (lf 3489890322) (lf 1117018065336205412) (lf 3489890322) (lf 3489890322)) (node (lf 12953526453) (lf 8560009904213916385294) (lf 12953526453) (lf 12953526453)) (node (lf 68727060930667) (lf 8707854103567829532742) (lf 68727060930667) (lf 68727060930667)) (lf 102266661453876)) (node (node (lf 122606352326811) (lf 999877188910473230) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557105825) (lf 6936714446720102334490) (lf 106115557105825) (lf 106115557105825)) (lf 2056403) (lf 1026930676404617240)) (node (node (lf 31338833158153) (lf 1044943977214443590) (lf 31338833158153) (lf 31338833158153)) (node (lf 8120967193) (lf 8191201133424225517600) (lf 8120967193) (lf 8120967193)) (lf 9445872510601273245884) (lf 8412526037910170271784))) (node (node (node (lf 2617319431) (lf 1080980470479323182) (lf 2617319431) (lf 2617319431)) (node (lf 106114751783081) (lf 792708308590264328) (lf 106114751783081) (lf 106114751783081)) (node (lf 1099008067021611234) (lf 936845486898937904) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 131951596797976)) (node (node (lf 828750302635278472) (lf 1117018066141511780) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844221082) (lf 7674638246268285353998) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138554371768492) (lf 9445732879214366670928) (lf 138554371768492) (lf 138554371768492)) (lf 15302459492)) (node (node (lf 53330676293663) (lf 806234503990509600) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912455614601) (lf 8191201130125690634266) (lf 114912455614601) (lf 114912455614601)) (lf 16980549813) (lf 9297915703657241051164)) (node (node (lf 128104984289417) (lf 1112518865097424988) (lf 128104984289417) (lf 128104984289417)) (node (lf 68175962783772) (lf 8191345248612301635616) (lf 68175962783772) (lf 68175962783772)) (lf 70927023808609) (lf 1080973873006903336))) (node (node (node (lf 110511187370119) (lf 9372026952319524274228) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466531) (lf 8707800026287440527368) (lf 1466531) (lf 1466531)) (node (lf 1908841) (lf 8117459208518689669180) (lf 1908841) (lf 1908841)) (lf 138549069316126)) (node (node (lf 102265051635858) (lf 9150666049822886068324) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723570810925) (lf 8707754993589701623822) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129856716849) (lf 1062971565232980062) (lf 62129856716849) (lf 62129856716849)) (lf 900805697581842456)) (node (node (lf 1335331) (lf 999897534573559844) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 9445669799132769419290) (lf 1712209) (lf 1712209)) (lf 1121531563521933496) (lf 9150593952646429409308)) (node (node (lf 4094042157) (lf 6493893499862860808200) (lf 4094042157) (lf 4094042157)) (node (lf 1144037465621446814) (lf 8117360116132747804708) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224751809) (lf 9372080988917983051816))) (node (node (node (lf 2013388806) (lf 9298185939426093072448) (lf 2013388806) (lf 2013388806)) (node (lf 1564851) (lf 6051225688587089690638) (lf 1564851) (lf 1564851)) (node (lf 136904835899593) (lf 9445723861019995635772) (lf 136904835899593) (lf 136904835899593)) (lf 123156845821996)) (node (node (lf 12684861595) (lf 1112503466297262088) (lf 12684861595) (lf 12684861595)) (node (lf 8523341855) (lf 9445732842930482954254) (lf 8523341855) (lf 8523341855)) (lf 141303419314353) (lf 6420241640352802766872)) (node (node (lf 95119098552453) (lf 1112511165563125808) (lf 95119098552453) (lf 95119098552453)) (node (lf 14765695186) (lf 8191093047033168429088) (lf 14765695186) (lf 14765695186)) (lf 70926889361469) (lf 8412490009113151242280)) (node (node (lf 15906218149) (lf 8191047997842755108872) (lf 15906218149) (lf 15906218149)) (node (lf 53332555735073) (lf 8117504231320823922724) (lf 53332555735073) (lf 53332555735073)) (lf 3408183) (lf 9298023798844391161900)))) (node (node (node (node (lf 1106053) (lf 8412580084404233699374) (lf 1106053) (lf 1106053)) (node (lf 26941189365801) (lf 8191093033839028895752) (lf 26941189365801) (lf 26941189365801)) (node (lf 1876069) (lf 8707709976285125509168) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 10268893319) (lf 1117024662405972080) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 6493992582353198022670) (lf 12953526441) (lf 12953526441)) (node (lf 504463088763568172) (lf 999907976310145094) (lf 504463088763568172) (lf 504463088763568172)) (lf 125356405981236)) (node (node (lf 87421577519247) (lf 98415821045774) (lf 87421577519247) (lf 87421577519247)) (node (lf 7121298999747529801888) (lf 8707601877799440515098) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1728691) (lf 1026937273474383896)) (node (node (lf 89464347826474012186542088) (lf 990906279244038224) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8255152219) (lf 9445579730438756728864) (lf 8255152219) (lf 8255152219)) (lf 115457138711704186634616894) (lf 8264979106917989695528))) (node (node (node (lf 9597689991) (lf 9150620984139798331438) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607917) (lf 8117414143935113560072) (lf 132504104607917) (lf 132504104607917)) (node (lf 1099008066820260004) (lf 8707854091473201627184) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 98966515908636)) (node (node (lf 828750302635278472) (lf 8855473100950141190230) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026805) (lf 8707655914397899292686) (lf 35738222026805) (lf 35738222026805)) (node (lf 69826438291503) (lf 9445795929609149972560) (lf 69826438291503) (lf 69826438291503)) (lf 15302557796)) (node (node (lf 432380750814494744) (lf 936847139521822752) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 114362699792520) (lf 9445579727140221845530) (lf 114362699792520) (lf 114362699792520)) (lf 991351) (lf 954858788983521308)) (node (node (lf 8560081976655523119240) (lf 1153043562411065438) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 139103053717661) (lf 9445723845626832846880) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590897) (lf 8486466136592473571368))) (node (node (node (lf 900803497552822404) (lf 1135017069743407162) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094074917) (lf 8560280116893024223240) (lf 4094074917) (lf 4094074917)) (node (lf 66528037642343) (lf 891816087694917692) (lf 66528037642343) (lf 66528037642343)) (lf 102265856147496)) (node (node (lf 33537319477275) (lf 9150666050922397696102) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557187757) (lf 8191291195521168441358) (lf 106115557187757) (lf 106115557187757)) (node (lf 70926084186161) (lf 1153051255569760364) (lf 70926084186161) (lf 70926084186161)) (lf 9150287705672744402968)) (node (node (lf 24741763391523) (lf 135800692785188) (lf 24741763391523) (lf 24741763391523)) (node (lf 7516979281) (lf 990876587799576602) (lf 7516979281) (lf 7516979281)) (lf 8523833435) (lf 8486285987109820284958)) (node (node (lf 7315365933) (lf 8117206978352254140424) (lf 7315365933) (lf 7315365933)) (node (lf 70925010329693) (lf 7305757420083579682852) (lf 70925010329693) (lf 70925010329693)) (lf 141303956119745) (lf 954858790057263148))) (node (node (node (lf 11745353871) (lf 9372026958916594040896) (lf 11745353871) (lf 11745353871)) (node (lf 1564823) (lf 8117261024846317568014) (lf 1564823) (lf 1564823)) (node (lf 132506789159081) (lf 1044938475025793084) (lf 132506789159081) (lf 132506789159081)) (lf 98967723868206)) (node (node (lf 14832378013) (lf 1044933528968298504) (lf 14832378013) (lf 14832378013)) (node (lf 17114341567) (lf 1152999578523254798) (lf 17114341567) (lf 17114341567)) (lf 1153054011597586608) (lf 900814493674995736)) (node (node (lf 8412526040113757855906) (lf 98418102747184) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16376365269) (lf 6936768493214165762080) (lf 16376365269) (lf 16376365269)) (lf 114852675792889672658288700) (lf 6641611585233067819048)) (node (node (lf 3288719375) (lf 9445426594857286320136) (lf 3288719375) (lf 3288719375)) (node (lf 8657838113) (lf 936838889829171236) (lf 8657838113) (lf 8657838113)) (lf 3547567) (lf 1026937274816561196)))) (node (node (node (node (lf 1335431) (lf 116561655742510) (lf 1335431) (lf 1335431)) (node (lf 62126769446959) (lf 9445471630853560107016) (lf 62126769446959) (lf 62126769446959)) (node (lf 59930430971941) (lf 8117459201921619902512) (lf 59930430971941) (lf 59930430971941)) (lf 92369177608216)) (node (node (lf 1253401) (lf 1080981572541087830) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 8117306060842591354894) (lf 16711622825) (lf 16711622825)) (node (lf 139104396091621) (lf 8191345275000580702288) (lf 139104396091621) (lf 139104396091621)) (lf 123157785346106)) (node (node (lf 8191210140627843104918) (lf 846775146571595802) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933327044768) (lf 7674638252865355120666) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8389566517) (lf 1135023664531472408)) (node (node (lf 128104984289447) (lf 1062963868517138483) (lf 128104984289447) (lf 128104984289447)) (node (lf 8255135771) (lf 8707755003485306273824) (lf 8255135771) (lf 8255135771)) (lf 1153061708849987774) (lf 900825489865179176))) (node (node (node (lf 13355835527) (lf 9298276001523035996206) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564880044) (lf 846751504118808584) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 61029808365639) (lf 8707863098672456384560) (lf 61029808365639) (lf 61029808365639)) (lf 14228357148)) (node (node (lf 50031738724379) (lf 9150666047623862812768) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064504349) (lf 7674692289463813898254) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129856946281) (lf 999920070938050652) (lf 62129856946281) (lf 62129856946281)) (lf 123159664394326)) (node (node (lf 123708011454623) (lf 1153019921635999776) (lf 123708011454623) (lf 123708011454623)) (node (lf 876635) (lf 8560181047596826542106) (lf 876635) (lf 876635)) (lf 2089207) (lf 900822190524940316)) (node (node (lf 3959808045) (lf 129754385465452) (lf 3959808045) (lf 3959808045)) (node (lf 138553297895580) (lf 9445732852826087604256) (lf 138553297895580) (lf 138553297895580)) (lf 70926889525313) (lf 8855464068462118993960))) (node (node (node (lf 900812294652502148) (lf 1117002671636545600) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1098981675319574692) (lf 8560289124092278980616) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 62129454227497) (lf 8560226102284798001212) (lf 62129454227497) (lf 62129454227497)) (lf 131952670539816)) (node (node (lf 51131384569883) (lf 806222407751811080) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971869) (lf 9445669792535699652622) (lf 139100905971869) (lf 139100905971869)) (lf 70926083956785) (lf 6862945483724127797272)) (node (node (lf 55528894308389) (lf 891811144321777712) (lf 55528894308389) (lf 55528894308389)) (node (lf 132506252353737) (lf 9445732849527552720922) (lf 132506252353737) (lf 132506252353737)) (lf 17114816699) (lf 8265006123018195828766)) (node (node (lf 59927477723173) (lf 639585921259388936) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510338081) (lf 8707709969688055742500) (lf 6510338081) (lf 6510338081)) (lf 3383707) (lf 7084360466799689891884))) (node (node (node (lf 221203) (lf 117661972889686) (lf 221203) (lf 221203)) (node (lf 2023575) (lf 693632415322816526) (lf 2023575) (lf 2023575)) (node (lf 9150666052579047833768) (lf 1153024867290693692) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 14228504622)) (node (node (lf 1302559) (lf 1153019920025387016) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 7305631313796454940698) (lf 12819226783) (lf 12819226783)) (lf 2023669) (lf 7084333434206809341976)) (node (node (lf 3154452519) (lf 990895284127760444) (lf 3154452519) (lf 3154452519)) (node (lf 1108007568553951430) (lf 8191147090228696973344) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224653501) (lf 8486285992607378423848)) (node (node (lf 7449468967) (lf 7305631303900850290696) (lf 7449468967) (lf 7449468967)) (node (lf 141302345490641) (lf 990882085357715492) (lf 141302345490641) (lf 141302345490641)) (lf 3482023) (lf 9150611975841031946284)))) (node (node (node (node (lf 1351813) (lf 1080973873409556526) (lf 1351813) (lf 1351813)) (node (lf 504430099387744296) (lf 8117360100739585015816) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 7852564517) (lf 8117504237917893689392) (lf 7852564517) (lf 7852564517)) (lf 13423018008)) (node (node (lf 204809) (lf 1026943874570682464) (lf 204809) (lf 204809)) (node (lf 4094124059) (lf 738668411596603406) (lf 4094124059) (lf 4094124059)) (node (lf 138554573168868) (lf 9445723872015111913552) (lf 138554573168868) (lf 138554573168868)) (lf 125357211287616)) (node (node (lf 1318945) (lf 999897533902471194) (lf 1318945) (lf 1318945)) (node (lf 5771943942) (lf 8707655920994969059354) (lf 5771943942) (lf 5771943942)) (lf 16712114389) (lf 6862945485923151052828)) (node (node (lf 101716168319113) (lf 114361222676560) (lf 101716168319113) (lf 101716168319113)) (node (lf 68725987057693) (lf 8560226086891635212320) (lf 68725987057693) (lf 68725987057693)) (lf 70927023841393) (lf 9298023796645367906344))) (node (node (node (lf 1610686470) (lf 9371810779537410097204) (lf 1610686470) (lf 1610686470)) (node (lf 483379) (lf 891787500392595464) (lf 483379) (lf 483379)) (node (lf 1108013067185963174) (lf 1044931877956026416) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 105563719991326)) (node (node (lf 405355854314037266) (lf 9372063005305799114848) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 35738221977629) (lf 8707709957593427836942) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129856913489) (lf 1062970465721352284) (lf 62129856913489) (lf 62129856913489)) (lf 139654083887216)) (node (node (lf 1008894837821505688) (lf 891811143516471332) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1712271) (lf 8191291202118238208026) (lf 1712271) (lf 1712271)) (lf 113643749955258445950943288) (lf 1135017067730141212)) (node (node (lf 58278008946722) (lf 140749501890670) (lf 58278008946722) (lf 58278008946722)) (node (lf 69825364418591) (lf 9445795903220870905888) (lf 69825364418591) (lf 69825364418591)) (lf 70926620958785) (lf 9150620980841263448104))) (node (node (node (lf 1409156) (lf 8855446067257749012544) (lf 1409156) (lf 1409156)) (node (lf 1564857) (lf 1062924286232985608) (lf 1564857) (lf 1564857)) (node (lf 132506789404901) (lf 8191345264005464424508) (lf 132506789404901) (lf 132506789404901)) (lf 105564659515436)) (node (node (lf 6241624093) (lf 806241099449761800) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808194401697948) (lf 990869990729809934) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 141303419347153) (lf 8412471985918548705304)) (node (node (lf 450388552992464930) (lf 1112503468981616688) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 14295916691) (lf 6936714450018637217824) (lf 14295916691) (lf 14295916691)) (lf 68727732019261) (lf 6420241649148895789096)) (node (node (lf 130304812916909) (lf 6936669400828223897608) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510321745) (lf 8117459195324550135844) (lf 6510321745) (lf 6510321745)) (lf 3522857) (lf 9297969755648862617644))) (node (node (node (lf 3557007385) (lf 131955624050800) (lf 3557007385) (lf 3557007385)) (node (lf 8120639541) (lf 7305631307199385174030) (lf 8120639541) (lf 8120639541)) (node (lf 909419) (lf 8707800060372300988486) (lf 909419) (lf 909419)) (lf 126455514972206)) (node (node (lf 52228882915343) (lf 806241099852414990) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862567473) (lf 8560009910810986151962) (lf 70922862567473) (lf 70922862567473)) (lf 2007219) (lf 954865385784950808)) (node (node (lf 1384489) (lf 1062952878165819452) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 9445525687243228184608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345131196) (lf 6862999535715749363752)) (node (node (lf 105015240155279) (lf 8560009900915381501960) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709890896033) (lf 9445732855025110859812) (lf 123709890896033) (lf 123709890896033)) (lf 3506547) (lf 900818893197967406))))) (node (node (node (node (node (lf 286727) (lf 9150422825756193669166) (lf 286727) (lf 286727)) (node (lf 855780697969049742) (lf 7305649318299359805448) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1153045214564843680) (lf 7674692308155511570480) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391869)) (node (node (lf 3489890328) (lf 1144039663100477540) (lf 3489890328) (lf 3489890328)) (node (lf 12416622761) (lf 8707583856803861233678) (lf 12416622761) (lf 12416622761)) (node (lf 68727060930661) (lf 990900777055387718) (lf 68727060930661) (lf 68727060930661)) (lf 105565196386356)) (node (node (lf 88521357582479) (lf 999877190588547086) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197728433) (lf 7674584209669826576410) (lf 141300197728433) (lf 141300197728433)) (lf 2056371) (lf 1080973871933161496)) (node (node (lf 57727112224777) (lf 1062958375723958342) (lf 57727112224777) (lf 57727112224777)) (node (lf 6443155480) (lf 8560136014899087638560) (lf 6443155480) (lf 6443155480)) (lf 2089087) (lf 9150395800859894513704))) (node (node (node (lf 4764803079) (lf 8486529190285791756334) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607919) (lf 9445525674049088651272) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003074085041039229092) (lf 9445669811227397324848) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 86871887822876)) (node (node (lf 87971199107208) (lf 1135032464651026532) (lf 87971199107208) (lf 87971199107208)) (node (lf 1126004373065261234) (lf 8117360104038119899150) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 62129856929895) (lf 8707908152260916215888) (lf 62129856929895) (lf 62129856929895)) (lf 16107765872)) (node (node (lf 53330676293657) (lf 806241101060374560) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147913) (lf 8560136011600552755226) (lf 128106595147913) (lf 128106595147913)) (lf 16443547861) (lf 9371702679952213475356)) (node (node (lf 128105521160329) (lf 120958292443228) (lf 128105521160329) (lf 128105521160329)) (node (lf 68176164134940) (lf 8560280130087163756576) (lf 68176164134940) (lf 68176164134940)) (lf 70927023808577) (lf 1117002670025932840))) (node (node (node (lf 110512261111943) (lf 8855301948771138011194) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466515) (lf 936823496666382344) (lf 1466515) (lf 1466515)) (node (lf 62129454243941) (lf 8191246184813662093372) (lf 62129454243941) (lf 62129454243941)) (lf 94569274638376)) (node (node (lf 102265185853586) (lf 9298276031209849946212) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570810909) (lf 891790798927478798) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129722695761) (lf 9445795937305731367006) (lf 62129722695761) (lf 62129722695761)) (lf 954848893110288408)) (node (node (lf 303139) (lf 1112511164757819428) (lf 303139) (lf 303139)) (node (lf 7516979281) (lf 8191345245313766752282) (lf 7516979281) (lf 7516979281)) (lf 1153058410315186360) (lf 9371954881531346681884)) (node (node (lf 7315267629) (lf 6936615357632695353352) (lf 7315267629) (lf 7315267629)) (node (lf 1843297) (lf 8191147092427720228900) (lf 1843297) (lf 1843297)) (lf 141304224686273) (lf 6641611587432091074604))) (node (node (node (lf 3087130630) (lf 9371981922920320254016) (lf 3087130630) (lf 3087130630)) (node (lf 1466535) (lf 6493947546356924235790) (lf 1466535) (lf 1466535)) (node (lf 136904835899561) (lf 8707863105269526151228) (lf 136904835899561) (lf 136904835899561)) (lf 125355869110316)) (node (node (lf 14832345243) (lf 990866690986631176) (lf 14832345243) (lf 14832345243)) (node (lf 12953575611) (lf 8707908115977032499214) (lf 12953575611) (lf 12953575611)) (lf 132506789224625) (lf 6641602569237720039448)) (node (node (lf 125905692598437) (lf 1044933531652653104) (lf 125905692598437) (lf 125905692598437)) (node (lf 134155184283858) (lf 8560027928508030550048) (lf 134155184283858) (lf 134155184283858)) (lf 68727329366077) (lf 8486276985408123666472)) (node (node (lf 15906349229) (lf 8559982879317617229832) (lf 15906349229) (lf 15906349229)) (node (lf 70925010313249) (lf 8191291207615796346916) (lf 70925010313249) (lf 70925010313249)) (lf 3424567) (lf 9371810775139363586092)))) (node (node (node (node (lf 1204357) (lf 8486367060699206123566) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 8560027915313891016712) (lf 62125695688749) (lf 62125695688749)) (node (lf 7315693667) (lf 846773494351364144) (lf 7315693667) (lf 7315693667)) (lf 3441023)) (node (node (lf 14429659287) (lf 1135039060915486832) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 6936714440123032567822) (lf 12953526425) (lf 12953526425)) (node (lf 558507933760831532) (lf 8707908146763358076998) (lf 558507933760831532) (lf 558507933760831532)) (lf 138550545711156)) (node (node (lf 105014032031887) (lf 1153019920428040206) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445602264933595545776) (lf 738675008666370074) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9224480056518695862450) (lf 1035944472729141272)) (node (node (lf 89464347826477860678582280) (lf 990906275217506384) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6241869851) (lf 7674737335355692335136) (lf 6241869851) (lf 6241869851)) (lf 1153061709118619870) (lf 9150422822457658785832))) (node (node (node (lf 10134560903) (lf 9298194936729743179822) (lf 10134560903) (lf 10134560903)) (node (lf 864788446912544936) (lf 8191201120230085984264) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1099008067021611172) (lf 990888682427482160) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 102265050841116)) (node (node (lf 101165808427144) (lf 9150621006130030886998) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738222026781) (lf 792711607125147662) (lf 35738222026781) (lf 35738222026781)) (node (lf 504464188275212334) (lf 1153035862406971472) (lf 504464188275212334) (lf 504464188275212334)) (lf 16107864176)) (node (node (lf 432380750814478360) (lf 1112503467907874848) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 1044949476249747592) (lf 7674737332057157451802) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1040503) (lf 8855220867485170778140)) (node (node (lf 8560118005452542083208) (lf 1062977067421630568) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 138553499295956) (lf 8560289137286418513952) (lf 138553499295956) (lf 138553499295956)) (lf 70926889590881) (lf 8412724196293774934056))) (node (node (node (lf 900812293645844612) (lf 963880284305670208) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337380) (lf 8707854069482969071624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62129454243881) (lf 9445624781828193304636) (lf 62129454243881) (lf 62129454243881)) (lf 105564391079976)) (node (node (lf 51129505521691) (lf 9298276037806919712880) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021037) (lf 8560226076996030562318) (lf 139100906021037) (lf 139100906021037)) (lf 62129722499121) (lf 6420178589958019465240)) (node (node (lf 29139809902627) (lf 1153019921904435236) (lf 29139809902627) (lf 29139809902627)) (node (lf 7516979281) (lf 8560289133987883630618) (lf 7516979281) (lf 7516979281)) (lf 8523833403) (lf 8855220868584682405918)) (node (node (lf 33538393350181) (lf 8190993954647226564616) (lf 33538393350181) (lf 33538393350181)) (node (lf 53332690051105) (lf 7674692301558441803812) (lf 53332690051105) (lf 53332690051105)) (lf 141303419248833) (lf 8486285994806401679404))) (node (node (node (lf 95668115988614) (lf 9298276011418640646208) (lf 95668115988614) (lf 95668115988614)) (node (lf 2023615) (lf 8191048001141289992206) (lf 2023615) (lf 2023615)) (node (lf 136904835670185) (lf 9445777904215524180028) (lf 136904835670185) (lf 136904835670185)) (lf 102266258800686)) (node (node (lf 121508719763613) (lf 1112516660436992008) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325103) (lf 6051252716781923729434) (lf 12819325103) (lf 12819325103)) (lf 1085497268139327664) (lf 954857689203441688)) (node (node (lf 8412526037914533249156) (lf 135801498091568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1761367) (lf 7305703374689027883040) (lf 1761367) (lf 1761367)) (lf 139105067180253) (lf 7084333443002902364200)) (node (node (lf 7449485359) (lf 6051252706886319079432) (lf 7449485359) (lf 7449485359)) (node (lf 70925010214945) (lf 9445669804630327558180) (lf 70925010214945) (lf 70925010214945)) (lf 3490139) (lf 8855446056262632734764)))) (node (node (node (node (lf 89070240841860) (lf 1008916279371497518) (lf 89070240841860) (lf 89070240841860)) (node (lf 62125695672361) (lf 6936768480020026228744) (lf 62125695672361) (lf 62125695672361)) (node (lf 7047258149) (lf 8560181059691454447664) (lf 7047258149) (lf 7047258149)) (lf 95667712540696)) (node (node (lf 18143619768329) (lf 1117010369560117334) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 8191093037137563779086) (lf 16711622809) (lf 16711622809)) (node (lf 132507057823917) (lf 8560280156475442823248) (lf 132507057823917) (lf 132507057823917)) (lf 138550948364346)) (node (node (lf 8191210140627843104910) (lf 891811142845382682) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445602263833815416992) (lf 8117360110635189665818) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7852564533) (lf 1144030863786229784)) (node (node (lf 128104447402121) (lf 1062963873282097232) (lf 128104447402121) (lf 128104447402121)) (node (lf 104576584825608357357961242) (lf 891800694532128800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1148555360443547838) (lf 954868685393625128))) (node (node (node (lf 7305658333200028598407) (lf 900822192135553076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564880040) (lf 9445579717244617195528) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 61029808136231) (lf 999895881682239536) (lf 61029808136231) (lf 61029808136231)) (lf 131951865233436)) (node (node (lf 405340461017030674) (lf 9298240000213807661152) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 68723570860085) (lf 8117414147233648443406) (lf 68723570860085) (lf 68723570860085)) (node (lf 70926084202605) (lf 9445732885811436437596) (lf 70926084202605) (lf 70926084202605)) (lf 131956428636256)) (node (node (lf 106113677893785) (lf 806241101328810020) (lf 106113677893785) (lf 106113677893785)) (node (lf 868442) (lf 8707755000186771390490) (lf 868442) (lf 868442)) (lf 2023655) (lf 9297996768450533867548)) (node (node (lf 31888924573730) (lf 135805524623468) (lf 31888924573730) (lf 31888924573730)) (node (lf 1826911) (lf 8707908125872637149216) (lf 1826911) (lf 1826911)) (lf 70926889394241) (lf 9150611973642008690728))) (node (node (node (lf 11611119749) (lf 1008922877649223744) (lf 11611119749) (lf 11611119749)) (node (lf 466983) (lf 8707863076682223829000) (lf 466983) (lf 466983)) (node (lf 66527500738601) (lf 8707800054874742849596) (lf 66527500738601) (lf 66527500738601)) (lf 136350717116456)) (node (node (lf 4093911069) (lf 806229004821676040) (lf 4093911069) (lf 4093911069)) (node (lf 139100905906333) (lf 8191345238716696985614) (lf 139100905906333) (lf 139100905906333)) (lf 141303419347177) (lf 7084306412609045069848)) (node (node (lf 55528894341157) (lf 936845484885434416) (lf 55528894341157) (lf 55528894341157)) (node (lf 131956429430984) (lf 8707908122574102265882) (lf 131956429430984) (lf 131956429430984)) (lf 2072701) (lf 116561655611422)) (node (node (lf 11879686309) (lf 5903651732698609958920) (lf 11879686309) (lf 11879686309)) (node (lf 70925010329681) (lf 846766897281597476) (lf 70925010329681) (lf 70925010329681)) (lf 3375401) (lf 900818893063749676))) (node (node (node (lf 679955) (lf 123159531028576) (lf 679955) (lf 679955)) (node (lf 9076653869361316282518) (lf 6051252710184853962766) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9150666052578913616040) (lf 8117504250012521594950) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 117659421818926)) (node (node (lf 18144022454287) (lf 806229005224329230) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 7674566195271317061658) (lf 17114325167) (lf 17114325167)) (lf 2056437) (lf 954858788715085848)) (node (node (lf 6912548903) (lf 1112510066856788028) (lf 6912548903) (lf 6912548903)) (node (lf 1108007568553951382) (lf 8560081971703559094304) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224522429) (lf 9150368779262130241576)) (node (node (lf 7449468943) (lf 7674566185375712411656) (lf 7449468943) (lf 7449468943)) (node (lf 123710025113761) (lf 8560289139485441769508) (lf 123710025113761) (lf 123710025113761)) (lf 3359091) (lf 9372026947921477763116)))) (node (node (node (node (lf 1105927) (lf 1117002670428586030) (lf 1105927) (lf 1105927)) (node (lf 504438345926295596) (lf 8191147077034557440008) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 130307766132963) (lf 8191291214212866113584) (lf 130307766132963) (lf 130307766132963)) (lf 14228324376)) (node (node (lf 2214797321) (lf 1080987070099226720) (lf 2214797321) (lf 2214797321)) (node (lf 8254890043) (lf 9445471634152094990350) (lf 8254890043) (lf 8254890043)) (node (lf 1135039063399366828) (lf 8560289163674697580624) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 131954281152576)) (node (node (lf 18144022470681) (lf 1062947928685772826) (lf 18144022470681) (lf 18144022470681)) (node (lf 6845685766) (lf 792718204194914330) (lf 6845685766) (lf 6845685766)) (lf 16712114357) (lf 7084306414808068325404)) (node (node (lf 128104447385737) (lf 1153035865829670992) (lf 128104447385737) (lf 128104447385737)) (node (lf 68176164135002) (lf 8707800039481580060704) (lf 68176164135002) (lf 68176164135002)) (lf 70927023841377) (lf 9371810772940340330536))) (node (node (node (lf 2684428294) (lf 116561655791668) (lf 2684428294) (lf 2684428294)) (node (lf 417811) (lf 8117504215927661133832) (lf 417811) (lf 417811)) (node (lf 9076843046387410583718) (lf 1062946276465541168) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 13423067166)) (node (node (lf 87421711769747) (lf 9372081019704308629600) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311925) (lf 846754802653691918) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129856913457) (lf 9445795936206219739228) (lf 62129856913457) (lf 62129856913457)) (lf 6420169582758764707864)) (node (node (lf 1008911880453079196) (lf 936847139790258212) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1827015) (lf 8560226083593100328986) (lf 1827015) (lf 1827015)) (lf 141303956185273) (lf 1008922875233304604)) (node (node (lf 58278008963106) (lf 5682236760618164142088) (lf 58278008963106) (lf 58278008963106)) (node (lf 567506335982895190) (lf 1153009474127904800) (lf 567506335982895190) (lf 567506335982895190)) (lf 141304359002353) (lf 9298194933431208296488))) (node (node (node (lf 1409180) (lf 9150593972437638709312) (lf 1409180) (lf 1409180)) (node (lf 1515687) (lf 9445795890026731372552) (lf 1515687) (lf 1515687)) (node (lf 132506789404841) (lf 8560280145480326545468) (lf 132506789404841) (lf 132506789404841)) (lf 13423181868)) (node (node (lf 10805813403) (lf 846775145363636232) (lf 10805813403) (lf 10805813403)) (node (lf 9298010295745849426076) (lf 8560289127390813863950) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 141303419347121) (lf 8486258962213521129496)) (node (node (lf 450388552992489509) (lf 990890336124108848) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 14430134419) (lf 7305649331493499338784) (lf 14430134419) (lf 14430134419)) (lf 70926889558125) (lf 6862963506918730334248)) (node (node (lf 15906250925) (lf 7305604282303086018568) (lf 15906250925) (lf 15906250925)) (node (lf 8657838173) (lf 8191246171619522560036) (lf 8657838173) (lf 8657838173)) (lf 3440943) (lf 9371756731943835041836))) (node (node (node (lf 28589181566994) (lf 136353670561912) (lf 28589181566994) (lf 28589181566994)) (node (lf 4362543145) (lf 7674566188674247294990) (lf 4362543145) (lf 4362543145)) (node (lf 876643) (lf 936857581526843462) (lf 876643) (lf 876643)) (lf 131953073193006)) (node (node (lf 88521357615255) (lf 846775145766289422) (lf 88521357615255) (lf 88521357615255)) (node (lf 70922862567457) (lf 8707583863400931000346) (lf 70922862567457) (lf 70922862567457)) (lf 2023635) (lf 954868684319883288)) (node (node (lf 22542605918217) (lf 103366106398780) (lf 22542605918217) (lf 22542605918217)) (node (lf 8120967255) (lf 7305757417884556427296) (lf 8120967255) (lf 8120967255)) (lf 9445872513900345000124) (lf 7084360464600666636328)) (node (node (lf 855780697969049742) (lf 8707583853505326350344) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 141302345474209) (lf 1044925280886259748) (lf 141302345474209) (lf 141302345474209)) (lf 3375481) (lf 954862088726413358))))) (node (node (node (node (node (lf 286739) (lf 9297996778346138517550) (lf 286739) (lf 286739)) (node (lf 104465350049934) (lf 7674584199774221926408) (lf 104465350049934) (lf 104465350049934)) (node (lf 1153045214430625952) (lf 8117414165925346115632) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3416479)) (node (node (lf 10268893331) (lf 1080990367828803686) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 720654013087088654) (lf 12416622745) (lf 12416622745)) (node (lf 62129722662957) (lf 9445723866517553774662) (lf 62129722662957) (lf 62129722662957)) (lf 13423247412)) (node (node (lf 105014166282383) (lf 1044933529370951694) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197728417) (lf 8117306067439661121562) (lf 141300197728417) (lf 141300197728417)) (lf 1859795) (lf 963886878691082264)) (node (node (lf 57727649128457) (lf 108863664537670) (lf 57727649128457) (lf 57727649128457)) (node (lf 8053850136) (lf 8707709967489032486944) (lf 8053850136) (lf 8053850136)) (lf 70927023726687) (lf 9297969753449839362088))) (node (node (node (lf 4764852231) (lf 9150611976940543574062) (lf 4764852231) (lf 4764852231)) (node (lf 106114751766697) (lf 7305757404690416893960) (lf 106114751766697) (lf 106114751766697)) (node (lf 1062977070778040484) (lf 8191345257408394657840) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 92369446043676)) (node (node (lf 101165808427158) (lf 1117024663211278448) (lf 101165808427158) (lf 101165808427158)) (node (lf 1126004372998078618) (lf 8191147080333092323342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69826572574823) (lf 1044949470142070864) (lf 69826572574823) (lf 69826572574823)) (lf 14363033686)) (node (node (lf 288248520107065368) (lf 1112485875721568288) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 128107132035209) (lf 8707709964190497603610) (lf 128107132035209) (lf 128107132035209)) (lf 16443547829) (lf 6420241642551826022428)) (node (node (lf 6789194545579406164104) (lf 1062971569863491678) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 123709890928797) (lf 8707854082677108604960) (lf 123709890928797) (lf 123709890928797)) (lf 70927023743073) (lf 1026937274548125736))) (node (node (node (lf 110512261111941) (lf 9150449853951027707962) (lf 110512261111941) (lf 110512261111941)) (node (lf 1482805) (lf 9445669789237164769288) (lf 1482805) (lf 1482805)) (node (lf 66527500755045) (lf 8560181066288524214332) (lf 66527500755045) (lf 66527500755045)) (lf 95668786282536)) (node (node (lf 1286173) (lf 9372063007504822370404) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 9445624756539425865742) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129722695729) (lf 1062977062791118952) (lf 62129722695729) (lf 62129722695729)) (lf 7895909108658213191704)) (node (node (lf 11208532131) (lf 1062947929356861476) (lf 11208532131) (lf 11208532131)) (node (lf 786513) (lf 8560280126788628873242) (lf 786513) (lf 786513)) (lf 8523849851) (lf 9372062967922403770396)) (node (node (lf 4094009381) (lf 7305550239107557474312) (lf 4094009381) (lf 4094009381)) (node (lf 6510338141) (lf 8707655926492527198244) (lf 6510338141) (lf 6510338141)) (lf 141304224555201) (lf 7084333445201925619756))) (node (node (node (lf 3087253519) (lf 9150666030031676768320) (lf 3087253519) (lf 3087253519)) (node (lf 1466519) (lf 6936669404126758780942) (lf 1466519) (lf 1466519)) (node (lf 128108474212521) (lf 999902478752006204) (lf 128108474212521) (lf 128108474212521)) (lf 131952938975276)) (node (node (lf 121508719730843) (lf 990866692798906376) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575599) (lf 1044913186258354190) (lf 12953575599) (lf 12953575599)) (lf 141303419117745) (lf 6862963498122637312024)) (node (node (lf 125906229502117) (lf 1062947930162167856) (lf 125906229502117) (lf 125906229502117)) (node (lf 16376307922) (lf 8707601881097975398432) (lf 16376307922) (lf 16376307922)) (lf 68726792364093) (lf 9297933724652820332584)) (node (node (lf 1062952877965025444) (lf 8707556831907562078216) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8657838161) (lf 8560226089090658467876) (lf 8657838161) (lf 8657838161)) (lf 3359035) (lf 116561655726124)))) (node (node (node (node (lf 1335429) (lf 8855301942174068244526) (lf 1335429) (lf 1335429)) (node (lf 35737416622121) (lf 8707601867903835865096) (lf 35737416622121) (lf 35737416622121)) (node (lf 6778806309) (lf 9445579739234849751088) (lf 6778806309) (lf 6778806309)) (lf 85772107743256)) (node (node (lf 14429642899) (lf 1008923978503028822) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 7305649321597894688782) (lf 16711688377) (lf 16711688377)) (node (lf 558506284292014124) (lf 1062958371093446726) (lf 558506284292014124) (lf 558506284292014124)) (lf 105565599039546)) (node (node (lf 7010483411371519295630) (lf 806234503587856410) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445602264933595545760) (lf 6936768489915630878746) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8389599349) (lf 1080980469002928152)) (node (node (lf 89464347826477860678565896) (lf 1044949474772582480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6376087579) (lf 8117459193125526880288) (lf 6376087579) (lf 6376087579)) (lf 1153061709118619838) (lf 9297996775047603634216))) (node (node (node (lf 11208302727) (lf 9371981913024715604014) (lf 11208302727) (lf 11208302727)) (node (lf 8855301943827497320616) (lf 8560136001704948105224) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1892455) (lf 9445723854422925869104) (lf 1892455) (lf 1892455)) (lf 105563585773596)) (node (node (lf 1269787) (lf 9150612004428334268512) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 9445525677347623534606) (lf 68723839311931) (lf 68723839311931)) (node (lf 567515133149790254) (lf 8560289170271767347292) (lf 567515133149790254) (lf 567515133149790254)) (lf 16644735096)) (node (node (lf 88521357631641) (lf 990890335050367008) (lf 88521357631641) (lf 88521357631641)) (node (lf 127556839325832) (lf 8117459189826991996954) (lf 127556839325832) (lf 127556839325832)) (lf 974951) (lf 7084360458003596869660)) (node (node (lf 8560118009301034123400) (lf 127555362209896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 123160135106716) (lf 8707863089876363362336) (lf 123160135106716) (lf 123160135106716)) (lf 70926889590849) (lf 9298167911833444024360))) (node (node (node (lf 7379454317793297612932) (lf 1008916280579457088) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 846777897163571364) (lf 990866692194926600) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66527500754985) (lf 8117504244514963456060) (lf 66527500754985) (lf 66527500754985)) (lf 13423149096)) (node (node (lf 4093878299) (lf 9372063014101892137072) (lf 4093878299) (lf 4093878299)) (node (lf 106115557073053) (lf 8707800029585975410702) (lf 106115557073053) (lf 106115557073053)) (lf 70926084153425) (lf 6420223625954293252120)) (node (node (lf 29140078370853) (lf 846775148047990832) (lf 29140078370853) (lf 29140078370853)) (node (lf 7516979281) (lf 8707863086577828479002) (lf 7516979281) (lf 7516979281)) (lf 17114833147) (lf 9371729702649489375262)) (node (node (lf 59926672416805) (lf 8559928836122088685576) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510338129) (lf 8117414159328276348964) (lf 6510338129) (lf 6510338129)) (lf 9482770506747171700928) (lf 8855220876281263800364))) (node (node (node (lf 1204243) (lf 9372062987713613070400) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 8559982882616152113166) (lf 1368215) (lf 1368215)) (node (lf 9150666052579048063144) (lf 1062952873535307836) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 105564793733166)) (node (node (lf 14832607389) (lf 1062947927477813256) (lf 14832607389) (lf 14832607389)) (node (lf 12819325087) (lf 6493974574551758274586) (lf 12819325087) (lf 12819325087)) (lf 1153054011597390000) (lf 8412490000317058220056)) (node (node (lf 8412526040113556504708) (lf 1153019922709741616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839151175) (lf 7674638256163890004000) (lf 5839151175) (lf 5839151175)) (lf 141304224719069) (lf 8264925063722461151272)) (node (node (lf 61026184060943) (lf 6493974564656153624584) (lf 61026184060943) (lf 61026184060943)) (node (lf 123710025212113) (lf 8191345250811324891172) (lf 123710025212113) (lf 123710025212113)) (lf 3514795) (lf 9371954890327439704108)))) (node (node (node (node (lf 1122437) (lf 1026930677881012270) (lf 1122437) (lf 1122437)) (node (lf 62126769446957) (lf 7305703361494888349704) (lf 62126769446957) (lf 62126769446957)) (node (lf 7852630117) (lf 8707755012281399296048) (lf 7852630117) (lf 7852630117)) (lf 98966247473176)) (node (node (lf 2214797321) (lf 1135024768069632086) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 8560027918612425900046) (lf 1531963) (lf 1531963)) (node (lf 139104396091565) (lf 8707854109065387671632) (lf 139104396091565) (lf 139104396091565)) (lf 14228652096)) (node (node (lf 8191210140627843072142) (lf 936847139119169562) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 8191147086930162090010) (lf 1630279) (lf 1630279)) (lf 16980582645) (lf 9371657643955939688476)) (node (node (lf 97318121808009) (lf 1062963869255565392) (lf 97318121808009) (lf 97318121808009)) (node (lf 1810525) (lf 8117504229121800667168) (lf 1810525) (lf 1810525)) (lf 2105473) (lf 8265006128515753967656))) (node (node (node (lf 1122313) (lf 8855301945472603127860) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863656) (lf 8117459179931387346952) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 108203214782563847118798886) (lf 9445732861622180626480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 95668115193886)) (node (node (lf 405355854314045467) (lf 9372026976508780085344) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 68723570860061) (lf 8191201123528620867598) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129856946257) (lf 8707908158857985982556) (lf 62129856946257) (lf 62129856946257)) (lf 126459138850916)) (node (node (lf 123705863938201) (lf 1112485875990003748) (lf 123705863938201) (lf 123705863938201)) (node (lf 1712327) (lf 891797395997245466) (lf 1712327) (lf 1712327)) (lf 2023639) (lf 8855301932278463594524)) (node (node (lf 58277203640354) (lf 1153051258992459884) (lf 58277203640354) (lf 58277203640354)) (node (lf 69825498701855) (lf 1044923081863004192) (lf 69825498701855) (lf 69825498701855)) (lf 70926621089889) (lf 9371972902526925963304))) (node (node (node (lf 11544002692) (lf 1080980471687282752) (lf 11544002692) (lf 11544002692)) (node (lf 93696104730989123072213014) (lf 999873891449683976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66528037642281) (lf 936852083968704572) (lf 66528037642281) (lf 66528037642281)) (lf 95669054717996)) (node (node (lf 6241394717) (lf 806232303356608520) (lf 6241394717) (lf 6241394717)) (node (lf 7084401006900703232156) (lf 8560280120191559106574) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 132507057856721) (lf 900812294651707416)) (node (node (lf 234211372563734562) (lf 936847140595564592) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 6107619411) (lf 1062934181837635610) (lf 6107619411) (lf 6107619411)) (lf 70926889607277) (lf 8855446048566051340318)) (node (node (lf 130304007577765) (lf 6051225685288554807304) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332689952801) (lf 9445579732637779984420) (lf 53332689952801) (lf 53332689952801)) (lf 3424553) (lf 954862088592195628))) (node (node (node (lf 10403111059) (lf 125358554284132) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 6493974567954688507918) (lf 1515577) (lf 1515577)) (node (lf 7449976939) (lf 8191291226307494019142) (lf 7449976939) (lf 7449976939)) (lf 123156980039726)) (node (node (lf 52229017165851) (lf 806232303759261710) (lf 52229017165851) (lf 52229017165851)) (node (lf 1581121) (lf 8117288053041151606810) (lf 1581121) (lf 1581121)) (lf 2007267) (lf 8264925054926368129048)) (node (node (lf 11745435815) (lf 999902483382517820) (lf 11745435815) (lf 11745435815)) (node (lf 1108003719927611542) (lf 8707655924293503942688) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664527069) (lf 9297942731852075089960)) (node (node (lf 91277957943850287122137102) (lf 8117288043145546956808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 141302345490593) (lf 8707863092075386617892) (lf 141302345490593) (lf 141302345490593)) (lf 3391859) (lf 6862999539014284247086)))) (node (node (node (node (lf 1006706695) (lf 1008922876441264174) (lf 1006706695) (lf 1006706695)) (node (lf 97318524526761) (lf 8560081958509419560968) (lf 97318524526761) (lf 97318524526761)) (node (lf 134706081112293) (lf 8560226095687728234544) (lf 134706081112293) (lf 134706081112293)) (lf 123155503644696)) (node (node (lf 88520954929289) (lf 1117015867118256224) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550665754) (lf 6936768483318561112078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131957302001836) (lf 8707863116264642429008) (lf 131957302001836) (lf 131957302001836)) (lf 138551351017536)) (node (node (lf 35736342749213) (lf 1112518860668239898) (lf 35736342749213) (lf 35736342749213)) (node (lf 127008023060679) (lf 9445525683944693301274) (lf 127008023060679) (lf 127008023060679)) (lf 16980549861) (lf 900812294920142876)) (node (node (lf 101716705222793) (lf 999920075568562268) (lf 101716705222793) (lf 101716705222793)) (node (lf 52782799994908) (lf 936836690805915680) (lf 52782799994908) (lf 52782799994908)) (lf 70927023841345) (lf 1026930677478359080))) (node (node (node (lf 21991843241990) (lf 1135017069340753972) (lf 21991843241990) (lf 21991843241990)) (node (lf 1482931) (lf 8191291192222633558024) (lf 1482931) (lf 1482931)) (node (lf 1108013067185733798) (lf 9445795912016963928112) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 125354929586206)) (node (node (lf 86871888846994) (lf 8855473108646722584676) (lf 86871888846994) (lf 86871888846994)) (node (lf 68723839311917) (lf 9445579720543152078862) (lf 68723839311917) (lf 68723839311917)) (node (lf 70926084202577) (lf 1153042459476738140) (lf 70926084202577) (lf 70926084202577)) (lf 6641530511643681980440)) (node (node (lf 1008911880453079192) (lf 1112503468176310308) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630351) (lf 8707800036183045177370) (lf 1630351) (lf 1630351)) (lf 9445854497302812360888) (lf 1135023664799907868)) (node (node (lf 1417261) (lf 5903597689503081414664) (lf 1417261) (lf 1417261)) (node (lf 432397797070389278) (lf 7305703376888051138596) (lf 432397797070389278) (lf 432397797070389278)) (lf 141304358904001) (lf 9150666016837537234984))) (node (node (node (lf 11544002692) (lf 9298167925027583557696) (lf 11544002692) (lf 11544002692)) (node (lf 1515671) (lf 1152996279988371464) (lf 1515671) (lf 1515671)) (node (lf 136905372803301) (lf 8707854098070271393852) (lf 136905372803301) (lf 136905372803301)) (lf 14228488236)) (node (node (lf 103914654638235) (lf 891811141637423112) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341807) (lf 8707863079980758712334) (lf 4228341807) (lf 4228341807)) (lf 132507057660081) (lf 9150341748868272947224)) (node (node (lf 95119098552483) (lf 1112510066051481648) (lf 95119098552483) (lf 95119098552483)) (node (lf 117661972979858) (lf 7674584212968361459744) (lf 117661972979858) (lf 117661972979858)) (lf 70926889492573) (lf 7084324435803647606824)) (node (node (lf 12684992677) (lf 7674539163777948139528) (lf 12684992677) (lf 12684992677)) (node (lf 6510321697) (lf 8560181053094384680996) (lf 6510321697) (lf 6510321697)) (lf 3391797) (lf 7084387488397454164012))) (node (node (node (lf 1879244818) (lf 1035953272043389028) (lf 1879244818) (lf 1879244818)) (node (lf 8120705081) (lf 8117288046444081840142) (lf 8120705081) (lf 8120705081)) (node (lf 1007723) (lf 8191345269503022563398) (lf 1007723) (lf 1007723)) (lf 136351119769646)) (node (node (lf 88521357615247) (lf 891811142040076302) (lf 88521357615247) (lf 88521357615247)) (node (lf 70922862469153) (lf 720660610156855322) (lf 70922862469153) (lf 70922862469153)) (lf 2023603) (lf 116561655562264)) (node (node (lf 26940786647049) (lf 936857586157355078) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510272537) (lf 7674692299359418548256) (lf 6510272537) (lf 6510272537)) (lf 9445872513899808129212) (lf 900818892795314216)) (node (node (lf 104465417232550) (lf 720650714552205320) (lf 104465417232550) (lf 104465417232550)) (node (lf 141302345375905) (lf 1062939679395774500) (lf 141302345375905) (lf 141302345375905)) (lf 3408249) (lf 9150395804158429397038))))) (node (node (node (node (node (lf 2281848838) (lf 900825490267832366) (lf 2281848838) (lf 2281848838)) (node (lf 1450033) (lf 8117306057544056471560) (lf 1450033) (lf 1450033)) (node (lf 15504023779) (lf 8191201142220318539824) (lf 15504023779) (lf 15504023779)) (lf 3359103)) (node (node (lf 10671562903) (lf 1117019164847833190) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 9445453619753585475598) (lf 16711622837) (lf 16711622837)) (node (lf 558507933760831588) (lf 8707863110767084290118) (lf 558507933760831588) (lf 558507933760831588)) (lf 123157382692916)) (node (node (lf 122606352326799) (lf 1062947927880466446) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197630113) (lf 8191093043734633545754) (lf 141300197630113) (lf 141300197630113)) (lf 1859763) (lf 1008922874964869144)) (node (node (lf 89464347790445215167578120) (lf 990906273405468723) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 6376104027) (lf 846764698258341920) (lf 6376104027) (lf 6376104027)) (lf 115457138711704186634747966) (lf 7084387486198430908456))) (node (node (node (lf 4765048839) (lf 9371972905825460846638) (lf 4765048839) (lf 4765048839)) (node (lf 132503030833321) (lf 7674692286165279014920) (lf 132503030833321) (lf 132503030833321)) (node (lf 1099005867797004452) (lf 8560280138883256778800) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 95667980976156)) (node (node (lf 101165338640520) (lf 1135043459767304312) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548349) (lf 8560081961807954444302) (lf 1548349) (lf 1548349)) (node (lf 62129856897071) (lf 1062963868651585616) (lf 62129856897071) (lf 62129856897071)) (lf 15034122336)) (node (node (lf 432363708182921240) (lf 846775146974248992) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 127557309112518) (lf 846761399723458586) (lf 127557309112518) (lf 127557309112518)) (lf 16443416757) (lf 954857689471877148)) (node (node (lf 8560118009301034123428) (lf 122057804071006) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 139103322218653) (lf 990879886334459936) (lf 139103322218653) (lf 139103322218653)) (lf 70927023743041) (lf 1080980470076669992))) (node (node (node (lf 756688309476966532) (lf 9371810782835944980538) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3825639461) (lf 8191345235418162102280) (lf 3825639461) (lf 3825639461)) (node (lf 57731273498665) (lf 8707755018878469062716) (lf 57731273498665) (lf 57731273498665)) (lf 98967321215016)) (node (node (lf 2214830107) (lf 9372081021903331885156) (lf 2214830107) (lf 2214830107)) (node (lf 2361457992901419434012) (lf 8117504219226196017166) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 70926084186193) (lf 9445795942803289505896) (lf 70926084186193) (lf 70926084186193)) (lf 8264843990133075312664)) (node (node (lf 1351717) (lf 98417297440804) (lf 1351717) (lf 1351717)) (node (lf 917585) (lf 8707854079378573721626) (lf 917585) (lf 917585)) (lf 8389615675) (lf 9297915704756752678942)) (node (node (lf 7315234853) (lf 7674485120582419595272) (lf 7315234853) (lf 7315234853)) (node (lf 53332690051153) (lf 792723701753053220) (lf 53332690051153) (lf 53332690051153)) (lf 141303956250817) (lf 900815594528817196))) (node (node (node (lf 25290780827654) (lf 9298239982621621616704) (lf 25290780827654) (lf 25290780827654)) (node (lf 1564839) (lf 7674539167076483022862) (lf 1564839) (lf 1564839)) (node (lf 136905372803273) (lf 9445732868219250393148) (lf 136905372803273) (lf 136905372803273)) (lf 136350985551916)) (node (node (lf 12684894365) (lf 999897532694511624) (lf 12684894365) (lf 12684894365)) (node (lf 12953575583) (lf 1062927584767868942) (lf 12953575583) (lf 12953575583)) (lf 1153054011597586640) (lf 7084324427007554584600)) (node (node (lf 6641602578041397330052) (lf 1112518862144634928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 134155184283858) (lf 738678307201253408) (lf 134155184283858) (lf 134155184283858)) (lf 114852675792889672658419772) (lf 9371720700947792756776)) (node (node (lf 1433647) (lf 693629116787933192) (lf 1433647) (lf 1433647)) (node (lf 6510223393) (lf 8707800041680603316260) (lf 6510223393) (lf 6510223393)) (lf 3440955) (lf 1035937877001551916)))) (node (node (node (node (lf 1204359) (lf 9298023799943902789678) (lf 1204359) (lf 1204359)) (node (lf 62125695688745) (lf 738665113061720072) (lf 62125695688745) (lf 62125695688745)) (node (lf 7315726437) (lf 7674737344151785357360) (lf 7315726437) (lf 7315726437)) (lf 86871619387416)) (node (node (lf 14429642887) (lf 1026938377012543574) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 7674584203072756809742) (lf 12416524441) (lf 12416524441)) (node (lf 558507933760782380) (lf 1153030364848832582) (lf 558507933760782380) (lf 558507933760782380)) (lf 14228602938)) (node (node (lf 8191075032088930599054) (lf 806241100657721370) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9445602264933595480224) (lf 7305703371390492999706) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8121131061) (lf 1117009266021957656)) (node (node (lf 97318121824393) (lf 1112516665268830288) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107586587) (lf 8560181050895361425440) (lf 6107586587) (lf 6107586587)) (lf 9445881521099733975230) (lf 9371783751342576058408))) (node (node (node (lf 13355786375) (lf 9372026949020989390894) (lf 13355786375) (lf 13355786375)) (node (lf 1080961229026328744) (lf 8707709954294892953608) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 61029942616135) (lf 8560289146082511536176) (lf 61029942616135) (lf 61029942616135)) (lf 13423050780)) (node (node (lf 50029859676187) (lf 9298185957018279116896) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064504365) (lf 7305757407988951777294) (lf 33539064504365) (lf 33539064504365)) (node (lf 1974385) (lf 8707863122861712195676) (lf 1974385) (lf 1974385)) (lf 16913170556)) (node (node (lf 106113677910173) (lf 999897534305124384) (lf 106113677910173) (lf 106113677910173)) (node (lf 127557309112456) (lf 8191246166121964421146) (lf 127557309112456) (lf 127557309112456)) (lf 2040055) (lf 900818891990007836)) (node (node (lf 8560118009301034107016) (lf 1153049059969204328) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 138553499295900) (lf 999887085589217312) (lf 138553499295900) (lf 138553499295900)) (lf 70926889525345) (lf 8486529186987256873000))) (node (node (node (lf 900812294652502150) (lf 1080973874617516096) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 9002857885867424759972) (lf 9445723832432693313544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66528037642341) (lf 8191291220809935880252) (lf 66528037642341) (lf 66528037642341)) (lf 125355600674856)) (node (node (lf 6241361947) (lf 9372081028500401651824) (lf 6241361947) (lf 6241361947)) (node (lf 103915996946589) (lf 936826795201265678) (lf 103915996946589) (lf 103915996946589)) (lf 62129454063665) (lf 6641584554839210524696)) (node (node (lf 55528357437477) (lf 1112492473865175088) (lf 55528357437477) (lf 55528357437477)) (node (lf 16174948553) (lf 999883787054333978) (lf 16174948553) (lf 16174948553)) (lf 16980598971) (lf 954868684722536478)) (node (node (lf 59927477755949) (lf 8707502788712033533960) (lf 59927477755949) (lf 59927477755949)) (node (lf 8657838175) (lf 8191201135623248773156) (lf 8657838175) (lf 8657838175)) (lf 9482770506746634698944) (lf 6862999537914772619308))) (node (node (node (lf 188435) (lf 9372081002112122585152) (lf 188435) (lf 188435)) (node (lf 2023591) (lf 8707556835206096961550) (lf 2023591) (lf 2023591)) (node (lf 8855486620552901755048) (lf 9445795918614033694780) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 13423198254)) (node (node (lf 990895282853224602) (lf 98415418392584) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325179) (lf 6936696432321592819738) (lf 17114325179) (lf 17114325179)) (lf 111830139851395718072385586) (lf 9297933715856727310360)) (node (node (lf 8412526040113757855876) (lf 891816092325429308) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6376054855) (lf 8117360113933724549152) (lf 6376054855) (lf 6376054855)) (lf 141304224653533) (lf 8412499016312405999656)) (node (node (lf 3154436111) (lf 6936696422425988169736) (lf 3154436111) (lf 3154436111)) (node (lf 123710025212065) (lf 8707854084876131860516) (lf 123710025212065) (lf 123710025212065)) (lf 3424615) (lf 8486529189186280128556)))) (node (node (node (node (lf 11074084997) (lf 1035937877135769646) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446953) (lf 7674638242969750470664) (lf 62126769446953) (lf 62126769446953)) (node (lf 7315693605) (lf 891809490625151024) (lf 7315693605) (lf 7315693605)) (lf 102264782405656)) (node (node (lf 270361) (lf 1144031967324389462) (lf 270361) (lf 270361)) (node (lf 4228358203) (lf 8707601871202370748430) (lf 4228358203) (lf 4228358203)) (node (lf 139104127590573) (lf 990906274613526608) (lf 139104127590573) (lf 139104127590573)) (lf 123158187999296)) (node (node (lf 8191210140077751713934) (lf 990890334647713818) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6845808711) (lf 8560081968405024210970) (lf 6845808711) (lf 6845808711)) (lf 16712114405) (lf 6641584557038233780252)) (node (node (lf 128104984289445) (lf 1112518864292118608) (lf 128104984289445) (lf 128104984289445)) (node (lf 68725987057755) (lf 8191291205416773091360) (lf 68725987057755) (lf 68725987057755)) (lf 70927023841401) (lf 9150449844055423057960))) (node (node (node (lf 21991843241990) (lf 9150449850652492824628) (lf 21991843241990) (lf 21991843241990)) (node (lf 434227) (lf 8707754990291166740488) (lf 434227) (lf 434227)) (node (lf 1108013067185963206) (lf 8707908134668730171440) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 102265185058846)) (node (node (lf 405355854179819538) (lf 9298276029010826690656) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 35738221977645) (lf 8560136005003482988558) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129856946225) (lf 1044956067211837532) (lf 62129856946225) (lf 62129856946225)) (lf 139653278580836)) (node (node (lf 123708011454621) (lf 846775147242684452) (lf 123708011454621) (lf 123708011454621)) (node (lf 1827025) (lf 8117504225823265783834) (lf 1827025) (lf 1827025)) (lf 8658034793) (lf 9371810766343270563868)) (node (node (lf 58278008963116) (lf 1153057310131617900) (lf 58278008963116) (lf 58278008963116)) (node (lf 69825364451359) (lf 1062937480372518944) (lf 69825364451359) (lf 69825364451359)) (lf 70926621089857) (lf 8855473075661373751336))) (node (node (node (lf 1278084) (lf 8412724209487914467392) (lf 1278084) (lf 1278084)) (node (lf 1515699) (lf 8707908112678497615880) (lf 1515699) (lf 1515699)) (node (lf 504460889471877160) (lf 9445669817824467091516) (lf 504460889471877160) (lf 504460889471877160)) (lf 98967589650476)) (node (node (lf 51131384602653) (lf 806234502379896840) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697964) (lf 8707854072781503954958) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 132507057856689) (lf 954855490180153368)) (node (node (lf 450384154677518370) (lf 936845487502917680) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 14430150867) (lf 6493992592248802672672) (lf 14430150867) (lf 14430150867)) (lf 68727732019293) (lf 9371954882630858309662)) (node (node (lf 12685025453) (lf 6493947543058389352456) (lf 12685025453) (lf 12685025453)) (node (lf 70925010329633) (lf 7674737337554715590692) (lf 70925010329633) (lf 70925010329633)) (lf 3457321) (lf 8412526040109193527340))) (node (node (node (lf 14161240211) (lf 126458065911910) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 6936696425724523053070) (lf 3825639465) (lf 3825639465)) (node (lf 893035) (lf 8560226107782356140102) (lf 893035) (lf 893035)) (lf 125356003328046)) (node (node (lf 52229017165839) (lf 806234502782550030) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221944865) (lf 8191075029336124031002) (lf 35738221944865) (lf 35738221944865)) (lf 2007251) (lf 954862087250018328)) (node (node (lf 15503532199) (lf 1044938479656304700) (lf 15503532199) (lf 15503532199)) (node (lf 1108007568553853078) (lf 792721502729797664) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104127525053) (lf 9371729708147047514152)) (node (node (lf 97318524477583) (lf 8191075019440519381000) (lf 97318524477583) (lf 97318524477583)) (node (lf 141302345474257) (lf 999889284612472868) (lf 141302345474257) (lf 141302345474257)) (lf 3424627) (lf 7084360467899201519662)))) (node (node (node (node (lf 1543577607) (lf 1026937274950778926) (lf 1543577607) (lf 1543577607)) (node (lf 132503030849709) (lf 8707655911099364409352) (lf 132503030849709) (lf 132503030849709)) (node (lf 130307766132901) (lf 8707800048277673082928) (lf 130307766132901) (lf 130307766132901)) (lf 125354526933016)) (node (node (lf 101715631349897) (lf 1080989269122482276) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001528610971) (lf 7305703364793423233038) (lf 138001528610971) (lf 138001528610971)) (node (lf 138554573168812) (lf 999913473868283984) (lf 138554573168812) (lf 138554573168812)) (lf 1736904)) (node (node (lf 53328528793629) (lf 98416626352154) (lf 53328528793629) (lf 53328528793629)) (node (lf 128107132035271) (lf 7674692296060883664922) (lf 128107132035271) (lf 128107132035271)) (lf 16980549845) (lf 8264898035527627112476)) (node (node (lf 128105521225897) (lf 1062970470351863900) (lf 128105521225897) (lf 128105521225897)) (node (lf 558499136593936412) (lf 9445669802431304302624) (lf 558499136593936412) (lf 558499136593936412)) (lf 70927023808625) (lf 1035937876733116456))) (node (node (node (lf 2684551177) (lf 1080980470881976372) (lf 2684551177) (lf 2684551177)) (node (lf 1532083) (lf 8560226073697495678984) (lf 1532083) (lf 1532083)) (node (lf 1108012517094375590) (lf 7674737350748855124028) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 131951999451166)) (node (node (lf 102265185861787) (lf 9150621013826612281444) (lf 102265185861787) (lf 102265185861787)) (node (lf 33538661785629) (lf 8117459183229922230286) (lf 33538661785629) (lf 33538661785629)) (node (lf 70926084202545) (lf 8707908159957497610334) (lf 70926084202545) (lf 70926084202545)) (lf 7084252369413516525592)) (node (node (lf 1008911880453062808) (lf 990890335318802468) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1826959) (lf 936833392271032346) (lf 1826959) (lf 1826959)) (lf 1153058410315284664) (lf 8855446047466539712540)) (node (node (lf 3288703013) (lf 6051171642093026263048) (lf 3288703013) (lf 3288703013)) (node (lf 567506335982895134) (lf 7674638258362913259556) (lf 567506335982895134) (lf 567506335982895134)) (lf 141304224751857) (lf 9298275998224501112872))) (node (node (node (lf 1171471) (lf 9371954901322555981888) (lf 1171471) (lf 1171471)) (node (lf 2023609) (lf 5903651735997144842254) (lf 2023609) (lf 2023609)) (node (lf 132506789388457) (lf 990895279497248828) (lf 132506789388457) (lf 132506789388457)) (lf 117659287601196)) (node (node (lf 121506840682651) (lf 936847137911209992) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523341883) (lf 999877189984567310) (lf 8523341883) (lf 8523341883)) (lf 141303419314385) (lf 9371702677753190219800)) (node (node (lf 99517413531813) (lf 999897535378866224) (lf 99517413531813) (lf 99517413531813)) (node (lf 134155184283858) (lf 8117306070738196004896) (lf 134155184283858) (lf 134155184283858)) (lf 70926889492541) (lf 8264916056523206393896)) (node (node (lf 130304812884133) (lf 8117261021547782684680) (lf 130304812884133) (lf 130304812884133)) (node (lf 70925010313297) (lf 891802893555384356) (lf 70925010313297) (lf 70925010313297)) (lf 3473717) (lf 9297996777246626889772))) (node (node (node (lf 3489857554) (lf 1080989268317175908) (lf 3489857554) (lf 3489857554)) (node (lf 8120639529) (lf 8191075022739054264334) (lf 8120639529) (lf 8120639529)) (node (lf 1941613) (lf 8560280150977884684358) (lf 1941613) (lf 1941613)) (lf 139649654702126)) (node (node (lf 105014166282395) (lf 936847138313863182) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557171377) (lf 6493992588950267789338) (lf 106115557171377) (lf 106115557171377)) (lf 2056419) (lf 963880281621315608)) (node (node (lf 57727649128485) (lf 990900781685899334) (lf 57727649128485) (lf 57727649128485)) (node (lf 8120885273) (lf 8117414157129253093408) (lf 8120885273) (lf 8120885273)) (lf 9335178535360133824700) (lf 8264952085320225423400)) (node (node (lf 96768768655502) (lf 6493992579054663139336) (lf 96768768655502) (lf 96768768655502)) (node (lf 1013431976714698912) (lf 1153011673151160356) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3449251) (lf 9297969756748374245422))))))
set_option maxRecDepth 524288 in
private def p23446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36a66d48bcb01b62c7c03881431b5630fc6d68daf867a2ac26d6cda91796050c06d8b1f00e200740034dab8046001a6d4c5430c15369e1c680b29b4b008c6b647b9870e0e7204fc09f0f71368e1c38d869b4300946b64d9f8032074c02a4d9d8336011a6cdc417091936661b086ae9b2f355c5e54d9180e2033c059460b98a63644558860b020e313c07e8b1f1b270e346ca4d918c1636446c98c531b2b11dc1994d9387160e1c58f8101189d36466268d55144e007430580f100c103fe07f80c11b1f0a8c2a78d8d8a0213cc1b283b09b1703a402d4d8988ee35c2007c00f0091361e1e2839c9af700bc0094d5d80e2355e0a180068e0b0dbc1c1460b98a6315423a8705189a182c5588333070e3572382cc5318aa11d407487051a0e355c25b8019179635e620b84888c1731543058c53096e300c2598c57060e35e423a8d7b02760fd46278c51870e0cca305cc5518a2300c30580c51aee346c513460b8c1631546288c0303da017c0ff86268c17314c3058c549b0b0e2c6c1c475066536060f98d7d828606d2628cc5308ea35e46be8ce918a2314c24584890aba105c62b8bcb1aff0c1c27081d3032e08d26bdcc530c1711d46bd8d788bc7178c3054d7d837a016c6bdc0db1ae22c7a6bccc4d1aaa289c6bb87049aaf06f40e6805d00322f2a382c0e918a6300c6ab84b318ae0fec3824d77803a33826bac1a1046535ce2458331073d35c61c583329adf0e2c6964d6d885e0c6a6b5c36f0bd135a600e80608e0b0c1c09d4605803a07cc0314603803a018a2ffc1e900c917e62a882ef054517de0f688c88be703e42f985ed80020182256c47503da12b22f4c025063116260f488c88b0f007429cc1e900c514b61c08704886b14b421a45298a5214e2295c52b0b11092e2958586832311140c84237846e092a2a7c23f0a9d17662f485d88bc717fc2f142558bfe09521c9c5ed072517d630285f48bd7181430144ef8bf213ba2f1c5f709dd0e4e2f5839284ab178c12a45e18bc20952679c0db00ad0a76297829c88c70d6c67942918522118a677c52f19dd0da6297836882ef14cc0bb458b8a62162a152c23f0549164e29885928b1b14c42c645418a5e150229ec52f0a7916462988590887714cc21d443f8a6610fa21bc533086d0dc629a837086f314d41bc43738a6a0dca1bbc53506ed10e627e84389acf11dc6744d658132358e00e80389aaf355c6294d618b0a12b26afc36f1abb0cfc627414b829601ea6abc0e91aad356e1b783189aaf341c02d80191aad356601c8061012203c409c4d57837a2f2c20b8cce9aab03a468d4051813200e2027c04f001201420b7c565073d05a60b7800d02d1354e08482729aa3001405b4d4f800600da6a6c1a304e5352e124808088e711cc2388407087d25ce4b8897304e535260118d429a8f1efc3d685a10f81351612c81fc9a7f0b9c69f81149a87026c01c4d4187c60e7a69fc25d061104a604d81288beb17d42774d058aca341269dcd3b016d34f614c8b409a7700140dc4d3986c21aaa69bc3dd073933e60438cf89a6b0a2c1848269014d1d5608780f507a21d52699c269061121561d288549a63061401f4d2f812e01f2696c071016d34ae04c803e854708fc1514d29805200540254d27812a3496038807c9a4701c4690c299016d347e0e1848a9a3b01c403d4199802e027c0cc80508a9f153c1514d1b802a015a68cc2f70435345e3c682a90f09345614583089a270f241cf4d1180ae016c00c81e48bdf17bc2ff860a86eb14d41ba4d0f87ce0d32686c299036d342e28f85789a130f941a64d0781d2015a682c1cf0915340e207841317f910e6131850708713406122816a99ff090c120801299fb0f641f38ba087b70f6c67e83cd07b232ca67ec3db19320f1465043db879e0f941ed8c9099f7002c02e4cf98096012414780a499ef040c082827299eb0f841a64cf3811a0dca2c7c5310b1d33c612e8259022d23361f783ae8a7f14bc29f45158a5e145214ec2930a2908e611c829c8c13096405246078c12181a465c52f052214f22f9c38d01f202ca2f8c2690621179609b830e8bbb15dc1d745d78c121792231c52f08c614f22eac4d1099212fc653454d8a6215342c545d18be2175a128c23d04a115f6249816a822715f42fe410f821e09a408945818ba217cc277457d8c0a1772179c5ff0ba9093e29882f30b21080611e824e83ff07fc133820088570004124807e849b08f412644258b0213cc2be43138e361dec1588786854308fc15040ab884a13d421540a381560974051430f8626096418747958f361e542d0879690cb0a3c054826d0355176e43288cb0b3a23322a1c1e109ef006402c443d84ce0c2a1b4c28d0a8507d60fa82550bb617fc2f1436186c213dc1b441af83a601620bbc177087906a60d4825b035d33b6676870e99df0a4c2a14ced8e0e1c161bd870499d71314674c40f0911339e0c1803a99cb0a240d24ce386720812670c1ed00c5337e2b2848c99bb05f466dc0230075336623c81eb0369145628a853e99af05fc66ac41302ad334e0d0804a99a312dc2444ccf88ee1222666c1e7095e08ba665c1950095232601280628fcf066c02547bd885e1f9a3dcc09d04e5110e14581330149067e0cf88c908a21ee20cfc443088e1ef20c8c443111105860cf819104e505760ae81610025) (q (ReplayFast.packedGroup 6 0x11dc29c8c6f1b923032745c387077906de02f81b700c13a266aa8d6514650dc61fc835286af0d5c1b84e8788ea12c42444e8589860d1a741c015064a3a0c0278e8500913a0e1928c71002a346c19c8abd1d060684271804b06a6006c0f98135066e019c5c480f718cd3a1600d8339157a31c40d08ce118193a0e192833918e2303455e81ed1d0307fc3374515837a36ea089c515022607ba2a3c5470ad139fe13f8528876b0b7c1da4d5185d607ea28ac50f046d08062908200851b170414685148baf175c11c452b8a8a14aa0dbcabd01f2319a0d9c1b703660cc46a84e7d8ae60eba1dac54b076a14aa28dc2e706190a1e143851b040139ee0a181549cf3079c1194e778ae2127a73ac2eb054139ce2bb849e9ce3050c0ac4e6f86c21a9a736c2cd061d39ae00a8e4c9cd303b472d4e6781c60172732c4af068d398e1ec83489cc3012423480469cbf050c66c40318062004a72dc0191cb5397600c81dd00b1396e0ee805c8f3f11e43cf4e59850a093272bc0951c75049e04b81269cab00bc025412d8052346c096806a9ca711e46b840b7871602da358c50109e60d9221bc36f0d61101e203843699ef02441e1813c833b07cc337418f805206740c78cf700d5394607381d700a902de14c80d1016d03ee03a80fb0179393e141824c9c9b039c02a4e4b878e0d2a724c32f066a0cb2723c4b506910d36267834c9c8b072414c80b7000a3832721c4170286071c23b81591c1a123412282950aa60b6a720c1e300b502ce1c580cb016505be06b83cb070e05ba1f2c3e50689339e00e8ce69c7f008c18d4e3d883e126a71dc17d007d38e62b8849a83eb07d40dc4e3781c60eb271ac335066e0de235ec2490d7938ce1348259015138c6194869e9bb700246ed47818492104c0c187809c5f13041a34dd79bae02f2716c3e7068938ae1ea83449c53025c30d46898492104c3444d6981f235a23f0c36f10e11f7e3ef8a95081e2a5a3efc413082e2b8a3eec0ed00b90dce1ba833b06e51f661b9852c8fa309244994667847e08f4333408981121f843ec82a90fbd022604487dd05661f42044c2ad05761f3a042c089010a004a47ec01d004623f2713c8f7003a235a333c0eb060a15cc16c4661811a004a32fc6610cbe0dec3334ced84ae150250ac02500cd212616182b1109122761e6834a911b06140bf8a0c83df143c0f747a380e2352a3d0c025003a2852296cced0a5a224c1be889c8a5b14b41bf888c88a31e84228887f08a62222228c45108aa22023d0c7a10f46113c3ce4e25899e0d1a711c4cb069138862b283a29c3f0e2c0658d369c3b009418d4e1b802a37c270cc585077d385e0768e1583ae016a709c0df017938462b283a09b230e2c6c84de386de378a07fc0ff0179383e1e683449c1b11dc0dc4e0b80460c62704c3d90689162e2c8858b04b213cc29f479f83d606da223c4470f461e7c222879c888f111c229844d10f9111e44384471101381e26583469a270e1c6894e0589720d1a701c3df1c0312f41a14dfb878e1ee26fac397090d177e071805a835f00640d745d18ba2177a6f5c0e91b9137a618c837d00f93406680807e9bcb026403e4daf860e08d26afc3e106892c7e0a18156944f07a46708003163d02b66af8a27002a02b406280569abf357c6fa4d97804601420b2c52502c900ee0ab80030075314e0e68dea989f070c6f241f585ba07d2626c179045d30fe23b81c30911300e012806082cb05941004bcb83fe1ca25bec1ed00c92c7e23b81c303692ac60f48477036923260608daf0179173e0cd816a815b02b461f85cf16fa2c7c4648c4d1bc20cec62748c99bf60bce00a8df2848f00140da40ad9bf600542e78b7d163e02b4558833f189e37846f98c4c83df09e4294418b83e62322056c025163e02b46fd801500ae038c626831b03161624601418b802a01640de8035040e365c6f881af000a314c5e58477082e37a40da81590912055c2f381ef048e112c179818a963f173c5be8dfd163d37fe13681fc9b2f00540d78d969bfb01c46974dfb8b9e2df45138df9812a37de03e80010071369e0388da69beb2ac42e7860b16f937ce07180568acf17ac2b34df183b601626f7c1f300cd37b6078806499f333e40244dd9803a37626f5c41719a311d46684de9828611dc0dc81b506660b741c482389a9b064c6a64de7871a0cca6f2c47719d5378e1c680f507790d6e1ad83749bc30f2c3dc4ddf800201f26d3c0f51b4d052e0a580069bbb11e40da4d538216354a6edc01102d5376607b80609baf0bb41514dd581e601826e9c475094e12226e8c1f300c936be176854e8c1b02543064c558306336a305c09b1ac5173e2e78c3f1b5e182c62a8dcb179637246018d1b144e373e0be8dcd803a00ea2e7cc550c16346c51380231b962f2c6e485cf1805372e0f0801900b937260ed805a9b73146c6dc4d9d802e36726e1c36f1b85371e07c80648b8b171424c4dc587f60eba6e1c42f062d370629282509b7f040405e4dbd89b615bc24f4dbb88f236026afc33d1abd36e6143853e9b6711e41994d5f987e008c6af83189b5303e40304c558c1636a42a18bcb002a01640a181db180636cc66c8c549b6f15bc24c4db580e236aa2e7c17d013200f22a8c5930b9d0bbe17785510b2536ce0de8da91b63005402c4da99b52289a6d6c4d7084d) (ReplayFast.packedGroup 6 0x6ca08dce07023519ce0528d9c823738bc4d940bb8176046c60f8c2108ea0cfc60d8de716220bcc6288c18828b0ef4607411b8176046c0a2867299373b4c5f44673802a346c19f805903ca03847698eca828b326c0148d9d1a8a326c0cd8d29064600a46ce806b067e021c1bb8145173a2e5c5c5836f03d619ca0a2ce5d015a0bdc00a8c9b005236740358087067e346c0a28cff0c1237fa753c38d1c8937fe043827302220a2c17983610d29326e7538dff067e39740568c4f19363be45ea82f308ad05161368267028a3ae277ccca51d862cea6ffcc4f1bfe12dc6524ea7989e2e626ffcec9189e2f9222bcc4f19250ef61e882cf86de082604b838282ef10bc20784b708ea122422b82090955046e05d833d173631e419f8c9d07a20dbc0bb8c95070e37841c1811b077905de1798e99167902ee014833d002a05dc16780bb16d637fc5ab8efd01220cfc77f8b709bff005420b8b77096a11d46a9c4890e0b06f402c419381e2364205dc2cf0176064c048833f1bfe132c75e8475113a2eba0d1c4751d79064e0148015008e012419381a308d6064c05d84cb059e3bc46a98705067e0ddc1ff83610a59354e00a802900d603c467f8d531df137fe5ad8eff16c102ee167801500523bf405d8d459a8a0294382c2691bfd02ee00a80291a3601ac19f808700b206f405280870122005412c811105e602ec009814119b22e4c5d78ea70e093bfe1e687049dfb01246ce83269df7105c0ab4ef99de211dc75e8aeb1b222d7a76cc1eb0cf52d8e20b840f16c534861c68d20859f0cfc68784b5059e024476c8c33182e0f9c3824ef781aa0e8a77ace991639351612d8d449dcf0aec0894bc7882e3b8a167ced9002a00a4023804902f20c9c6ce82cf096a0cfc02c8c33178e305c0de84171dce055a167c0291b3a0cfc00a8059037a0b3a1a5c23d048205aa167c2cf082e122423a834b18650b3e1a58bc282bf057c14182cf049905de19e802902ee3bd45c8833f175a0f341b78705012236747788ba5070e0c5c1dd8343094a2eda77ac33f1dea38ac6184ef5867e38bc7158cc09de73a6458c4ef1802a346c02c80ed03c905de0bb8c8b182a133c2758ef082ef13ac7798c37187612e421783271a5205dc4424ef389d63b74778c3270d453bbe11e824109f2141c210816a9ddb09b412d80a49dd710bc75d4cf9864e33e2774c1e71af93b9e0018d5a9dcb021c1394d19839e34626bec477038e35f2771c47509113b861c580d11c8930e626184b518713b7e261889c9dbb13042678cc496a73a645a94edb87aa33f276cc4cb1a1d3b5e2618d0e9dab070468c4ebb88f23aea769c4171da3073423b8ed1187d349e0658d269da32c7c1078d7c9d9f0e2c766c0cb073901d6043807501793b2e5f18b031b4e2d72764c4771d793b1e07183b09d8b034c0954ec383823b0614c879e9d7f038c05f4ebd882e07342444ebb83d612aa75cc1110176004a75bcda7166d3ad611e824102d93ace5f08bd517c53ac65f08ddd192d3abe0fc810500d53ab61c5838713c13aae180830706d13aa60ec857709352ec61e383df17613a9e5d383c7175d3a962098b1e9d470c9c0254e7383b239ca6eec1431bb93a861c38db29d2f135c71e4e9387160e1c59c40b5871a03d405a4e91847a08fc16d4e83848608fc0604cb387aa0fac6594da98a460d921a5c3d5069535be27984ff084d335e25e834699a715dc07588cc8d73161435c44ad896e12b213cc32519a5044e13c81128a6b033c6b744638a6a118a148c5170521332e26b849c98e30fac1a24a33805e0c845194c6f88f206e2635c0df075d086e17e821a98cf0b941014c618336013a62bc01500a9312e0118038869312e41a44bd581aa3782058c071066606ec058807c9713040406e80bc9653078c02c4a33802e332a237c53f09ea145c21f846e8d5b0a4c29f43b3885e115a1b4c1b71466346c06283b3165237f40db8a3317aa315c1d98b2900e2346c0628e83002a2e247498c6106c20e2c6c8807d073a03c40488381078604f41b486ac97ab06dc5198015068a38b474983d918c12af61d2869e8c6707b46e343b38c66036c5c483b3015a038c6af8c60876718cc0718c6117aa31bc06d8b89018a0ecc55e81b7146636c474181bd18d60cd462583dd012e103c70e8385073a11241988488981b10bc0f9881697ab2f546258c0d066a315a606c6331d220d125eac3b3157a00940db8a331c3614e46064633836e346c51943b3836e28cc68d81b7146600546798b89067e319c06280e31bc231820dbc1b71aca2af20dbc1b718c20ce475041b79d2e2e2407481b7157a0ecc19c8c568c4b104c32743b39b5231bc74b8b8901d2372c5ea8d8b028606f46f58c0d02fa335c1d98c6b0c5e18942348633098231c26d4cda9015a0d1c25a8c709d4302b474d833f18cd3a7e1e183449b533a5c5c48339066e2af4633801d036e036c6d48b289d3b00746ac4e9b878e0d121cfc387073d3a660638dfc9d2f38b462b83390c162af26d3c0c71b4d3a5604a80d51bed3a4e6838b889d23038c06d8c6107c22e22747c4b5068d31360f38c4c9d1b008c6ad4e89813237da1d9c17d028606fc0aa8079007d06de08c8b8900ae346c005801914662f5400e8e890286318400381b700e2319c6df8b28836f0e1c00e83b3036e2ca45c4833301b6))) (q (ReplayFast.packedGroup 6 0x4fa783c2590409344e2b08d1281eb03d45334e3983b238e2782c2e3046511be1a9847107ee11bc2394f03946e35ac5294f0195823a3456e4e199b9a31343014ccd803a37341a3806302f233326dcc38d01f2386228bc293014905ae6dc853f0a2e05aa77fcd6b1dfb0cdc5d5452f87e20d4a238c5330a5e11c2181c3030469395611e824102cd0c861908e5496ff2dfc6288b809df3050c7064ee38b2e044a6bac30709c235d24b0c36f12c122be194865a90c30f4c1a145b9915e230c2dc886091d70044006804891d323ac47482729dab154c7624ecb88ea12cc2434ec587f20eba760c4750962121a726c4771c9a12bc2444eb986a2139a745cd6514013a2651c8d6b14a939e61c38a2a9c9b35f46528b1e9beb105c247411b8966046a6d9c4171a9b12cc7714d41827e021c09d4d3789ca34121a4c475069237d46c14d2988ea12d42454d0587fa0d4a680c3231ca932960bc8e78993701c46904c7784b6029a625c55d1a81039607283ae92bb12d477149539736105c5ae439f87960e7a3f3c02902511f6e23a84b119d11d4e06f80be8bcf0e1c70844c598ee2e646a48a3e88f709243ed4435896e1314652421b8992086a1c1c07300e2312a094c0170fcd024e00c8952804f009c049812903462cf45888b3f08ea12dc75e8b030032341c4a98b37028202b20d1c1a319e504a6013838300320cfc21a8129193611d425b8ebd1bce2f8a21ac383067e00540138a41193a0cf47468c788707024c0138d070bce0e0c21a838b08f6360c64d43838126179c6838027070630646c28c208707009c0498953015a179c6838753071603441c14753992e073c76045ef9da62f822f3c0931a0e009c64a838b1b66329a255c1c1036511f604c80cf00f911ee6c18c20886b2f8464b8c5318310e0e72280ac8253306c0948c20828312dc23a8d04815f11d425540278126009c1c1847d015e00640d1833f086a0f342f38d8b0282227425a847a8bcf06f46c98b1b15fe155e25a8bc684970924083c0cd010102be1c1847d19e6341c1258d0719e60e0c23e8035020e0cf41948557006a0ca46158b1308ea02ba2abc3d906c221cc1fa8343098e044458e40af86c202640388753066602bc03e447d9c0e0e0e23e833f186202641e6838306de0cf460a447d88fa006419f8e0f12ba2fd223ece0f1a0e382419f8cae88f7044458d4435978630cc58a8417096a11d42448d85037a362c6124317878e04420d1c00b01fa036c05e41118716033c1ce40278126009c08881a3144212d419f889d1435068e013811109960c5c00c833f113a068a18bc027099604446798d07067e22742f34111867e00546aa8cf30222092e0a08e9b162a36146194141984a2c4c6158129871a360a088c1291a12355419f84cb002a33cc6588b4308ea3af45f681110122155c0cd81eb00e230fc058840902823402013c02714b2287c260833f113a294a013c33f1aaa009c61d8c311d4230a2013cd55067e34a469b83c70686134426084cf004e0cf4646402786de0e1c6288d5b062e0eec745847b08fa009c17084350bde092a69bccc10982398a694ccaf1972130444e4d09899622724abc09f1a9a011a4a9c1dd1c99068e50481a314a9179e52a89e11b0a291a2abcc4f19590b7620981bf163d09ae2638d0884ab0e1c6ca4239896a22720bdc4d11a1104a62658e62822300a400b833d1df902ee17281fc812702ec13581111a52307c5b68d37177e105c0948c19012607440a5c56508ee1232049c41712a6255c6938477038e050c58f8d7d091a06e40bd818105ba155c11c85e704aa01bc049801f01aa052a094cc1f177e105c19f8c1b1b4e2c4409480ad1bef074404a8d738492034c6b981588253038c20b8477038e050c24681b902b2154c14a8245075e3afc16c83c301e20bd40944d1d819202541248d1c9a6f34a45b681111a6e3a5460c4d379a522db469b81109a53044419f8d29173635145cb8df7172a0ffc1e280a306c202643834df7973639a405681cf1cd202b404c80511bee000c0008e0d056201fa6ffc47518a134ae17c8b9e9a530cfc0888d29007634ac6a4833d17ad34ae0518d2a9a53327404d83d117aa32544b580ad1cd234a26b9c00500f5353e6a781569a8b3b4c5ae4d2b813634dc1b08d2b03ba070c3754d379cd234ae49a80ac8077105c0e6817d007534a671d8be68223290450b8a43096e27cc6958a3b07ba34a4088838b015a277407080a306c2025c06a86c29a5711d425b8ebd140a39a44a780ac9a53035469b496b85ee025c76242e985d21642135c0bb04d625ac7168d1f9d1e2dda625c39309dd263e2618ce892d709ac7168b74877f03d41c683be816b032414c80b484d7381c1354967819a3a224aec17d1a550d367048ba484d70d34135833d12b9258604c838292bb2e441a28c4b06fa382a1a6c26b012a0f9c6878051126a0d34268800100fe0e1401f817d0225256623b8d1e929f07ac76a493581a637e2492c0011a5d19ce74c8b2484d738b4135426f9c5e27f2135ce0713f5046e23a848a8223073c2b280d71ae502ee05d8111132e256408d8ed31279046e4ac899704be09c40148c4f0ce6263a088c0bb002a046c4b3896b096a11d40888935082e354a088c26f04d607f4492826b04e200a4035833f1cba2584088894f02de0bcc4ae41b38532) (q (ReplayFast.packedGroup 6 0xa6c57580711ae22d7c70b8b591a420cfc5b0429b81c60cfc5af8ea116c10a1e2b28d28821306bc0378087021207e4143835d062a021c1958e05010e103414d8a4917aa0cfc528429b9c2e0a6c516440d837a076c0eb8a57145e104c738435d810e3814505429b838a196a143c095131d04b60708e408213352403781f9021206bc14d812d01aa0f8477b8e0319ea04442a9839d01aa0cc4043835d17aa050c14381b5037a0714206841b093e279220dc0e1067e3904529440d810e0cfc5154287894e249418d412d80de06bc08481f91a920a6c0438a4b1a16076c26b8087149e04b40e28e77145104b60438a4f03b6135c0a181af062a0a1c514812d04920ca43e9429b810e281c5ea833f141104260fc810900de021c14d805b03b6103220cce9913c9103619f87f114a50d7626b84e114b50a6e08481af00de0d1c0718e17062a021c257812d04e20a6c1a4ce9913b10a6e18a8249010e0ca43424297838a195a138ce9913a907e6747806e82130254043898e80df06bc14d810900de0a5a084c1af16ba24ac084406f835e07e41a4806e84bf075c72141f9835e0a6c04a81f9010e135c1ae81090a6609c412f84f109f614c405083670e161c4c252870c86bb0cfc75941f9835e07e414dc087140a238408441f9835e0d2403781db00b606bc1a4806f012a076c02c800b1c2e0a6c26b80231996127c20d841d0ad60ea4705803d06d605e41ae822f046a07e4186825f04ae142a14dc1db1b7901be0d78be7132e01ba14bc315010e369426242879c723c54204817902ad09d62b7849a825b0944292828704a20934141846d09ea096c21f4109869201be0378109067e3c4a084c06f021204b40ed805b04ea038414b80231ab90a5e59b8bd5067e2ce213ac0c5015a02540f8c249010504b664a8bd51e2d01be70b80ad00de2e6c0ed81c500b6038c4a98af280df385c0568109004635b403781db00b6038c68e80231ada2cec12484d7038a2682037ce17015a26444c98995194602541248143038a04b40ac8071083210340378b3c8213021c52081db08f2016c0848a3b18a20cfc51e41099c2e038c05689dd013f07144a9407380e2001a037c249038a027c6ee8295052e0a6c0f8808700da01cc03780c30bea042408585e102c209d40c0824d01421b3a4d0c14302aa31346ee498f862a028c4abc3290c31254e14c809e81970e2c0658c4a9293157476546c183ae038402d434986920ce4360494381b23882360c47f010e27cc5ae89530d81247620b8df68e0b159477b434986720d22360cd7d038e374c71f4349862a021c19480a3012e3a6437e83611c2e02b406986c10106038c1248b02859f148412842399caa075477741f7874e127a0c7c495075d04b6069824900f5022e0458376813f050c637409d819a348a043c1af010e027c04e833917d10276043809f1c362ff410e8477002a251c4a48029131e2fec0d0818f008e2d9c04e812d1d5e07dc4ab421d802a1c120c7c087013e00540d08d0117be0f9c167833f17ed027e0d78e1b010e063c19f8d5503460ce410e809f04722f847508be2847312d411c8bf317da103c1a4409f9c36021c0c7833f1aaa068c19c821d08ea00540148eaf0342011c09681f7013e08e46f38b02813f25044a1809e843b2f9c5fa8b09062e2fba0c7c339010e063c0d78b5d043a3a64581421d867e0bcc759418f810e08740d7833f096a063a10ec087035e386c5b2821d067e2fd210ecbd51b4e2fbc1798b08831f0d0c44e83e716c102c674c8b08810f386c0148087067e35540d183390162063c20b8d7d038e079c7268d1b025e01aa0c7cca71972330418b8b548163021c00a8e510162105c0e385571ce202b2058c0b1043a021c0d18d550052005470d8d1b067a01ac062812f1d4633fc0c789a119ee2472058c0870346005472880291c3606840238091025a079c23c81431bba02c40e28b24810f0ce47908417010e050c23b8d7d038e2c7c0ac81e7091205e412484af015a075c1174087810e3c8467c801500b206f40eb8417028611dc0ac898f049231a2043cf211dd2068423b80869e4333e400a8e1b176e329c0a18f21198a104c02c81bd03ae05641248c6c9e43005470d81a11a0232341f382cf067e330267cc33919f1354e5d68dfb174933e600a8f2119f2087600a8029067a0c9c02c821d009533e6014833d19f201aa043c417002a00a40238087095e354a790cf2103ce005470080589e43005401481a1008e024468d8087018a138402c81d70106092478d80ac9e3f071c2444e01837a3772125c071049522ae03888a9819a34823d4c7a9115211544554de3802e3952685c3eb1c010ece20983b28fe30f9c16747ef9cb2013a3b0c7ef0ec211343f8415b8826056a4dbc3d11bc526ce66b89b684e726c44d982728d63342c35883ac9e3b09240ac4f1b99ae0da278cc30707f604fa78bc33f19393c560ec8f149ce309247384f1589b60c0a072c57701c932ce1f08cb287c70f8c6484f13972a2e5c7508b9c994332845ea8c989a170eb468583ae810f00a40358233010e3c4614580a49b2314142134d43866206e2354c3610d5117b600e8d4316c902ce07985ed016533de6c88071022203c467b807c9e1f054432b4f0d80ee0d92785c0990df93c1e12d8f069e1315cc0724ded83e637b214ec29d051a) (ReplayFast.packedGroup 6 0xce45f2465b8c96383c5f946598ade37122f3c0d90bcd19460f187dc8c97192c19f8a948c972fec0f9847900c6000c00e8a0b002a01640de81b48c9312dc68c46438202384a306c5650392122a2e8c0e11cb5151e0df8e5e89eb16b47734237846e17440c442d184da31da108c6510c960844322429b853214d20fdc0e71b95018603081fb0a0e13e42a1829b084e150c26b8547002637240ed8deb09ea039c168833f1c321832168c2d1127e3a6c4a042d18c923a6c4ba82d11231151e00980db1b910a6e0ed829a85b708fc12182da8537150c14d80131b9237ac07380db0a8e190c49f8e531219190e11e864304c6098412b826508f207144888d7112e5190e3218f0f0cc5151e4bd891f05a2251a14dc54300260a6c27acdc91c36039c06d84f48537150c1318257006a332c0d541fb80c207ec1a38543053625a400984f90a1212f4704896d12b615bc1fd836507550a6e14d85470982251c0be833d1b9a24222a3c3410652365c12b8263034a151c32642dd82fe0b7232bc241047a00640f081668c2f039c72040318482090c01841fb83f601822e7c241047a107c2e7450b85321f3a0fdc013002a14cc2a18b2900ae036c30b81fb0c1a16242854649922e0b444b8450b8a86005428589328c2f25bc49c82d11225183630688f680c3018447680131aaa38244cf44f1810e009a030c0130c2e25942fa894500c2241c0d1891b0c9213c416ac23f047a075c16a464981ce13c6168897880c3004c30b8965003a018401c834501e202441e1813d02720c1c07484f08c2f0d0410380270b0e241a30ac0db1a35142e68d8b2901b6142a306c8fb05a223ca2a3c61712a1142e4a682d1121d13c64da83df133d0b5618082d485b7040406142d1847e08f427840138a16004a0fdc015005233fa0dbc015165104864c18589120d004e09081b705a2078c0098e0711d9004e0908013036e0b440f1866b002604840db82d103c606f412b8263040e06940a1817d040e0d041318261004e3bec0fd8615120d0b460db825704c604841038013034a141c27c8509047a0b6c46b81bf0c86195c0a8866308520b441b3865c85b706dc12b82630242081c00981a50a8e19ac16d82d10cb506de12b82630242081c00981a50c1a06dc32c89370a8f05f40df8642836f0484009860d040e098412b830904c606940db85470c9205f4335ce071289192611f823d0c8e1924154864a836f06f409080130c1a081c13082570612098c0d28659124e24dc0be814302ae192c66a840905fa25dc0db84d3093215bc74a89708cb30484009860d04ae098c10381a5047e08f432c82f7124205f432382a90c91196609080130c1a081c13082570612098c0d2823f0d1a192c14c817d1242243420d8e95127d1836103826104ae0c2413181a50a0e13e411e88d511ae236c0e582f70cb2183431b8699092e10a215cc2b90ef1196e0708921127e349c48642db84c2095c11f823d05aa0b6c2b883108027150c09082070682098c130802703f6150c0098121040e0d04013826104ae0c2429c823f047a19a4335866d0552151e70389788a7307a40f589088027006412082430026006411e824103ba059c0b6826304ae048410381ad08ca107c22f8e690036196c2a3853911e9151e35184cb0a8e267a32dc121040e0d040134637847e08f4316c6830d1a0acc34e462991de05f44a3461791ba05f449c461583d21912306c64b02a21a0a2fac50709f2090411e81d300321494210816c8bc3105c350452583a60064292456b83a613ea2a3ce9511d914ce00a841c824338b4090453183aa13ea090c12111ea142c6b288d48a4b065c72a450b802a107427c82570a1209941ba8365014a186c352837d068913ee0ca8de282430484716808711aa38244968e17124e06bc4908099085710ac02844f5847e08f446988d711b613c612482990d01131604a861a894f0254307441d8482090c6bd41219d3e048220dc0e31d05103604b8614824714442a34121881a253413082570612248c11f823d0242256c1f086910d0e0aa434b412184c2095c2068309129a248c069841b0482099411f823d0486038c20e86810d221a343e881210246006431b86170026043401480a0883b098412b840d0612253449180d30836038c14c890e883708fc11e862b0c520aa4316440d9246095c132840d01da3a0c68d890f11b20284063860c881b248c4ad83e109f214241b386a685ff078c02e42d181da15dc0f18e908537236426088ee83f307640cb841f1d2e0b440b441099cf228a2039c2ff0a7d01be04381af021207e403789fb08f2076c02d80731c2e03844fa8d7113a501ce4f5814313de09240e281590826129c4fc406f835e04240fc829b004611e40a1806f1c2e10340398d711d420cfc57b407380e62bd2206c0e11c820cfc5d28ea1175901be23c810903f206bc14d841b00de0714206406f883611e408481f9035e0a6c0378249081b0cfc5bf406f883601bc0d7810903f20a6c2068315010e107419587d304a2149c3f2441d8536103420e84a789ae268220ecba51c062ee427089a0883701bc0d7810903f20a6c0a1840d010e016c071841b038a36d4577441b862a22ba206c1bd03b6075c5c2895315f60cfc5c2835d174a03646a9435d81c637cc00580bd01820bb46c7429b96ca11e40ed805b018a)))) (q (q (ReplayFast.packedGroup 6 0x8f416f877b0f0e1e5c0f785fd0bd6048c1ca83630f250b7e2ca823d060a16f42e588710c8e08fc329851103de17ec2fe86070bd60b7c3ad878f0f120b342a28719073215a216fc12301aa0e04166876705be1d7a1c0c71f0e460b7e1e582df0a550b4e0568595047e08f41d482d3060a16f42e188710f821e343c287650f7e152c16f82cd03de1c842fd80c70bad0b4e1d480ad0b2a08fc11e875d0ef61e1c3cc87970ae60b4c2dd81ef13121c6c3cd85fb019e152c16f85d6856325cc1c082b10753171c2df8798856325cc3b884eb07020a9c220850309f208fc11e812f06261e642bf83a90f2504be153859504c2095c11f823d0b7a170c2e583090f821e343c287bf0f5a0ac40f787210bf604bc30383b50e8d0e06153826104ae26442e385cb061208fc11e86d10ef21dfc3c182b50e2e0e0409986ce8da30acc16187890f161c6409983810da1264611f823d0ef60acc3c34771933225cc26987711319263e11f823d1a2e25e611f823d055a0aec3bc477189a610e427c826304c2095c0f581fd0eb21dc4249876f088a15043b9497384c6098412b84ed08fe01844cc8955133607f40f585470eb224ec0ef830b015a0be43b5464f882e193a4b8c409187d231e00b8eee918b01844aa457d88fe0184120823d02f205fc49d80170afa059a461c91304c6098412b826511d205fc46b48ad80320d2a349c0e703c91a2e34582a90d2518de17c863690af215c2d688ac88932dc42248b6e8f9b070c3e648c19b5a10a245fcc1f037e2f9a172c2e705ca22121f0c3e11959221e5fc8bf717da380c5f14885805201aa0c4c27f02e20622224c3cb078e2db221dc4410876111a0c8c19108911f3625b81eb0f9922061e68cfc8e93036405645ab8b560da22cdc06f13e1113e2d085ab118d06460c88887089e2212224c88110fa112443f4453918a230c2cd88ac833f114c0cf88c10e9222fa4b7c4b5196d0b8e17182a2863b0c741ba473d8aca036439e496d8032015a34fc69f12da25c4600496d867a1a7c4b98a128d3f1a7c5b48d55180a25bc54e833f034625b4343496f8d3e2da400a896f19e62c340388d55180a346c0628111066a01f4600837d0bd112061c383c718a20e6c2408e4a92df02b434f8b691aaa3824602469f92de2a7419c869e92df25bc34f4977866e1a1a4bac0970d8525be19b896f0d0d25ce6b28a9c92e3365c509496f81ee01940f98c0a92db19ac58648bd895e359a3dbc0f716f91ec651883390f6201bc19e8a248f631ec40118a3108f20ccc6f5833f02111ec619c80ad035e28040e3855714611ebe0678cf68acf159c2fe474d969a03dc537474b96c625b45d9474988961eca22ac1f308a9129607b80f3169511563a68749094a1d2a229c45508a61ec422287b688a7114c22688bc88ab1154224844f0f5d25b6207841316c90bae15082eb1e09099e1338259034924b60c18ea492570e2c3524929828636aa387c70d0dae11543874925838e36ea093c0f7024d246e48d8a23124a359455649259236288c4928b7901320ce401381a30c2e2c741b4892780e2033403e4925867238b4611491b924a246c6aa8c2c924b246c6168b7905e63bd248dc925123630d2492c3371c12308a490c071022200946f4491b97aa2de41c38da301b20da419984770c2e30f248cc0251ab90d661ac80c0850703443d1415b8492056a100c2830401245e12d826d0151244e0be81850c95169e20b864a8b07160c2d341238566048a488c11900dd10d6265843491e7132c76e48e1899630e2457c1191db521ee1f08bb085ab039c16a47e78a8617d22e7c0170b9d0d6e19287e6811b02341ad4871802624a2435c06113251fc66ef80368f9f07b43384673866e35ac34340238f9e2ae433980ad0046302419a8c6d0bee311a23ec07108f91f4e75086868047008c5178087157206bc6d88bd1037a36ec6364385812e0e12011c673004602b23e7c673067202b2352c3d907391a662fc83c08ce70d1434c867315711a6663684790fe22c946f388708ce70d1c25787d3145e00741e183410f9e19cc5c28d590d4a03a4183869918b919ce33987f190d61fc2438c33f0d0d21ae74f87d3145e068c55c801d01b635623e9c7d30fe338b45c247d39aaa382462e47cf9812009c2c38ab880470cd46238023066e356c343470b8a8613c234fce2d01591a661ef83688d0f1a7c60386990d0e02b43858e2d17011c2e34380ad1c1237ac62c46998d0e02b46318699096a3192352c01d00c632946e6469f8d0e02b434c84c118c91a66343834701591a1e3438339066a2ad463285f718851a5e17e83688d0f301c34c8c630d2e2e0470d868714551a6634c81af179d1a6634f8a2b010e1a6455a469f8d2e2e04343c60b0d0d1a5e34b8ab5035e2f3c34f8c631b92036c5908e1b00e228ac00e8d568d3f1a5c55a81af179e1a660e38dbb18c91a5e0d78bcf0346021c5908a2b00e2050c6d5833d18851a460c28dcc8d1b362c0de87da8d0f0ce455a4685864a137c68245db8aba15941b4400f8016003a008c87310e20dec43d400d80220034025413d85ca0bc409e45a78b4e176c34286868b4f167c2d3859910d51a162db85a30d091a1e2cf859710cd1a162d688ce824f0f44093466b878a044232dc3610d3d192e32d8be5066a2f743358a950c9635ac5f9466b8cb6) (q (ReplayFast.packedGroup 6 0x25fa057c10d067202ba090c44f08a502be12180af12d2048447c810d095e05c44b184df04f50a1e19a895084f7246c4b284751ac20cdc4af417192d20cd46d08950824302bc13182610406043428184f904ae135426c843912c6163448d853d04860a1a057c26304c2080c086850309f2095c13280af02e2110429c827b024209cc26c858d0a7a0a1c4dc4121815e05c429c826304c2080c158827b021a0cd409089830cae151c49c427b895e0484057817104f614e43ed82a8856310bc33c42a984c6098410182a912e207ba154c47f0882141c27c8423128e05fc208876e84f702bc0b884410242098c1308203021a140c27c825704f60aa448388d109b206142c6853d1216090c3bb834b0ee60d442d0876c855302bc0b8812104c6098410182a9030a090c32242a984f602bc0b8844104c60984101810d0a0613e412b88ef11da07b426c858d0a7a23c4143c34b06a219d433e85a10cfd09ee0578171088211fc090826304c2080c28384f904f61084456427b84f60a1c20889471c4e3382143c47f088213e42838423118614e43b7427b921205ce23a8cea815f0484086843908b213540578909120e22b414340af84c6141c21f8533021a10e426a842d095e05cc47788ed03da02ba0b9c10d024235dc21c826109aa0994131825704e6116445686290c9e251a0b8c10d04c6098412b826502e205cc26f89ad120a35dc474417382e2098c1308203021a095c0b982b909d20ac418f830b05520b0c47781ed04f50b0e27c85030af235dc16f89b88573098c130825704ca135448288e90486180a158c10d02e60d440b884af09d20c7c23382a9056223b46bb89b085630ac447784751d7a397446b42b184ca14241ba8d770cbe00ec0ee89468553234447e805084f723b4478850309f2098412b88db061615e4169417384c2098c10182430cdd05c60b8827b02e509fe27c82570a7d09ee1218261021a098c10183250cdd062668d86931b6105ce4d685470c9505c608680350242005c0f78e5509260ac4777814704c60984101850309f2095c11f823d09be1174185857902e205cc3b587f71002202c40782770a220ae20b9c23f047a09fc13d81730ffe2014418882b0552143c0c4417384f608fc11e82c31052200c3fe8173055a144411b42c3847e08f42d684f506d20ab43fa427f8ed21dcc27a877482e305c4106898f12f607b447d417184c2140c2c6823f047a05c4436883910de211c431879b04fe143415cc2b3031305cc11b417185721a740b8823f047a062441b884504ee14441598236831314340c485970bb2180473f42b9847e08f43bd87870f2e1e641598ee28563048400b81dd1ca9090e29c896903e623e2090c10d0562098c15c833504c2080c27c812109b2232c12182c3062614e41a5c8170f8e206c249844510290c4e1318261040625a447c8c0d12a1090e12b82b904c6069c0d6801702bb010c67f412184ae098c15c81ad034e005c28384f904860484021842102ba3ad20b1c31312c5048615c810d0562095c1318335034e098410182c30242058c1a5896911f2254421781f30f950d2e0b185390ca9048608682b9066a0b0c090831392d21f6c4b2412186261f6c090431384c6098412b826504e6103c35042c392c624142c4898085730ac4086850309f2098412b845f08d2137c26a82b9058625a44dc82d9061615e416fc63712f50b6600c81dd1d690b4e17c855f101d0b0e0868335021a0ac422f846909be135415c819b04c609841018265048600cc161853902ba1952161c26304ca00cc12188f903e605743e342b984c6095c19a82610a061634101826505860ae413985e1128d0ae615c8121082e23dc2c48938858725a44998965082e0ae635a867709521ada158c45b08710436732810d02f212bc4aa899903d60862143cc5311ed07be00b834a821b3994086412f80c2048e23f8026821b04bc0918999021a237c0be893b03de195c01341ef91be35dc47f410d824604bc0f7810d11fe0ac4278410d825e2664131826100be080c143898903da017c130825704ca355420d8871014a2454086809701e61b2a158c9990b9e397c49d428784c6098402f8203133204bc0f6812303de12bc27c8509047a0e5414385cf06ce24ec3e487fb0926054440f4287802a21ac23a84890812105c1a5893a83df13ac2be898c825f2554030847f09da04bc15389690a0613e428481ef050e256c2bf82ab86ce1cf2143c06100260fec6948553075d07be4aa806108fe13b40978969002607bc074895a83df0a1c030412f92aa004c34f830501ce25a44aa8061047e08f41554123847e08f44b9812312d225540098061025e1a7c18281ef05570b642a98d2883df1a7c0738012825f048c4aa806108fe13ac22089730a0613e415381ef0556256c2bf8565025d0aae4aa80e90025048e1558122825f263c1d4812f0f310aae03082ab08fe009c29c42ab80c211fc1318261004e080c32241ef847e08f40f783130b8e04bc15582b3056a1c5a155c23f047a1de41618718824712bc4cc877110d611d4091848a83df08fc11e81ef05560ae20f7c23f047a1c5c15487188247048c17a823f047a154c4bc80ad05b2039c076887109f2095c2848265014a0d8c04b86d682471dc427589730562048c23385c70f21048e22082d3015a165427c8509047e) (ReplayFast.packedGroup 6 0x22427c82570a1209941a983250a820dd41af852d008233fa018c01b11b202bc4998017011213e412b850904ca0cd41fc833712a20d4c71a895f064a33fc4b4843912c61504021842f06de1ea200dc0af1266006401a826304ca006c19c803319fd006e0578933003200c467f88f90486006c03140af829e14cc4b4816d08fe2544283814f015e06f40a384f9082e058c214816909e20c94350416d92a201844aa833912d205a60c588f8829f02bc0de8147029e2554009806108fe105c23b8345068e123419985af072e246c0f2866712b5053e14388d9066e3a344af412189f233b2057c0af08fe01844aa81430242071434f8db111b2053c096890e829f01c46d58286824302bc23f806112aa098c13081fd0672090c32a40af92ca051c28384f90852071c11e84170fae051c23b8d9b0fa2154c34f80af01da3a42057c4f90a120d7c3f44089815e04840b48965029e258c04481bd02da24cc0e4869f00320b6422f8e5482db0484057816902e225920b4c0af029e04844b1847f09aa2312090c089037e05a423f80610242053c32584d5127505a604481c3024202240df89448243150c0b68169011206f4120823d033a117c090419d811206f4120823d0032059a0b4c0af011206f41318257035a05a20b6c21d0111053e220814f02da069c0578089037a098c12b81c3033a24ca0d3c0af011206f41318257128a06760b48db1035905b60a7816d015e150c499416d829e05b4220825709f2136429e8261015e02240de826303fa36c40d68543128e252c46181eb0a6e1dca0b6c47f00c20b7a0a7c0af011205b423f8061033a053c0df8954833b02bc04481bf038a25320a7c16d0c2e110412b816d09b20984281858d015e02240de826303fa10e40a381a7047e08f418882d70922053c19c8242829f08f4185814f02a61da20b6c0af011205c40df896482d3141c27c823d084205a2057c0af09c6095c27c84e50a7a10e426e8089037a141c1318db1035e06ac211816d0c960d3c223416d82da05c60e3808882db02bc27184dd09f2141c0d78423011206f413182571b6206ac272853d04c2140c2c6843911da0c4c4d589b50306111c20987b306a21ed42d087aa815f022428184f904c6098412b8265015e05b423f84d709b6018421c89990b1a14f44cd898d127607140568e1b05aa237c0d588710142060c04a86db0dbe1b7425485a30d9a088c369416d815e0224435816d02e213e4283842310d606f4281850900260b546c5834b06ce15fc0e38937127e1594451416d90d602bc044816d02e3071c49d416d90d6004c27080af011206f40b68d8b03a224fc4a38e03129505b600982d51e3625ea057c525015e02240de850709f2090411e8421024300640b640af811206f427d847f00c20b4c4cc898d1b4a25f4197899904c6098419e88ff040a0672044c0af04e60484043808900c207540b8886b015a135c0ec8439131a08ac19587bd043d0756057808900c2048404382d304e608ac10f81d509c613746d289aa83ab08ac10f82630a0e10fc11480af01120184090808704e621ac26b81d5131a0cac3de4229854e02bc04480610242021c16982730a0e098c12b822b087e087c15c84e309ba08e44d581ab128a060c217898f0ec61eec1148990857302bc04480610242021c169827310d6135c6d2898c8473140c27c84dd09ca15e210fc08900c202bc4be84dd1305022610f80af0112138c270812104e608ac11c806f0572266c6d9893a857311fc28184f9047e155c4a58e0305aa068c49f8579126e2434074855f05320334399423992fa155c49c422b867a048210fc0af0a4a0226090833908fe04840578089043e0cf421c808704e6141c28184f904c21084195833f03a6164c1a5888310fa12a440a408988fe02bc090808704e6140c27c826304ae08fc11e817109ce0ae400987e705aa362c18381ab0afe08ac04481e71bba24da0b8c339024305c46d882c3015e138c21c833504ae13e4272853d04c2140c2c684dd04e6087c1148121120e26d44d58983085e07cc405882d0b4620a2090c0af0586138c2578239069604842a9848e824302bc16184e30472137427c850708460d2c13984e5066a0e641b182270452095c29e82610a06163413181211d7210ec1c041218b72048442b43998fb626ba11cc0af044e0b0c0b884e304710e060f9890486c702bc1138229043e0b0c0b884e30872098428184e50b1a137411c850709f2108c185834b881e169a185c25709f214f43b78809104a209c41185a3089a26ba161c1711cca09cc05788ff0ad636ec49d41719cca09cc057817109ae138c29288ff10d624ec23a8d8082e310e4057850709f2098c12b82b90a7a0b0c0a388c1035605c426e81db131a104c3b0417184c6095c1618147035613e415c853d04c2140c2c6843904e602bc25784e70616104c22387610fb60d4411481d705a626d42bc818302e10c2e5e389aa858702bc1858313058606bc3254313835e2512185c4dd05bf150c49d42d391be137447642c384e612bc23a8ce8857309cc05784e509b626343ed886a85631f6c32542a980c211d41548d790c950aa6030840f12b909ee0a182991c1909ce1398e65133108e600b823884e702bc271825704c2099413184dd04e622f44d641718f2a351c2ce85ad0b6622e2086c99d1d1a))) (q (ReplayFast.packedGroup 6 0x67e1fd8e7c833b04ec6a0819599e2029a0c8c17f076505c619284d506a505b67078b4282d3097412c811482cf11dc78f415d81b215941d08331090d054e1738114829b054c056814d179a0f640b38b5902ba346c50083d91aca044454581a31601057606d815c82cf054c056814d1abe2f320a9c14d179a054c5ac80d502c737844bb4153829a2f340a98023066e372434380db078a05760888b0082a705345e6847718a235c43438b01006333cc06d8101006105360a9814d16b1054e1ae8e99160105360a68a8b1aaa3a2a0a6c14d16b237ac0d1833f00462c046c98686829b0ce408c833d17a601bc5e4404d8bb6228a017c02f064601320a5c1cd0d3d048614481750349045e0df8b65037a13da050c0a115da045c0df8aeb0386150c57d41178242045c57c80a115da150c16e8aea82432bec08b8af90142313c5764117822e274c0908d9715e1045e08b8aeb02422bc40a6835b02950536385814b94be02842c48aec8243048408b8aeb0273005c0cd8d008243048419e8a5e8243274c00e805113a5045e57e80a11cbe2bb2050c0a1022d021604280a4815311dc30640a18152028452f8afd00de0cf457840a98152045e4e9808714be06bc5758db10a2a2bf2086c099010605343f840a981420ce452f40a18c0a2bf2047c2f11dc9022628c86ac80c7023c33040618a9a127a029c015008b0684680404381da1772020c0ed1c8100c600580bc80370f141cd40138062006c0098053008223b40ed8dc9035e0b5406d88d711b6010c46940418036014c009803109f2095c2848265047a0b54053836500820c4c011809904921bda020c4f90a12006c022836504ae09940298031014e022419b806100820d4c3ec84610065018600d804500a637ac0ed808909f20b5428183fd0af6127a029c2650062095c05480450026006c27c826304c2142411f836500a623b446a81db012e1bac37c81b119c61bca029c2650062095c05484f90a120d9404c861a808b004c030803111be21ac00d84f904ae1424132823d03b6029c2a1893b06ca0264785832f0dd61bdc0a9814d0e12119436b4043847e08f40e282490a15010600d80130062022428384f904c6095c11e81af05aa109c0d5803313560c4c3c080228067076c24e4013803600c4019825704c60994130801311d206bc0d5834b0a0e13e423f8429011214242a080a706ca11440cf831d0e1e223c1bf88a0806700c400d81af04ae004c1a5850709f211fc214850904ca029c1b280990e11004e009801b066a141c27c847f035e10a4018850904ca00cc46e88d7082e0dd41b2888f06de0cdc47340338026006c044833504c6099401880430066141c27c847f035e10a412b8509014e0d9402280530082075c04c87090e1a1214375404181320102029c08908fe140c27c826104ae385c19b805307ee14fc2c78579061a02643898583126226a46ec890a80a709942848089066a0dd427c825706a614b467f83ad08d614fc1d580530b8208d2022c26104ca0cdc16a8045083603a41fc811702710116132850906ea11fc044850309f209842bf804100c6043402283fd060e1542022c4f904ae14fc2ed837f114d010e19c8012808311fc044850309f215fc384870d09061c42009c013008602b4022847f0a0e13e402084291276105c0e3801b03ae00c443888df04ae099405080950dd9011616a801a8087004c23f8041029e24ea020c5f50035004e00d801305aa1f9c11f8477008224dc021890d053203346b8893f01d218aa021c93708fe140c27c85090836036c2bf82ab127d010600d80130fce0b5402084770112105c0a18043091235f477d84c703ce05e475582328087006c00987e705aa01040a1814a8083071c0e4893680630104018801b010e141c27c82630ad6386c299842910d610fc6d881bd008a010c25a82a8808b09841318087040a022427c8257034211b429f8d750026010e47f89251275010601880430872141c27c8041084e006c0438089008a04840c88162808b059c022815c82cf00c402184390a0e13e402084270036021c04482570a82067c0b1c9050c9607cc6be8e1b1355010e00d808904c6098427e832503420d4c19a8ce3008611ca020c01b010e0224131826109fa28cc0ca8041064a11cc1028353008708cc2e4827e806300c419b8042829f050c0e3814b882e3c72021c03100362664009856b05b6251c48f801505aa341c4bd8283134500c601880431332269c03080151a0e12044d1412f879a0e1c057c0d90739018e447889509062242021c01b066a021c48489851ad6269a018c031130a004c01883350a6625f2020c01b0a6206544634031803600c449780871ad623d2018c01b077a15ac70d8db1128226940de81d7082e050c78e86868037006c01888f88037006c0978954806300c46b288d88063006c4aa8061015e24cc01889630986005c23f80890a0e13e420784211dde057443f4031815e24cc00b801b12aa01840098241047a066c0f78167081206f46aa809312b6052c4a6401b815e24cc04485070a06098c13082650036236400b80311246107419b833912be045447c89690b26080c21f80f708a900c619a80310112140c27c826104ae1424132895100820ff41f9891b0b1e14fc4af837906be0dbc44888970b3e224a020c031003623640578933002e) (q (ReplayFast.packedGroup 6 0x113e21e816d062a048c6aa844b1c2e03a46cf8e8f06fd112e1a0844b02da0c540918d55086e10f423f83819b2e0e02225c44b089b0094028444b82da0c540918d55086e062c510443d9c5a0c54091843d02da03a46aa84371b3e372c6cb8a1e887b0c54091843702da0d0421e84490d3e112c30b8444889701c40b68d55086e112c50f89291789112e012807102da10dc669826f1aae2f0a224ce171bd6008a21ec315087a048a222c027155110f6066816d01d235541a0831508770ca431744378752381c21b816d1aaa10ec6cb89e4887710ec0b680e91b9610dc66e8e2f161510ee0b680e91b9610dc6aa89d50a8e279a21bc16d086e10e600c8d06886f081c1a08437004e10dc038816d1aaa10e44948587152d10e62c489ce886f05b421b8617067e03a46aa84391b2e01c450488a9140110e66cb85470cb205ec52e443780e205b46aa8589086e365c4df44379252151c4e84435886a30a204ec2990286350c04e44358a862f02213c24313850bfe07382fe88430054210416d862a05b416b4421965203bc02b42eb89c236ba0b6c2eb035e3824210816c85d738240b682eb1d1e2d22175ce0902da0bac74784211b2e109a216cad5010e2922213ca4d002a021c728838285d70094028834702da38242108e8500e212bc2118a070c9600540d08e5106c22f3417582990d1d108e0128d5688433a3c7038c2a82db05b40d78e09068210840138c290b122b5a210c54302db0d0418a816d06c2382471880151c36394420ecb4717de092c01143db85363aac3d7416d82da0f6c7048b1287b70f6c19f83f3154624645e043db9c12383c612416d88360f6c0b6833f1c121624534416d9c1205b21edc3db067e3824038858915ae2a4430b8d1b156603146a543db86820f6c0388589083a009c30b8d1b018a383c3438d4b17d910767078ad287b70d04088829b0f5e0f1c1ed83050d0d106e1b08341062a38c21f9c11105361ebc1ef869f060a246a1dcce8f14410ed606d8dbe8767074433143a9862a0b5a1cfcd6b195d0e6655489cf19ba2a5a1cbc9bf029e270a1afc35f15250e0e548814f15650e0601389c086ff283c0a78a3086f3053c50343759576053c54c436797e2053c62f42df81a20b7a1b1c0ed04bd0d7e0a7868686b7048c1a0834f8146026c4ab42a98552246c17d869e86570b940fe431d8a2e0902189c14d0d3d0c460eb80e118ad0c3616180228617357c09142d986ae10da16bce2d02450aa617b8696850f035c1cf4283819a0282117c87b1751077e0ef8e3c843b393c3f7415799aa112c70e4123843a08bc70b81af0246055c14189f116f62d6c70d814f17210a0e70b81af050600541798d1b1c36016405080c5037a0aa416b82870316053c5b342d785ae29ca154c0230f462d92141c9bd13de27ac16189fc845f08bc15482831a3d0b560f48dc68557383c53f42a98552005402c812305060b6453a42a98246055c4de89f113da17dc4fe42878552053210ec30b002a08746f882d5050e2e447478b92850f005414381d700b10a1e00a8df1050e062c5c381c9029e2d9c0e983610cb90a1e1a082aa843b0a1c186821c85b30b6428a8b76861b162416ac12305a90c2e091815713e226f40c589fc85b712bc25e849f0ade246a154cdbb170d0a0e2c481231c5e2a1210ec341043a0d12137c0f91805091e23c81eb038202de12380b68247055c09183410505048e1a0812302ae0aa41a0826f0e16346c0768db1037a0bcc05081e505b60c2c16c89530d3d0c2e2a38ec316b10b6e5bb82db170e050c124815908120d1c25784d11b6e2eea184c54716b50aa61a082a91c5e0cfc224834484df09bc4f642e789a636da170c4c30c950b7e23c838b053234ea16dcb670a862eda16ccb750a862d5a16bc14f14ed0b567048a7c85a7075c3ee42c3838a36ea15cc1c51ce10aae5db806f03162a0a154ce09174d0a4623b81c909110a262af895883eb050c0e3847703ea35f20abcd97045e2e4c0ab8d6514f10a1e7048b8c845f08bc5ad8b6b0a8e2e4a117c1af0a862e447038b6a82af0d04037828908f2055c5c784b9045e2d6c2a18ce9172108be1a0806f02ae2e3c144892c82af0a241a0806f050e0aa41a0806f02ae2e442ab829082af150c26b8b5b045e050c0bc8157081200ca144c34100de11e414442a9868201bc23c81e705123774148c1af16b50a260d78b5b038e07145c88b7b1c2e39040708b8d1ae20282143c1d303b62d6c2ab8b908507021c2cd89fc84ff11e40f58d6084fb2144426837b109509de11f8c66829707440a542758502093212ec25d1a6509ce07082fe82a309dc0a842658a1a09f42b3852884c70b841dc852a84c30a645884117839e045a12dc25b183a10d4651425b91e6238461b425783d607cc550425385362c420cfc417183d03ae075819e8487021c3d8423b84760e0a120c47108e5063607c80a0830f06341298186847f096c21e423d849239ea11cc52704a108de69e8535168108ae23a834b091108a60738056844b09742f84223820202fa110c3cf0689087e1d388c8811f0a3c047421785ea12bc10b8210843b2dbc1ec8b6c824308840904133826634520fec289044a0c220f7c291093505462898151046d07560eb8db08363070466c41ad89a609d20d5c38b1629023e0ba808e834f22c445985ad10b1) (ReplayFast.packedGroup 6 0x884082859500e602b417d81db03b21614072806f00b6038c19e8da7165503960ed8061015a03940718d9f19f60ec405e81690a361cdc3f182bf1071039605680d301ea043c0d380e483b3016c0718466834f01840fb871481cb03d408780e505d21d42072c0f5021e1d5a039c59507ae03942c284030b2a076403085771d52069c1d588bb0a4616a427680731171039620180e51b4e2cfa0f7c0bb07ae0884082859508020af4056822d045e07bc64b84bf183108b605d8221057a02b4082859508020f5c0ed822d192e161424081af038a2f82116c0ad03df158414341a78b2a0f2445a82f50a9a093c0d381ef04590af605d83d70442390406280e1056e0e7475b40bb844204142ca8b9d0b0a0af423d8b6d097e010c22a80ba88f7041411082bd1ce60f3c5ce847b00de0cf41f1447b8b2a076c0308a7b03b602b45ce85851b7202840718d9f16ba0ec40e2847a890301843f642bd973a0af413f8b6c857b2e541c38595031a076c02d80c5073909de07180d30e69010e2018042845f0c3c1548858826f03543dc4105820a08bc09b8c9f1836150c2a38be2845f041413b8cd7011a0cf464441658a9a09641178165093102ee10381eb0a06093c434823f040e07ac05d882e820b1204082827f897e09fa15bce93071a2cda082c10504ee0adc30b80ad1bd6068c4558b10856f041413b8617015a0adc60c81a316221d2464d42b7815a068c6e480c50579041624082770b2a12f415b82e90a9a041419e858b0652222444585ad109d0ade15b8480820b164412781051109120613b82210c2e02b40d1846791562cfa13bc137090209dc30b8c1b0a862f8c3438c9f0363050c0d84277890204dc2338501097e161412b85950c2e02b417c8503049e09dc4344503905e0ba4406450188ce120409b8543177e2a8430b84fd85861a7a233c481026e308456784671aaa161c5214467992e185c23380ac890304dc2a182210c2e1a1c2408e2f17860b0c55244f983fe19ea240c17b18650f2645a82e910b108060ff872a826f150c6f5845b1b92031406d8137015a080415e8c9f013e2ce215ec48111562cda100cbe317c20f2427c41378b2a076c0308dc901b6116c6f58543026e08843438201097a0714332420199620a6c5a741378b2a053444380c507a613f425e8585116a1fcc09b886904020af446744fd89022fc227dc2c3015908063f98235040221a215bc4bd0d71080615b8201108113e65f081111605139e0cd8ddb1b39085e2608ed8842332ac27c8ad0841f139c2da85a50e890836108820d042e083a106c69b041a19ea27cc60514890e161ee83848703036c1c042658b5a0992276c5b109d913a609a804e841f083c33643eb9c1232121f1c123171508be17c84e8831b08bc1f584f907c62e5a07ac18d01ea29ea27cc3d707922e521f5c3eb10f60f4c5d0422f845e32845cf44f584ba3c42274c843106a0acc43342b589d2212441982b51079069e0d384f5116e16dc42e44f58b6216bc2d4885a89db16642d7885e89d31ce439882b30e5d0aee316868b055a0aec34044e78e82167c3a1422f996608ba26cce2b13d9135e08889d4899b38ac63e44a99432036434f449b84921a7a05cc0b90002019a0adc15b1675124e07980f7160d124674c8a6c891f0924069872c84e70054139448783d203dc03244859c122afa068c0d1125512061e487b888e7092441d40ff81be03fa238cbbf04962c420adc17f0396056a234ca6315460a6c34f409d9626027421a43df8f5e044418283df1235119e06c8d1288cb02844f98d69172d0ec612885270aea0ec222fc5231b220d921acc50106b201dc6eb418d81ee06321bbc0970c21018e031837688bb315450b445b81ce372222cc9f318aa2d7222ac0ad055234ac5b642dd88aa28fc50b82dd1409114e22989be88ab244c60e8183177d114e0e589c288a32a840e080ac889f130c4b7444b998a12f46634437899a3322047c13b011e04fa148c40f05210ea61d48a0c820f01c40834315897a1aca0c5c00b119105b61f2891a811b0c540b6808d05ad05b60b680e303150236046816d03160e06683800b1c2e03fa05fcd8d054502360b6818b05e6062c18a843702da062c0718381011a02fc18a8aab05ae196466b891a8733038c4b64381811a02fc1a08380811b05b40c582f302da062c071896d017e062c18a839905ae05b418a81a3011a383c225439983160c5421b80bf1c0e0e62225ca9319ba272a05fc31505ae0c540b6818b017e16240718659123608840468cd7186502360718cd3011902fe0b6818b05e602fa21ec0bd0837002c6f943b99e1a232205fc025017e0ee40288a1e8773161c2fb8a58817f009470380510771023632183ef020202fc046869882db106c0b683150c2a0b5a21dc0db1b3d10de0d182d68753021c54b43979c1228620c5c43b035e10dc1cb818b087a0ea221dcd9702da0e5c0c58437075210ec21ec47f0682009c531418b887a06bc0c5443d889a062c1d4839702da10ee18a82d71aaa385c4ea814f13b1062e1cb843703162c6a1d4cd9702da10dc1cb83a90847355407489d71b9227921cbce2d087a05b41a083150246112c2118d9701d2367c70b8d55062a0e5c21d82428847112c18a812302da03a46cf843d089e108c1f78e9c884709bc0388e8f08462fda21dc0cd0875))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfa03fc08d0d5613047048c8280fb02bc19d80af0c2a01f46aa8361019e0cfc03f8aa314c60f7c234407f815e0cfc1fa86151aaa033c03f808d157d01fe06e83d909960444537407d815e0cec0678d55015e0d8401a8615046e093c129844107ea38742f4826d185230ac58984b5086601c443c889b06f60df4452807f00fa11ac23080cd0f4e054444f426d84c2398c25a84a31ae22c62127c361011a1aac2658e09190108de193824f011a08dc351426187e62c6a129cc11161e0a6c3d783050d3d093e0468c151d0a304a11bc4cf0996322a06ec3d91135033e05780cf12360fd46aa8c190442039c18280dd0276064c5884221815a355460c861504a5033e05780cf0a86005417f86151aaa0cfc110807380e6325a110c361015a07fc14d8a670f9e2cfa0adc29b02b62c0a067c0cf195208840498ed317d508866aa8c99195202b421282371aaa3264107c0db06c21cf2067c0af07ea355419f820f0126039c18280dd019e17bc64a40cf9aaa0d843188221019e2cf2110c0cf14ce0a1c581420f815e0fd46aa8015015a0d841078c95049e098411081391a020634727883e84c3355419f8ac70c2a31cc59b802500e203342f48de900fa02041b58873012209140c6852d08c2139a127c4571929085e14d8b3c841f02b430a829b167a050459f40dd8202037409d40af805e11fc68d8d5501ce02bc107824f067a382410b869f154610d41618c2a842f085c117424f867a07fa117ce0f196102de23c81eb016d083e057801500b206f468d80e7018a355430a820f0d3e08446128c9b1625084634f821105be37ec58a42119bf630ca107c0af1aaa05a42608d38841b0e2c1c38b2e82d338240468c82815f346c07380c51aaa185405680af028b306c5888261056e34b2057c02f1a36039c05680c51aaa150c30a806180c201cc7498d8705362ce2039c54717c1018664f8c97056e02ba017c02f00e601847078c1e822b038434f40c786de2c3a052c1bd1ccd00be0308073018e045448d8e0f028a2db460c80271542182c50b802f1b262c42017c015004e2a8473381bd02d23074610802f1b762efa017c015014a00ba0b4c7db18410516707814516d9045612a8060818f01840398e0f018d03d60ac800500fd031e0638d5504aa3062063ca17004e359455040a59cd235540718075014a09640b4853b05163afc177854f0b9901ce0398e0f00c101ce03080c700e6009c1278acc80e7018401380c7159a01cc6aa8a4101ea35a459e40f5818e01cc65480eb0579031e013807300c2083c117820d138e29ec04a8115021e03d4533860f018e08440768622822b37cc00c8114841b083c1178061041a2e7c6ec8a44841b083c013822f00e601841068e69003237cc08780f508ca0afc2538211815a34d417b8638841b009c08a810f01ea18fc6a2820d01da15cc311864109063b440638b02841b02b417b86391a6a069604b860e822b37cc071800b00b6030405e8169022a09b40d281e5059235441064115822a054c1338210845f0184039820f004e08bc53d8ed3151e39a405683d112d500be0cd802e845f009c17980f50bfd0846178820c841f083c0138211041e009c039822f138e00ec5478e69015a0af45338ec3159d08be039820f00c208bc73482bd0b0e0afe16a89dc857b03a41fd8e3718d615b41dc428783d235f2107cd5500e701cc030820f1c1e3252107c0611c1e009c0398061159a083c127c4871735083e0308073041e0e1c04980af0159083e5f38547194d01ce107824f00e6009c13bcac71aca28ea127c061070e093c1e2839d073603142b28e5b0159093e0138073049e271c01d8a8e849f01cc117ced30b0e28120b7c1ff104101ce039816e844312dc64b416f992e0d8425b86aa80e7009c030822f044205bc056824f00e612dc567407394f60f2c0ee8072849f05bc05681dd03fe121c3e68b9c82df0e1c0b78d8317390886110822f1da62d743db8be880370e1c00d422f8bce02b4116c0e71a3502be1e280ae84433b4c547420f9a1201820e6c1cd1b0507be04c81d9812e27ea0e6c4ad076e2df20d3c64b0492316a0c2c185043106361248be082670b940994165839a3342072c0a30c3902ee06986bc809300a402440b583d23462044ce2307c22eaa030c061011230c47478c32811301840448e2f19810226703806080e70ffc0e187ea80c3009c64e8ac9193e306c0f684b709f1010e2ca810500e6010c0448c9f172e306c25f82fd016a0594343830f04ee327c59c868703d60a6403040b5972e06342008c91045e035439f80e11d260e72030c8431cea2032021c073020a165403081db01122e5c021868705f6177c5cb868701a6386c51e8095193e2ce40928b9701e62b24037833d18e902266388073020a335c5d7406180e604142ca818d0802386c0ed8061016a02ec6488a3d01ca035404a808901c21a1c17d812a8113165439f820f0e76022436340e59d263b3459c40bb9c360c546588e9514a902d60828073175e2e5c7018ba080e704142ca8221017607bc0398165015a0c3c15480b501c6372c2ef83b1034e1614072848f177d069e2478be8816b165415480ad07ae069c05a858501ca0efc58841a78b2a018405a858510d212fc6d38b10816b02d459f41658b2a010a072c595097e21a42c882ef02c901ce0f780bb07ae) (q (ReplayFast.packedGroup 6 0x372406d80c503b6029c352838b13d2380c4f340a7860e0fd426d8daf04623c1c0ba820504d2029c09e40eb9d5a1a92067ce091499010e0048043019e275c07180eb1cd227fc0a18103143e071c6f9800b01820a54706410380860104075c0430012033c4eb80e31a221a7c0048043019e275c0718dcb13fe03ac12483b1044227b2075c0430012033c4eb8df3001603fa067c0cf001203ac50d84d90012185c0358a1e81d7002406781030086002466980eb143e09ac48d40cf8012033c081ce9913d9033e004869f008603a44b689ff0012027c510404380120e5a00fc8ab14c5002600f80090086246c13583411aca1112021c59500120d0400f80cf0676010a067ce65005d010e0468c151d1e305a00fc01f019e0d04004891b1cca010a00fc009019e007c1a283cd1c5a2dc200fc01f01d21962067c009003e033c19f8e2d1aca29d2067c0e90cb205b2035c145068d01a6455869e803f3824004808d18220cf46b28aa280130d04067801f067a00246f5828a8013004c067801f067a0cfc0348009024602340358e2b190d01ae747822c80130cfc19e8e17035e341c07481a31b1600240de819f1d5e098c144822f03ce01ac3588103078604c41a184af03e208cc4d9816085130a2464683d312c108be01184791a1a3a34599419f867e03a470b81af0d620f0c723822f051101a61a0801f067a01a4145418b81c637cc0c583ae80d3033c00f833f067a06bc0748d8b07f60c1c78c8d41037a04ec1d68069075e147c2a9834106520b440538365051e0a4c2828233087e10a425784e1088e0d0c3258df5033d0a2e1a78122845f131c430822e851333245ff814f06d10a1e23a8d0c84c7330466b8cc2849f0cf4091401f819e093c6b2801f1c5a37ac155401f819e093c6b2828704c60a1c04a8e0f1202240c56e8a931d1e007a143c28703ae074c707835f15b90a1e6c582aa849f033c1278e2d04db0cec09142639b3e09860628df884a7023419d8ac2849f37ac70b80e907de016c6cf88cd070206f42a98e9d049e34a42248a6f013e2a5a127c37515cd08de04c8082845f1a1c0a78bf6842335c458341f5968632bc5f6845b013e1a1a067c0cf03ea382419f808d04220cf4266812284230cfc04681a3067a320463e8b2d1b92116c1c680c51a4631020fac1f51c120842116c08d024638ac64442119d1e08ba0fac33f019d06260eb80e700b50606194865a80730cbc1b088748043053c55b401f8072008400f8180819f38240c480cf15b22b4c0fa8e2b14f907d67478ad71b92116c06d8ab3115629a2067c189045a07d412980ce83eb093c0fa81db199907d63028cb8831306240fa8e2d14f907d63028211174d06261308262819f07d42a1845b0312033c56c8e0515a9033e0678ce7046d07d60fa8cb884c7023419d8c810a86372422d8bd901b631041258b2c84c3093c129c44f068d093e12781471d1e2b6466681d706cd093e747826b17e235fc65e423797e21814548422d91020d12110c0a30819085e2f68a968423182c56c4181830200fa0f8c1f1089507d67028cb4830306040fa420f82021d4a0f8c4b9086d033e0678cb6833f0f3465f418998be381462d416f85be2c520adc09b16e9054623180bc828b0d0425784c7005d04e60468a3882672824343809f13c104163438a531dc2278206ec2c30d0d033e70282c30c95011e1a580ab0c7900a6014832b0266011a04ec565082e0e84198848c80fb2b3c039c547151d01860468c108093027423f8073067e018403e80151aaa185430b8d1b00b21a7c062833d037a05140248211012207c421a409d89e201ce039809c8173157c2b08c28813b005403080b90a86027205cc06100fa12bc60f80b901262efc0cf816681730184110409d9652027434f40619aaa018205bc38d01f202e2054c1eb15c901260148e61064e012203fc1e9019d018603e8e6500c101ce732807c80c300540398061015a0bfc278406180e6068c19f870b1a3603140304073802a01f403f86150a862ca402c80ad092a02a4269836100e6070405b85610d5d02de65580b7168102a60ad807280ff01f425780a901ba3254082809300fd041603e8c95095e0a2405640dd845a02a42ca80ad084a15846cc40a98312024c05680dd027201f425780a9192a262c4c38c97158e31cc0e7847503da009418d8431091210546c1848b095a285418c854906aa178c13140a9812602b40548615042d02a603e84af012602a405640dd89d601f2067c3610ce102766108aa105862efa03ec0cf013a01f419d8104819f02742a180cf00fa054406e808d097a305a0a8c34701bb033c04e80150c2a2ca4238869e819f355404e807d020a0cfc06784d1011a07fc33d81e903d62b0a067c09d00fa041419f80150c2a0bfc05681c103fe033c5678ac7016e299a067c0cf03da12fc33d40cf8b1231ea04ec09d07ca01f204ec07d013a307c6aa8c190aba033c0498e6b177e06f423b8d9a819f355404e8c1f00fa165405684251aaa3064770820f1621027603e8d55013a13c456681e906c21754278816e815f0f0c088409d80fa13246aa8d3880ff3b245f0407d815e033c03e8d55067602341f5407d815e0cec03e80af1aaa033c19f808d090901f6057833b002a01f402c81bd05fe150c30a847f1aaa033c1b0807f0d3e027414d82611b76) (ReplayFast.packedGroup 6 0x383c5d740458012000c70d8341068e02dc09f8123008a0c8c02f84c116ae2dc41e681ff03e6204c1ff8e0105b502de09f826c808b0d1c09f80030012386c05b8044827f00240018341016b386c024404596ee38945da40039c5a000c0048341008a081c0248bb71c5e011671680b5035e02d40048003008a005416980b90699011605a8e09001200540018023027e048c5b280450e9601640de8e70827f00246aa800300460d042788bef15ae35541618cb8826f0e7c64040b9802a394205ac00300120d040248b7480d7092408380a0808f1a7c05c891a8007000c023806a8113075c1814047835e011c0018e0f0012005402282d7001200540228e510d0e02340a78bda808f000c0238145113a04dc023834100120124278813f1d0a30bc0448adb185e39a405a8686826f011c0a2889d008e05147428c2f1d92192a023c1af1d0a07c4004834109e202ac1a580470442072411783d5026e002401a842d18b603dc0e9422f80122e8c5c183c7022208b618880a0839307c474280ab008e0884325822303910886004801505a60bcc68d80c50442364c59142219c563a9c05040479d0a011c7048cac808f07c47428bab00120d042788adb05e6043c252804683e3002400a80351aaa39440f88221045a367c21d80c5045e37ec62d422f8bce10b42f98b44845b002400a8e511aaa083c12a8c5a8447074406c809c84433b7c0f8c009002a39446aa868703e232b4110843b05362d2a110c009002a3944343820f829e192a0f8c009002a394426182910d0d074e31e8311021d01861fd813a8007381c0f881d30006357c19d806083e3074c1a08009009209b20e9c1af001200540e9804503e20b5a102c0971ae507c67048009002a39440e9804500060234620814f17b1074e00180ab06961aa20e4c34b03920ecc3258ed716bd07260de834b029e0b8466741b99d322c5a05ac4cb0169067e74c8a648007000c7038e8f011a0cec60b4197929e31120cace9915fd05ee07183ae80070024001801505a5000e19d817b02460024043801505e601640de8e8f011a11dc5618b3500060a646244187819a06ca0bdcd55001104fe1a080090092381c5b841398272192a09ecaff136e2f0a09ccc5b04962d1205bc4c109722dca054caa5124a2f0a03bcd410276065409f404383d202a2004c0771c0e002402180b714b101de03b8009008638b44fe40cf81c610f2004c0090b0e002470380ce825f383c56f40cf816e0d040048207004e010c573405583861f22021ce2f00ee010c02a8e171d1e04bc05b89fb1abe292a05bc13d019e02dc09c40cf830e04b405b813d13ce033c0bd80b7027a061c6698e0f14a9061e05b813d067a274402a8a31040e033c0c389e701c6372c50783b1049207fc0f48668830f015405b813d14620cf44e880cd03d212aa067c0b7027a033a0bdce9913f902de05b80411c5e015205bce2f00ee38b405b813d827a00240c3835b01d20234717865902f6323a0c3c13d0012061c0468e2f0616320a0c3c13d0012061c717813d001202342c38ac2830f023430b81a31c5e320c624829b166904f609e8041067a04bc2a18d6501322aec2158a9882eb0bdc095416d82fa072c11e41618a8e2a4209ec33d001204bc704858715b104be7178008816f38244fa407780aa0624021405580ee010c004808d016e038c6cf8055144a280c098814f146d015603b8043016e038c6cf8055001204bc2138a31140204c40f98d7d004504be19e80e31b3e04c409e812f029e3a3c507413d93fa26f416189ea8263038c6cf81db19f602f446480c105da0a8c27984ff0942230424f412f941a076407dc24901a6020a068c2990007375400181b8816f0024021805501f6023405b833b0246276c4e280d1147102de05b89ef13b2369c34340b7825e03ec74c89bd13fa02dc4fb412f9c5a028207dc1af0486023419e89db0496280a068c0f31ba101de0048e0900ee383c5234077811a0cec51a4055808601541c0807700aa010c00480d113b21a1c6c98448816f0a6405b40d18012010c02a807701d2367c6f580d1115605b44f240d182c2294a05bc1f3016d01de02a83ef025e034406f8101041e190c07d80770bf20dcc1e0412f80aa010c0048449084e06bc51889251401034602a8043001203446c580e9035e06f446685531a520dfa068c055008600246f58423035e092c50640a783e606ca02ac009014e034401180550212365202ac00901a2029c0118043025e276421d80db0202280411180bd052a002c02a81bd1df104be00480d11452029c6c4802281a3029c02180090262034421d813d087604bc74d8161829e2822097c12f14a503460688a4713be292c1c68299039211dc72280c51b3e06e40a18a0681a3034414d816082db053c4ea41618bce2782098c031026104f61bc8a4a826300247048131149903ae2af80ea8263002405380431c12292c4ef88e511c603340e48e45029e1f6c4ae838f0722281c52484150816074c0cb858105d6174c2128a4f030e157c3b240d181a22792075c1d11be9029e02180091b92036c05380eb0d0e28a418b89d881d7372406d80eb148e040e45589de81d7372406d80c501d5029e0218dc901b6031400480a7145224ac4ec40a780860cfc6e480db018a150c00480a7149a277c4e48a0703e607140d940a7867e))) (q (ReplayFast.packedGroup 6 0x3e46f7419d88ea3b546cd407d978635ac5de403987f203a470b8381033a1ac2017c07d1a0e362c00581bd005e37ac30b80ad04ae03fc0c382be805f03a44b681231b1606f403984751b36105c2a984891a9a23342578039005e0fec1c0819c80fb359403e434d879e36e20cec0e9060e067478c407d81d201f46f58dcb0411093e2a381f680fb0c2c23a80e91b1625b403e81bd03ee105c2a98d4d1b8a093a03ec0e91b1625b40de8d9b03ed000e001807c831b000c0c643478006114216ec00305b90d160018e9284af000c12b434380061d221a0c003117d0cc60018eb0865b000c653432b8006265a056c00301590c9e001898a8633000c4c3431780062e7218ac00319450c2e0018a408613000c5f34305800631e2181c00319390bfe0018b9a85f7000c60f42f180063082177c00318310bb60018c9485d7000c64c42e980063242172c003172d0b860018a3c85bf000c64f42db8006290a16bc003192d0b560018c1a85a3000c5b642c580062cea160c00317290afe0018a66857b000c59e42b780062cfa155c00316050a560018b368523000c5a0428f80062772145c00316550a260018b1084ef000c60e426d800628fa135c00318e9098e0018bd684ab000c6394253800628ea127c003148908f600189f2845f000c50b422180062f8a107c003177d07de0018a0483a7000c5ae41c980062f820c7c00317d10616001893c827f000c5674139800629ea097c0031595048e0018a8e822f000c56340c78006271a039c003159900e60018ad08067000c5504009807200240198a7d1746368419a8b8c8067002401c803300e62b546b28a4880e70cd403980c7146a2afc3488c10818f031c2fb8da51391031e6d28a1880e706bc1968d3703ee076c0e484dd1ade1272019c0090072346c30a833501ce00cc56a8c7f00e617dc6134073835e04e2019c0391b620cd4004836100e600cc55f8c1103da02360ff8670806706f4217803309763aea019c00900661f6c61440739c3606bc6d881bd1a36039c30a87db0839002601c8009066a01cc0468b8f150211344fc408d80e6045c06382070246023409f411794f236944de40c7818e27c43488b6a818f17dc6d289ec80e70bcc050833500e62e3c540826f1df901ce19a80730a86048c25d8eeb061101ce19a80731b6206f406381170bee1f6c541411782e62e42063c335025e2daa039c335040e386c097813e801300e4074896d1aaa00240d48073018e0cd4074896d1aaa063c19680ab0c9a1a84489834b14ad031e0048335031e04bc609407381d225b46aa80090352362c0de8073097608ac19a80e912da35540c7832d111a1932039c009066a063c063813e801337ac19a8008808b12ec77540398006011413b8003008a2e540248207007101160228003173229ec0e98b6d00e61a444f9407380062e6453d8b6d0bee0f8c0f680150a8e2d7473480ad00e6078473380a11b8e0cec5cb407380062e6c08b87da808b000c6aa804500e630745658d77147d01ce001804501d2355403980191b96017412b81bd041e271c55084bb0309083e30180031aaa285c5138a4080e7000c022820f00e62a82104c0030411083e0018d55008a0b746e680031aaa082650b854714090116103804483ef06bc1b080ab035e07dc04c820f0fb606f402d80e7084a0822107cbef1976104c29b870919de2282104c0990962103c3ed889f10ea1c244518eb919de07c444c85ab114107de0d78a0714961f6c0de81d100b6039c51441f185820b1411b4039800630646498ac7172a00e42a18e1b17c2339c51d40398006324c64a840f0fb63b040f88a3b00720264055843b01262cdc49380ac83e3000c0de80b918ae02b406d82c1020e2cda075c4b301d5074e00181af16ba385c27d40458006341c00c80451bd6010455084fd177d01160018d8b037a05140228acd0fb62b2a0a2c003183a1f6c60f40458006341c00c8e17015a05140018044828b000c6c581bd1a0e00643ed82c317cd00ce09180331546368461340338a860d8470d832d028a137401984071ade07245d1842f10ed072626e803303b6127c28e86171a6e15ea0a2c00319262f8462a8a3a8247000c0918145181e063c5b541459c36076c6f5832d00b605a41f14123800605140918c1d031e2dca091c1450a860724091818f9aaa362c07483f9065a063c1a941c980062db4024845d177d051600185431c36076c6f5832d00b605a40a28b9882d313740fb8352828b000c22c413f827e2dac3468c14827f385c0d7800916f61d2c5c88b5b08ea12c40e88488825f04bc09f8b73186e0fe46aa8d071b160cb400c81bd06a612bc115413f80123bfc540412f811a031c091cda114e9031e6aa8d8b037a1f6c6d28a1e811b385c0d78009011a3684541408d8fb636940de8db113d607444f740099aaa0cb40044045841e328a004c0e907f2385c69b86b08007011419e8009000605a2004c045067a000c022813f011a00241798e99166901160018045025e000c02282528007000c0638009010e0cf41a08049067e0ffc09188af1cdd031e0048003010e051419e82f3067e031c2608d0e818f0f9c74c8209018e2c520a2c13f000738b40018e2f008a00241a0804914e904fe1a08009010e012412740b7929e2f22001c0031c360022022c0030a8638b405b813f008a) (q (ReplayFast.packedGroup 6 0xcec504415b835202ac0ca815b02fe18920adc195015606a40ad816b0c16287a0adc4130232028c0e38a1f02b6060c36c419581a235dc6278a0c82d3073c0b940d18c1627fa05bc021002a0344328816905e60cd405b81b90bee2df40798b30816f02dc2a384fc816f065425d85f7016d063616180ac82d3005432881690a8e3a6417982aa82d302b410780fb812e03ea068cef10043008470d80d1031a39240b4418d8232028c09780c702460cbc2098f0b08be0632068ce1b0292385c068860b03390346305827081630cbc08c80a304da025c20986fd08be1c02010c0b10042385c0a480d1139a2adc536809b0375034601080d101561f7c70b81190146066404d8e490e0106ee0648d248333273c21381d102d5063608c812f018e0cbc0c1809b0f3a219438040d1804226fc04d8e17029a034c0a48d2514c1008600a8d1b05a637cc02c81bd01a203140108dfd14dd0086010816b896208aa068c01500b206f401a82b1075102c605881491c2e046405180d102d5052670b835c81a302ac0a480d10c16295a068c475033206f4068809b0696187a068c0d1145905260a4860b08310526258818d0292067616183488333066404d85a70c3d0666516834b012e0744376418d8822198c0e883490136187a0b5ce170232028c1ae80ab023209c404d861f0696085a068c0d113c5052604d81830c42089c30841379aca07da09ace990579041e23c80d08163005402c81bd1be60b4c0f980b116a635f432540b18fb6008c16180b082070b0c18440f9838e36ca075c09b1a61029e1fb8f08812711d4004c09703e60022035c241052611ba033c1bf1b75018e0e8841708ea00946b58d9b0ac6156419985e91c3a0db42188dd309de019c0798392807307441024011812e00260698d2f010600140da82af0375001e004802f000e004453e8335171a35ac19b8ba080230024017800700720044551836103fe07ac338401180c600644b68e5d0a8613dc67980c5037a004403581ed1aee292c514828713bd01ae34f80a71625004600c896d0d0a0cd4192819b0332318419b800d09d2022c0b583610021018e0358063066e0cd404980911b9e35ac6084093984a373c5234063864a346c073821d066e185419a8685002a01ac1b0809301d603e426a8353078604d447580630fc22cb46dc8c8481f32d1c1a68cba81d735ac6298c10812711cc343406b978201ac6bb8a0680d7185419b8bc117da18cc5824039801200bc0038335066e01f401c8abf13923a34569403980fa0cdc0d78335012611fc30b8dc901b600e40fa8e8d00d5024e03e8337066a024409b8335035e0cdc049847501320ccc0758d6b071a2cb407ac0db01e903ae07580f58a2a016a075c0c501b634945a1409397b235ac5f64091948e35ac51a407d89c6346c19281a109d20d4a035cc4111562cb201cca47020628a2003c1170582001c035805304a602440e4807d05da185c6e480ad01b600e2048c099012101f60298253013200740e48417007a05e403e82eb0966059a003c2c1022e001c035c2ef009235dc129400786c2001c1768e1b0a86185c0ed8329039202b40e287e4800f0954012806b04a602646c18e8d0636336c21880070123024c21d80ad124e0a52003c179064e072420b807d05d636cc76581490aaa156c11d800680fb0c1c2708daf046606f40f3833080d702e405681af0c2a063408382948073027c14a402f801200bc01c806a80ef07ac4034039866a01dc01c807702720b440f6807d002a0cec17281cd05fe19440568dc70142038c6e583b103a607fc12487f880fb0c8c01c4077866a014c11e8e17035e028c05681d30132092403b82ff03a203d203bce17015a06bc0e9824903b601dc37182390dd501ae03e809100d629e4075833714fe0dbc07c89bd0146026437f83571e1503e6035833714fe0bcc0508d1b01da22ac53b40eb864a365c4de409180d60cdc075806b01f20cdc68d8db105e603140de80a101222af41a94091895e13540ce8c61012234920cec19d03ca09bc5c88c5316b507965d68bc716c106765b5826f16e103e6192833701d703ac6bb8b6b1ad62dc2075c9f11ad627da03ec06b035e138c70b833700fa29e453f8a7314ee03e41a9816907ee2a0c0758a8681f30c9474689bc80fb0cdc07c802d00fa05a60ed816900b500b62718015034200b413c40f9866e385c0d78207064a01f40ed805b01c6028407c89f112ce2dea07cc0f904de092c34340f993d6259c189407d9c2e06bc03e89f117222d6c5bd809903a2092407ac41701e901f60d7807d1ad62eb203ec07d1c2e35ac20b89f70d0e0264074c1d1049203d203ecd6b16c101ae09c83e300d60b442fb813880ef074c02081c5015901ae012806b00a208f2035c015035e0b4c0e982f300d602b201cc2d1027235dc11e402d809e00b4015831c805f00246aa80e9005e0fe402b896d066a0cdc6c5800b007213546f586590c2e03fc1d68ec50a3e125c14e83650a0a01dc11f843f19ca11b201cc0e9066e0cd44b6803900fa03e40ce81e518a63c020f2ca931d1a2a320ceca9f1d1a2a9207cc9bf1382314c4e7407d80fa35dc07483371b1606f419a896d01f2067478140f9941235ac501407d81d20cdc01c8d8b037a015c005833512da0fe43d0807d03ca03e406082cb02f503e60ce8c311632) (ReplayFast.packedGroup 6 0x1c23a8c51026a017c08c800700da02a400c896d035e397467980c50d0e04147088d77035502a609a806d015235dc6298a088153040419a80a8809b02ac1ca804c8153017c03680a900da04d4080805f0232001c1ca8361028a33cc06d800b00b6075c34388c90e79051623a8211082e360c1c58ead041a00746b68cdb1292088c5a5817916a21a1c2718088826b017c08c800700da005468d86150452031409a80231b460a6c5a641359a3603146d18687013a38441c58b07035e050458a411d864a3182080c11d020204d41858d7705f504d602f8119000e01b46ff81348203040400c805f0232001c036843b1b3e39441a280c5015a38446c383028203047402f8119000e01b40808135070e360c18582fb1b9e0c2209ac2d51aee0b82080c05f0232001c03681011d420c0a080c05f0232001c0368475020202b407381d718a2390c110411d80be0464003806d009202e4056811d1b3e10ec06283451c220c0c33582bc823b012405c80ad00be0464003806d0206040623a85650202006c1104101882e0744246406d866e01b409a81011aee047405681fb049d047602f8119000e04046bb81ed040e0e5409a836101b2091c14780db1795040603681350202116c08e410180be0464003806d026a02b40ad8145020205a20a2c0ad068608dc2a182490289056e056822f0a8637240fb80db013e0a3a036c33700d90136212804c80db04d40368d77061604d402f8119000e35dc62981f702b602b40ee81ed040e0e541b0805583fe01520adc05f02320504003406d80be0464003813502b60bec185806d015a0c04728800b17121ebc15e406d8536057415e806d0769056e6b2815a82d3036c05e806d02bb03646f2415b80be04640038135045e056c0568e5100162e246c2828e82b7017c08c8007026a088c6c281f708760a3a0a2c47d055504d609a8337027b06bc0244135866e04d2026c34b009904d608c805f002a012472880ad1c36001c30a8343026a02746c282aa826f192c1118314826b0a6c15e412f88820d2c258815c80530b34014409d83a2027208fc4bb032104766b2822e81e3309c6d08c1081d730546d08c368177068419284e3066a013c1a9806b07f23bb203ac2c31705010e0718119015a04bc02180d304920bdc03a872c8087038c056812f017500fe003803f026a359407581490232028c09b811f008607fc0f680e3012e06fc6e886e10d7603c408e8ebf05921bc2021c119014604bc07180431ba203dc4bb411f81c6025c0f981ff0d76374407b811f027a286a09bcd65012e27fc0ff8136827b0fb437a413783da184a09ac03f01d604640518119066e043c30580970c1e03dc07989e0820f025c249860e81d703ac08c80a3012e04d40ff8106826b038c09a82d30016065209ac1190146038c0568137008604be12885210a4e3b1a083c2570c2503ae6b280d19d320a3a049c6ef0dce0ab43724043812e02ea01fc003023200fc19a83251a360bcc016833701da043c02184d506a607fc1fb83a50bca0aa404981ed0cd9024e3a780f701e62c52021c119021e010c04980d10e9a18ea068c0f30c75024e03387b70d0d019e25b81ed1a31010e068813d177900fe00a803f03fe095c02180670126399c0de80eb015a19446dd830881d70bdc05bc0e30232025c06986bb0cda01d603a8f108127019c04980ad0ca20c241a08dba8127070416181070555019e10782fb0ca20632021c03f144e2494107403f802a386c16982f3015a024c184809f0579000e0018021835e00847348119007e2a9c55b8067139a026c0758ae303c2028c0ff8043016d03ae010803f035e2a9c7348ab7014b12dc4a7403f804206bc01f80a50a8604bc7348019026a03ac4e7413588ea33ac0de8e67039e067a097ce690d3e27040978aa91b96038c74c8a62825f103c3ed81f11d8102966d88543066a06f405284bb02e63bac56040a58fb62aa201fc12f006600fc0398dcb01c6019674c82be807f39a40b480ac804300fc0d7802100ca038c6e5815b1aee289c52b406582b635dc4f180f316f9008601f81af1cd2006403280e31cce372c0de81ff0232028c01081ed1aee05cc0ec80a50045008634f80970041029606986ba80cb06bc734811900ca078405180a503da35dc1a4809703fe02de0e086e080cb39a40d78065014b3a64052406583da35dc1a48065083102966b289d6807f39a40d7803f1b620bcc2a18335037a02940dc8b53096e17dc0cb40a5814a17dc0b98e991665029674c87db163100fe01f80a51b96038c74c82c4814b39a405681af04ee07b418a825b1a31019625d8d18807f150c0d7803f09d612ec0f68e69015a034c03280e3040101960b48134807f01946e580e3007d019600c8e99028a0294144403f9d320a22010c0d303e61aea001c02100ca000c01f864b154e395c4e6403f800606a401f80b702fe04640518376816f00fc08c80030352270404d81830826028c36c80fb0156010434f403f800626fc544809b122600fa001c00300cf0bcc24840038006346c19a80ed00ce151c0684067951201145464003800600ca032c021016e0194325806702b7182c50e4065823206a40ad8065033207b40bf80a303fe025c36641998c16034432880ed00163a644eb81959bda02f2068c0fb0d3d019606881ed0bee35dc501806501ee)))) (q (q (ReplayFast.packedGroup 6 0x2401582d703d2081c02f81ff01c2035431340b180120cb401580091cd23b4c0c740a985920b8a01bc01d02fa00da046c3d107ba0ba201cc0e103ba1c9a015c02b007200240348d65144101a600482f31d322c6a01cc02b00720cdc034808b8012359416d40398056002402f8069035e385c0a480a3021e041c01c860b14b101ae004860b05b501a60d78d1b1c2e0bcc0628009012e34940418b2704922c2a033ce99056d00e620b860b1d3200e44ec404b829e088201fc0fb055500ae004802b187630ac004860b1442346c1ee8e1f1dee2c6c2b2811480570024015803f197206bc0ea8366807f00ac004803f065a06bc0ea8db1005a2ff401181bd198a09240a18d0302b100fe1ee803f07ba002470f8ef701520ada01fc009035e075468d8db1066a00b406281bd06963884624814d18d211dc0a18157091100ae01580a3035e00fc5038e9913be03ec3608a28807f0d84262402b8012182c52c81af141e028c1b0809704463a6406a8a3113ce038436140098012017c01f80068023151c0e9400980be004401f810500d600fc0088d650012017c082847f14320054015403f872a0d840f9800900be0232015c0590a2a10d2008c00900be00440f6806701160e54001803f003239a401182f700d2066c0ff80b11a360c94025866d18c200ac22140b185ee3a6405b82bc80d33594008806706161edc19b8a5280cf00440f6800900d2017c0458395007e39a403380b1015a0bcc19b81ff021e1a1c07b86348163004402f808b072a019c6b2803f1cd2006474c8df313b1022e008806b83da0024034805f06c2025c0814047814638a2008cd650012004450f804705e63bca023c0090022359450f82fb1a3630a41ee8e1f1632038419a8bd51dee03ac6188047064a02c2008c00900d2017c0688395000600fc00c8e690d3e004407883351a360bcc192819b066e3184094800d1dda01ac045802b010a137c221825905260a1415482a104fa0e9c15d40f181a200440048d6501e20cdc50d40f180120e5402f803f1cd21a7c0698126802300241ca805f007e39a434f847504ae0042068cd65001204240688a19066a36c468d8c1101e206f41de83251d32309458980b101c2246c023811a81a303541ee80091d9e04241b08d6500d2368c06881131b620774382869e82270f7450d89d70146174404b869f0e0e15941f884250e210346004847507ba3b3c6b2806901a2346c031869f01c2249457f40d186c2275c05189ff012e105c36180e101a10426004836100be0bbc1ee8ecf01aa0a24031869f01c207fc12b8728820b150c01f41038ce2037430d40f581aa049a06eceed040609a430440d18d3e052c66f40b189be14ba048c099021a1baa044c249046d01d61b0861a80133594004406d8c4218641a8861c80c70f743824009835e0022029c0d5012e0f7477b80830aba15940898384801301a4004844100a60cd4016806300ea022403683dd072a360c1c387050122075c02d80e1066e0512048c337021102265018d6b066e282203ac069005a0cd44f88d6b00e9018e0348053001200b419a805f007e0cdc0484053801211040348053072a0d84031808903ee028c04b80d50d8601b4068822301c202b2044c3dd08820684058806d082e3b3c4a48705015a0c4414884e1011102c670d83dd061236141558ef701530c442b280ac80c701a407a823c80a7002402f8007007e0c6419381c90206386c02982ed04aa3a6403180a9052901b606a809707ba0e7477b8083071209241c282650255002605880dd001201b40ed805b018a04140ed84dd00b603141ee83a30aa6127a082cda300d201d619b89f680db01a4051839506c202ac03a83dd023e01b452b8097020901b605184130e12226443a81ef06a201b208fc0ab012e2834082c34b0e1101d603489fb13d604144fc4009840e0cd40ea8e1b1b6206f40048dbb0c95002603a800902d603ec011400980ea0c4c23c800880eb01a43a5811f00ea192a08fc0691d0e36845c840dd80d2017c003803f06c203740518a49140e025c20980fb1d321c2451489df025a02aa06ec1d51c3636c468d81bd018a025c06e87db034e020a06ec30d17dd02c603480dd03ee02c411e410380be00fc12940dd9c36037407a811f062202b409b812f0205047e08f8e1f0579047e1ee8ecf05560b14082c1c702d503d670d806903a60bfc1118d85045a02b206ec05f000e00fc0e48e99052a03ec054c311015900b619a802c80db12c444f402d864a00b2034cd650152150c09a810501ea0e54054805f0c2e01b41e281ff01ba0d8403480db03e6047c13f881d0a8e0ff4508411f86c212a4394406980da037408280a901ea0f1430b80690a8e135a034c06913ad037668d80c51b4603d2036c0a90c2e01b408f80dd1411047e082805f03fe02a409a861700da1a1c07a83951b620cd430a81bd06c205bc0f6811f064a204208fc247160e2cbc08f8b4a826b35940828049015201b4170822f03da04d46e580db1b8e0a3a09ac049041104163028104826707143ea4105835e03d4054806d1c36116c6e480c501b63ab46c381328203046400340f58232017c00340a980da046402f8007026a02a407a896d035e03146d18a531aee30c207ac05f0232001c75080a9026a017c08c800700da294c5fa847d01ea2d32054c05f0232) (q (ReplayFast.packedGroup 6 0xce4177403980d2002404381af1c3607541c18ad680470acc3cf40178012081c034807f004600e419c800900d6005c25b808d15aa00240f58117043201140bc8321157d024626f8818811b002408b832503d6081c740406b801201ac0b0408b98a6192a03fc0230012081c01c833900122b5c004820703fe151c54881e100eb07ac32a406b86720024103803880d3002412983391391008e0de8db1037a081c27b802280cb000c003405f837e1c9202cce4f049a0a0411a4057806a04641ca83610136028c3794055881e3b02028c3610f9100f60738301032604ea011ca4d140e151c50c4001800200e40088117004601cc01e80c7008f02e41888065027100f60eb847d057e0384721812308763a5409c402386c2045c0eb845b1c3604e405180c701aa025c048803d0046048a000c039002202b408b80d9000201cc2b2809d02460a6c15f843b07460f7409c40019c3600040634039802200cc08b813f06c2014415f805502720f7406a804700ae01cc6298705024602b40e1803880af00cc13980b6808f011c09c405580a20afc019813f0092036c063809900ae01cc0a08c53015a048c0ee825700a9015e6e58e3b0245014674c8139009211f4063404d865a01bc182401180220cf4043818080530c5c03783e2804b0b9416f891104d500460128011009a005416082ef06c2009c0db833f1b62346c05683ff011a00a417b8852809b0b04129802b8136028c03a4011804a009c01581b700220b4401580a3012e03541b086c31d3203841444011802200ac0db836107ba028c04b8707007a10142b884d303be1c3402681e30dd5013610a821304161bec36b81210de500f619786fc80230c5c01581e31b6208f423e80a10ba20042015c02b05e20cfc75082d4805702dc19f82e507fe0cf41e283e305b21a9a000c05100020572012c0270c2e009c2a18049004a0b6c16b81a308fa0ada012c0ad004a02b40d1809f0a8e0a22012c1c9034601a2011c1f906c2028c4ba401d81c2346a00dc0d3050500266b2802301a2007419a801d1a36031400d802b036e185400480251b460a6c19b8b4e8047008c01e8361001230ac02f81ff01d500f6011803d0012288400e802b07f2006c6c58041037a062c51889e703d2061a01ecd550055008e00e8009066e008c658833500fd008e0158deb00350076045801b016a00aa00dc02b0012035c00d8cb9017a005430a822916aa0a6c011401b8036035c00e80b3007a00246b28a211da6283a01ec02b003239746798009020a0a6c58d858713cd00760158049002a01640de8057018a0cd46798229003900960048c4912422c9a00ec009003a00f414d894316362cd40128ab1000a37a201ec0091b122c9a00ec0091856317c0358b488037035c0158009003632e40d7818917fa008c06c8249046e296430a824b16a9006e06b8361009a00ac00480ab035e0624077801d013203a42a98425060e139401e8337066a05e406e82330036079c6be8bf681d300ac0c481af040e002404c80f1082e03a419a8673189103c61898bf105361cf406d8b0a81df29345078223146102ae16b82db08fa0adc06d843b0156097c0c740ab85ae02b4111818e809b035c1b0802b0172005400480ef035e01f46798367069602ac026859507fa226419b83c507b62d3a077c2d7015a088c09e818e81af00ac6aa8d6501a3022c0048335066e3a2205ecd6514b102ce0048d65149902c6209817f0f4901ae0f481b280d30a6c1554067829e0aaa01bc0a3012100ae004802b062e0cdc0158009175e00240158317066a35ac5c9402b805601ac19b803701ae00ae0338037005601a40db80ee80d300ac70d8067018a00dc02f80ed00d202c40ff8337006e002402f810f01660342058c009056e03c40564067801200dc0338d1b012e028c02f83370179019e0048066806f00dc0458337006e02c430580091d1102c601b8335011500de0158e1b04e60bcc01b8335066e017c0ff836101d6002460b8d6b186500de70d800905ae02dc178402b805602c417b80f3006e081c04b836100ea13d434a40b181e600dc0048c5f016203d44bb40f3805600dc07b8103020e0bdc04b8d650012279c07980c90249041e004860b1461040e0588337020504160048d651461040e07b8037016200ac103805f012e028c08182f701a6038c35f830f1a7e0fdc0a8817b0d8e1b14146837b0d91040e00480f7012e00dc6b18a3081ef02c419b802b006e0bcc07b82f7040e002402f810f016618e427a81a481ef002474c8b2681bb0024658807f9ad6320a01bc037012e01d401b802b040e017c06e807e81d707a4338403781620cdc01b80ed1a36035e0518009012e017c05ec10f0166183a01bc0b1066e02c405380ed0056081c02f8037044a054c75f80bd0592002c3ee40378056002473480b101da346c04b80a7006e0bf405180d6806f2ffc01b8a5c81af081c02f81ff03d21bc2068c1e90c6902ce07980f7169d02c6015800901620b5c05980b781ae02b2058c009005602c405680d105ea040c15b820700be07fc05b40d1801200ac06880ad01d60b5c06bc0d707ba025c0ba40eb80560344056800901d60adc081c0c901e303cc17b8097024903ae071802b01a202b417b820700be025c06986bf01ba02de0f480b681a302c4059c00905ae034405982b681a3) (ReplayFast.packedGroup 6 0x192a00fc1e10a8e0272007c003003200d400f80170002078419b800f1d4201ca007c01903c2078c10e801f0842000c01a80171a36003c3e982f70059003e12e8d3f0886003c02780c303fa0a7c054402d84921a0a00fc0010032007c26a832502e20fdc034401f872a0192001c019006a0004088802d027a007c1928002805b000419b8ea101ad00660f080010032027408a83351a92023200cc5470276000419a80bd1c160cdc1b780d68003000400c401b801a000400680198202006c06e400d805a105c0168165001a006401c813a803300b400c8015001a01241118e1f02361b040954049805a006400a80490d82035411181628093006400a8d270032005406a8019002a378419b8124805b006400a800d005a007402480531a4e049a029c049001a00b400e8019002a06bc693812c809300b400c8015009206bc2e880630d3d01260168019002a047c360814d0aca0154029402d805a00e600c8e95002900b60168015001a050408d402d8032003401680491cb603146fc8038809300b425b82070032005404581270196025c0ff81eb189e0244325402d896e081c00c85d1011607fc0e181eb189e192c048821b012d007609d81af0229006600c801d002a00b404e81af0ba204440a080ea805b006400a801d18a6088c08886c101d5006600e801519e600c400c802d0312012408b85e700e5012611187d2805b00746798019006200546ff80d718a601ca00ec015003a00b402e8ee10091017600a801d005a11d46f3833701a1012600a800d009211f408d4049831211f409d402d825a02840d78189024e088c09a401d803a00540068c53022a11f4093401d9cba0054006801d023611f409a401d8282005600e800d000e00b400a811512da038c01cce99025500560038015005a000c01c801d023e022c04d84b702320034051806d0e060fa426f809680730cd401c8d97017900e673480a51a9203c2016c007003a00540068039010200b4059805d0092365c09040498072001c04d813d02320c7c024812305ee186448b8e330406345403b404983ba012202ec019037a098402e402d8072001c04d80151a6204f200ec015000e0074629813c803b11d462980f912360fdc0168d9b0aa605ec00e402d8296029c00ece990259005600a8e1703121b040748e99028900560d78007002a00e4040891d0245005600381af02920cd419b810901f63a6409a400d9b6206f4010803508ea021401c800d002a122425b84b1091a159434f80ef00fa00b200acdb1037a346c00e80e703aa11d424484b7025a3a64088400d80420cdc04280bb081200d401c80211a36031400a8475081e105c08e8cf3013a003405a411d9b4635c409240bb881200d4042803900420cd400a8119082e042472e800d07ba103c38280ee810b36c40de8021066a005401a83951a0e001c00180bb064a007c19b8cd10812003420b8108801b0c940cd811d0252003404282851bb5042604683bd00e5022e045817718a60cd4046408b8212022c18f8d9718a60232084c10918a60452084c325011502ce03281088093028c374404397aa01ca019c1c51cf5006e0008049003602cc06980ad0086385c7698032816700846fc804680870104021401b8042011c0598e69073202b400d8df88013002422941578012273a0a9c00913a105460048ad6828b0024534413f80122b0209ec009154504ee00489c082730024561413780122aea09ac00914c904be0048a70825b0024531412b801226ea093c00914c104960048a6a82470024559412180122afa08fc0091511046e00489c2822f00245454115801226fa089c009137904460048a74821f0024537410980122b52083c00915bd04160048aaa8207002457440f780122a1207ac00915b103ce004813e81e3002455740ef80122ada075c00914ed03a60048a7c81bb002409c40d780122a92068c00914fd032600489ca818f002456e40bd80122a7a05cc00915cd02de0048ae4816b002454040b38012048a055c009153102760048a72812f002454d408d80122a32040c009152101ce0048a928093002408b40478012031a021c00900e500ce004803280470a2445582d4804300240408009008e012400081170042008c15f81390066002409180970085008e0048023015a020609f80090002045c01080150ca201cc023803318a6048a011c0090042011c024813900120324019812303960bdc14c8249058d008600480470066012409c8001022e39a405682f7004204fc12b834703fe008c03981e1083e1f140d6830e8047002402380490272192401940218012011c0008117009204e4010813e800b07ac23c81c1074206d400280230101000600483950001011e00481af0246386c0398047015a0744111811705e609ec15f40478012011a03fc2b700de0a2a01ec111015a0f0c01e406b80120002034c395006a01a403583711b62346c0768e6d06a60aa442a406b872a001a034c01f007212bc1a984af097e00241fb8371150e0cdc00483f715c20ef419a8ac4803f00e419c806900120cdc552806b07ee246c2598aa9036e0bcc00f869e80d712bc1a94069866e0bcc004806912360fdc552806b154e0cd46e18a9e80d700245318aa50d0a137c3aa8a7480d30cd40048aa5079e161454f836f05e6298c1c683ba8073002400b80391546))) (q (ReplayFast.packedGroup 6 0x46000800b010e002415e8d2705fd000e0d780050005003600d800b0021000e001801b040e004c00580171c2e0c0407381d7046208d4006832b057a0064176400d83ce00340f38d7d030a072400cc0af011d005e00580ad002202b400b88ab0095005e005806680230af44558302801b35f4155400380020cf400680031b260042001c0010036000c0124015831e01bc19e826280230004005807e801f0004005808700120af417f8d1d0611002e00081a3000e0044005801b0806003a008c00700d5002e003806b0002004470b80e31be6033c005810b0182087c05f401180020cf400080070022006c04380090052009404d83d101c90046000800701fa0c1c00880df00c1003e70b818a801b0134000400786720002001c33d0003000419b8003000e00346d14007800e041a006c00f0031000e0068002801f031468d40038006000407a801502a1003600b8003072a003401780b8801b005c000800d003e3554007401f8002003407b4017872a000400f8009002e000c00a8d49066a04fa00fc003003e000419a802100020bcc19a8395002a001c09f89b7021d008609c83bd020d007e19b8000803b053c1b180ac8033003c00d8ea1000d003e004801701ea006400e813701ce038400780f6803b000c05c847d025e036c03180f68033005c07a8019003a04da00cc01701ea006408280030172396c76980aa803b000c05c896d044602aa00cc003017206bc70a80ab044604da00bc0090132005c08281af1c2e05240558137025e092403880cd00f5005e0048099000602e400b80f71b1610e40de80ab02fa105c6a740178012005c7348935026d005e0048003017200ec055400980320024002830a8013005c004801d067208ba00ec0170042005c00481af1c2e007400c814f03ed0076121869e802f005c00e4009803e150c0048003067207da00fc2070032009c00e40099da6007c18583390011008619c806a803f000c19c8004803b0084023401b866e0cfc000c00101e5006619c8017801200340a940098006055a003c0030036031a002c543000e00140048017062e028404f81d2802f005c0358005000e0aac14c818f1b1637ac0de879f041d005e0028007000601ac19f8deb004606c415b88ab05bd002674c8005007e001e0358005054e04c400282a701c6001c20d88c8800f0014153800901c63b1c1ac8da9000d002619f8002800f000c0d182f302f6028c00282a701c6372c1d88403067a0a9c19482b51b1a0a8c133800905ce0b72002c007000a010405640098e3a1b5403c877c800f01ac002c3390007000c0028543015500160018017001203b40f18019018a001c00281528013000c0038153003203dc04a8147001204dc13a8e59059e393c126825104b213cc0e282a30126076c082817d05ee1b4a00cc147002e0024001861701b604dc11c824d04a204bc12c84f305320a9434740178006005c7208136802f000c6e48105000e054c6e580ab02fa002412280328013000c00481370c2e010472080f701ea0384007ce1f025d0026001854301560924004810503b60a5a004c0030a8602ac003816d02a5001e00180f31b62386c0de81e103c6041405581370492050c004800f000e02dc0bf8154801f000c6d881e3026e0784055800f08120ae2007c00301e636c40f081e31c36041400481370156346c34480b702e213542e285e4801302ac68d8db11b8208e40af821d064a02c405b400781e605c434182f705f203dc1fe8102800700040018dc909ba06bc0ed800900b2003c08c8d8b066e036c1b080070032005c093866b00e50066343866b0269005e1248132801f000c000800f066e002409881af0032005c04e81271b4e01ca00cc0eb0d0e369c09a40178012000c007813100020cdc70d8017049207140048003001e000426e8395035e076c02c8e1b0146001c04d86e2802f04ac08d88ab0191003e001800109ba06bc0ed800900b2386c103800f003a046c12481c506c21f52007c0090006372406281af001e03ac044809c801f000c00084dd035e076c00480591c3602540078081024609240e280a30dc5003e0018dc9018a386c0d781db001e02541b080a30dd60434021400f866e0002004c0031c361b0422d800902563a6408940098006386c3608e1708b600ac0508e5301d100161b08036800700240ff80170006185c002800f013a010402b8080800b07ac002400f8a8e0012001c017000636c400480050032362c02d80c501b6007c044800f0101007e0ff8117037e07ac028401983fe006408b81bf00e900660ff81eb0382006404e817d04921d6472787c280330bdc3e28d35012a1b8200bc00309ed002600280031b62005c2a1800903fe01d200bc0031b62001430b81130032005c73485470229006600280031b62035474c812b0ba203840f5811503fe017a002c0050a86047a002c019000a010409e4005800a04440018db11d2a04ea00cc0050d3e044406980031b6237e409d40058c2e0062001c1e303c2000c002811f0d3e007c09d8615013e04b200fc1e1000a047c00181e309361a7c08c80070132036404140198d3e092c0968cf30062002c06b80ff1d4204f2002c0030232001c00181e103c6151c08b800f01b200c403983870009003e08b829b024d000e0f0800100320cd4001801f001e0c942a3808d008a) (q (ReplayFast.packedGroup 2 0x401380010672001400184af035e003400780110026000400580870012074c1558d27039100460008015003a003e0088e17001e02b2008c01105d900360d780050016005c00c82bd05da003401e4019800200140d780170016021c0048019055611f40e440178036385c00b4019800612bc009c41702cd) (ReplayFast.packedGroup 0 0x7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23446 : (runProg 6 (evenMask 217) (s23446,get4 s23446 0) p23446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h70 h72 h74 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s23446 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6795,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2485,Z7634,Z2485,Z2485⟩,Z3864⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z5776 u36 36),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1421 91),Z7078,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2755,Z7784,Z2755,Z2755⟩,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z754,Z6149,Z754,Z754⟩,⟨Z1646,Z7309,Z1646,Z1646⟩,(R u121 Z2940 121),(R Z5015 u36 36)⟩,⟨⟨Z1003,Z6586,Z1003,Z1003⟩,⟨(R u44 Z2242 44),Z7439,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3210,Z5346⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5555 u42 42),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1232,(R Z6827 u119 119),Z1232,Z1232⟩,⟨(R Z2588 u98 98),(R Z7665 u119 119),(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R Z612 u74 74),(R Z5804 u42 42),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1494 u85 85),Z7110,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7811,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨Z787,Z6294,Z787,Z787⟩,⟨Z1851,Z7348,Z1851,Z1851⟩,(R u121 Z2979 121),Z5086⟩,⟨⟨Z1034,Z6664,Z1034,Z1034⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z7474,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,Z3270,(R Z5378 u36 36)⟩⟩,⟨⟨⟨Z176,Z5649,Z176,Z176⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6860,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2647,Z7699,Z2647,Z2647⟩,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5857,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1518,Z7142,Z1518,Z1518⟩,⟨Z2869,(R Z7846 u119 119),Z2869,Z2869⟩,(R Z4911 u36 36)⟩,⟨⟨Z830,Z6382,Z830,Z830⟩,⟨Z2011,Z7376,Z2011,Z2011⟩,(R Z3102 u108 108),Z5175⟩,⟨⟨(R u21 Z1097 21),Z6736,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z2431 u109 109),Z7506,(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3303,Z5417⟩⟩,⟨⟨⟨(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),Z5741,(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135)⟩,⟨(R u91 Z1383 91),Z7054,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2687,Z7722,Z2687,Z2687⟩,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u70 Z705 70),Z6000,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u27 Z1572 27),Z7166,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2903,Z4952⟩,⟨⟨Z921,Z6476,Z921,Z921⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7406,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,Z3174,Z5321⟩,⟨⟨(R u70 Z1140 70),Z6774,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2450,Z7540,Z2450,Z2450⟩,Z3574,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1202,Z6801,Z1202,Z1202⟩,⟨Z2541,Z7640,Z2541,Z2541⟩,Z3881⟩,⟨⟨(R u91 Z546 91),(R Z5783 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z7083,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2776 u38 38) u182 182),(R Z7789 u119 119),(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,(R (R Z4832 u8 8) u72 72)⟩,⟨⟨Z761,(R Z6162 u119 119),Z761,Z761⟩,⟨Z1653,Z7317,Z1653,Z1653⟩,(R u121 Z2944 121),(R Z5023 u42 42)⟩,⟨⟨Z1013,Z6606,Z1013,Z1013⟩,⟨(R u37 Z2284 37),Z7443,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3234,Z5356⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1242,Z6833,Z1242,Z1242⟩,⟨(R Z2592 u98 98),Z7675,(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z616 u108 108),Z5828,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1501,Z7115,Z1501,Z1501⟩,⟨Z2824,Z7816,Z2824,Z2824⟩,(R (R (R Z4870 u8 8) u42 42) u72 72)⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z6318,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R (R Z1866 u98 98) u108 108),Z7352,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u57 (R u27 Z3003 27) 57),(R Z5106 u42 42)⟩,⟨⟨Z1038,Z6686,Z1038,Z1038⟩,⟨Z2374,Z7478,Z2374,Z2374⟩,Z3275,Z5392⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5670 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u10 Z1324 10),Z6870,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2652,(R Z7703 u119 119),Z2652,Z2652⟩,(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z674,Z5863,Z674,Z674⟩,⟨Z1528,Z7147,Z1528,Z1528⟩,⟨Z2874,(R Z7852 u119 119),Z2874,Z2874⟩,Z4918⟩,⟨⟨Z884,(R Z6396 u119 119),Z884,Z884⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168),(R Z7386 u119 119),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168)⟩,(R u57 Z3117 57),Z5230⟩,⟨⟨(R u21 Z1104 21),Z6742,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2438,Z7513,Z2438,Z2438⟩,Z3309,(R Z5422 u42 42)⟩⟩,⟨⟨⟨(R u103 Z346 103),Z5749,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1388 91),Z7062,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2692,(R Z7728 u119 119),Z2692,Z2692⟩,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R u70 Z712 70),Z6014,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1586 91),(R Z7172 u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2907 u119 119),(R Z4956 u36 36)⟩,⟨⟨Z931,(R Z6486 u119 119),Z931,Z931⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7423,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,Z3181,Z5327⟩,⟨⟨(R u21 Z1151 21),Z6778,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2454 44),(R Z7544 u119 119),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3620,(R Z5475 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5542 u36 36) u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1210,Z6805,Z1210,Z1210⟩,⟨Z2554,Z7654,Z2554,Z2554⟩,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z565,(R Z5792 u42 42),Z565,Z565⟩,⟨(R u91 Z1429 91),Z7089,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2790,Z7803,Z2790,Z2790⟩,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z773,Z6250,Z773,Z773⟩,⟨Z1657,Z7335,Z1657,Z1657⟩,(R u57 Z2953 57),(R Z5027 u42 42)⟩,⟨⟨Z1022,Z6617,Z1022,Z1022⟩,⟨(R u37 Z2296 37),Z7458,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3262 u119 119),(R Z5363 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5584,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1251 u72 72),(R Z6837 u119 119),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2606,Z7679,Z2606,Z2606⟩,(R (R (R Z4759 u8 8) u42 42) u72 72)⟩,⟨⟨Z628,Z5847,Z628,Z628⟩,⟨Z1506,Z7120,Z1506,Z1506⟩,⟨Z2860,(R Z7835 u119 119),Z2860,Z2860⟩,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z813,Z6346,Z813,Z813⟩,⟨(R u37 Z1885 37),Z7366,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 (R u91 Z3038 91) 121),(R Z5128 u36 36)⟩,⟨⟨(R u21 Z1044 21),(R Z6702 u119 119),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7482,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3279,Z5404⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5714 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1358 u74 74),Z6874,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2660,Z7708,Z2660,Z2660⟩,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z681,Z5958,Z681,Z681⟩,⟨Z1545,Z7151,Z1545,Z1545⟩,Z2879,Z4940⟩,⟨⟨Z898,Z6458,Z898,Z898⟩,⟨Z2054,Z7391,Z2054,Z2054⟩,(R u121 Z3144 121),Z5261⟩,⟨⟨Z1113,(R Z6746 u119 119),Z1113,Z1113⟩,⟨(R u44 Z2442 44),Z7519,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3341,Z5432⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z5753 u36 36) u42 42),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1392 91),(R Z7066 u119 119),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2698,(R Z7732 u119 119),Z2698,Z2698⟩,(R (R (R Z4817 u8 8) u42 42) u72 72)⟩,⟨⟨Z724,Z6026,Z724,Z724⟩,⟨(R u91 Z1596 91),Z7298,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2930 121),Z4968⟩,⟨⟨(R u27 Z941 27),Z6510,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z2217 u108 108),Z7429,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3199,Z5335⟩,⟨⟨(R u21 Z1161 21),Z6784,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2469,(R Z7555 u119 119),Z2469,Z2469⟩,Z3830,Z5496⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5547 u36 36),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1224 u8 8) u152 152),Z6823,(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨(R u34 Z2561 34),Z7661,(R u34 Z2561 34),(R u34 Z2561 34)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5796 u42 42),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u21 Z1455 21),(R Z7093 u119 119),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R Z2800 u102 102) u117 117),Z7807,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z777,Z6274,Z777,Z777⟩,⟨(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163),Z7340,(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163),(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163)⟩,(R u121 Z2975 121),Z5076⟩,⟨⟨Z1029,(R Z6622 u119 119),Z1029,Z1029⟩,⟨Z2345,Z7464,Z2345,Z2345⟩,Z3266,Z5371⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z5607,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6854 u119 119),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2642 u119 119),(R Z7683 u119 119),(R Z2642 u119 119),(R Z2642 u119 119)⟩,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z5851,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨Z1512,Z7125,Z1512,Z1512⟩,⟨Z2865,(R Z7840 u119 119),Z2865,Z2865⟩,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z6366,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7372,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z3074,(R Z5155 u36 36)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R Z6710 u119 119),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨Z2401,Z7487,Z2401,Z2401⟩,Z3283,Z5409⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z5734,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R u91 Z1379 91),(R Z6881 u119 119),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2674,Z7718,Z2674,Z2674⟩,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u10 Z690 10),Z5982,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1549,(R Z7161 u119 119),Z1549,Z1549⟩,Z2899,Z4946⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z6464,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u121 Z2100 121),Z7400,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3167,Z5313⟩,⟨⟨Z1136,Z6768,Z1136,Z1136⟩,⟨(R u44 Z2446 44),Z7533,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3515,Z5441⟩⟩,⟨⟨⟨(R u10 Z471 10),(R (R Z5757 u36 36) u42 42),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1398 27),Z7073,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7773,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z739,Z6122,Z739,Z739⟩,⟨Z1621,Z7303,Z1621,Z1621⟩,(R u121 Z2934 121),(R Z4993 u42 42)⟩,⟨⟨Z989,Z6522,Z989,Z989⟩,⟨Z2222,Z7433,Z2222,Z2222⟩,Z3206,Z5340⟩,⟨⟨Z1182,Z6789,Z1182,Z1182⟩,⟨Z2476,Z7560,Z2476,Z2476⟩,Z3840,(R Z5511 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5529,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1199 u119 119),Z6797,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2486 u108 108),Z7635,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3874⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z5778 u36 36),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1422 91),Z7079,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2764,(R Z7785 u119 119),Z2764,Z2764⟩,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z755,Z6151,Z755,Z755⟩,⟨Z1647,Z7312,Z1647,Z1647⟩,(R u121 Z2941 121),(R Z5017 u36 36)⟩,⟨⟨Z1005,Z6590,Z1005,Z1005⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z7440,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,Z3211,Z5349⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,Z6828,Z1236,Z1236⟩,⟨Z2589,Z7666,Z2589,Z2589⟩,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5805 u42 42),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1495 u85 85),Z7112,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2807,Z7812,Z2807,Z2807⟩,(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨Z796,Z6302,Z796,Z796⟩,⟨Z1854,Z7349,Z1854,Z1854⟩,(R u121 Z2980 121),Z5087⟩,⟨⟨Z1035,(R Z6666 u119 119),Z1035,Z1035⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z7475,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,Z3271,(R Z5379 u36 36)⟩⟩,⟨⟨⟨Z177,Z5659,Z177,Z177⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6861 u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2648,Z7700,Z2648,Z2648⟩,(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5860,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1519,(R Z7143 u119 119),Z1519,Z1519⟩,⟨Z2871,Z7847,Z2871,Z2871⟩,(R Z4912 u42 42)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6384,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168),Z7383,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168)⟩,(R Z3103 u108 108),Z5177⟩,⟨⟨(R u21 Z1099 21),Z6737,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2435,Z7507,Z2435,Z2435⟩,Z3305,Z5418⟩⟩,⟨⟨⟨(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),Z5746,(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135)⟩,⟨(R u91 Z1384 91),Z7056,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2688,Z7724,Z2688,Z2688⟩,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u70 Z706 70),Z6005,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1580 91),Z7167,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2904,Z4953⟩,⟨⟨Z922,Z6478,Z922,Z922⟩,⟨(R (R Z2166 u74 74) u108 108),Z7407,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3176,Z5322⟩,⟨⟨(R u70 Z1141 70),Z6775,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2451,Z7541,Z2451,Z2451⟩,Z3575,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5537,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z6802,Z1205,Z1205⟩,⟨(R u34 Z2547 34),(R Z7641 u119 119),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3883⟩,⟨⟨(R u91 Z548 91),(R Z5784 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z7084,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2777 u38 38) u182 182),Z7791,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z764,Z6166,Z764,Z764⟩,⟨Z1654,(R Z7318 u119 119),Z1654,Z1654⟩,(R u121 Z2945 121),(R Z5024 u42 42)⟩,⟨⟨Z1014,Z6607,Z1014,Z1014⟩,⟨(R u37 Z2285 37),Z7453,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3258 u119 119),Z5360⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5579,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1248 u72 72),Z6834,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2593 u98 98),(R Z7676 u119 119),(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5829,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1503,(R Z7116 u119 119),Z1503,Z1503⟩,⟨(R (R Z2829 u39 39) u183 183),(R Z7817 u119 119),(R (R Z2829 u39 39) u183 183),(R (R Z2829 u39 39) u183 183)⟩,(R (R (R Z4872 u8 8) u42 42) u72 72)⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z6320,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R Z1867 u98 98),Z7362,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u57 (R u27 Z3012 27) 57),Z5111⟩,⟨⟨Z1039,Z6690,Z1039,Z1039⟩,⟨(R (R Z2376 u102 102) u109 109),Z7479,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3276,Z5397⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5709 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1329,Z6871,Z1329,Z1329⟩,⟨Z2654,Z7704,Z2654,Z2654⟩,(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z675,Z5869,Z675,Z675⟩,⟨Z1535,Z7148,Z1535,Z1535⟩,Z2875,Z4923⟩,⟨⟨Z885,Z6398,Z885,Z885⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168),Z7388,(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168)⟩,(R u57 Z3118 57),Z5231⟩,⟨⟨Z1106,Z6743,Z1106,Z1106⟩,⟨Z2439,Z7514,Z2439,Z2439⟩,Z3310,Z5426⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5750,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1389 91),Z7063,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2693,Z7729,Z2693,Z2693⟩,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z713,Z6016,Z713,Z713⟩,⟨(R u91 Z1590 91),Z7293,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2908 u119 119),(R Z4957 u42 42)⟩,⟨⟨Z933,(R Z6488 u119 119),Z933,Z933⟩,⟨Z2170,Z7425,Z2170,Z2170⟩,Z3192,Z5329⟩,⟨⟨(R u21 Z1152 21),Z6779,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2455,Z7545,Z2455,Z2455⟩,Z3739,Z5490⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5544 u36 36),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1214,Z6818,Z1214,Z1214⟩,⟨(R u34 Z2557 34),Z7656,(R u34 Z2557 34),(R u34 Z2557 34)⟩,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z570,(R Z5793 u42 42),Z570,Z570⟩,⟨(R u91 Z1430 91),Z7090,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2792,Z7804,Z2792,Z2792⟩,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z774,Z6258,Z774,Z774⟩,⟨Z1658,Z7337,Z1658,Z1658⟩,(R u57 Z2955 57),(R Z5028 u42 42)⟩,⟨⟨Z1025,Z6618,Z1025,Z1025⟩,⟨Z2299,(R Z7459 u119 119),Z2299,Z2299⟩,(R Z3263 u119 119),(R Z5364 u42 42)⟩⟩,⟨⟨⟨Z139,(R Z5588 u36 36),Z139,Z139⟩,⟨(R Z1252 u72 72),Z6838,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2613,(R Z7680 u119 119),Z2613,Z2613⟩,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z5848,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1507,Z7122,Z1507,Z1507⟩,⟨Z2861,Z7836,Z2861,Z2861⟩,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z815,Z6354,Z815,Z815⟩,⟨(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u165 165),Z7367,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u165 165),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u165 165)⟩,(R u121 (R u91 Z3040 91) 121),Z5136⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R Z6704 u119 119),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨Z2382,Z7483,Z2382,Z2382⟩,Z3280,Z5405⟩⟩,⟨⟨⟨(R u70 Z290 70),(R Z5718 u42 42),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u27 Z1364 27),Z6875,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2662,Z7709,Z2662,Z2662⟩,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u10 Z683 10),Z5966,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1546,Z7158,Z1546,Z1546⟩,Z2896,Z4941⟩,⟨⟨Z901,Z6461,Z901,Z901⟩,⟨(R (R Z2063 u72 72) u102 102),Z7392,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,Z3158,(R (R Z5268 u36 36) u42 42)⟩,⟨⟨(R u70 Z1133 70),Z6764,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2443,(R Z7520 u119 119),Z2443,Z2443⟩,Z3508,(R Z5433 u36 36)⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z5754 u36 36) u42 42),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1393 91),Z7068,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2699,Z7770,Z2699,Z2699⟩,(R (R Z4818 u8 8) u72 72)⟩,⟨⟨Z726,Z6106,Z726,Z726⟩,⟨(R u91 Z1597 91),Z7299,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2931 121),(R Z4970 u42 42)⟩,⟨⟨(R u27 Z945 27),Z6512,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2219 u108 108),Z7430,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3200,Z5337⟩,⟨⟨(R u21 Z1164 21),Z6785,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2470,Z7557,Z2470,Z2470⟩,Z3833,Z5505⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5548 u36 36),Z88,Z88⟩,⟨(R (R Z1225 u8 8) u152 152),Z6824,(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨Z2568,Z7662,Z2568,Z2568⟩,(R (R (R Z4742 u8 8) u42 42) u72 72)⟩,⟨⟨(R u44 Z583 44),(R Z5798 u42 42),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u21 Z1456 21),Z7094,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2801 u117 117),Z7808,(R Z2801 u117 117),(R Z2801 u117 117)⟩,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z778,Z6282,Z778,Z778⟩,⟨(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163),(R Z7341 u119 119),(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163),(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163)⟩,(R u121 Z2976 121),Z5077⟩,⟨⟨Z1031,Z6626,Z1031,Z1031⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z7465,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,Z3267,Z5372⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R Z5608 u36 36) u42 42),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6857,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2644,(R Z7685 u119 119),Z2644,Z2644⟩,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨Z645,Z5852,Z645,Z645⟩,⟨Z1513,(R Z7126 u119 119),Z1513,Z1513⟩,⟨Z2866,Z7841,Z2866,Z2866⟩,Z4907⟩,⟨⟨(R Z827 u72 72),Z6370,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z7373,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,Z3096,(R Z5158 u42 42)⟩,⟨⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z6732,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R (R Z2403 u39 39) u175 175),(R Z7488 u119 119),(R (R Z2403 u39 39) u175 175),(R (R Z2403 u39 39) u175 175)⟩,Z3292,Z5410⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z5735,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R u91 Z1380 91),Z6882,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2680,Z7719,Z2680,Z2680⟩,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R u70 Z699 70),Z5986,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1551,Z7163,Z1551,Z1551⟩,Z2900,Z4947⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z6470,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u121 Z2106 121),Z7402,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3169,Z5315⟩,⟨⟨(R u70 Z1137 70),Z6770,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u44 Z2447 44),Z7534,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3539,Z5442⟩⟩,⟨⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R Z5758 u36 36) u42 42),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u27 Z1399 27),Z7074,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7774 u119 119),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z751,Z6126,Z751,Z751⟩,⟨Z1622,Z7304,Z1622,Z1622⟩,(R u121 Z2937 121),(R Z5003 u42 42)⟩,⟨⟨Z992,(R Z6526 u119 119),Z992,Z992⟩,⟨(R u44 Z2229 44),Z7435,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3207,Z5341⟩,⟨⟨(R Z1195 u85 85),Z6790,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2477,(R Z7562 u119 119),Z2477,Z2477⟩,Z3858,(R Z5512 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5530,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z6798,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2487 u108 108),Z7637,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3875⟩,⟨⟨(R u91 Z541 91),(R Z5779 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R Z7080 u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2766,Z7786,Z2766,Z2766⟩,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨Z758,Z6154,Z758,Z758⟩,⟨Z1648,Z7314,Z1648,Z1648⟩,(R u121 Z2942 121),(R Z5021 u42 42)⟩,⟨⟨Z1008,(R Z6594 u119 119),Z1008,Z1008⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z7441,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,Z3219,Z5350⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5574,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1238,Z6830,Z1238,Z1238⟩,⟨(R Z2590 u98 98),Z7673,(R Z2590 u98 98),(R Z2590 u98 98)⟩,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5811 u42 42),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1499 u85 85),Z7113,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2811,(R Z7813 u119 119),Z2811,Z2811⟩,(R (R (R Z4868 u8 8) u42 42) u72 72)⟩,⟨⟨(R (R Z798 u8 8) u144 144),Z6304,(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1863,Z7350,Z1863,Z1863⟩,(R u121 Z2981 121),Z5088⟩,⟨⟨Z1036,Z6678,Z1036,Z1036⟩,⟨Z2368,Z7476,Z2368,Z2368⟩,Z3272,(R Z5384 u42 42)⟩⟩,⟨⟨⟨Z183,Z5660,Z183,Z183⟩,⟨Z1307,Z6862,Z1307,Z1307⟩,⟨Z2649,Z7701,Z2649,Z2649⟩,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z671,Z5861,Z671,Z671⟩,⟨Z1520,Z7144,Z1520,Z1520⟩,⟨Z2872,(R Z7849 u119 119),Z2872,Z2872⟩,Z4913⟩,⟨⟨(R u65 Z859 65),Z6390,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168),Z7384,(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168),(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168)⟩,(R u57 Z3106 57),Z5191⟩,⟨⟨(R u21 Z1100 21),Z6739,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2436 44),Z7509,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3306,Z5420⟩⟩,⟨⟨⟨(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),Z5747,(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135)⟩,⟨(R u91 Z1385 91),Z7057,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2689,(R Z7725 u119 119),Z2689,Z2689⟩,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z707,Z6007,Z707,Z707⟩,⟨(R u91 Z1584 91),(R Z7168 u119 119),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2905,Z4954⟩,⟨⟨Z927,Z6482,Z927,Z927⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7408,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,Z3178,Z5325⟩,⟨⟨(R Z1143 u85 85),Z6776,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2452 44),Z7542,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3589,(R (R Z5464 u36 36) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5538,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1206,Z6803,Z1206,Z1206⟩,⟨(R u34 Z2551 34),Z7642,(R u34 Z2551 34),(R u34 Z2551 34)⟩,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),(R Z5789 u42 42),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),Z7086,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2778 u38 38) u182 182),(R Z7794 u119 119),(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z771,Z6238,Z771,Z771⟩,⟨Z1655,Z7332,Z1655,Z1655⟩,(R u57 Z2947 57),(R Z5025 u42 42)⟩,⟨⟨Z1015,Z6614,Z1015,Z1015⟩,⟨(R u37 Z2291 37),Z7455,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3259 u119 119),Z5361⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5580,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1249,Z6835,Z1249,Z1249⟩,⟨Z2594,Z7677,Z2594,Z2594⟩,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z618,Z5840,Z618,Z618⟩,⟨Z1504,Z7117,Z1504,Z1504⟩,⟨(R (R Z2830 u39 39) u183 183),Z7833,(R (R Z2830 u39 39) u183 183),(R (R Z2830 u39 39) u183 183)⟩,(R (R (R Z4873 u8 8) u42 42) u72 72)⟩,⟨⟨Z804,Z6326,Z804,Z804⟩,⟨(R (R Z1868 u98 98) u108 108),Z7364,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u57 (R u27 Z3014 27) 57),Z5116⟩,⟨⟨Z1040,(R Z6694 u119 119),Z1040,Z1040⟩,⟨(R (R Z2377 u102 102) u109 109),Z7480,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3277,Z5401⟩⟩,⟨⟨⟨Z191,(R Z5710 u36 36),Z191,Z191⟩,⟨(R Z1354 u74 74),(R Z6872 u119 119),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2656,Z7706,Z2656,Z2656⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z677 10),Z5870,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1540,Z7149,Z1540,Z1540⟩,Z2876,Z4938⟩,⟨⟨Z894,Z6450,Z894,Z894⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z7389,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,(R u121 Z3132 121),Z5234⟩,⟨⟨Z1108,Z6744,Z1108,Z1108⟩,⟨(R u44 Z2440 44),Z7516,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3312,Z5427⟩⟩,⟨⟨⟨Z406,Z5751,Z406,Z406⟩,⟨(R u91 Z1390 91),Z7064,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2695,(R Z7730 u119 119),Z2695,Z2695⟩,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u70 Z717 70),Z6018,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u91 Z1591 91),Z7295,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2909 u119 119),Z4960⟩,⟨⟨Z934,Z6490,Z934,Z934⟩,⟨(R u44 Z2172 44),Z7426,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3196,Z5333⟩,⟨⟨Z1158,Z6781,Z1158,Z1158⟩,⟨Z2463,Z7552,Z2463,Z2463⟩,Z3763,Z5493⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z5545 u36 36),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1216,Z6820,Z1216,Z1216⟩,⟨(R u34 Z2558 34),Z7657,(R u34 Z2558 34),(R u34 Z2558 34)⟩,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u10 Z576 10),(R Z5794 u42 42),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1447,Z7091,Z1447,Z1447⟩,⟨Z2794,Z7805,Z2794,Z2794⟩,(R (R (R Z4850 u8 8) u42 42) u72 72)⟩,⟨⟨Z775,Z6262,Z775,Z775⟩,⟨Z1765,Z7338,Z1765,Z1765⟩,(R u121 Z2973 121),Z5072⟩,⟨⟨Z1027,Z6619,Z1027,Z1027⟩,⟨Z2329,Z7462,Z2329,Z2329⟩,Z3264,Z5366⟩⟩,⟨⟨⟨Z141,Z5604,Z141,Z141⟩,⟨(R Z1253 u72 72),Z6850,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2616,Z7681,Z2616,Z2616⟩,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z5849,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1510,Z7123,Z1510,Z1510⟩,⟨Z2862,Z7837,Z2862,Z2862⟩,(R (R Z4889 u8 8) u72 72)⟩,⟨⟨Z816,Z6356,Z816,Z816⟩,⟨(R u103 (R u101 Z1985 101) 103),(R Z7368 u119 119),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u121 (R u91 Z3041 91) 121),Z5144⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),Z6706,(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨Z2392,(R Z7484 u119 119),Z2392,Z2392⟩,Z3281,Z5407⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),(R Z5721 u42 42),(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u27 Z1377 27),(R Z6876 u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2665,(R Z7710 u119 119),Z2665,Z2665⟩,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u10 Z684 10),Z5970,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1547,Z7159,Z1547,Z1547⟩,Z2897,(R Z4942 u36 36)⟩,⟨⟨(R (R Z904 u2 2) u146 146),Z6462,(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R u57 Z2076 57),(R Z7395 u119 119),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3160,Z5294⟩,⟨⟨Z1134,Z6765,Z1134,Z1134⟩,⟨Z2444,Z7521,Z2444,Z2444⟩,Z3510,(R Z5434 u42 42)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z5755 u36 36) u42 42),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,Z7070,Z1394,Z1394⟩,⟨(R u37 Z2703 37),Z7771,(R u37 Z2703 37),(R u37 Z2703 37)⟩,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z728,Z6110,Z728,Z728⟩,⟨Z1606,Z7301,Z1606,Z1606⟩,(R u121 Z2932 121),Z4972⟩,⟨⟨(R u91 Z967 91),Z6514,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2220 u108 108),Z7431,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3201,Z5338⟩,⟨⟨Z1173,Z6787,Z1173,Z1173⟩,⟨Z2471,Z7558,Z2471,Z2471⟩,Z3835,Z5509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5552 u42 42),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1228,Z6825,Z1228,Z1228⟩,⟨Z2578,Z7663,Z2578,Z2578⟩,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z596,(R Z5799 u42 42),Z596,Z596⟩,⟨Z1470,Z7107,Z1470,Z1470⟩,⟨(R (R Z2802 u102 102) u117 117),Z7809,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z780,Z6284,Z780,Z780⟩,⟨Z1799,Z7342,Z1799,Z1799⟩,(R u121 Z2977 121),(R Z5078 u36 36)⟩,⟨⟨Z1032,Z6654,Z1032,Z1032⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R Z7466 u119 119),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,Z3268,(R Z5376 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R Z5615 u36 36),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6858,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2645 u119 119),Z7686,(R Z2645 u119 119),(R Z2645 u119 119)⟩,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5853,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1515,Z7127,Z1515,Z1515⟩,⟨Z2867,(R Z7842 u119 119),Z2867,Z2867⟩,Z4908⟩,⟨⟨(R Z828 u72 72),Z6372,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7374,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,Z3100,(R Z5163 u42 42)⟩,⟨⟨Z1095,Z6733,Z1095,Z1095⟩,⟨(R (R Z2404 u39 39) u175 175),Z7503,(R (R Z2404 u39 39) u175 175),(R (R Z2404 u39 39) u175 175)⟩,Z3299,Z5412⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z5736,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u91 Z1381 91),(R Z6883 u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2684,Z7720,Z2684,Z2684⟩,(R (R (R Z4804 u8 8) u42 42) u72 72)⟩,⟨⟨Z700,Z5994,Z700,Z700⟩,⟨(R u27 Z1564 27),Z7164,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2901,Z4949⟩,⟨⟨Z910,Z6472,Z910,Z910⟩,⟨(R (R Z2112 u97 97) u109 109),Z7403,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3172,Z5316⟩,⟨⟨(R u70 Z1138 70),Z6771,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u44 Z2448 44),Z7535,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3564,Z5443⟩⟩,⟨⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z5774 u36 36),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1401 27),Z7076,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7782,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z752,Z6134,Z752,Z752⟩,⟨Z1626,(R Z7305 u119 119),Z1626,Z1626⟩,(R u121 Z2938 121),(R (R Z5012 u36 36) u42 42)⟩,⟨⟨Z1001,Z6570,Z1001,Z1001⟩,⟨(R u44 Z2230 44),Z7436,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3208,(R Z5342 u36 36)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6791 u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2481,(R Z7564 u119 119),Z2481,Z2481⟩,Z3859,Z5518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R Z5532 u36 36),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨Z1201,Z6800,Z1201,Z1201⟩,⟨(R u121 Z2516 121),Z7638,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3880⟩,⟨⟨(R u91 Z544 91),(R Z5780 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z7081,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2774 u38 38) u182 182),Z7788,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z759,Z6158,Z759,Z759⟩,⟨Z1652,Z7315,Z1652,Z1652⟩,(R u121 Z2943 121),(R Z5022 u42 42)⟩,⟨⟨Z1012,Z6605,Z1012,Z1012⟩,⟨(R u37 Z2278 37),(R Z7442 u119 119),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3233,Z5352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5576,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1240,Z6831,Z1240,Z1240⟩,⟨(R Z2591 u98 98),Z7674,(R Z2591 u98 98),(R Z2591 u98 98)⟩,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5814 u42 42),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1500,Z7114,Z1500,Z1500⟩,⟨Z2813,(R Z7815 u119 119),Z2813,Z2813⟩,(R (R (R Z4869 u8 8) u42 42) u72 72)⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z6306,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z7351 u119 119),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u121 Z2982 121),(R Z5093 u42 42)⟩,⟨⟨Z1037,(R Z6682 u119 119),Z1037,Z1037⟩,⟨Z2371,(R Z7477 u119 119),Z2371,Z2371⟩,Z3273,(R Z5386 u42 42)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5662,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u10 Z1321 10),Z6869,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2651,Z7702,Z2651,Z2651⟩,(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R u10 Z672 10),Z5862,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1521 u158 158),Z7146,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨Z2873,Z7850,Z2873,Z2873⟩,Z4914⟩,⟨⟨Z883,(R Z6394 u119 119),Z883,Z883⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168),Z7385,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168)⟩,(R u57 Z3112 57),Z5206⟩,⟨⟨(R u21 Z1102 21),Z6740,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2437,(R Z7510 u119 119),Z2437,Z2437⟩,Z3308,(R Z5421 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z326 u5 5) u39 39) u135 135),Z5748,(R (R (R Z326 u5 5) u39 39) u135 135),(R (R (R Z326 u5 5) u39 39) u135 135)⟩,⟨(R u91 Z1387 91),Z7060,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2690,Z7726,Z2690,Z2690⟩,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u70 Z711 70),Z6010,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u91 Z1585 91),(R Z7170 u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2906 u119 119),Z4955⟩,⟨⟨Z930,Z6484,Z930,Z930⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z7409 u119 119),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z3180,Z5326⟩,⟨⟨Z1148,(R Z6777 u119 119),Z1148,Z1148⟩,⟨(R u44 Z2453 44),Z7543,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3593,(R Z5468 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1208,(R Z6804 u119 119),Z1208,Z1208⟩,⟨(R u34 Z2553 34),Z7652,(R u34 Z2553 34),(R u34 Z2553 34)⟩,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u91 Z558 91),(R Z5790 u42 42),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z7087,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2779 u38 38) u182 182),(R Z7796 u119 119),(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,(R (R (R Z4840 u8 8) u42 42) u72 72)⟩,⟨⟨Z772,Z6246,Z772,Z772⟩,⟨Z1656,Z7334,Z1656,Z1656⟩,(R u57 Z2950 57),(R Z5026 u42 42)⟩,⟨⟨Z1021,Z6616,Z1021,Z1021⟩,⟨(R u37 Z2294 37),Z7457,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3260,Z5362⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5583,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1250 u72 72),Z6836,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2600,Z7678,Z2600,Z2600⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z622,Z5841,Z622,Z622⟩,⟨Z1505,Z7119,Z1505,Z1505⟩,⟨Z2859,Z7834,Z2859,Z2859⟩,(R (R (R Z4874 u8 8) u42 42) u72 72)⟩,⟨⟨Z806,Z6330,Z806,Z806⟩,⟨(R (R Z1870 u98 98) u108 108),Z7365,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u121 (R u91 Z3029 91) 121),(R Z5117 u36 36)⟩,⟨⟨Z1041,Z6698,Z1041,Z1041⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z7481 u119 119),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3278,Z5403⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5713 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1355,Z6873,Z1355,Z1355⟩,⟨Z2658,Z7707,Z2658,Z2658⟩,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u10 Z678 10),Z5871,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1543,(R Z7150 u119 119),Z1543,Z1543⟩,Z2878,Z4939⟩,⟨⟨Z896,Z6452,Z896,Z896⟩,⟨(R u103 Z2043 103),(R Z7390 u119 119),(R u103 Z2043 103),(R u103 Z2043 103)⟩,(R u121 Z3138 121),(R Z5259 u42 42)⟩,⟨⟨Z1110,Z6745,Z1110,Z1110⟩,⟨(R u44 Z2441 44),Z7517,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3314,Z5431⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),Z5752,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1391 91),Z7065,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2696,Z7731,Z2696,Z2696⟩,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z720 u74 74),(R Z6022 u119 119),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1592 91),Z7296,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2929 57),Z4964⟩,⟨⟨Z935,Z6498,Z935,Z935⟩,⟨(R u44 Z2175 44),Z7428,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3198,Z5334⟩,⟨⟨(R u21 Z1160 21),Z6782,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2465,Z7554,Z2465,Z2465⟩,Z3787,Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5546 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1219,Z6821,Z1219,Z1219⟩,⟨(R u34 Z2560 34),(R Z7658 u119 119),(R u34 Z2560 34),(R u34 Z2560 34)⟩,(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5795 u42 42),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u21 Z1449 21),Z7092,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2797,(R Z7806 u119 119),Z2797,Z2797⟩,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z776,Z6270,Z776,Z776⟩,⟨(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163),Z7339,(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163),(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163)⟩,(R u121 Z2974 121),Z5075⟩,⟨⟨Z1028,Z6620,Z1028,Z1028⟩,⟨Z2332,Z7463,Z2332,Z2332⟩,Z3265,Z5370⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z5605,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6853,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2641 u119 119),Z7682,(R Z2641 u119 119),(R Z2641 u119 119)⟩,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z5850,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1511,Z7124,Z1511,Z1511⟩,⟨Z2863,(R Z7838 u119 119),Z2863,Z2863⟩,(R (R Z4893 u8 8) u72 72)⟩,⟨⟨Z819,Z6358,Z819,Z819⟩,⟨(R u103 (R u101 Z1986 101) 103),Z7371,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u44 Z3069 44),Z5147⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),Z6708,(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨Z2398,(R Z7486 u119 119),Z2398,Z2398⟩,Z3282,Z5408⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z5732,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R u91 Z1378 91),Z6878,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2670 u36 36) u180 180),Z7711,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z687,Z5974,Z687,Z687⟩,⟨Z1548,Z7160,Z1548,Z1548⟩,Z2898,(R Z4943 u42 42)⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z6463,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u121 Z2093 121),Z7399,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3166,Z5297⟩,⟨⟨(R u70 Z1135 70),Z6767,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2445,Z7531,Z2445,Z2445⟩,Z3512,Z5437⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z5756 u36 36) u42 42),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),Z7071,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7772,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,(R (R Z4820 u8 8) u72 72)⟩,⟨⟨Z733,Z6114,Z733,Z733⟩,⟨Z1620,Z7302,Z1620,Z1620⟩,(R u121 Z2933 121),(R Z4982 u42 42)⟩,⟨⟨(R u91 Z971 91),Z6518,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2221 u108 108),(R Z7432 u119 119),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3204,Z5339⟩,⟨⟨Z1180,Z6788,Z1180,Z1180⟩,⟨Z2475,(R Z7559 u119 119),Z2475,Z2475⟩,Z3837,Z5510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z5553 u42 42),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1231,Z6826,Z1231,Z1231⟩,⟨Z2580,Z7664,Z2580,Z2580⟩,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z608,(R Z5803 u42 42),Z608,Z608⟩,⟨Z1489,Z7109,Z1489,Z1489⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z7810 u119 119),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72)⟩,⟨⟨Z781,(R Z6286 u119 119),Z781,Z781⟩,⟨Z1850,Z7345,Z1850,Z1850⟩,(R u121 Z2978 121),Z5081⟩,⟨⟨Z1033,Z6662,Z1033,Z1033⟩,⟨(R (R Z2353 u38 38) u174 174),Z7467,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3269,(R Z5377 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z5621 u42 42),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6859,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2646 u119 119),Z7697,(R Z2646 u119 119),(R Z2646 u119 119)⟩,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5854,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1517,Z7139,Z1517,Z1517⟩,⟨Z2868,Z7843,Z2868,Z2868⟩,Z4910⟩,⟨⟨(R Z829 u72 72),Z6378,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R Z7375 u119 119),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R Z3101 u108 108),Z5174⟩,⟨⟨(R u21 Z1096 21),Z6734,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2406 u39 39) u175 175),Z7504,(R (R Z2406 u39 39) u175 175),(R (R Z2406 u39 39) u175 175)⟩,Z3301,Z5415⟩⟩,⟨⟨⟨Z300,Z5737,Z300,Z300⟩,⟨(R u91 Z1382 91),Z7053,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2686,(R Z7721 u119 119),Z2686,Z2686⟩,(R (R Z4805 u8 8) u72 72)⟩,⟨⟨Z701,Z5998,Z701,Z701⟩,⟨(R u27 Z1566 27),(R Z7165 u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2902,Z4951⟩,⟨⟨Z920,Z6474,Z920,Z920⟩,⟨(R (R Z2164 u98 98) u108 108),Z7405,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3173,Z5320⟩,⟨⟨Z1139,Z6773,Z1139,Z1139⟩,⟨Z2449,(R Z7537 u119 119),Z2449,Z2449⟩,Z3568,Z5452⟩⟩,⟨⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z5775 u36 36),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1403 27),Z7077,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2753,Z7783,Z2753,Z2753⟩,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z753,Z6138,Z753,Z753⟩,⟨Z1643,Z7308,Z1643,Z1643⟩,(R u121 Z2939 121),(R Z5013 u36 36)⟩,⟨⟨Z1002,Z6578,Z1002,Z1002⟩,⟨(R u44 Z2233 44),Z7438,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3209,Z5345⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z6794,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2483 u108 108),(R Z7566 u119 119),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3861,Z5519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23446 ok23446)
