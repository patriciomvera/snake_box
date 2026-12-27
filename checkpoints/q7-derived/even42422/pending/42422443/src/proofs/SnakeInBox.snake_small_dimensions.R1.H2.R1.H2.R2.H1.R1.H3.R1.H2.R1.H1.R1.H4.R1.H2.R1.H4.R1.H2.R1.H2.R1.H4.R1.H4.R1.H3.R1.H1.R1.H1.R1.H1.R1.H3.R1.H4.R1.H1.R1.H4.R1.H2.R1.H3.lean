import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s24076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837764098355052588) (lf 57349) (lf 57349)) (node (lf 26941189365801) (lf 96766418878476) (lf 26941189365801) (lf 26941189365801)) (lf 16443482325) (lf 68727732019261)) (node (node (lf 113260302041222) (lf 7822257242551085383708) (lf 113260302041222) (lf 113260302041222)) (node (lf 8120639541) (lf 108864805060676) (lf 8120639541) (lf 8120639541)) (lf 13134604257418583777378) (lf 3178765)) (node (node (lf 1286173) (lf 9150449846254446313516) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 15906726115) (lf 3457383)) (node (node (lf 31339370061833) (lf 1112497972765573188) (lf 31339370061833) (lf 31339370061833)) (lf 113812943986823) (lf 111830139851395718072385586) (lf 878304193461829676))) (node (node (node (lf 4630618117) (lf 963875883037933632) (lf 4630618117) (lf 4630618117)) (node (lf 132503030849681) (lf 129751768203276) (lf 132503030849681) (lf 132503030849681)) (lf 991319) (lf 139104664527037)) (node (node (lf 10537345171) (lf 9150611967044938924060) (lf 10537345171) (lf 10537345171)) (node (lf 4094124059) (lf 129755660517446) (lf 4094124059) (lf 4094124059)) (lf 61029942616135) (lf 3162411)) (node (node (lf 10671579287) (lf 1117024661063794740) (lf 10671579287) (lf 10671579287)) (lf 12819325103) (lf 132507057823917) (lf 3391859)) (node (node (lf 101716705222793) (lf 1802359) (lf 101716705222793) (lf 101716705222793)) (lf 127556839325832) (lf 8121131109) (lf 109964250579008))) (node (node (node (lf 1188972292462395396) (lf 900814493674995736) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 417827) (lf 14765211674) (lf 417827) (lf 417827)) (lf 14698569883) (lf 141304358756543)) (node (node (lf 10671562903) (lf 7084360464600666636328) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504365) (lf 130857722298476) (lf 33539064504365) (lf 33539064504365)) (lf 9076870067985174806694) (lf 3408183)) (node (node (lf 811043) (lf 1117010368754810966) (lf 811043) (lf 811043)) (lf 141300197728441) (lf 13503516619794991923246) (lf 3383707)) (node (node (lf 7315234829) (lf 15972884590) (lf 7315234829) (lf 7315234829)) (lf 1925339) (lf 9298276040562678857908) (lf 131955758227542))) (node (node (node (lf 1155085) (lf 8412471988117571960860) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 130853695766576) (lf 1515687) (lf 1515687)) (lf 140202699579551) (lf 9482770506747171700928)) (node (node (lf 12416393353) (lf 1080989266169593896) (lf 12416393353) (lf 12416393353)) (lf 95507501207548606221221916) (lf 136904835899561) (lf 3162439)) (node (node (lf 125356406571170) (lf 140754065358856) (lf 125356406571170) (lf 125356406571170)) (lf 1459212463387459588) (lf 132507192107241) (lf 963877532842246168)) (node (node (lf 1433647) (lf 14765064200) (lf 1433647) (lf 1433647)) (lf 1958095) (lf 1153058410315186360) (lf 774704907478728732)))) (node (node (node (node (lf 286727) (lf 109962840899630) (lf 286727) (lf 286727)) (node (lf 11215908654132681343016) (lf 103363488743436) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 5839052823) (lf 141304224768221)) (node (node (lf 9731940489) (lf 1080969474154692636) (lf 9731940489) (lf 9731940489)) (node (lf 12953526453) (lf 127556503011396) (lf 12953526453) (lf 12953526453)) (lf 15906676963) (lf 3293453)) (node (node (lf 4093878285) (lf 1035937877001551916) (lf 4093878285) (lf 4093878285)) (lf 9298023808194401697948) (lf 1126030764565946594) (lf 3195245)) (node (node (lf 10920940896786378440712) (lf 1112516664463523908) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 7896134315035445444742) (lf 2007251) (lf 131954482970668))) (node (node (node (lf 4764803079) (lf 116561655496788) (lf 4764803079) (lf 4764803079)) (node (lf 132503030833297) (lf 1153049057351761932) (lf 132503030833297) (lf 132503030833297)) (lf 8120868889) (lf 9445872513900345131196)) (node (node (lf 14295474323) (lf 9298275991627431346204) (lf 14295474323) (lf 14295474323)) (node (lf 138001528627387) (lf 140752253927494) (lf 138001528627387) (lf 138001528627387)) (lf 131407277777123) (lf 3309867)) (node (node (lf 14966579351) (lf 1035937877941076026) (lf 14966579351) (lf 14966579351)) (lf 17114325167) (lf 139104127590573) (lf 3375481)) (node (node (lf 8560118009301034123400) (lf 1818743) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 876623) (lf 8389566517) (lf 1116999922857476160))) (node (node (node (lf 84122371432583) (lf 963880281621315608) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466515) (lf 130852219371546) (lf 1466515) (lf 1466515)) (lf 139103053766813) (lf 9445881521099733975230)) (node (node (lf 14429642899) (lf 9371756729744811786280) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 1153052362060709992) (lf 68723570860077) (lf 68723570860077)) (lf 66527500754985) (lf 3195197)) (node (node (lf 12148088995) (lf 131956832010342) (lf 12148088995) (lf 12148088995)) (lf 1153027620231151800) (lf 140203907735783) (lf 107213927612460)) (node (node (lf 59927477723149) (lf 140753059078248) (lf 59927477723149) (lf 59927477723149)) (lf 13758931085) (lf 2040055) (lf 1117018065000661092))) (node (node (node (lf 1206988891270258692) (lf 6420241642551826022428) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466535) (lf 8560172059089269456956) (lf 1466535) (lf 1466535)) (lf 9371950412022486253726) (lf 1157563659344281792)) (node (node (lf 50031738740763) (lf 9298275998224501112872) (lf 50031738740763) (lf 50031738740763)) (lf 106115557187765) (lf 136904835670185) (lf 3342663)) (node (node (lf 6912548903) (lf 9396215820) (lf 6912548903) (lf 6912548903)) (lf 125907840344261) (lf 132507192074417) (lf 878307490923020316)) (node (node (lf 7449468967) (lf 130851011411976) (lf 7449468967) (lf 7449468967)) (lf 14698602707) (lf 8255135803) (lf 954848892573876252)))) (node (node (node (node (lf 1335431) (lf 131953476108340) (lf 1335431) (lf 1335431)) (node (lf 106114751783085) (lf 8560172032700990390284) (lf 106114751783085) (lf 106114751783085)) (lf 122609976533143) (lf 139105067049149)) (node (node (lf 96766755176584) (lf 131954818383900) (lf 96766755176584) (lf 96766755176584)) (node (lf 12953526425) (lf 1044956072983199812) (lf 12953526425) (lf 12953526425)) (lf 15906709733) (lf 3277083)) (node (node (lf 121506572230797) (lf 9297969756748374245422) (lf 121506572230797) (lf 121506572230797)) (lf 4362592315) (lf 1639370194860933164) (lf 3342701)) (node (node (lf 97318121824393) (lf 140750643159108) (lf 97318121824393) (lf 97318121824393)) (lf 128106595147973) (lf 2023603) (lf 878304193998700596))) (node (node (node (lf 13355786375) (lf 138551888052348) (lf 13355786375) (lf 13355786375)) (node (lf 7084346957107568115856) (lf 7305757414586021543962) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8255135771) (lf 9445872510601273245884)) (node (node (lf 14295670937) (lf 6420241649148895789096) (lf 14295670937) (lf 14295670937)) (node (lf 9224227824150620029082) (lf 15973711982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 128108608413863) (lf 3211569)) (node (node (lf 4362330137) (lf 1117024661466447930) (lf 4362330137) (lf 4362330137)) (lf 4362592305) (lf 9298240007368016167084) (lf 3539321)) (node (node (lf 1342130966965370924) (lf 15570231400) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1679555) (lf 16712114389) (lf 16107765955))) (node (node (node (lf 92919001391241) (lf 9150539907251877609496) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685090997) (lf 107763951239216) (lf 12685090997) (lf 12685090997)) (lf 1135028616763703500) (lf 141304358969585)) (node (node (lf 7895918115861830975622) (lf 900825489865179176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311925) (lf 128108608659657) (lf 3375425)) (node (node (lf 15369412771) (lf 1080990369707769956) (lf 15369412771) (lf 15369412771)) (lf 565315) (lf 140203773485231) (lf 116561319952468)) (node (node (lf 103915728511117) (lf 7305604282303086018568) (lf 103915728511117) (lf 103915728511117)) (lf 1695823) (lf 2039929) (lf 136355549569144))) (node (node (node (lf 112160656195725) (lf 900814493943431196) (lf 112160656195725) (lf 112160656195725)) (node (lf 2023615) (lf 990900782289698876) (lf 2023615) (lf 2023615)) (lf 15369789603) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 7084360466799689891884) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916399599773) (lf 9150666052578913616040) (lf 3293515)) (node (node (lf 15503532199) (lf 16577151002) (lf 15503532199) (lf 15503532199)) (lf 1026932878649893058) (lf 141303419347121) (lf 1035935127282958366)) (node (node (lf 131403519221927) (lf 6493947545257412608012) (lf 131403519221927) (lf 131403519221927)) (lf 1744981) (lf 16980598971) (lf 1116978479159509020)))) (node (node (node (node (lf 1597603) (lf 131953878761530) (lf 1597603) (lf 1597603)) (node (lf 97318524493969) (lf 8707754992490189996044) (lf 97318524493969) (lf 97318524493969)) (lf 1108007568553853078) (lf 141304224653533)) (node (node (lf 1728659) (lf 9298113862040845713436) (lf 1728659) (lf 1728659)) (node (lf 16711622809) (lf 1153051260133146692) (lf 16711622809) (lf 16711622809)) (lf 15906676933) (lf 3375401)) (node (node (lf 14832607389) (lf 9297996781644673400884) (lf 14832607389) (lf 14832607389)) (lf 12953575611) (lf 139104396091627) (lf 3309935)) (node (node (lf 15637815465) (lf 140750777376838) (lf 15637815465) (lf 15637815465)) (lf 127556839325892) (lf 1859763) (lf 131954483036212))) (node (node (node (lf 13355901063) (lf 6346382606463792283672) (lf 13355901063) (lf 13355901063)) (node (lf 8855301943827497287824) (lf 8707709964190497603610) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832853147) (lf 141304358985967)) (node (node (lf 116560313385106) (lf 8412499016312405999656) (lf 116560313385106) (lf 116560313385106)) (node (lf 35738222026805) (lf 15973728366) (lf 35738222026805) (lf 35738222026805)) (lf 9076870068535266394310) (lf 3326257)) (node (node (lf 532505) (lf 1080980471687053376) (lf 532505) (lf 532505)) (lf 106115691421873) (lf 9298240007367613317292) (lf 3391869)) (node (node (lf 3288702989) (lf 15838666860) (lf 3288702989) (lf 3288702989)) (lf 1794255) (lf 16980549813) (lf 963886881576763476))) (node (node (node (lf 756688309946753158) (lf 6346391615862070296604) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2007221) (lf 14765391920) (lf 2007221) (lf 2007221)) (lf 9298154428528259072156) (lf 141304224751809)) (node (node (lf 3825410057) (lf 1026930677478359080) (lf 3825410057) (lf 3825410057)) (lf 33538661785629) (lf 136904835915977) (lf 3227973)) (node (node (lf 15369412781) (lf 1135043461646352504) (lf 15369412781) (lf 15369412781)) (lf 1728707) (lf 8855513644349823500462) (lf 138551552508028)) (node (node (lf 15906349229) (lf 107761266884616) (lf 15906349229) (lf 15906349229)) (lf 16040714439) (lf 141303956185273) (lf 756688309945958424))) (node (node (node (lf 11745239175) (lf 6862999529118679597084) (lf 11745239175) (lf 11745239175)) (node (lf 9076653869361316282518) (lf 127555966140476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1876069) (lf 3227913)) (node (node (lf 837756402579759250) (lf 1080966176693501996) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472885) (lf 909419) (lf 3391845)) (node (node (lf 15503515783) (lf 12616958003) (lf 15503515783) (lf 15503515783)) (lf 12027664488512300269574) (lf 1153054011731837104) (lf 1035935127954047016)) (node (node (lf 16040452263) (lf 8559982881516640485388) (lf 16040452263) (lf 16040452263)) (lf 14832804051) (lf 16846250171) (lf 837761899331797032))))) (node (node (node (node (node (lf 155653) (lf 864785696119324716) (lf 155653) (lf 155653)) (node (lf 35737416622121) (lf 990888684440387596) (lf 35737416622121) (lf 35737416622121)) (lf 16443416773) (lf 14020088513050675347516)) (node (node (lf 113261375783046) (lf 1080966175619760156) (lf 113261375783046) (lf 113261375783046)) (node (lf 4362543145) (lf 8560181070686570725444) (lf 4362543145) (lf 4362543145)) (lf 130307766132963) (lf 3195149)) (node (node (lf 1946378253) (lf 9298023798844391161900) (lf 1946378253) (lf 1946378253)) (lf 139100905971869) (lf 16846266603) (lf 3228009)) (node (node (lf 57727649128457) (lf 13154803780) (lf 57727649128457) (lf 57727649128457)) (lf 127008023060679) (lf 2023669) (lf 878307491996762156))) (node (node (node (lf 1105927) (lf 131954281414720) (lf 1105927) (lf 1105927)) (node (lf 106114751766697) (lf 130851279847436) (lf 106114751766697) (lf 106114751766697)) (lf 712729) (lf 139104664395965)) (node (node (lf 12147957907) (lf 1080990364875931676) (lf 12147957907) (lf 12147957907)) (node (lf 4228341787) (lf 130855172161606) (lf 4228341787) (lf 4228341787)) (lf 61029808365639) (lf 3195179)) (node (node (lf 122606218076311) (lf 8486367067296275890234) (lf 122606218076311) (lf 122606218076311)) (lf 12819325087) (lf 139104396091597) (lf 3473779)) (node (node (lf 128105521225897) (lf 2023644) (lf 128105521225897) (lf 128105521225897)) (lf 127556839309448) (lf 8121131093) (lf 1026927930309902400))) (node (node (node (lf 9740061028098481635332) (lf 1080958478769815576) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1482931) (lf 14899429402) (lf 1482931) (lf 1482931)) (lf 16846119067) (lf 140204578824415)) (node (node (lf 10268893319) (lf 1080962877890134056) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 17181802604) (lf 33539064504349) (lf 33539064504349)) (lf 1908841) (lf 3424567)) (node (node (lf 1368227) (lf 1035953272043389028) (lf 1368227) (lf 1368227)) (lf 141300197728433) (lf 13503584176538449985582) (lf 3408255)) (node (node (lf 33538393350157) (lf 16577839214) (lf 33538393350157) (lf 33538393350157)) (lf 1053962173398220994) (lf 991351) (lf 1117010368419266646))) (node (node (node (lf 147336437276676) (lf 8486258964412544385052) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515671) (lf 17181311024) (lf 1515671) (lf 1515671)) (lf 1144036915530088654) (lf 1157564759124410560)) (node (node (lf 101165338640520) (lf 1080990365681238056) (lf 101165338640520) (lf 101165338640520)) (lf 95509714830349899919622172) (lf 128108474212521) (lf 3211591)) (node (node (lf 125356406571176) (lf 1112496869495832588) (lf 125356406571176) (lf 125356406571176)) (lf 1459221259480481796) (lf 141303419363565) (lf 1035935126880305176)) (node (node (lf 3288719399) (lf 14899281928) (lf 3288719399) (lf 3288719399)) (lf 6107603027) (lf 8523849851) (lf 837755302262030364)))) (node (node (node (node (lf 286739) (lf 837768496401563700) (lf 286739) (lf 286739)) (node (lf 1369121227842879528) (lf 990895281510252556) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 122609976631495) (lf 141304224768189)) (node (node (lf 11879456909) (lf 9298023790048298139676) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 129755526299716) (lf 12416622745) (lf 12416622745)) (lf 15369789637) (lf 3326221)) (node (node (lf 10537361549) (lf 131954818514988) (lf 10537361549) (lf 10537361549)) (lf 9298010295745849426076) (lf 1941613) (lf 3244397)) (node (node (lf 11879653543) (lf 1062957276212330564) (lf 11879653543) (lf 11879653543)) (lf 8486430125394151096454) (lf 2007219) (lf 1116999921515298860))) (node (node (node (lf 1122439) (lf 126457260146790) (lf 1122439) (lf 1122439)) (node (lf 106114751733905) (lf 1153051256375050252) (lf 106114751733905) (lf 106114751733905)) (lf 991257) (lf 9445872513900345000124)) (node (node (lf 14295670931) (lf 6641584558137745408030) (lf 14295670931) (lf 14295670931)) (node (lf 138001394393243) (lf 1818844) (lf 138001394393243) (lf 138001394393243)) (lf 128108608643271) (lf 3359023)) (node (node (lf 14966841503) (lf 8486466146488078221370) (lf 14966841503) (lf 14966841503)) (lf 17114325151) (lf 130307497500845) (lf 3408249)) (node (node (lf 3959808045) (lf 2023646) (lf 3959808045) (lf 3959808045)) (lf 876635) (lf 7852564565) (lf 116561655914580))) (node (node (node (lf 92918464454791) (lf 131954818351128) (lf 92918464454791) (lf 92918464454791)) (node (lf 1482805) (lf 17181130778) (lf 1482805) (lf 1482805)) (lf 139103053717709) (lf 141304359002361)) (node (node (lf 10671546503) (lf 7084387486198430908456) (lf 10671546503) (lf 10671546503)) (lf 68723570860061) (lf 66527500738601) (lf 3277117)) (node (node (lf 15369314467) (lf 1117019164847833190) (lf 15369314467) (lf 15369314467)) (lf 1153027620231151792) (lf 132507192058031) (lf 107214867136570)) (node (node (lf 12685025453) (lf 140754066145384) (lf 12685025453) (lf 12685025453)) (lf 15906611405) (lf 2089207) (lf 131956831969382))) (node (node (node (lf 95118293082253) (lf 6641602571436743295004) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466519) (lf 8707746011679214305340) (lf 1466519) (lf 1466519)) (lf 6913040483) (lf 3162371)) (node (node (lf 10404224882845128286226) (lf 9372062974519473537064) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115557187741) (lf 9150666052579048063144) (lf 3162443)) (node (node (lf 11342766243) (lf 16577036300) (lf 11342766243) (lf 11342766243)) (lf 125908377215173) (lf 141303419363505) (lf 109964250284060)) (node (node (lf 7449600047) (lf 17180983304) (lf 7449600047) (lf 7449600047)) (lf 14430134419) (lf 17114833147) (lf 1026906486611935260)))) (node (node (node (node (lf 1597575) (lf 1135006071808557108) (lf 1597575) (lf 1597575)) (node (lf 97318524526737) (lf 8707745985290935238668) (lf 97318524526737) (lf 97318524526737)) (lf 1108007568553951430) (lf 141304224719085)) (node (node (lf 1204243) (lf 1117002669220626460) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 140752253911108) (lf 16711688377) (lf 16711688377)) (lf 15638241477) (lf 3293467)) (node (node (lf 121508719730843) (lf 8486340039101441851438) (lf 121508719730843) (lf 121508719730843)) (lf 8523358271) (lf 1639378441399517228) (lf 3211631)) (node (node (lf 128104984289447) (lf 140754065850436) (lf 128104984289447) (lf 128104984289447)) (lf 110514274869385) (lf 2056403) (lf 878307492533633076))) (node (node (node (lf 1237127) (lf 131956697333860) (lf 1237127) (lf 1237127)) (node (lf 8855301943827497320616) (lf 103364428267546) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14967087323) (lf 2089087)) (node (node (lf 14295670941) (lf 6641602578033813061672) (lf 14295670941) (lf 14295670941)) (node (lf 1126003273486450842) (lf 2097372) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 131407143526599) (lf 3244337)) (node (node (lf 253977) (lf 1135039059975962682) (lf 253977) (lf 253977)) (lf 4362575929) (lf 8855504637150434525356) (lf 3187075)) (node (node (lf 1342130966965354530) (lf 16577790056) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1794253) (lf 16712114357) (lf 136352865214584))) (node (node (node (lf 110511187435657) (lf 9150548914451132366872) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515701) (lf 8560172052492199690288) (lf 1515701) (lf 1515701)) (lf 995415378645057692) (lf 141304358969537)) (node (node (lf 1253401) (lf 7822284270745919422504) (lf 1253401) (lf 1253401)) (lf 35738221912093) (lf 128108608659625) (lf 3547567)) (node (node (lf 12148121769) (lf 1117024664285020260) (lf 12148121769) (lf 12148121769)) (lf 581699) (lf 140203773452463) (lf 117660831580246)) (node (node (lf 130304812916909) (lf 84671522357256) (lf 130304812916909) (lf 130304812916909)) (lf 7449731143) (lf 13872496543863466164280) (lf 138554572824700))) (node (node (node (lf 112161729937549) (lf 7822194192156302082076) (lf 112161729937549) (lf 112161729937549)) (node (lf 1368215) (lf 8707755018878469062716) (lf 1368215) (lf 1368215)) (lf 15772475619) (lf 3383707)) (node (node (lf 87421711769747) (lf 9297969755648862617644) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021037) (lf 1925227) (lf 3342667)) (node (node (lf 11745419427) (lf 12013928496) (lf 11745419427) (lf 11745419427)) (lf 1026937276696404162) (lf 141303419314353) (lf 878296496611885096)) (node (node (lf 12819243183) (lf 7305604284502109274124) (lf 12819243183) (lf 12819243183)) (lf 5704933445) (lf 17114816747) (lf 1134992877669023772)))) (node (node (node (node (lf 106663500726406) (lf 1135009370343440442) (lf 106663500726406) (lf 106663500726406)) (node (lf 132503030849705) (lf 14765096972) (lf 132503030849705) (lf 132503030849705)) (lf 712789) (lf 141304224653501)) (node (node (lf 10403111059) (lf 1080981568782778396) (lf 10403111059) (lf 10403111059)) (node (lf 9150449853405299277976) (lf 14765572166) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16443547845) (lf 3408169)) (node (node (lf 121508719730829) (lf 1080969475765305396) (lf 121508719730829) (lf 121508719730829)) (lf 12953575599) (lf 139104127639781) (lf 3342703)) (node (node (lf 12416524425) (lf 140754065866822) (lf 12416524425) (lf 12416524425)) (lf 110514207752328) (lf 1728691) (lf 878307492936286266))) (node (node (node (lf 13356032135) (lf 6862891440528599253016) (lf 13356032135) (lf 13356032135)) (node (lf 8855301943827363070096) (lf 107762474844186) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14967070931) (lf 141304358985951)) (node (node (lf 116560313417874) (lf 8486285992607378423848) (lf 116560313417874) (lf 116560313417874)) (node (lf 35738222026797) (lf 2097374) (lf 35738222026797) (lf 35738222026797)) (lf 9076870068535266394278) (lf 3391797)) (node (node (lf 1297071879068287000) (lf 8486466149786613104704) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 141300197744829) (lf 1957999) (lf 3416479)) (node (node (lf 7315267629) (lf 16577822828) (lf 7315267629) (lf 7315267629)) (lf 1925327) (lf 16443547861) (lf 131955624009812))) (node (node (node (lf 900803498022609030) (lf 6641584557038233780252) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 93696104730989123072213014) (lf 14899609648) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1135028616360984732) (lf 141304224686273)) (node (node (lf 204809) (lf 1035937876733116456) (lf 204809) (lf 204809)) (lf 68723570810925) (lf 128108608430249) (lf 3260741)) (node (node (lf 98967590600866) (lf 12013600776) (lf 98967590600866) (lf 98967590600866)) (lf 1859779) (lf 9372026984762365821102) (lf 878296495538143256)) (node (node (lf 15906218125) (lf 8560172030501967134728) (lf 15906218125) (lf 15906218125)) (lf 1695943) (lf 1153058410315284712) (lf 774702708455473176))) (node (node (node (lf 11745353873) (lf 7084360458003596869660) (lf 11745353873) (lf 11745353873)) (node (lf 1515577) (lf 129754989428796) (lf 1515577) (lf 1515577)) (lf 59930162520133) (lf 3260681)) (node (node (lf 981871590655615122) (lf 9297996777246626889772) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557073053) (lf 876643) (lf 3457381)) (node (node (lf 8486285992611741450374) (lf 12617932860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12027736546106338197510) (lf 1153054011731804336) (lf 131954482937896)) (node (node (lf 16040583343) (lf 8707556834106585333772) (lf 16040583343) (lf 16040583343)) (lf 14295916741) (lf 16846119099) (lf 864783497096069160))))) (node (node (node (node (node (lf 286725) (lf 109962706681900) (lf 286725) (lf 286725)) (node (lf 35737416605737) (lf 7231970430594467725324) (lf 35737416605737) (lf 35737416605737)) (lf 1098999269653364932) (lf 1711436586065756220)) (node (node (lf 113261375897744) (lf 9150422815860589019164) (lf 113261375897744) (lf 113261375897744)) (node (lf 3825541145) (lf 14765555780) (lf 3825541145) (lf 3825541145)) (lf 15638241507) (lf 3244301)) (node (node (lf 4093878299) (lf 954873083708735532) (lf 4093878299) (lf 4093878299)) (lf 139100905906333) (lf 16040943843) (lf 3309929)) (node (node (lf 57728185999369) (lf 16577495108) (lf 57728185999369) (lf 57728185999369)) (lf 127007083520135) (lf 2056437) (lf 109964250415148))) (node (node (node (lf 1543577607) (lf 1116998270368809024) (lf 1543577607) (lf 1543577607)) (node (lf 132503030833321) (lf 17181016076) (lf 132503030833321) (lf 132503030833321)) (lf 991317) (lf 139104127525053)) (node (node (lf 14295441555) (lf 9150620974244193681436) (lf 14295441555) (lf 14295441555)) (node (lf 8254873627) (lf 17181491270) (lf 8254873627) (lf 8254873627)) (lf 61029808136231) (lf 3244331)) (node (node (lf 12819095707) (lf 1080969476167958586) (lf 12819095707) (lf 12819095707)) (lf 17114325179) (lf 139104396091565) (lf 3539315)) (node (node (lf 128104984289417) (lf 1818675) (lf 128104984289417) (lf 128104984289417)) (lf 647235) (lf 8121131061) (lf 1035935129564659776))) (node (node (node (lf 1188972293469052934) (lf 1080959578281459736) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1532083) (lf 127553684439066) (lf 1532083) (lf 1532083)) (lf 9224371956933029675162) (lf 140204578824383)) (node (node (lf 14429659287) (lf 9150395800859894513704) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 17181818990) (lf 68723570860085) (lf 68723570860085)) (lf 66527500755045) (lf 3522871)) (node (node (lf 1859747) (lf 131956697792612) (lf 1859747) (lf 1859747)) (lf 141300197695665) (lf 140203907735787) (lf 3441023)) (node (node (lf 59927477755949) (lf 2097331) (lf 59927477755949) (lf 59927477755949)) (lf 14832738501) (lf 1040503) (lf 1035953271707844708))) (node (node (node (lf 147337511018500) (lf 1080956280014962716) (lf 147337511018500) (lf 147337511018500)) (node (lf 2023609) (lf 7305793462074738245692) (lf 2023609) (lf 2023609)) (lf 1004422578034032798) (lf 1157564759124345024)) (node (node (lf 50029725442067) (lf 1117024660258488360) (lf 50029725442067) (lf 50029725442067)) (lf 95509714816837451367415836) (lf 136905372803273) (lf 3227975)) (node (node (lf 1368103) (lf 9395658764) (lf 1368103) (lf 1368103)) (lf 11953940565910645915652) (lf 132507192107185) (lf 131954482806808)) (node (node (lf 4228259887) (lf 127552476479496) (lf 4228259887) (lf 4228259887)) (lf 14430150867) (lf 8389615675) (lf 864776900026302492)))) (node (node (node (node (lf 9518817198302440767492) (lf 864790094165835828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1369129474381430828) (lf 8560136003903971360780) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 122609976631447) (lf 139105067180253)) (node (node (lf 11879456905) (lf 1026930676673052700) (lf 11879456905) (lf 11879456905)) (node (lf 16711622837) (lf 130855037943876) (lf 16711622837) (lf 16711622837)) (lf 134706081112293) (lf 3162395)) (node (node (lf 12684861595) (lf 1117002670294368300) (lf 12684861595) (lf 12684861595)) (lf 9298023808193998979228) (lf 68726792429613) (lf 3260781)) (node (node (lf 11342766217) (lf 1112518863486812228) (lf 11342766217) (lf 11342766217)) (lf 8486466154191170060422) (lf 2056439) (lf 1035935128356700206))) (node (node (node (lf 10134560903) (lf 16107765904) (lf 10134560903) (lf 10134560903)) (node (lf 132503030800529) (lf 96767358402586) (lf 132503030800529) (lf 132503030800529)) (lf 1794139) (lf 9445872513899808129212)) (node (node (lf 12147990681) (lf 9150341752166807830558) (lf 12147990681) (lf 12147990681)) (node (lf 855787295844221082) (lf 15571058792) (lf 855787295844221082) (lf 855787295844221082)) (lf 131407277777095) (lf 3440943)) (node (node (lf 999903581552459926) (lf 1080989267377553466) (lf 999903581552459926) (lf 999903581552459926)) (lf 1581121) (lf 139104127393965) (lf 3449251)) (node (node (lf 1342104577880981538) (lf 15570108467) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1486246157188972610) (lf 16980582645) (lf 117661167542358))) (node (node (node (lf 92919001325703) (lf 1117002668952191000) (lf 92919001325703) (lf 92919001325703)) (node (lf 11363716799950966136882) (lf 140752253567002) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 121510330736797) (lf 141304359002353)) (node (node (lf 14429708439) (lf 1080966176425066536) (lf 14429708439) (lf 14429708439)) (lf 35738221977645) (lf 1621361843598311524) (lf 3309885)) (node (node (lf 12148121763) (lf 136355549610104) (lf 12148121763) (lf 12148121763)) (lf 1153027620231119024) (lf 140203907735759) (lf 107215269789760)) (node (node (lf 11879686285) (lf 76974940848136) (lf 11879686285) (lf 11879686285)) (lf 14832738445) (lf 2023655) (lf 1117019164512288870))) (node (node (node (lf 112711552868493) (lf 6862963500321660567580) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564839) (lf 8781532987974186729532) (lf 1564839) (lf 1564839)) (lf 15504023779) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 1080959579623637036) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399665309) (lf 8855486620552901755048) (lf 3195211)) (node (node (lf 11745435815) (lf 12013748250) (lf 11745435815) (lf 11745435815)) (lf 125908377247941) (lf 141303419347177) (lf 1035935127148740636)) (node (node (lf 11142328850567662002214) (lf 140752253419528) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 14698569875) (lf 16980599019) (lf 1035913685866692636)))) (node (node (node (node (lf 1335443) (lf 864793392700719162) (lf 1335443) (lf 1335443)) (node (lf 132503030849709) (lf 1153029266142167052) (lf 132503030849709) (lf 132503030849709)) (lf 1108007568553951382) (lf 141304224719069)) (node (node (lf 1237139) (lf 1135017067730141212) (lf 1237139) (lf 1237139)) (node (lf 12416524441) (lf 1044957172494827588) (lf 12416524441) (lf 12416524441)) (lf 134706081079493) (lf 3211553)) (node (node (lf 12684861581) (lf 1080969475362652206) (lf 12684861581) (lf 12684861581)) (lf 4228341807) (lf 13429788191944845590572) (lf 3244399)) (node (node (lf 12416589993) (lf 13289021510) (lf 12416589993) (lf 12416589993)) (lf 128106595147913) (lf 2056371) (lf 109964250480692))) (node (node (node (lf 1368199) (lf 131956831551590) (lf 1368199) (lf 1368199)) (node (lf 8855234388183685070992) (lf 990895282449776666) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832853203) (lf 14093884496544902529086)) (node (node (lf 98966516727954) (lf 9150359772062875484200) (lf 98966516727954) (lf 98966516727954)) (node (lf 1126004372998078618) (lf 15571075176) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407143526567) (lf 3260721)) (node (node (lf 532511) (lf 963880284305670208) (lf 532511) (lf 532511)) (lf 4362575921) (lf 9298240007368015970476) (lf 3219847)) (node (node (lf 1417261) (lf 15838576691) (lf 1417261) (lf 1417261)) (lf 1925325) (lf 16980549861) (lf 138551888470140))) (node (node (node (lf 110512261177481) (lf 1080990364607496216) (lf 110512261177481) (lf 110512261177481)) (node (lf 1548469) (lf 8707746005082144538672) (lf 1548469) (lf 1548469)) (lf 1135028616763703452) (lf 141304358904001)) (node (node (lf 1677910025) (lf 9150449844055423057960) (lf 1677910025) (lf 1677910025)) (lf 68723839311917) (lf 132506789404873) (lf 3178821)) (node (node (lf 15369347241) (lf 1135039062794535012) (lf 15369347241) (lf 15369347241)) (lf 1614019) (lf 9372026984762366017742) (lf 16107724944)) (node (node (lf 130304007577741) (lf 96766150443016) (lf 130304007577741) (lf 130304007577741)) (lf 183625824460870) (lf 141303956283625) (lf 139654084452478))) (node (node (node (lf 112161730035853) (lf 1080958479038251036) (lf 112161730035853) (lf 112161730035853)) (node (lf 2023591) (lf 14765490236) (lf 2023591) (lf 2023591)) (lf 15504007331) (lf 3178761)) (node (node (lf 102815008792731) (lf 7084387488397454164012) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138605) (lf 7449976939) (lf 3539279)) (node (node (lf 15503515811) (lf 16577331248) (lf 15503515811) (lf 15503515811)) (lf 1026937276964839618) (lf 1153054011731837160) (lf 878307491728326696)) (node (node (lf 131404458762415) (lf 84671790792716) (lf 131404458762415) (lf 131404458762415)) (lf 7852433477) (lf 17114816731) (lf 774711504548495400)))) (node (node (node (node (lf 872488965) (lf 109964048859200) (lf 872488965) (lf 872488965)) (node (lf 106114751783057) (lf 14899314700) (lf 106114751783057) (lf 106114751783057)) (lf 8120885333) (lf 141304224522429)) (node (node (lf 14161207443) (lf 8486529180390187106332) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 14899789894) (lf 1531963) (lf 1531963)) (lf 9003074085041039229124) (lf 3457321)) (node (node (lf 990895282651873420) (lf 9298023803242437673012) (lf 990895282651873420) (lf 990895282651873420)) (lf 12953575583) (lf 139104396091621) (lf 3482023)) (node (node (lf 15637881001) (lf 1802291) (lf 15637881001) (lf 15637881001)) (lf 1044945627757707400) (lf 9224480056518695862450) (lf 1035935129162006586))) (node (node (node (lf 1122313) (lf 900805697581842456) (lf 1122313) (lf 1122313)) (node (lf 434227) (lf 108861986488346) (lf 434227) (lf 434227)) (lf 16846151899) (lf 141304358887647)) (node (node (lf 116560313417880) (lf 9150368779262130241576) (lf 116560313417880) (lf 116560313417880)) (node (lf 35738222026781) (lf 129757942218856) (lf 35738222026781) (lf 35738222026781)) (lf 9076843046387410583718) (lf 3522869)) (node (node (lf 1335331) (lf 1117024661869101120) (lf 1335331) (lf 1335331)) (lf 141300197744817) (lf 69826438291503) (lf 3539325)) (node (node (lf 4094009357) (lf 15972810803) (lf 4094009357) (lf 4094009357)) (lf 1794243) (lf 16443547829) (lf 1117009268907638868))) (node (node (node (lf 900812294115631238) (lf 7084306414808068325404) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1515699) (lf 127555160834096) (lf 1515699) (lf 1515699)) (lf 122610245099679) (lf 141303956250817)) (node (node (lf 466969) (lf 131954818482216) (lf 466969) (lf 466969)) (lf 68723570810909) (lf 132506789388489) (lf 3293509)) (node (node (lf 125355869667490) (lf 16577003528) (lf 125355869667490) (lf 125355869667490)) (lf 1613893) (lf 9372026984762097385646) (lf 109964250251288)) (node (node (lf 130304812884109) (lf 1153029265873731592) (lf 130304812884109) (lf 130304812884109)) (lf 16040845519) (lf 1153058410315284664) (lf 109961364504600))) (node (node (node (lf 13892837521) (lf 7084387479601361141788) (lf 13892837521) (lf 13892837521)) (node (lf 4362543157) (lf 130854501072956) (lf 4362543157) (lf 4362543157)) (lf 59930430971973) (lf 3293449)) (node (node (lf 981886983818403986) (lf 900825490133614636) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472861) (lf 1007723) (lf 3359079)) (node (node (lf 1384489) (lf 12617441340) (lf 1384489) (lf 1384489)) (lf 12027736550504384708614) (lf 1153054011597586608) (lf 1116999921246863400)) (node (node (lf 1071961176731410598) (lf 8781343810401557757964) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 134705007206597) (lf 9372081034554964132026) (lf 1116985076229275688))))) (node (node (node (node (node (lf 155655) (lf 1135001673762045996) (lf 155655) (lf 155655)) (node (lf 11215908654132681343016) (lf 7305757406889440149516) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1761367) (lf 141304224768237)) (node (node (lf 113261375897734) (lf 900825489059872796) (lf 113261375897734) (lf 113261375897734)) (node (lf 8120639529) (lf 14899773508) (lf 8120639529) (lf 8120639529)) (lf 130307497681093) (lf 3260685)) (node (node (lf 33537051025421) (lf 963880282963492908) (lf 33537051025421) (lf 33537051025421)) (lf 9298023808194401697964) (lf 16846282987) (lf 3178861)) (node (node (lf 10920940896786848227366) (lf 1044942877702815812) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 127008023044231) (lf 2007267) (lf 1035935128222482476))) (node (node (node (lf 2617319431) (lf 1135012668878323776) (lf 2617319431) (lf 2617319431)) (node (lf 106114751766673) (lf 140752253452300) (lf 106114751766673) (lf 106114751766673)) (lf 696345) (lf 9445872513900345131228)) (node (node (lf 12147990675) (lf 1117024659453181980) (lf 12147990675) (lf 12147990675)) (node (lf 105016045559963) (lf 1044956073117417542) (lf 105016045559963) (lf 105016045559963)) (lf 108203214782563847118798886) (lf 3260715)) (node (node (lf 14966579355) (lf 9298023806540972556346) (lf 14966579355) (lf 14966579355)) (lf 12819226783) (lf 139104127590605) (lf 3252619)) (node (node (lf 128105521160329) (lf 1818803) (lf 128105521160329) (lf 128105521160329)) (lf 745551) (lf 8389566549) (lf 131954483134528))) (node (node (node (lf 1188972293469052932) (lf 900822190256504856) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1466531) (lf 129752707727386) (lf 1466531) (lf 1466531)) (lf 121510733455517) (lf 140203773386943)) (node (node (lf 10671546515) (lf 9297969753449839362088) (lf 10671546515) (lf 10671546515)) (node (lf 33539064438813) (lf 1153051262549065832) (lf 33539064438813) (lf 33539064438813)) (lf 57731273498665) (lf 3178813)) (node (node (lf 11611218083) (lf 1117018065336205412) (lf 11611218083) (lf 11611218083)) (lf 869299194305118384) (lf 132507192090799) (lf 107212585435160)) (node (node (lf 59926672416781) (lf 2097399) (lf 59926672416781) (lf 59926672416781)) (lf 15906480325) (lf 974951) (lf 131956697751652))) (node (node (node (lf 147337511141389) (lf 9150341751067296202780) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564851) (lf 107764756545596) (lf 1564851) (lf 1564851)) (lf 1144036915530023070) (lf 1157564758855909568)) (node (node (lf 50031738724379) (lf 1135039058768003112) (lf 50031738724379) (lf 50031738724379)) (lf 95509714830349899516968988) (lf 132506789159081) (lf 3293511)) (node (node (lf 3154452519) (lf 12013633548) (lf 3154452519) (lf 3154452519)) (lf 117111747322053) (lf 141303419363561) (lf 1116999920173121560)) (node (node (lf 7449485359) (lf 129751499767816) (lf 7449485359) (lf 7449485359)) (lf 14698586323) (lf 8523833403) (lf 109961632940060)))) (node (node (node (node (lf 1204359) (lf 109963243552820) (lf 1204359) (lf 1204359)) (node (lf 1369129474381414440) (lf 107761535320076) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 118211661586583) (lf 139105067180221)) (node (node (lf 97316510998665) (lf 1035937875927810076) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953526441) (lf 17181474884) (lf 12953526441) (lf 12953526441)) (lf 130307766132933) (lf 3195163)) (node (node (lf 14832345243) (lf 6862999539014284247086) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 1639378441399517284) (lf 3309933)) (node (node (lf 15637749927) (lf 1112519962998456388) (lf 15637749927) (lf 15637749927)) (lf 8486466157489704943750) (lf 2023635) (lf 131954482987054))) (node (node (node (lf 11208302727) (lf 136352864796792) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607889) (lf 990888685379911706) (lf 132504104607889) (lf 132504104607889)) (lf 6107586587) (lf 9335178535360133824700)) (node (node (lf 14295474329) (lf 1080969474288910366) (lf 14295474329) (lf 14295474329)) (node (lf 1126004373065261234) (lf 15839494252) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 131407277777063) (lf 3178801)) (node (node (lf 253981) (lf 9371981919621785370682) (lf 253981) (lf 253981)) (lf 4362592317) (lf 9298240007368016167116) (lf 3473785)) (node (node (lf 1342130966160048162) (lf 15570722920) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1695949) (lf 16712114405) (lf 126457260564582))) (node (node (node (lf 110511187370119) (lf 7896161310237346398232) (lf 110511187370119) (lf 110511187370119)) (node (lf 12685090997) (lf 103365904662576) (lf 12685090997) (lf 12685090997)) (lf 139103053717661) (lf 141304359002305)) (node (node (lf 14429642887) (lf 9150422822457658785832) (lf 14429642887) (lf 14429642887)) (lf 35738221977629) (lf 1621353597059760168) (lf 3350935)) (node (node (lf 15369347235) (lf 9150548947436481200212) (lf 15369347235) (lf 15369347235)) (lf 1153027620096901296) (lf 140203907735727) (lf 13423370384)) (node (node (lf 15906250925) (lf 1152998479547695112) (lf 15906250925) (lf 15906250925)) (lf 15906480269) (lf 2023639) (lf 1135033563021803622))) (node (node (node (lf 94568470151309) (lf 7084324429206577840156) (lf 94568470151309) (lf 94568470151309)) (node (lf 1564823) (lf 108864268189756) (lf 1564823) (lf 1564823)) (lf 15772459235) (lf 3318163)) (node (node (lf 10404369013426501156891) (lf 6862999537914772619308) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100906021045) (lf 9150666052579047833768) (lf 3260747)) (node (node (lf 11342766215) (lf 10335739930) (lf 11342766215) (lf 11342766215)) (lf 954875284611965122) (lf 132507057856689) (lf 131954482839580)) (node (node (lf 11879702695) (lf 1153051256106614792) (lf 11879702695) (lf 11879702695)) (lf 8043744303020015894674) (lf 16980599003) (lf 131951865495580)))) (node (node (node (node (lf 1597587) (lf 109963646206010) (lf 1597587) (lf 1597587)) (node (lf 106114751783081) (lf 108861046964236) (lf 106114751783081) (lf 106114751783081)) (lf 1108003719927611542) (lf 141304224719037)) (node (node (lf 1269907) (lf 1080980469271134236) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 8707908145663846449220) (lf 16711622825) (lf 16711622825)) (lf 16443613413) (lf 3277089)) (node (node (lf 14832345229) (lf 7084387492795500675124) (lf 14832345229) (lf 14832345229)) (lf 8523341871) (lf 1639378441399468076) (lf 3285391)) (node (node (lf 11879653513) (lf 16577511494) (lf 11879653513) (lf 11879653513)) (lf 128106595131529) (lf 1859795) (lf 1035935128759353396))) (node (node (node (lf 1630343) (lf 138554572406908) (lf 1630343) (lf 1630343)) (node (lf 8855301943827497320592) (lf 8560136011600552755226) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16846135515) (lf 1720444884832141374)) (node (node (lf 116558702772370) (lf 6641611585233067819048) (lf 116558702772370) (lf 116558702772370)) (node (lf 1548349) (lf 15839510636) (lf 1548349) (lf 1548349)) (lf 131407143297191) (lf 3309873)) (node (node (lf 532509) (lf 8486457142587358347328) (lf 532509) (lf 532509)) (lf 11806208975238779568176) (lf 9298226494919463764140) (lf 3375485)) (node (node (lf 4094042157) (lf 15839158380) (lf 4094042157) (lf 4094042157)) (lf 1695939) (lf 16980549845) (lf 139651400097918))) (node (node (node (lf 110512261243017) (lf 1144046256949018648) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443220149) (lf 108863462883376) (lf 16443220149) (lf 16443220149)) (lf 1135028616763637916) (lf 141304224751857)) (node (node (lf 204823) (lf 9298023796645367906344) (lf 204823) (lf 204823)) (lf 68723839311901) (lf 132506789404841) (lf 3195205)) (node (node (lf 15369412777) (lf 1117024664419237990) (lf 15369412777) (lf 15369412777)) (lf 1630403) (lf 9372026984762366017710) (lf 136352529252472)) (node (node (lf 12684992653) (lf 103363220307976) (lf 12684992653) (lf 12684992653)) (lf 14966972615) (lf 136905641238713) (lf 702645114417414168))) (node (node (node (lf 10671497351) (lf 9150359765465805717532) (lf 10671497351) (lf 10671497351)) (node (lf 2023575) (lf 14899707964) (lf 2023575) (lf 2023575)) (lf 8634112179769926238370) (lf 3211529)) (node (node (lf 120407194837147) (lf 900822191598682156) (lf 120407194837147) (lf 120407194837147)) (lf 106115557138589) (lf 893035) (lf 3318163)) (node (node (lf 15503581351) (lf 882808893070671932) (lf 15503581351) (lf 15503581351)) (lf 1630279) (lf 1085498367919587504) (lf 1026927928699289640)) (node (node (lf 16040468655) (lf 990876589812301836) (lf 16040468655) (lf 16040468655)) (lf 121510330785989) (lf 17114816699) (lf 810740301567524904)))) (node (node (node (node (lf 4630585349) (lf 954868683783176256) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607919) (lf 127552744914956) (lf 132504104607919) (lf 132504104607919)) (lf 5839167513) (lf 139104664527069)) (node (node (lf 14161240211) (lf 1080989265364287516) (lf 14161240211) (lf 14161240211)) (node (lf 4228358203) (lf 127556637229126) (lf 4228358203) (lf 4228358203)) (lf 1892455) (lf 3522857)) (node (node (lf 1302559) (lf 1080989266974900276) (lf 1302559) (lf 1302559)) (lf 17114341567) (lf 132507057823949) (lf 3359091)) (node (node (lf 15637749897) (lf 1802419) (lf 15637749897) (lf 15637749897)) (lf 1044945627757707400) (lf 8389599349) (lf 131954483085370))) (node (node (node (lf 1188963496369373188) (lf 1080949682676662296) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 483379) (lf 8707755000186771390490) (lf 483379) (lf 483379)) (lf 14967070875) (lf 141304358887615)) (node (node (lf 10268893331) (lf 6862999535715749363752) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 130857453863016) (lf 68723839311931) (lf 68723839311931)) (lf 9076870068535266164902) (lf 3359031)) (node (node (lf 319523) (lf 1135039060378615872) (lf 319523) (lf 319523)) (lf 106115557171377) (lf 13503584176538450182190) (lf 3359103)) (node (node (lf 7315365933) (lf 15973376110) (lf 7315365933) (lf 7315365933)) (lf 1925315) (lf 16443416757) (lf 1135023667417153620))) (node (node (node (lf 900812294652502150) (lf 900812294920142876) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1564857) (lf 129754184122416) (lf 1564857) (lf 1564857)) (lf 140202699612319) (lf 1157564759124410608)) (node (node (lf 10268893321) (lf 1117002670025932840) (lf 10268893321) (lf 10268893321)) (lf 68723570745373) (lf 136904835899593) (lf 3342661)) (node (node (lf 125356406538402) (lf 140749501956104) (lf 125356406538402) (lf 125356406538402)) (lf 1459221260487139394) (lf 9372022478413690945710) (lf 954870333587488792)) (node (node (lf 1062952877965025420) (lf 108860778528776) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1827023) (lf 1121531563521933496) (lf 756690508969213980))) (node (node (node (lf 95668115996806) (lf 900822190524940316) (lf 95668115996806) (lf 95668115996806)) (node (lf 3825639465) (lf 17181409340) (lf 3825639465) (lf 3825639465)) (lf 64328745918533) (lf 3326217)) (node (node (lf 981886983952621714) (lf 1080969475228434476) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996946589) (lf 16040960235) (lf 3408231)) (node (node (lf 26940786663433) (lf 16577429564) (lf 26940786663433) (lf 26940786663433)) (lf 127007486189767) (lf 1007715) (lf 878300894926897196)) (node (node (lf 1450033) (lf 7305703363693911605260) (lf 1450033) (lf 1450033)) (lf 14832804037) (lf 2072701) (lf 1134999474738790440))))))
set_option maxRecDepth 524288 in
private def p24076 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22402e4be797be0f0a5f2c4330c7a11442318b538b9e2d4a5f1cb2b0bf92f7e28385050b392f4608b845693e727cc54d4bc387fe116a4f9c9f315392866144834693e727cc50c89d10bfe07fc1e88433142e2ea408483350d121a2c34086830dee1b3c399873508a21adc36f868d0d2a08340f08bd101060214015811f1786277a5e8c3f107a20e9c1d280910056021c08f8127147a03b41ff800306c22a024f9ca9d17a228641e883a913e6265c5508a1700ce0cd434486f70e1e1adc288820d041e11e40f0817d010a020c0958129002200d45ef815e97c305f40af4bdf84862f625eec083025604a4008803517b7057c5ecc25304f12f4654e83c5076a28641e883a913e62a8450b8a8117a22a8c0338aa50d1218f45d986f700f61c3c2ad8afb0ace2a7a5ebc1e117ab047c0434bd38a9e077c47f4bd1942e019c19a86890dee1adc0f3820c979f191c2334bcd8c7a156a5e4c1df10e9112622483c2971b16b43174a738b6e16722f8c5f1055d29c61ad859c8d931cd43644a3f85220d1a518caff0e0d281e070827893a32a7453789d1140e049c0828a3c940f27440808105147a2eac54d49d194de281c1d48a711462047c093833514e6274451f85130e121cd434a8bc294e729c41d48b8d179928c65388335146129c60e28aa094630f441d48a31179a1c2438687350e2e1ac4365820d05c6078414e8087001e28f421f80fe94630ea45e48bcc940f29cc08089f3140e040c5188a71170b049c5d549f3970a049c4f94b8582022e9c4f94a7387522f3c5398a07038e2e125e7ca1714320ea403386890dee1c3c5e6c51315412f2e38b86ca943307140e18a1897931c3438b86cb05420b8a5e3c6cf0d152f1600f836096b30e9c0818b58882f18f421983cd022e114c20b84629787036c09d46978e2e1a5a4e8c3d1075228fc4e885130056022438480830e6a07845e0c6b104192eee0f08bbb041a1a8635087330d5d27ce084810513e52e361d38b8d0e0d2efe07682e70276024c12580d3022e02d247cc06b11f1105e1fc8416977b173c20b4bbb875207845dcc2a103612ede0428087176b00ac0484bb38866185a5d8c43308cd2ebe015808901012eb61aa83c909260dc25d5c0970c612ea60848066974f025c5d2c43f01f515162a28578974700740324ba18b9e172c2344b9f87660ebc5cec5cf0b96118a5cdc12b0652021a5ccc2690b3212ea5cbc19b00bd175e2eb859c972b092c0af4b93803a010259dcb3b016d1a4638b8690972315ac2ad4b8f80ce1a045c6c7330d1a2e2e15080ee8c2f18f4233460b8c16185c2ce4b8980620e4c1c54b598e0e1c3c39986f70d1a1a245ac4b8796fe01925c2c51315ba019a5c1c3b117030924123801a96ff2b742894b05803a060c5824b7d895a0e441c54b7b81a604e402f817d041d2de62ff851296ef19a42a7866296eb1bdc35b4b738c7a197a1c6c35715ae09e41c5838d02d60f5c00d83eb0829069e0d380e100bd2dc61e283ff06dd2dbe0b48acc96db1bdc3874b6b879201d22a6c29501c515162a6854507852da60648414967f172c1928b3e8c93172c3244b67812e006a5b2c29703510ab612282ac8de71bcc1d642ad86460ab22eec5c90bb92d8e342804116c31c9c33c4b5f8e6a1c22577c5c915dd1cfe3a0873e96bb09bc1a64b5b969a01925acc063000603b236bc7350dad2d5e58e836296ab0d445a7c021169e018a5a9c3e5082d2d461a88065169f0d845a6c68b0d9e1b7a177c2ef16612b9e0b884bc8d7b0ca42ac4671830e096c5738698849b19c435e423d847a093234ec71d0d392d2e2da862a969313742be4b478d761caa5a2c5b90c552d0e2dc85eb0c551c7e236849c8e031c7438046738ce61c7c2c04b4188da12f235dc73b0d752cfe2fb86488d7f19cc35f825a8dfb1d0437e4b3d8b2a09e259dc2f70171189e2f5862703a618aa59cc2450b9617dc2ce4b3784aa057a59ac1c109ee144a599c14302f518c621c80fa8c5b18c42c2862c90bb217446082c311952cc612285f105652cbe2e780c507ca1052596c5c90b5e214a595c24505592c9e2e48b26965316dc3174b0b8b922c2a1a7c5cd02ea11d425d434b869e097c1a54b27852e16c42ef4b25812e03ea591c5bb09391c1614a81a8867b0d1419e8278899f2bf423e86dd099e19be33787049643076c1e78072963f2bec57e8b1d8e162c6e39386d896330f3408b80708d5b07b412d86ad0e5a1b0a1c5c35707152c5e1e48072962b16142c98404962707340394b11852a2c3e06280e2961b05c425f4853852e177a428c84f10a2106c42945e185321782585c2990bbd213e2108425109d2c260bb846d09752c1e2d785da960b0194581c20b16031a0c39a86b095ff1ccc3504afd86a211f400f83628cdb0194342866d0db20d8a57dc47d0a212be62da859c8d5319bc3544af789fe0f0a57ac43b0b391a8e39a86a295e700a40204af189f2079c0d74aef8b5a1772576c1a500b92bae39d87208dc31ccc3704ae989ee1442573c7410d7d2b960cb805c95c71a84399868095c312844844adf8e661a3256ec70f0dee1a222d3c5a70c092b6e050801a95b30f742ae4ad78b9a05c413c42b1864a17dc1584ad587c2021a569c14b0035255e14880e291cb255c26388e495a305c425d4acf8346064c13c4acd88d6129a565c1470035) (q (ReplayFast.packedGroup 6 0x1a34094804707a629f44bf83d1082e29fa346c9d100061a3453a469583062bca346c3d107a629f453b8bb314fd011e0018a771412011c080810314662e1453a404793a2000c5048a7b07a629f453b8a750752071c03386890dee1c3c28985ff03fe011c53f44078e421602023c3d117ca0f146048a670ace2fdc53c400380062aac0018047155d0abe20380f0808f0abc001804713a1185e08580970175011e02381270c2e1a2e0828a408c2f011c093811f066a07141d486950d160cd40e281ff07a20e9c2ff8ab31482185c077868d0e661abc3658aad0ace3022365c3d1041a083c0f0818311f2278234ac3d31561011e0238101020a2e9c5204047866a07141e983a90d2a10fc55880470a261c2438687350e2e1ac436582e3053a03fc0078c0715a91ade00780fe8d2b0cd40e283a9008e1a2e289870d0e2e1b2c30b82e28c9b0a84525461785422902023c3d315620f445d785ff1566011c4f0455180220572023c1c503fe0f446048567008e2ab2157c00315560cd40ff83d10d16000c2a8811f024e286c1578a408aa3274400181ff07a62ac41e88bb703be07ec0e28629066a154408e843f0c2e1932314c109143515464378859068e04cc14888388a8b0ffc2498374880f002c0d943a5820a27d2001c9d100062aec34a81ff06960e9419a81b707a62b0421983cd07a20e9c2a2811f024e291c08284070bfe0a8417180ef15be1b1a2a2c4670a8a153c2a887a707850e962198695079a07fc1a583d107520e940e283350d6e144c384870b0e6a1c9c35886d91112049c3148101020a114c58c83f107fe022451d8bc513a518a619a83cd03fe0f444418579022e222c3b48453078616dc28386289107220c411488983fe301c2a2c467010a021c0098545115d220e44488fe8d6f0f342ff8bd08d2b2aec0ff83d108660cd4326868b9442070c5d486890dee1adc10681e1176e047c09382af148d1936326811f024e28941578a4a8c9b071419a81ff07a60f445db846706962f4c562400393a20f4c1e8800313762adc5608bb3023e049c0948a47055e105c51042af820a0e9c0e18b8e80072744001888307520714289870d0e2e1b2c38487350d621a5432689a70d1618245c58101020a290c21c809701fa18c419182ae97170cd41e882e305ce092c5c5811f041a04ec0f088f901b6278a5c5c335041a083c0f0817d010a021c007801102b601ac31882a1148519361d481c50a261c3438b86cb0e121cd435886950e0e1ccc34683d307a210cc5f7864d0c7a2ecc23181290b9e105a326c33507a20e9c10681e10c9a047c0938a49020a2efa326cbb1010a193432788af915e23fc097888980d62222441c3a9038a000c289870f0dee1a244418ba91439220e4e881c50752000c289870f0dee1a2444187070e661a341e883a71766047c0938ba913ea04145c5488387a62ea45114003800617fc4e88bef0d170f343458a87022e2f0a345c68b079a2f2419a83d3157207140ff83d10752101c1e0843914862eec47c89e3163e045c55a85670ab618fc0968263068e2222345c3cd17920cd44d589a707a62ae40e283d1175e278c4418a8717ea0f0421c8a43177602143458567008e2ad25ffc4790a211a2e52189a70d15220e1e88baf13c60f345e483d3157207141d48883163e159c55a4bc98202041422b84391485220e1e88335134e0f4c55c8407078210e45218bbb010a1a2e2ad82b11105101e1e68bd08007274420385ff038a0f4c0ff83d10752000c55c8a1d066a04245d486890d061bdc39a870f0d6e1a54288820d08f207845db811f02761a2c2b38ab517ee2a1c5acc35517fd1a2e50e89ab134e0f4c55c83d10d162a1c5e48bf48d170e945ac400387a210cc22b845117ca288c1f8810103fe0f441d383a5066a2ea4344868b0d021bdc36787330d6e1b7c346820d03c22edc08f8127149203b41ff800306c22a32203c3c50bfe07140ff83d1074a101c50e8a8700420cd408480650d121a0c37b87350d6e1a5410681e1176e047c09d8b59884e2d3a203c3c5038a0f4c0ff83d107520e9c1d284071446283c5d98c09023e049c2b389f5143e041423e8afb0e0e1c2c39987270d1a1b64076800306c5101e1e283b307a607fc1e88c130c7a2ecc6048463023e049c2b38407038a0ea41d383a5182a28ec544833502122ea45ac86890d161a0428886f70d9e1ccc35b86e90d1a083c07684c7000e0df260ac1c507520e9c01080650d121a0437b87330e1e1a3457d8a4502122e2a604c63d1811304e0e281ff07a20e9c19a810917521a2434086f70e661adc346820d03c22edc08f812717162922608c02108fa19b2607c183181b036c02249d193a229ba605c127174d3026332865f05260d1c09581fb08ce0f042ad4c0783c208325f2cbb302522f9233cc3c517e9011e0c1833501b6083c35987270cf201160238001008930164ab8291180709bc1a34c018cf21c9c3594b5795f611f45ab4bff87fe0dd25fac35517ea11425fec3fd07ee2f7a5e4c1ff07521c3c288847917f6111c5e44bfb86aa0dd25fcc0c112ad2fde1d4802115f62b740344bf587fa0fdc5f34bf38cca197c149834693e7091415749d193a217fc4f98a9b17de2a725f8c009007d2fbe1e6843317a12fb614c827891f300ac044808291070a8447c888297d7022458c4be98056) (ReplayFast.packedGroup 6 0xfd41f8803707b60d5c06d897912fa0f0c27982a514f630b4228440d881a0fba152c10308f632dc0e082a5035e0a0c0f08bd597aa04ea669c433002a057c0538452994b33245378cd30872043c6524cd386ea0f141ed83571412275c00e897b12fe28cc0818b5909162edc1e18063199f1a245b68cce99a3026420583ee999f13cc24c8a7b199b11e4665c1c10a2133261bb83a10736331e2498b58998b054400d4cc3806600d413c4c9d878e3272660c3b30886110465fc74517f51c661e98718977704945dd4cbd812e328c5924cbb990e0f0a65cc01102bd32de27b81c103662b8e5718066996b2e145e44c9186ae3242659c0df04f132c601d8278995f0c8c4f94cad86b6319a655c4f50a2132a61e5861f08021162653c3c309fe29f2652c09719362c92651c45901fa328619185f0993f31d42ce4c9d893230f264dc39307fe02dc05d80c119330a2c0714c97804211f464acc8900c52bae0e087248e5b0f6439642a585460a945754c93879e076c03a4c9189fe3052647c61915dd31de2d98c76991b02d42df80b699170194644cb4d06c5321e2818c858a021672641cbb70b3a140c1e14c7187c2158427f849118e132062478b5898ff11e41b14c7d86aa0f1c1e14c6198c223fa63dcb410ab131e61e3848f13a131361e38c4c96df13fc1ec856116dd31de14685dc98eb02641f74c73802a057262fcc5f17a131c64278c6698df2e8c5c28b9298db06e40324c6b878e121c24a836b176e116428d83c298d311042ce4c618cee1a0c63046ff8dfe1bc42404c67879614bc4fbc61f0c1a2edc4fb859c98cb0c842f84c6398be23fa539c3e714e531860dc8ba2987b13fc0e78c3c98bf2e145d14c5d89322d6262dc3e1175d316608f8c1e98af066c02c4c5580120dea629c6130b39314630c852e989f0f1c1c98c4d89322742625c06915c62bc2539c5ef14e531262198a76988f2dd410546f38d0201a220fc41f06f917a624c8bfa87c711b425d41418b5613e41e981e715e21bcc0d8814107c617a437bc4810dee1bb2622c64b0c55310e1d783bb0a6531061f28414987f13fc61ec5650a6530ee27f85610a6530e637086d4986f15bc61ac4910a6530ce1e384950a6e16dc5fd4c318372293a617c5b70c5530b630c8a7e98571b8433a4c29833e0162613c63d08c5309606380cb0035308e2ff851498430ebc0384c1f83c201fa60ecbef00b130460e6806e847715cc0e681990475213e0a2884e979f050c00d4bbf87f616723a2c48b0936167212dc25b0e891c66250837a8dcf150438c86e6976700740314b59878a2d625ccc02106c12df61c886ce96df12b42ac4acd838e2e8a476c1f7010921661ec8388909f121425484768e830f84042473b83ce23b239cc3db006e021a39ac5f7064a27ca399c01501691cb6256838a8df300dc37c41918322068413c472787b600dc0404285803a0a12392c35118211c8e1f088588e3b0f745e747038b8e2dba31bc42b109d174e2e38acc894f171c253436186a20d821b2c35106c90d7e1a8835e86c70d441b145c38b86174a2e2c5c50c6d18d62e2863486fb0d4c1be437b86a60dea37dc4c512990de61a983788be309142f846f987b22df2369c3dd17651a7e369869e84b71cb412d46eb8e6a1baa37bc71d0df5101e39d84068deb1cec39c46f18e761be2355c7410d551b3637b86cc8ddf1c9c38146e58e4e1b92360c7330d810036399800c8b031c942c046ed8e4616021eac6f507a90eb637783ac8dd71bb41d646c38de20eb2360c6eb0759096e361825a8cd71b0412d400d8cd60032573c5cd15cd2da61f58b68968317345a045e18b921782583c5c9160d214e2e48852961317345844b0d8b9a2c321c7c357071d0ad612282b48567091415943ef86b20fba2efc5c90bbd176e2e485da86df0d541b744bd8b9a12f2260c5cd098112e62e684b895a3173456844bb8b9a12ea25fc5cd097d0e261ab838888ef0d6c23b437386aa0dca209c5cf082510562e784148833173c20c437586aa0dd2596c3e1177d16462c88b9889c313845964c1b896e05ea60cc2530169305e0cc815c86eb0f141fe849b06e930561ec83c2976f10dc5db4c13832e0162604c3af0772114a603c1ef16652fde0f782788e331bdc38c437186aa0e841b84545878a0d541bb854516e30d545b846d98db21c9c3428bf697df00b45f74bf794f62fd60e0806496e30e845b84bef805e09e2142cb93007e0a143384be58382019a58ecb1d0a212f4e20f803e8d9f0d545b8467f8d9e19fa5e8c02917252f26014871695d7096c2c08aeb0d812f160ce82788497092c5e1c1df02c52efe01a81f901052eee0908278976f10d42ce4ba9801603c2336c0210cd92e9e08e87e0874b04241d246938d521a4a362c25b0da61b125c6c665171a199a347c7350d1d2e3e00a80b889df13c4277846d098128d62ea866889db0e6c2764a0b9416040c51a4b8b830601125c2c6770d071cd434149f786b20f0a4e8c35506e123fe00e86948563091415848af801e0202445c5f50c91222612f81fc910700ac02c48598c7e07ec2ad47698052007434187350e4319dc38bc0db007d1c3e084810513ed1c360ef87828e1309840fe46cb866a083235cc6cf0d711a36129815a808f0f942ce40038006011c53a441784f20f460cd80e100b1011e00189d114ee))) (q (ReplayFast.packedGroup 6 0x340421683c301d228cc04b8b25199203f2074ccf314ce007c53b8a7501d219dc36b8cf681d329d453b80db012613dc68080710116293c03a81b519e6299c00f8717008a002468486dd0db61aa434b8ce90366080c074813a9a1333cc533801f19ef0d841f88cf69a0b34040498d0519e9341e1e68a749a0b33cc5338a6f1a0a293c28580030052007c38b86770cea1b5c3708a7906c1341668080931a07022c6084cf381260f2453a8cf314ed3406049811714e91b660dd86d899ff20f467ec129010133ee24983a099f310f421d8afa99ef33c40494cf5992629ea63cc39718f133ce1ff8cf18866045c2294cef975e0c9c47c4ced87be04ac5d74be787b22f9a674c4f7037606ba670c4f7035d328607e8ca101f5337e0cf815e99b70f34088807099a70a042e14ccf84e607f2664c125199132a622b84530b6e17b42ce4ca781162c4a64bc32301f930661ef8127175d2f9637a8602969f07540394afb890e12542ce48ed811623b253cc41b06f12826249815e8c630e4c36741a78056023441e8191034d0a9613c81a781c2220a0a0c0cd0831024e152802b12f625fc0a083570126025c00d8143034e040453a86310242049413c832981c230620d3c2a502820f6c049802b034e0e241948a748db313dc57d4329812e10e408780fd164a049c09081250db1069e504897f12f60a940a083db1862293c049809703720d5c015801b027a0e541c98a7914ce325c0108a7b00d21a243548a7515e210e41e58c9114f9024e53a8a77065205041ed8a0906ae25fc4bd82a51862293c0d38a7b03720f2c519810301261b3c533802100c61a24354802b071210cc2058c91078629f46438be5014232a2194c1a714f60f2c50480930d9e299c1a882a5005605041ed838b071225fc519810306ae017c0cf8b4f07e2329c2198b690651329e1ab8c910786140456843298036052405c41a7941225fc4bd82a502820f6c519810301261b3c533802b0716325c53c819f034e12c402f80df04f229dc152802b0256021c1948bb0812728244bf897b054a05041ed8c31149e28cc0818357072a0e4c53c8a6706a2008464b8063169e29ec34486810d0a0fc43548adf163629d41b183cb037211e4653805300aa024c2168c9114ee29f46698be4994f28240a082a5072a29e41c98a671466040c4bf897b07b6325c53d8351169e29d41e583f106ae00ac3938083064e329c07080df025a09e4219814315b6114a653c1410e4e0a9401583db01060c9c1c98a6714120084519810312fe25ec6188a4f00c61a1458d836308f20d5c1ca8a79192e29ec1a88b4f14ea06e41e5868115be1a2435483f100b2024c0c6842d192207f2618c02b011a337c6094bf7812e006c0a18279024a07cc03f483d81022fdc04141418282025c53a810f107a18c25f2c2a50056006c09e8af0828330c4667850b14ea29bc5f28a6706a6282451981030042018c5e3868516361a2435482a515ca293c4bd897912fa25fc5a7836319b6130c6388a7d194e050266dcbe514ce28240108a330206018c3428b1b06c611e45378353169e0fc46678cdb054a2b945278a7919c233bc07080df19da33a400c876b015a1d3c028815e99d329e453782a5005625ec4bf801b028a050c67484bd04f229f427f81fb010e0cac2af4ced802a028c676815e99df0a945728a4f0056017c67680b902a605243c2801a99db0a940c6819b005625ec4bf809504f229dc0958ce9010e07ec53e4ccf941228cc0818cce99af07e40fd82789863282453a8cd7186133ae1fc8c8699d31a0437086890d521c640048af099c3293c653c1b9141130c653a8ccf0a162f945338a090042018c3428b1b06c61a243548bc714de0d4c5a782a512f625e44be897f19b630c46708a4f0732130c638814114f9024e51983cb054a00ac4bd897f0126006c05c813d028a09645788bb7194d024e152802b012603b453b811f010201546694ce199c20e62618c2a5141225ec4bf839919c230c2609c02b011a304a667cbe514ce28241528a7b192e29e40cf802100c61a1458d836308f21a24354897b12fe333c66d8ce114f60a94015897b12fe077c27b815d02c604f40a18253035e29dc0f08ce7810e33960948ce3825609e2670c02b011a30a466fc0810106038406f8bf7864e2fda5f2cbe514e92b96015808d15c933761f58bbc999f07045044be586aa0a940158a0917ca04040818a33012e0ffc5ac801b02a202ea5f2c3c506ea0d54504897b12fe336c62e8a7b16b2122c5db83c317ca333c5044cdb87be29da66cc10f012e03f2152c2a514e932966528bc8854b28241528cd78202040c5198439164a20f60938a768db310542c989f2854b1b644eb80db1412007466b8a6716aa018c1f8868516c22f2453782a5146610e40878097164a20f405d81211931335e36c86ce99ab0f0c07e8cc98bf227ca652c6770d062eca616cc9901751b6650489d7003a25ec4bf8cc914de0d5c1ed8037194a299c1528a330872043c04b8b2501fa006c0908125028609e44f982530bf202ec1e183f107961b641b043f583822f1c03242a59412275c01b83db01b600744bc897d02062d5403183f507e61a2434286870d522d8458d86970e2e01141b18009004a009c53b8c2d079629ec27b82a4985b10cc50489d7003a040c03186870d2e1a243548b5507e6) (q (ReplayFast.packedGroup 6 0x302a6c6c3c91625362e2d885da9b13078446f4d87803a23fc5c28d389b0b0f1c5fd45e9878e17a26c1c39306dd360604b80fe9af70fc45cc4c6580560234535455d88f22d62179c2f318c9155e2ae83bb0aad2d1e6bd8b470e7935fe1e7807481f3025c07c4bcf86ae00ec5e74a0b8bca1812387c70f141516862d084cb050e170a6bec25502c135ee2d2823c9af3065c0ae4d778bc61712190c32105692ea6190855a835b2bfc56f81b1035a0eac5d449038aca240a146c5b3051a177a6bac30108b135ce312853495df0d5c1ac8d148197192c577405b864e016c02e80cb01c205b413c4d71841e2c040334d6f8b622c2a08dc1d7023535b6127819b02b535ae10582830419188e311859c9a97352c05a46bf804a1afa6b4c45708a60f0c311861107f229c26b3c4b704f135960eb80729ac70efc2af4d61824a025c66a4d5f83ae01d24a5c4f9129535765b08c0c9ab70a840d94d5983a20454045806e9aaf07dc46f4c7b864609e2535c1f718f5284e50981bd14d535566468405016d354e008834f071535461e9837a8dcf0f4c373837a9a9f00c41c54d4d88da12e26a5c0d3008930ae0148af318561c62581cb0300cd29560db8a549a931aa40d94d4784aa056a396c0370e5935160868c0a9a8706340a1815a9a83025406f80b89a7f125c244859c987713dc58f46c389220f3c0ed8c3a875b05740b1814504ae1672078c4f7037e0a841d686c30d221aa4078800b195934f608480689a770f2c1e0851908b10dee014837a9a73071c0324d37890e12545db84509a6b033420a4d33892214c2698c391092627423edc0db0fb534be30d85308ddb10cc3764d2d87223132658c039196134ae09380fe91eb0a8447a4d2981821192693c029007d1afe01386be9a4b2e3c0b04d2380a60242690c06b03bd347e4438d0f10e134764f980fc982b0d5c60a4d1b8206321268cc03707b60e2268bc291069134560628bbc9a2709bc12f80e29a2304ec08f8ad49a1f089c1a54caf81fa32bc07d4d0d8172342e00a815e9a130f145fd4a3582fa0112478c1190179046e1e6811b00e921ae052801a85b30b4c16c82c7122d0b3e16782c310d60ae443742c3859e0af416188f09207073c60848ef895a00dc20a838e859f21b447782cf11e923ee30a8a3491e7342448188f3057223ea684cd0911ea0b144784d09857e0b444774d07818602fc00d4d05803e00fa680c02100c933ee1218249017533de30e845499a7158c6084c95969a01a25a8c02119292556064801a928317342e5855e909b031c00d48499092108c210884c9093212421589408e7b1694669424d849a1cf2451c4c91145253e0108b50925b17342e58554923f1b5c358485192aa24b4162891e8c6f214431b8423084e253a151c0bd016e090c1514cf597de017a5c8c8dd128a132c4a6445b8c7a2e4222ac4550766116a679c32703f9332608181c700cd032e06580c100b52dfe5bf806884a3038412880b4995b13dc0d94c9780520de2642c02100c5308661088f898f70f840414c7587c223e229cc169098e0622298c531076a14e2624c01b170205cc13c45ef8bda17bc1e146358532038a18bc3170c69309e00881609297079c0d84947872a00c4396494386aa0f141e148538cce19942d688528cdb0d4433648df806e0f6c04148db85a208f246cc94311be236c26288d89287251c26584c91285251e4a584c7128d304627f853497cf17ac3244bd588660f741e14bbf8aca0f842ac4ad98c7a2b625cbc1cd00e92d5e2ff845094fb13fc65683c28d37325c5924481830e1a6c24046f188661a4a34dc6f10d3529ee1e0845294ef00cc19e4a75822e01d2537c403177d299e0858b24949f0f746134a338b9213aa4ebc56f12ff14e429985ed190925f62498bfa92f7047c36949798a0614041fe83f70b391bb630c84508dd713fc2b281f707c22cb463d85328d270f7c23245d398ea2f7a217c0e1172d06061ab8be681d30224038409386a22d5a006c093001a1a4c4eb408f811e3042073c159017900360498d070019039627f855a801b03a453a800d07b60d5c049810100e2022c5278cf314ce007c6498a7b09ee039438b800914ea31240748101012629d403a81b50786114c4bd897f07e210041fc836117be1b7453e86a915e103960748101012601d433b8b5f0dae0d841f88c4901d204040498c9314f606d40c0400d81d204040068a33181629da006ca6f0052024c074810100e2022c5278075036a33cc533801f12f225f46498a7b000613dc58f8bc909ee0d4433b86750d461b5c37586e106c60394073842f08620dec23d847f001a06c4376813f03ce1c042e94721803e1c82362c6cf19f62d62074c0e913ae024c349c089163229d21eac19b031a2b2c151c09504f103a6680809319ea024c68380931a0201c40458a4f00ea33cc5338d0507b600dc1ab801f01d228cc04b801b027a053405d80b507e2034c1b086dd0db61b7c35486970cfe33a402281e104062f52074ca7719e6299c53a84f70126340403a81b5003e10cc074867716be1b5c1b083f103032de422c40e981d233cc5338a7501b613dc0498d0100e2022c5278075036a34141bb801f06a225e44be8717008a0024012802703021a4c15186c51a121b7436a86a90d822bc41ea4693800e00240d9869301e103a668283db06ae) (ReplayFast.packedGroup 6 0x341a383350d161f9202dc09300b6022401583d101be30a202dc093011231d40f0805b07c233bc5968c5b00560f4470380c702fa38746a08dcb07e2045400681c5066a2ad423e835f123e0822049c089163231d41f08cef165a316c4cf841680b728c44d740019c6a0004511805b0125150e19a81050663109c09d405b92ce079c5188a1f072a016a128c0a70035024e71a80011446285c1e98093033e13d401e81bb03ce38c423c8e17027a2bc457f86a30e0e1abc3898df70662150a049ca1714460d7450f83990aee11f470940019c6a000450e802b128e287c7128ad507c2020c4b38de3024e27d46b3805308fa13dc0dd86d901261c1c3858a1b000a2bfc58d8cad06be0a841f888f10019000650e8e350002259c128819f0056017c21780df06fb335c56a84af19c5094671a8001033e09441be81271756286a1bec1f903f6078471a81bb07c2259c01584170102014c719837d001a077c19a8163143223d21bec25502be00541be80b484a338d4000819f12ce00ac56a84af025204ac13c825109a213742ab863d14490946129815f02c600540ef825106fb046450d4001942e0d7450f8399143a00ac7128ad512ce04a409581e500be038413c8b33093e11f427b81bb0db2024c383870b00021b8458d86ef06fa0d7c20e84cc91eb27d400681df165623d271aca2101122c645574e238182281a533c089005633bc71181fd021609a45338070999f09bc6674e3388f238c627b8ae9163a1c1c0028aff19d10f4604483e118ea316c59683d11c45222613088889c5f0b445a34e2d8136006a715c243048e057a714c1d71c3d389e1248243017138960f08a309c4733bc0968bae87a3022401583d102162e0c0384e2186ba0e645f44e1f822a01ba70ec14902a6006c1d880729c37037c04a80b68cd709b409641e58336063413c41e383c607943354d6b836a2ffa29cc4010b3903f608680fc866313d41058d6b041a32ac28985390662178c34c873f0b89381e03d841707a2381a70cc47915d11b2e0e286ca9c2f057c0ae825503bd385606f809501a1384e4a284a11a9a2522708c2551a81383e08c8452946311f427b81bb1462001458e4e0d97762eaa705cb5f15d1382627a8b1c9c0f35540964a318db228c46744e05836e18ca20bc02b025201ec20b43d1805601ec1e88bba9bef13e46fb468d83361a32701c01502b523c612a88f09acf0e241c5842f0822359a6f1c12b1b3307ec39c4125821e2eac04b80bb024204946cc4d7587b6378a457c3df024e22bc07f4ca396d2006a574c1bb15d1185e30b810b079a10e453a8d751945380612a830694cf025c1d883b30036299c0a18bba9bff07ec0958ad49bfb075c6a34bc5831e2f126fdc09b01fd12be2578b328e5b2ec44f0471b820a03c2319c335020a0a8410681ad0d5d14fe04b810d0169016e39683db00b6288c27a8a01006e0e2c258849f0712079c50e84110e3614fc319805b1bf62ec450d4d81887e360238dc1e7037613d4389871b16be1a8c35c851115e208341058479027a0cd40be8b37001932a665483c299e71c9c67988de9bf704ac21782789bf328c45784df783ce1502079c12d01e6006a02dc02b01122ebc02d88f8909b13fc4264d618872358266cc43919b137d654d8bc913c137ce0158b80846f07cc042831d046d37c6121824702c137be0ca8ded84a6058a6f5c2a1149137a66c0811c99fb00cc67e46b7824e1adc56a4de787660f0429a4de5806a20f26f1c5cd0b9e00dc1c74d3b879614c469d85369bc30f942024b4d80d22d341b04d498042041c1508d4900d1377e0e98ddd8c4a14c20c8c191011a237c0f981ef0e4e0f6c1ab802b1aaa220c5c080e1034e36d40d0c5cd071d06460d081a5011a237c0f981ef0e4e0f6c1ab8c6500562e046da838f0b9a0d3c0c84ddb80560e6402e4dd983a635ca641c3cb1905375e1e5852f078211426d6c3af1b5937561e98c96946b0954692816301a628d210dc163184e08b410d80829ba715bc699471980521c626dcc1951b7137461ef802b011a33fa6e7c243048a0c2a6e6c249048a03f26e5c0c7018202d26e4c3df024e020410980869b8f025c0868255017531a62218c689b8b00846cecc891b39370e0938baa9ac32eac0878d609b83050c0ae4dbf87460e2a6dec01902b536ee1ef80869b73093c0b14db7871e36d62e780cd04f12efe13c81431a8d28ce2e68a32909b12b45df4191805621340c84d5581be220a64dc0c91aa90b6664d86ce85870b641614d77803e1c5a5a3c281168d34f600e8d3c987706ec61d4bbf83ee2efa61bc1cf186d0c4e1898d76984302246104db3818a18d2476c3e111d91c0e2638702963b2c741b14b9b87be2e6a53ac3cd14e936c61e48bfa9b5f03145a9484f8a0a213a5b4c5cf16d136b61dd8534848309540b1423f847e09046d5c4f9036535ce1e58d729a931a2427c8d489b5308fc12081bd0365369e30c83cb08ad36963128d9e9aab03142078d549b4716f424e46bd8d7a1552568c46d09a62b426d0c49306e52eae0878baa9a0b00a46824d9f8872044c22c4aed872e2bb26cec02118d90de65e983789b37028c00d4d99979e2f626cbc0230e2d3656004871694e30d645384d5d9aba1a126c9c6df0cfe2f22651c3cd022e025c21c8ca314cd19ce33987369b23076c29b4d8f8216)))) (q (q (ReplayFast.packedGroup 6 0x78a5f4c001004206e4032868516360d8c23c8001004206e403286870d2e1a245ba89bb136e0f840158061129e0fc455788f11772003419a820d03be078470b816315aa050c129811f1776150c52348f1805605f4105820f03c20cd4041800d00a223c25e1c3c107de2f7a3edc109066a1f6c36542e784aa2f0c08c80950175092e006833504960b9a5dcc25502321abc70b437d833e00ac6868d4101c20df25cac1e119c12de615081ac8d6f10fc35b4a79823233da533ce0d145923d604a88f49417060c615491f97761ce244fc35b028a006a443c4cb113d1bfe2ff8b348db7093c14d46c9851209e235ac4790cd919ce50585e50ce519ee01b83db071618ce46f817719e5175e0048ce08a9f026420243d18542252a172c54f0aa613aa171cb150569060612980bc824b164c5de846880b709e45e285d709d5000e30e86688003000402d800314b6000c52c800314be049400f83cd0866046c0068d8f022e28b40c087170cee1b5c1b083f108a506061508a75036a007c0048cad0d4a2c6c5f440f385ca04f45ca40038006049455b8aab0c66003419a81c5003e0d7408b8c3b156a03cc33b86c90dae0d841f886171486041415083d105c503ce08b83cd134e26ac19a8717179200240118a9d01e60f6c55c891f109e2da45338b2f07ca32345db81808c67046c55540f3838a03ca1e8c5ff08a903ce57886a108d5000e09280031b1e29046c7896d12e2007c1e6843314ea06d407983f107f210041b086dd0dbe1aa433f8bc90e2e28f4004818115e22922001c1250c660f7c00f835d110e000c01b83d10dba1b6c36f86a90d2e19fc06d8717008a00240be867b001a0cd4082813b023e306439c467b83ae095435a8dfd02c616ec0a28405093a102c1c484d1071d0f4600f836107a200340e286ff0cee19ec35186970a86047c39c81e109ee2ee237fc01f07a2003437f87168007007c00186df0cfe37d2001c01f06c20f440018df5153619d401486e114f1221e31983df06ba0f342198a751632045c08d81b5001a0cd40828c290dba2db44438357078613cc5bc8456910f10cc1ef839b110e347c38084530c9e0fe45d8846302522ef2614c125003e2fa61b083f101e51bfe0038009020a07141508cad0d4e1a44075811f0dfe1ce2360c4f507a61b02319c6331b1e291a319c35d155e26ec4db83cd023629d408b800d036a041407983f908022fa456081e70c652fa62198bdf03022f541cd876a8d8f10cc1e684528d6b095408a80bd0176034c00a804502fa37f21e8c36306c211e41e8412593ce2754092800513c6363c4e989e1037613dc35a811b0d8e003457f8d5a824b278c09286dd0d9a278435ac11b001a1ad46c789d28d6b0cd41e681bb020a0a8417181170bfe1c02092c36107e22784079c3cd19e1016e0008091139a2884500801f00b6288c35a83d3142e237c0f081250dba1b7c354867f01e51ad65108a010002273400f80910d6a1b7436f86a90cfe2f2438b8a170012306446f46b5939a007c1ae8361024a285c5e48a1d0cea0f7c67e86e117d104964e68a1b003e0d841f8896b12ce237c393812503c2047c4fa86b5001a095408c8dcb17851ad636585430d2e1ad25e1cc9711e12c3e01f804101a605f4686405b940200044e6801f144202446148b0f0002024459683e11402273400f896b12ce0d841f88a1d19fa2f0c33d869701b6286c6678de30e4e049413c811f13ea016c2a1800c999f0d741cd80030fba325e02d80e2978700044e68a2115fa287c048896b12ce036c5e18a1a961f287450d8001012228044e6801f14422c3c614c6dd0dbe1aa433f871707c200240118083183307846744b0f87c200040488cfd165a273400f896b12ce28841ae8afd06c60d8450f847901b62f0c33a86e117d2378c5e28b0f04f12fa64e680db142e0e6c64b87dd083a038c14c882e9787007c1b1847907c233f401f8045004605f41be8b0f84a6016c5e14a67822e101a518cd131655251e2fc82b2923f0e241c784ad074524560a6801a91f312dc1c748f5812e04b2444c01f1791101e5b480bb016e0a2c58743d187e20f420f1c601080e078a419c14508ed1f6e0f08d108e17079c70247098542041443e47018866115a37fc1e11c091bbe32185fc8db30f3408b84588d5f005405d45a1866a11ae0f381b704190f460eb811504aa0d7e05d8295802a0582104c46b0dfe129a0b9c5a10e021cba079cd9519d1024e0be8e1680df0d1c14887da80b7046412a836106c60fc423c88f101760a546854001800225ac0448b19134500060008a0101122c6452c40019c6a0004037805b01e6022458c8aab011200ac614819f11122c6460c8ced03fa05cc6fe800d068e024c19a874d15b503ce04488f9075e3594006806f005630a403f83df18420edc0798b8100b60cd41048e23063a2ae40f389148413022447c83af00e606d4037802b185201fc0cf8be907be30841db80f31702016c2bc84e51c460c741958adb027a198c2ff8ab909ea37e4289406f80de016c2bb808906ba0d7c1e883af07b601cc1048dda87a3333c677870914cd03ce139826d028603ca1afc08911f20ebc039857706be08260aa820915690d7e04488df1c41082623e883280df0f7c47c808919da306402d802b06ba07f4130816d02e6016458c8ddb06ae2b6c03781d70127) (q (ReplayFast.packedGroup 6 0xeec1d788df15ca0d7461b839886f318941bc46118c22188a2c6c58d16790d7e12a835e91bb25344a484c911b92c76080810313c2274c12a862517562c7419848d989862364077c34f02b9002e07580ef00160eac0d94a398206042451c4bdb85fe02e237bc195031609e227ec7df098e1fb21afc36306c211e41f8835e85d70bac07f43a988f20fc469d43a789fa1bda157c3a707520aba5ecce1b0176092413c4503879633645d583230a05048e09182788a07377c4f985f10a0614ba591c82f08521f7258ecbf906192bae2f88530959f12443ed4a358c4a0f2c29b496f8b1e10121bec56f1bb90d463128d3a850704fc141835d14690a0e09f81a5050600840e0808d0056304c070800d021201a434486850d522c6c1b184791c560d441be86c1146630c41db8a41012e006c09e814319c22eec60f46c18ae62aca1a8c13f034a00840e082830056003408480690d0a2c6c1b184791c560d841f88c1301c202341a88a33186237441d7825114860df601080690d022b7c34486a90bae316464f4351827e0a0c01081c1001a04240348685163606941b184791c5625bc3448b6d0d0231942b98ac5027e0d4427a86c10a26271c21685ff18620ebc1be496f982603840c889971ba22a7235ac31f0ab507c60f8896e8507142c09f86b50382065c14146b5827e069435a41a79ba20f7c131825f034d0b9e23c8b1c8507072c010835d05061f6c08082e6946b065c4d8c08d0322376a4d6c243048e056a4b7c1f504f11aae1b1836108f20fc435546c988f2382235ac1c10d691aae0e5825502320d7a338cacf046919b6715801100662f6a0f6c2430d9104fe0f6813f15d6279209fcaeb03da070409f8abf03ee0084336847900ca1a145b0894f07e21aac00686710e722f2454f46718d0e1a5c3428b61135a26c40ff8670827f0084336847900ca1a145b084f5027e078434086e1129e0fc4355800d12de291451a873903c62a7a51ac127156925be032868516c21a0456f86890d52338c5e4811f0e722a7a09fc0650d0a2d8434486a9135a26c40ff81b1035e002409f8b93007e05f406a87db050a0a7c0064671823e19c2396c69919c91aae0e58a348d3300dc0c584b7180d0cbe5e78bba850709543ed8d47002a051459180ba847f043c0908c2d016d07b60f689e3038207b44ad895d07be066411f832f010e00d4019828317b227ac320872c865f07b40e081990042047c09389d3020601a434486810d0a1aa456f8b1b06c611e464f880485070044010815b02be072c23c800d06c6042464a423f83da070411f81e109ee0664010866d00ca11e434486a903620a743ed8d81001a175c4e9423f83de07844ad895d0042049c67289d30206175c034800d0d0a30ec58d8c7e83db07040f6823f199e1ce401080650d0a2d840108bc9153908fe0e081ed004201943428b6107be33b40e08cce83db19b423c84c303da325c006811f0042019434386970d0a2d8434486a909ee36a40ff89a90ce107b63368479024e047c26181ff192e0034084802100ca1a1c34b868516c21a2435480db1aee303465e813b0012009c141832f030e1a6435581ed047e35244b78670997b0084032868516c21a243548cbc8ce3042406d8d77181a04ec012802705060cbc3384bdd87be2f7235ac6b50fb533b66cb808699d3176467244af806a12ba671c107193d333e01080650d0a2d8434486a903c232f667080091aed327e1508cad001603aa64bc1990fb5322e1a182329877072c6dc4c29839608ca60cccb108220e3a5f4c4f50a1d2f4e2e5855697730954399c7331a8d2e561298cb094cf11e464548f18b92172c3334805801a1f6e0e582408e4b0e8c41646f398d203fa339cbb7193d175e1508107035a1bca29fc03707110df6010845108ae0fc40808b4c86f310e408984568663095429f4251821e10e465e409380520de2000c09314be00040e0825101260004010806100ca1a2434286a916c200f404887171792002452b8b9511bd0b9e03484791911094604989d512ea25cc000802100c20704032894f0cda1c9434483f108f229743548a59033e2ee470b81df001a04f40a18163195a094c1508a66849704f46a440d789c60e8a049c00100c2024c048824b0372279c0108ba3129e1a1434383f116c22c6c34b8aaf17920b9c550800d0e4e047c06b424b800200840498d390d0e1a5c3428b1b16c21a2435481c700c202444a783f10496237c39381e1023e035c00682e713c2175c38b40d78212035a125c0010126071c4a783f1004234e43428b1b16c20184048835d073637d440282e703bd078e6ea802917a5035e19a83308127000404981c701ae19b206ec45108aa0ec412840d78002024c0e3894f000200840498d390d121aa45ba8b6d08f611fc23e8479038e035c03083f107e603740cf8e17027a2bc46568ab1053a2ee466c8deb001903760e38abf136226b40f38b350d960372049c0010042367400080d7158206e423c802100c201943448b750d52079c578820b027a024a06bc00117d2071c3368be90002071c4a783f307e2008469c86870d2e1a243668b7508f611fc23e84790056018406b81e3001a109c3ed41e3833e385c12382551772268c1be8aaa81bb13dc33981b081af071c1f0802b00c226c44d68aad11e22ee400681090d961f6c12580dd01ae) (ReplayFast.packedGroup 6 0x118429e88568007260c21983db1aea13d41c184d509b212c4547800302521192001c33d0006153400685ff03922e1a2e3c03707b60e3c2088d75067a15342ff85c70c3a13ac0068479039214522e3c3db1aea17643258ce51761153633486650bb2190413c4333803a01fc2768dc30a06040c01b83db1aea13d429f838b0822102c25884ab0506036c19984f18ae62a3a110c2210e4d0cce4c180630d122db4199800d0232184441f854d01c6255c1458db3061a35ac2784333930607245bf8a8f0bfe0cf41994503850628ea276c283150d10b63428b610d121aa400e8717038200246d5437d83963802110c2210e710d4e67486668667199447d83328497285c09f8a80847f0ffc04b823f175508c60858d028087010c0458b190461035608c845880870354021807f04960d4c4f0424b80fe010c4f08cc701ab0354118c04300fe278206ac04306ee14ec03f89cd13b203541ce89e5050612844f381cf01de24240de800d02322c7444740ef961a353407740d580fe256c4ae81990506279c2b78231039e1244006850302ba06f412589d2808703540458d8d01aa022c58c804315090dee04b811c850b072c0cc825505090d4e1bb807f16e1064604c80ba81ab010c03f80d503210a7e1e383550232189436783ff16b231ac0f5c3b908b103561bb81ff039e0a7c06a800d05ce20f454487190dd219fc0f5811915090a7e0e7896b12ce283c24c85e9078e0fec20189d706e10646021807f03220a7c55782b1803a32d45fa429f803a0ddc3b48bf50d8a2a2a142c0bb002a351a0f5c01d04aa00a45e8803f02fa034c399419186ee01fc50786c5143504ce0cc84930fb5035627c802907a600740de8d3d0d121a0434286a90dc22d846d4871906f600fc2e384a501aa0a140f5829f0361010e0218d59008601fc09982b103210b9e0cc8ace8563072c0148a1b05621b5436f86e10cfe1c645c98aad02fa2b3a158c255003e0d8c1b0835f08f20fc40808b0f170a321212dc4791b260d8a0c8ca1b027e2aba099c01f0d561b7c33f88888087010c006808b16260ec40e68b211632007c4d1899f155e06440df8aad03322aac50686c90359010e014800d0086042409940438086286a0d6c3df1bde05742a88c730286301c6734133990a04963428b611aed010e099800d024a007c0d683a504b60d741bb807f14420e6c06d8043033215bc6e9849109e237bc6474043803e00a429d8a1f0e321b8c37486d70cfe0d8c021847902fa058c14688d8835b00341ae837700fe043c4958109037a0e6c4384133801a04941ae837700fe0a0c0df892b13ea0a8406d839b108228c447b4125801a04940da81cf003e0df45104125836a0f4c1a9837700fe0a0c0c8800d143e06b40cc8229042624ac4fa83a50e3610b450e83df09da021c01981330562049415941338542064450f801f00520ddc17386dd0daa1b7c3548adf0cfe327c099803e89db0a8408f812b02522cac17386dd0daa1aa456f8c9e85cf007c1ae836308f2036c1cd84f10c6a211a0d6c191050613e400f807f12d6259c0068a1f033224ac4fa83a5143a0f7c0d681e1010a0b9c5ee41ad85420a0c0c88a1f09f2007c1ae83d306ee06c40d686a50daa1b941b1837b144a11e424f84ec9257370c50e44ed8ae613b2491c127010d244e1ef8cfe8d2710fc09386928a1f0f141ba8d0908f2122c2878bb716ad20f61d08c4c8e2b18646eb40038686000a1bcc3cb06f117162f7859c886310cc2284409810e0864040437d996a34f2199c63b0b390c3e0458b1884b732d464242318c4a04640e983cb0ade0df46ec8de71b5a120c24683bf08b20fe464141f3887e049c07d41e98116069e1e78b4e834b049c6c0419195fa30e438c408f850e061a046c46f0a1101fe046807f18ca270a046c02b011a0a940d3807f18ca2ae2046c07f011e3194546407f80fe35d44cb8c13032e064403f8baf137601fc0c8808d1b1a00ac57689b312d612840e081a503c2020c1ef89aa834b13d41e985410e261c5435186e518aa33820c8c07f011e261203fc08d0056064403f82a51b1a069c50e419180fe023c0468983141e30c41d78b1281e3321c51a407f95ca03c41c9807f00560a940d38a9c81e301fc0478191150101fe5fb802b054a065c609807f034e2ebc55b407f97ee30b4250802b054a023457683d306a60ddc0cb8c1318ca069c06f883d135226940d28a43020607cc03f812d04da0c3c191832b063a12fc11881cb001a03c41508431122624ac491892f0b8a07a4204833304b507ce0cb808d03e530b601582a5011a2bb40d38ab497ef023c4c181a7150d2ebe2f481cf093202c40b1483d9826038406f802b054a0d545fb42a586aa2e020f9c1ef03e60a920d2c0c50831023e60980e101be00ac04681a5011e2c4c08583af17062ebc677883d173e04b20d2c1a512ce25ac60980e1034a374450e4bf7811a2fda60fc1d11c3d301e0f98c48967b06fc64f4a0d87be33f24d8c2930c6d188e0828a0c854b355415241a5832226c431181f303de2b94141835d011a0e640d28d55110603844db89bb04f126c6311835d13610ea601086830dae018c1b1836102020ea2519c103148126c60cb81cf135a304c0f981ef011a26c46aa80e1092215bc51982788c47188c046802b01060f7c4a6c283156d188e015808d0106))) (q (ReplayFast.packedGroup 6 0x238a4a8c4cb09922542518cb6900360e1c067841883bb04540ee4a09965627cc04b844319a927961aa8cf91975275e1fd840312fd26ce08a8d5e935304641af49a582022d524bcc4ff07ba31f2100c1fb15a9042e0858c9282cf059c100818685b70b6c164891692330aec16a82cd123125be130827301c503a61e480e892d3024446f44af872600c402f418f831e12ba23bc48908ed1a6e04b869a89e32c84278496588763342497c02d1c2924ae2d88de09253073c6e948ef87b223ba489c1191ad124361e58a7c871b32c41c643ad9c560eb2484c5f30785241e04b869b0fb524160448b1691f7001c6bb445b87ba116a47bc1e1104d2366320848381122c820e4c483039122be0ed8a7488ef051425984768ce329ac01981f70ad208dc33846eb94d600dc375489194d62cb453b487b83b614ca20ac41507111506482890d083a241a1e9c4a109ea0f4c2a047d98fb20b3c0f2461787fe185a079c44301e521e604b82d890af022466d455d8aba2ba242ac335027521164bc89429087049c233484186ae0d541cc874e8e672ff4399483f8c36334a41ec01d00d11bb61e586ec904f00ac6dd447582ea11d425e480d818a0e0c0718cdd097a013c0ba801a8fb7025c19487d9059e2c545f787db0162037c13c81e50286057c00d85bb14e11f6e04b8b15191a0cc420283e71a391f662c1896e859f166c2c5840485870b3c16187d910f20aec43d47d9859a0b0443e40c38182030c04044778a0211da0d5c1ab102d1da632585548e670d541e28bd48e37020c19380808e0f32e402f46e78796186466946e58332121236ac02b04d2099c6f981fd076e020a368c03707b60e2a366c92903561b9a300c2430d821802355c26904ba1a443558491035100160028af08d930f745e646c1839e066424881628d57091c12186aa8d7f008423c8d9c8d57076c0b046a78bba13aa348c2470486076c0ad466f89fe0f2c5ea4663848e090c2488cde8c8301fc00046358d7e1b42300c26904ba133c30081cf0351180612382430932057a2f6c3e115aa2ed404245d183b20c1a2e3c1d91ae517161e3848f0a5d16061e581190c4a10cc22c457583b2133a2a6c05502bd14fe19a87828a2b07fc000451381b61f62281c80d102a0b1441344f18b32162c1238243039a363426684ed893a0582266c1cd099913660e88a74885b046421644cf848e090c24c8160899b06644d64485848e090c504447f832e26b223dc08b1b1910b63128dce88130f2c64843f583ee0f8427f85650ab10d4e08b8cfa85c300dc1ab8b8085570d5c0188b80854b0f3c0744285887e22ba10dc113043509fe01582a48497038c05a41dd83ba35fa10dc4391b9907be05b828b017507262468c82827f2b746554133806e0f6c1ab8132826b00dc1ed8357074604ce29f8d531945000e021807f000604cc1258b71153504ce09f80430006072400681330269072650b807f13be007427a81090392018c3448b6d026a2a6c1ff8b59078a10cc0d6c4791846114209fc04300062a7209ac07f0495000e03f8003139a0f6c6ba807f026a0a0c4ec89e112b60d5c1ff8b59078a10cc668894308de07bc4f5413580fe278a07ec03707b635d40c58195043503761ff8b59078a04642198cd11286116423786108007000c06e853b14360f145ac83ff12ce0f6c6ba850b06ea122c5db894301fa17b422840fd89161422079c097055603f206ec003006e0f6c27a850b0a7601fc50780dd143e0e8c58f838b1aa606d424f84cf02fa056c0ae82590e3d03760018a1b0006259c50e80dd023200dc6ba807f03321f6c0e58255050a12146a383f9002a184405a830d067e2fe4489821d0e7103766e189f5001a041421984c3141e036c00f896912ca00dc27a81ff033206fc15081ad06c60d8423c847b08fe0fc41f980dd0a2603cc383867d15fe04fa06ec2a1037e04142ff86010b021a7c06e813d1b561a943538b610d222f2c022803f000e009c0758187026a09fc17040dd81ba057a079c6a90d9a03cc6d541ad8dba1b7c354867f027f2fc46d54003800610b40d68353027d086e6728408827f007409f84cd001a28cc031868916da13d429d803707b601fc0e5825504362acc1a181cb07ea2acc06d81c1166a210c2ff8db30cd1133600e8a3300c61a145b08a410e2e00241508cb686a700dc1ab8097024e302c6c0801b02020a7409e8cb6835b007409f801d035a28cc031868916da04cc1a944b184261ce21a9c4f50d8200340e48ab3006e0f6c1c8838b096214fc2088357170235d4285833d0a9a17fc28a847906e6274459483b30c760d4c23341ad806e0f6c1c8853f08220d5c5c08d75024e37242048493035910b600e8003027e2aaa1fac38f069e072c199c2551a8e2b440b0421b999a086a0f7c43308a218542e2413f827e0fd4388413f96b211e427a8cca8007000c1418a848007007401b83db06ae142c29d807f09da370c281810300c61a245b6866f00060e8c29f838b1aa6127c1418a8901b604fc2ba81ef08f22c245f484cd0e72237c2ff85d108c208bc33141ef803a040c031868516c230340be87db001a0a84216413f91222b6c4254003803a01fc2768dc30a06040c031868516c21a245b68333027e036c606800309e200dc1ed838f082205f44c1807f09ea2a3c2e3826103de038c39c884510aa) (q (ReplayFast.packedGroup 6 0x844a7806507e21a2434380bb16ea1a5c08c800d066a150c106811f03c2209c4d3412f92e604bc19a800d065a0e044e282450486114c184861d133d114e08a825d04d60e144ad80e30122144a097c365070215dc4e28453025e139432e88d0825f130c25d800d048611b412282430caa12fc45988bf118a232417d85e50b3e216c097860511561fdc39b807b0bce22da25fc2450b522d1c45a88cf11d60bec2f28867025e181445687fd0e6e01ec2f388bc8977090c25d84bf0cb6231c5a388e8897f12ec121846d91822d1c46a4453938a114c23684bb8cba195c46b446d8702114c15b85950b160914121846d10ba235c46a862f089e1094469446d856e099c12e834688a70adc133825d068e091412188c1058a232a1c0c365137e27142b689af06ca15b42c8858b04d2099c12e81e703fa22c445d8521117213142ef88bc86cb0e0422983650aca1aaa1b2c9b707020d94116c4f1039a08b44d6436586ca26bc229895b0702114c1b2846d12e615f412e82690352091412181830fea1fdc3fc81d7001a0ae416287fb0cb61ffa236c97304ba09a40d48247048638ac0ad847900d6256c0c1846d1c1619da236c2430492352a229c38101122c841c24381870225cc2b589c487030e042b189c4870307fc1b28001070216642c589af08a612741aa8b810046259c4ad818318dd114e12e826903fe0f8e0d48e2a870b19041c0c27f13050d962b389c48677204c15c881a85bf12544f242c980422d6c1b2428b8bfa29c207cc31b043e0d32051c33b03c9015e1de801a80a306346e0404984aa0122027c2751bc901361d883bf0a6d0126447828b009209b41a340498092130c146804910e602b40518453111e013407c83b1009e331416f404f93f6114c0518873015a0124447804d09860c7447c80510592013c39d40518516282422980ad00a2056457f8871001901362618705009a015c0a4837f8ed6006a07cc04910e602b4229888f01f20b7e39d8d230fbd013e0278091097d0b2616488a511410b261648861098a218a164c4c90996227207cc87300a202c444780f90092130c05189fb063a09c447c894914120b2416f838507c6013c1bf8381073a17a42bb43e382a202c4345438590e6028c4fd831d11f225244478385198a0edc6b14385809e0f841bfc09101090b7e5a08357070a3312164c5bd02b2223c0288049098602b422980b106de217c38f83e319a60d2a07cc049015a114c47c80b1059216f407c42c988a602b40248b911146014402484c3014627ec13888f912922824058828b15fe096414582430d16227c00c8475069e20341bf889480a302c44478453015a012402888f90b7203e416484c302921c1402680570e821bea164c0b111f2114c05680490b72014407c8b9115da1fba07cc4c3129205440ab88a3168211b425d8b090e3e0d5c1ec855b0e820ed4472836e80a3223c32d834a80930a2c02485b900a219642ee4051911e012443980ad08a627ec18e827111f203e416f865b05920a2c071805300a2209c2f6873909de2ad2164c0b10591115624884ea85bf223c1a542c9884a1fa207cc453015a012444780f90592298a07cc2df01f206dc43b40f9816203e41648d0e85bf29fc164c65b114d03e63f887e8809328244a489fb08a603e464c814d015a09c4058868b0092013c3f340f981f221cc0568453111e282400682c901621154501887f145d0b2600681b70162282422980ad111e003416f8885084a0b22442c8750cba0d2a164c88511520b2443b4873815a0a2c47c8c2101c51fc621287f090bf217c44947df8fd61fc426587de81f302b407c473b92a6223207cca0913f60c7407c46fb8df625120f5c3af03d5114e08089fb063a23e44a4888f141202c41a580f908a61c3c22a89511812186432d855b03be21cc00681bf020a27f439d810913e127f608489fc90e721cc0064a39828a1672345c2590146090c6cd889f077a0efc5778af688a70404058868b163229d4229814d1b3601244ab468b93f60c74504810101f21a2c0064a37875e0ecc23349fb8516223c1a348f9911e0a2c18d8346913306f42eb488180760f6447c445387620ef42294873947227ea403c35507350b7e439888105922262165c2cb10360b1c40342cb85be0b2c40049f9874a0032311ca370c4627e251bc103021228da44acbc30ab521fe15081bd10d921c644a887f059221c2584c4b709fe0f644a4855a9147229c4518864911f0a2c03f80e290bf217c264888e95ff013c0714af787de17f42ce49498b960c7c0f647418146227c6cd8357097912fe1c28741097d239623688e5070a12f237dc6fb12912bb6029895693f704144fd4a05837e28124a9c85f0996224a452c8a5098e219a472c17515d9238647088e512a52bb60bc8d9a94130c640568a0905160d1c03f8bf894130c645048b25165528261dc83bd14112b9618c89f282df106c3a9416b82de05aa2f3c5e70e7e079c18b4add8a0e0f0a568c403197d2b3e21983cd022e0ffc2294a098766282216cc8f505b129f600f8c89174529ee044807282d705ac00d447188e2006a1a8c11906a126961e584330c321bb422b83f1134929de12a8d4294670f8457b4951876a29ea152c2a5000116962d2873d17ca1caa49dc355073d24de2cb85870809238e49b841b127523864a888e1098a) (ReplayFast.packedGroup 6 0x7c12d8a63037602dc00c8d7d08511c0e53181c7016e07a403880910e911a3e1ab8aa48c5b1a3c3518b3c8c4f0a84005453f8fe210a653180b70a7e29fa0f4c1e900fe298a0f4c62703d202dc00b81b90f0a1d244a7805307e21d6c05c842918ee1e2a313c355151d14fe1a5853e8af31ecc289c4210f5908463ae842b0f6508161ac83570eae10ac21087471a2a1d4a0f4c071144902de0388a25036a08146808685163635ec1028021036a34043428b610a26005c0f480b701a6349c1de83b106b60d642bc896113da257c108457983d208141de83b10c82271c4e284f101aa2aca289c357133626640da820503d20ef41d8835b06b2253c1f88aa90423184406a420586aa264c4c881e9077e0ef41d883b712262a4a0f4c1b500e228941aa8a8f004229fc08480690d0a2d8458d81e9069606d40388a2506aa2a3c010810900d21a145b08b1b03d2298c19a836107e200041de83b10f4e14942288ab283d30d545478071144a00844e289c706ae2a941df83bd0762004c1db801700fe010c4f58ac500520d841b18283007e29ac0fb83f108f22b0c0698229017214bc48680e50b72189a0b9c2050f62138c3bd407182e6298c0f4817300e2298a0e8c1d10f060b043c941d185760ae43bf40718762004c1db808b0102020c039807104221d040e8874d0e9629fc15f8759022e18b20b9c1ff1096210c2be85790a7605cc2898a7e82e707fc15b833506961e845a484e709aa13943d187750f4a1ea40b98702909707fc0ee834b14fe0cd43a68c9300d606dc3c148438f620d541ab884b0eaa0224421839c909707fc000875510960ec41aa8a991abe01ac0dd8788909707fc53f834b066a1e9a421c3bf0762124443d482986aa0d5c1cd874e90370d5c1aa83988f7b1ef4409c35906ae10ac210875f1a2a1ee2406c3df087a2b723ffc26316b91ff621c84088a9f092465740bd817a153c05a42498492027c69f47fb82ee2d042aa47f98b9a172446e47f7887634fa3facb2310511fc653f81c314c511c61ad8470889f113c61747df83ae2daa346c68d002a0ca2016c02d1c591dae21f83df10850c7618e831b01091d0617882ac84470a3c111834685eb0a2417a83468e7732c41c74737882624ba38fccc3010d1bee26e839882ef15540bb855a8dcb0f1c24c85328dab0f1c1b746cd88ea12f41ad801a8d1713fc2b085548cf30f240448d648ce30cd40848d708cb313fc1e583e1125a29c45db8a3283930724519462f827a2f82078c1d901e118165ac84c10e89180621b85ef08b1179e21b84588bbb183c31085e909320fec51c85188baf2c1c6c58d088b7b0fdc5db8ca88b3315946084595896620ca28dcbb707ee2f7c4a143b98a36149c1e140b797b602da0e4c435077207222c8ccf912f115c627885348a3307646be4513876226ca27ac6070c2629c2278c60f0c4229c2277c26d04be06a2276c0210c4a35cc29781b514cd117622e8d3489af06dc00644c181321302266c40b071d130608c825507f202ea1c5c71b025900ee01d84b7071512fe1f084bb888e113c33c448587c219c223fc4ff0aca3762236c49913ae17a2002c1b9000a31b216fc3c71b0a259416f442d8746346211bc083006608d411b86f68703192c5f342af8b52236a156c0f50559033e0678954845b02dc05c82550239024e11689b712e6024c0f48966812708b44db8973012600340e9842d133d024e084838112b606f400f824500d21a2434086850d522b7c3708b6116362e644cf8cd912da175c15081e1055e024c39c811f11f603aa049c38112b6007c0498994845b142c236836512e616642c581cd099a08b2236c9730506259a1c0c07f12e50d964b9807f06ca0e044b94449848a092421f8d2a87031b944d7436584ba130c097826b01c6256c06d82e10742212a112c967011613c210ac26904ba06a44d6412f825e08940dc821512e5089611289b7042a04bc0dd8972844b04bc10a897312ce06dc0ee800c842b04bc0da8247048608540cc815a842b08942b28591042908b6123824309d908964db812f045a07044b34215825e06d423f82450aca18044ad89bf135e085410f8994842b13e41bb84a1073a1b32097c365025e0e0403f8225042a26dc006856f03a616444d7860108920e745708994889308944db812f00fe18041b2856f0b22087e01b83db1b7d085610f8215132a0d941348599098204bc112807f070226dc2b78601039e26bc1ce8ae0843f0adc1128381025e16542c58245048608a411782c311e626dc02185190a4615c44ca862b06ae0f6c2244215856e089409785950b160914121835707b6237c10f821511e60b0c4db85710a32148c224862a844b04bc1c08225099a000a112c9af044a0b844ca4225825e01fc4ad838109ea1c643718b5f17fe0892229c08b162d089671582251be10e061b289be86130074505413f827e2e8a097c365025e114c1c0830888a7135c2c8438184d2097427381a900aa1b52184c6d1132a0d944df812f06120e140158b81070226544d784a10f5d0c264b9817d04d209740d4895b0612260c00083818ada2712184c029175a31344b389b7003a2d8c56642a583ce2022097c973025e0c244ad82a5133d0c260c189af090a38ac4c1849100010a9613f8983054a0c244b342a5822e0a92184c983048a33644b682430492))))) (q (q (q (ReplayFast.packedGroup 6 0x9d6065804d0c3609d4261813902de10a415884f5048a097416681d086ff130c0da813902de0d54289805507450b5e16b87a685f713243c7422b8c1229c2113c63b177a09ac53840cb81960ec41df8227045614bc09c86410b710b5e101878e84570d541ab8139073201342b9856d0001089e13e822709ba04e2113c27d05ae032c11386690099023e3bd808f0f95089e113804d027216a43ba4227819604e411580170a2a14f41d883bf019608ac1bf85bb0a5e145400c816102de089c17d8d2086ff032c115804d06fe197c18f85cb077a0ec41aa835906ae101422b8119015e15e4538863b082610821bfc04d0456032c1df83bd07620d541ac85c90b62194c1bf840508ae0464087857917c629c228ac3bd0762131e05984570b7d08ae189822b0ca601320b6c16d0ab112760b783bf076208bc11385348517005c05c828b143108ae09c816f0b4e08ac3ad42e984c6300a115c0cb002e02e4026865d0b920efc1de82430b6629c42fe82e904550a2e00b8b3a84570a4c0b78019002e389c05c85b30f26127414583470456089c0ae431386b20d5c3a887bd0eb6106c68a87c285af137c09c42cd80aa08ac0d440cb809a032c09c816f0b72014c16686190e910b3609c80cb05ae0b34189816f0b7201542d6849d1c56180c3048742893b0d6c1aa84df09390b5e09c835506ae0b5c1cd4205840a132c26387cc884f16d437a42d7827205bc02986570e8d0b3616b82fd059a07fc1a5874f0a2a109c2bc84f48a2b1454166c2d705fa024c166834b0e9e13d400042cd86ae04e41aa82cc8af3097404981ff068d0b5e09c80170af216a43ae85c9016a0b5c3048c768ebb04e42d48747819610aa2bcc13902de0d541ab857901961d223a1c0530e91139e0b784e709e11bd61ad83550ebd19460b7835506ae0e641cd805509d5180e2e485ad14e10b3603f839a83a307443cd82cd0f21178e117834a860b05bc1828d208ae3005c29ec5a90169032e09c83570ae214f4135825d16a616a406584208b730d5c40345a982de169e1aa83570af115c609c816f06aa0d5c2b8857980a60e6a2b8c5cb0bd60b5c2b8427d903604e2126c5a904fa093430145138e8e36f2213c27104ce13d21bfc26705150c4e333804c85af0d6c1ac85b8842316d415741398f6215e409c82110ca2013209cc7a10f6e04e4108c7b304220d5c21287ab1b5e144a09cc04d0032004c00b86570f6a04e416b82d106fe1e54056875d0166109c3d54139809a195c3da83130e861bd42f180190026005c2d387ab026e04e41bf80af0eb915e602685790caa1ec22bcc04d0ee615e432e87b08ebf147426e849c89b70d6c1ab84da8b73090c2dc859c859b0b343c047558bd616b462247498ee61d243af42f385e61e7a3a8c4250f791d3e1328271068d14f62db82ae89931f5429e87ca84eb09d413484f4840b1f2426487c482df1d3c009882900b22bbc0b7874f002620a402c805d0eaa08142728d6f0ea113561aa835709aa0e623bec35506ae15b41cc477794ba295c2508a60898b1df426287768b7f0d541ac85bf08091e4e1df83b10a5e056429a408f82d2023a12bc2fb077e0ec429a82568f170efc00983b7002e0d5c0bb86cd0aa91dfe1ad83570f321f445a384c315ce1dfa3c2c5c90b9619823c1c7d10eff1f2c26287c68ecf0004545474f8e9e1d5226dc17109b612f23b0c26304e606a23adc7bd084e1d6c3b3475f8efe1d8420d875e8eff108c21387b88eeb197432a842b8ee61086210842308561f0a210c76708421d823b9c3bd06b20edc1ab841308cf2ef406684668e9f1d3c42043178a7a0c5a3a7c4e70e9d1d4e135875285170c7c145475b884a204a1e8c1b707a11d661178d2286c70f3c6c842db85aa0b6a0fcc02106c5063e0fc818e8eaf024c4c1445d87d2117201dc3d90075105e095841681bb0f5c06e466d806a19b23a9c26318311d360de8d4885170efc1de827106320a2a3a5c01902bd1d262db835506b210123a3c35b06aa368a35ac31b0d691c0e50981c114091afe3c4850d8f8e14343e9425786b60d5400c849d04ae056a34ac4910a5d1a3e00682a1147515c600b80b88a7f0c8c04340b7816e1f42157c5cb0bd629c213ec27d055d13c61aa835700aa0e72214c35506ae2604250898e85630d541ab8a65094229b212dc22902b907a63e887cb016f13243bd40718f161e1c2648772809b0d54547825b15860ac402681e9016e01c4214856f14c602440dc8748885301341df80b7076230d2158c04d04b602dc03883bf076228ac61a81e900e2096c515804d016e00642b780910e9e139c26e815c809b01c451282b114c610a429f857d025e02dc35f804d138e13c2214c2b104b602dc1df83b1085227244e58ac70ae214fa214c1e90562298c010868f016e0efc1d884290a6614d423c83630dbe2f1c33f8d010d2a1fc44b0895f09e110a60f482b114c6096c3478c6113dd0ac621482b10f6110a6158825b0d1e10a4563856500862b22214c35704b61a3c1ad8ac30aca12e43d784a115890ac61ab81e91275096e214868f03d20d5412d82b113b911f665a806484b710a4141825a8853096c05b807106aa006450a842908f211f460b8a2888530d540388a1503d2273c00f83630dbe19fc1aa8071142a1a3c0f48889139d096e34781e900e20d543818a15139e) (q (ReplayFast.packedGroup 6 0x6a0c4c1d90bba14da024c2730092350a0c3c43f05d62e920bdc6830d46001203ec0131ac201f45d541798e1e2e9a0bac5fb056505ce0098375078a0f844e8836f091612fc2de41718b9a2f4a039c3e1011615a42428073076a24b209bc4ff0ade0f841fa892d095204da0b7c64f17cd05a6672871e8197032c4944167839a07dc04583e1046d04e602280d301cf29d41ff811701ce2d62026c013078e30fc2cc81f707c20fd451985910bde2d0457d827304c209b4220804c826f004c27f83e10796072463341318a3202c46a340cb87c2158427f86c103ee073c0cc855b046617ac173864f168902de0098b66816305c42698b40808f16ec023408f879636941284075802605d40bc801a80e3004c44589090c9101ae5c88b4111b90136096871e805f00bc0bd40198726346200bc2d10499004e00c80130272013413e84e50baa01ac00b87c10846106c3b280b10f7501ae00985c9009a0d641ab8413044e1dca00cc013027205bc1aa835700aa13a41cf4017802604e400c84df02bd004e3ae801300d604e4026877d0cd1004e035804d0026186403885cd002d01c602680130c9e01ac30c865b02de01c410e82fb03a20a1c27a4071809a004c035861b0c321d3c00bc1d109e9004e035804d077e0ec403a86550a6a14bc038801302aa07a2009c07507620efc035804d0caa14bc3c9808f063e172c24e813906b6004c00b835709b612e4366863904d229c40b380b702d101c603a83b1077e01ac065804d0caa14bc3c9808f0b960ef41ad835506ae261c03884b90c7229c40b38451152102de12b8a3f051501c6035804d00ea19543c9831f093a01c41ad83590f9e1e5c05b82b7058a28fc3ce8b3902ce0a2a05bc0710f9a013403580750caa1e4c3cb873d0e561aec14087cf0b3e08f2047c06b0a1601c409c835b06b2130c24684d116721f343e787970f3a179416285a480eb01ac026827d0ada197a035c13900ea1354065835500ea05bc038808f0f0e08a45288071016e01d40658355077a0ec4098806b08ae2a12035c04d02de023c3c3813900d61d643ba413180e201d409c84e70ef21e94101878d00e21e9409c85a90ec605bc03d81310ee102de0b7807500e2023c3c38229009a196c05b83050ed902de09b87a4811f04e42738019036a10840ae407582720d541ab839902de01c40c3805500ea1d2c26887ca80eb0d54065898504860ef41d8831303ae131a038c07500e2032c0268355016e023c3c9808f0486127c065804d06aa01d403884f5131215b4248817302a613aa047c075011e127c065804d02de0efc1aa83b70c32184c30d82b103a213d4157892d131e23c40c482fa83a30d541664189843a1d3a047c0cb009a0d5403a8071011e02de2b68a88811f05bc03a80710272032c02683bf07620d5400b852f011e261c4c480b700a602e42dd8a710cbe18ec54a40b786aa0d5c1cf8138811f0ec41df869480eb032c1aa808f151501c61028075093e04e405b84e70a4201c205bc20503a2055405b41698ae204e20b3c3bf076216dc2dd852e811f04e41aa835702ce1bec24f81670fa201d43c4815902aa02dc3bd81690f321cf4397869d0e521cfc37e828108f22d1c047818903fe00f410885ff0a2e1c4435c822b0f4e0b5c15c82f28457127c026832d0c9e08343ea84c9062e15fc25342118f3205bc3e982dd0ede01ac04841878b7204e20b3c18706aa04e41ab839b040a084409c816f00a608ac0b3807504b609d4285816f01120cd4386427582ce003212dc775009908ae09c84e702de006412d4187893e061a0ebc04d06aa0d642db822b0809059e102816704ea075a166c2cf06250a1e06583bf06aa0edc496898e83af0adc03a87d10f120c040eb4275819601341ad835506b204bc4c2860a8423032c0268355151215cc52841d7968e1e620c3c6510271059e0b386bf056e081403a849f030e13ac0a9877e830f1afc0eb8139019605bc1aa8357150628440c3817d00aa317c4ed418780322cda0b3c0190272139c59b4075827200640da816702e601d40c382110a19061e0658355151501d60b38205036a05cc24f80cb009a0d6c1aa8359030e09d4275807513162634305800d0332295203ac1b5003237c40b08075037e003213ac167036a04e400c821189ce0572102c49f02721e0c10284e70989061e0da8139019601341ad835500320d641ab8989130e2a5c3058a69038a294c6bc839c82e7032c02683bf07620d5429b85331306158c2b684f5085226220b3c1b5027201341df83b102ce05cc0b3827502fa06d409c80cb009a0d541ac84270c0e02dc4d68491131234fa0b9c77d0a69059e13a817d036a00640b98d4702cd01d60da80cb009a0ec41ad835506b2182c181898d00ea07044b14173836a10843e84167836a09d40be8dbd135a10841bf8169050e059c34f87310b86168c2cf817304221eec058842a82e706d406583550f7e16fc53a870282cf06d40be85130842061c0b381ff02e61e3c3d3831b143109d60da8275059a108609c84e709ba144a166c13902de1dec27184f084eb09d40da8139019601341df83b106aa0ac429a877b09c6261c4c484f4856304e43be804c84eb06d409c804d06fe1df40e8c4c3019601341df83b106b60d541ac83b7016e14d42da861b02ae09d4496878b09ea193c59c81d112ed) (ReplayFast.packedGroup 6 0x4b41408dcb02a20524298816f0465115634c83d909fe159449681ff033e07dc39c8bbb039e0654119834501ca0cac68b81211292049c3248c9d162a0c4a229c6210a6d111e2fd89f288531cd45d489f2883f13fc2b1872317e5106e1d18858882731a4648438b83fe067c1c54317878e0c5c29743f381220c021c5c3d909fe159449687fd07960fd40fb884d0716096c259873901ca10d41158c67065612541d3c12d019a10b21c5c56507b207dc12d873908be03921acc46108590c16230838e86030e2c04042dd910209e2159c4ff0ab2039423a863f05022b5a0bfcbef013a006a09bc2111689032e09b80ca809b05fc0ff819f0aca0acc02683cb09090ace27f8c370796032a0cfc3650ead05fe0bf86c3115e0132025cb210d221aac025822682ff05fc12882dc82ff28740cf817f05ba0f2c03084ff04b6081421c8437047a0c6c180800d13f20acc175834b150e17a4223864d10f9067e1bb819f06ba0e640bf82dd0796018412d8305086a10e4209823d06020c6c4fc82eb06962d5420d8934833f05fc16e85610cc6067c638431b8796096c21b83030ac6122424b865886030f2c12d8437086a13fc0ec84270dce271c69f417f89fe05fc16e83cb040a296a0bfc2dd079613fc0bf820513c505fe16e806106ee0244180835d02fe0c6c1ce8429148a040c5a887e708f204641818358863723fc6318677036a070c1d48625001905fe01483cb09fe142c29d84c30ac213b400681c302fd0c0616e837706020b741e584ff040a2a1a18bc31717f5067e2e685c9033e115216ec04d05ba1b0c50d42dd94b20f8416e89e10052268c4cf804d0ac2130c27f850b0a7606e4427831b150a05fe6808c5f14fa253c340868502fe16ac3708b610412107c6824317842229ba16ec99d1342296402684c30a1631e40158a85004212440cf81b9048231b400686890212253c5a886a90b560fcc16e8a41012e006c09e8317035e06cc0f0829d0d6e2aaa18bc4fb074d0b7663686870d2e22642a18317155505ae1d9852e82630abc16e404d86ee05ac52c83f508ea32740e781310aca0034285804d06ee073c03f84c682d705ac0508377089f13fc1f0892d078e313424c84c9074214bc13f84a882d72ab4285804d02d600ac05084ff07c224b41bb83990a1601340ff823d03722a146e28479085e2acc39183b9089e0d1c0068cd7066a037c04a88fd0392017a227c72307c21564364808711ea0efa1bdc1d904aa34920b5c1b918c62782050c563156501ce05b811c809b2abc050816b039e0ddc026807282d713fc1f0837714360f3c0ee8b2103b6096c044816b042a0e741bd892d0a66304424b84890ff608442ce875507ce0fa42a0437b8ac6178c17588fc83030514336889f02be09d405380ab03010c4e05c837b030106ae39183e1125a19b40d5814d04a6004c13a80a70132025405581810b3a335c25a8b328357057c0d584750ed106ae0af847511c1028605081b506ee01340398377036a01340fb807f1442022c4768d03073a38a440482ad035501ce0ff875700e6286a050c0a10626113c1e489b309ae297a227ca21062706d41bb816b89fe30cc1e383e109321b9426785370ac60c4c108862b12d60622050c767143606d41e781dd001a35fc53d84ff07c2085422983630a6608442b1844f168a34940b180a102d61c12229c1b712ea296c112c25b055e1fda026c22508a628841fa85cd0099134e1368b410d79132627f81d90dc9131e0de839d12151316308859d04f20aa418544bf849a02ea079c02b012e227c07944b9812a0932079c0f314de371a0c4c5e908060fec64383c709320622254c5e9080600ac1f084ff078e1264108862b14de158c3918145113e1b940f480ab02bd129e1e58da4893b1bb4249c40119d50d6e2608dc701e614e20a0c3ff176e174c4a14113878a0d6a04fc4390226250c2828bdf0a36027c1f7814101f512361ff82870c09121661e8903092e122430686588903189408c81d904aa10ae185830d06320ad2214c3cb0872096a213c1d914691086048882c877307641dc43038796158c181440587ee17a21eac43310890f0e2808832877f01d436643bd87d2104a1dcc5631a5d0ede1958200876316ac240419387be064c0d18168873f0a74656435b87c205cc1ad83a086ff191c2ad435b86ea213c249851b17f50a8e623867c832305640c8874483030604151435986960bac40e435787be248a03ec07d19b50d562b58ad884830764120431f8656039218dc5e918fa29cc2e24115822a1f7a18bc11f11ed0c4e5908c4d01120e82182c2510c81035631280d4860713fc628430186021b3a175c2eb14c50c0664083a085f710cc1ef81d082e307dc0b842f385e208ca0eac3dd04220b72039c3cf03aa022c03986ea85d70cd453f42dd87ba24b457a81d0859f159416742d78396322a167c1d30c1e3042166c21108890ac62ad807b146d004e0098914805b004c01642af80262032145c01307710a1e00986008503004c61240cf8026033a0b5c01302d509f60098d0684eb004c6cd425b802628ca12bc01314610946009866e849b004c662423d802637ca11bc0131ac108ae0098c828453004c435422780262e02108c0130bdd08160098bd483d3004c1ea41d780262b4a0e8c013078507360098ada8393004c565401b8026))) (q (ReplayFast.packedGroup 6 0x96c0ba82be8167004c24c801707b200c405980f5048a135c27f8de708c20b0a122c14f09cd03d624c80f51a861a3415d8245057d0aee06883d90062038c27f82ba81eb0f6401880e3092e12640a7852b017a014c6a78d19047a089412b40b38026126400b80d107b200c424b847709fe02cc6a1868d01ea149c14a82c3855a0afe161800c8577059413c429587b200c407182ab082503d61ec80e318222e0c13c863f0bbe1982059c497093214a405e8b0b0cd1005e1ac80170ac60d2c05940bb9c06011a059cd750026005c059851f025e125c23b82ba816735d423b8013092e005c28f812f08260cec28e85210ac602cc27182d48167158c53f404781760e8c05a803b0e0a056c00884c6802f005c15f84ff07b20d64059821507c6029c35a892d0026117c00b82bf09fe0f641ac80b3042a0f8c05386b5147e24b4009849908ee011a053c0a71c05011e0ad80b90022011a059c33b002e03d412980ad0166004c24b84990bbe0a5207ac0f5057e0d6410a801708ee004c24b83d909fe24b429382ba81eb0afc00682c10676005c08e80f50e4d0b1e053824c857f005c1ec84ff125a004c24b849908f211dc0da852b065e0aee209811c802f0d6400b82bb057b094c27f83d90d6a0d1a15dc013002e0e1c1ac8215074e0cec15f82ef001a0aec15e82d3058e205215ec801057a200a15dc7e30fc20aec3f242bf80260e1c1ac8215074e0cec1ec84ff055a003416587e30fca0afc3f94017870e0d6410a83d909fe24b4009849908ee005c1f1815b0022011c35743e389de0a3c0b6401780260e1c1ac821507b213fc49680170a4e0a2c1088d3e8517026405d83e70515005e1ac83870676004c10a83a707b213fc28582ad002d0e9e1ec84ff125a125c24c847718d212d21c3c01308ee125c1ec84ff125a14ac23c8499036a0cbc209833b09c9005e41188191022005c41b433b86b20242197c98312ce29f44ad402f87b2020438d802e85ab1f943f982d50fc104de2928523026e058a18bcb6910b10c4e1d182d18076115215cc6650cd218fc5f6416587b20592156c73517522caa00bc5e5002d080e1c38848834300845a6416b887a1bba07bc3d90a920c12071c5cf0341004e0508012805f04bc1ec88df165a152c6db401381c60f6427f801300620c9c100401381c600c401783d909fe24b423b80f70486096412980a7002617c408e832f0de503de0718031005e0f6427f892d06b2047404b80b705562f3c25480af02d60ab407b8313192216c459385df00b2058c149807b0a5a003452c82d11266080c15c893e84072474463820312210b4616882c5057e246a168c31705a2249218bc917117e080c487416b823a0aac04b8c4f07b213fc4968477162a10a40b54313805e047407b8c91055a038c15583d909fe24b409081e502c614b4556800d10a20c4c26588e711860b14466431392422564162893081c70f6427f816501c50a561d187f482d71bcc6f485b702d5038e1ac8313005e0f6427f892d08ee0a540718253014e32c418b811c8027004c298431784b21bcc0098aea852b0d6401780e306260f6427f892d04a6029c18b8bcf05290c4e13483128533140c19d82bf05a2202a125c6690c72314a071c35901221c9c1ac802f023a025c5e7809107b213fc07b8c7d1922092c3828a3f0182058c1d180e30a5a0a645c8880f105e20747178830862709741f1429587461152125c3d909fe24b4017811d012e2f3c18980f718fa03d41ac8091006e0a1409083a318822162017c3d909fe00bc0b2c3271b3100be125824302ca094c1ec84ff125a0a5400a809504f2335c0f284b7005d0a56125825304860f6427f892d062e32c423b801b00262f3c2428149074e3394387828d052a2ad2104c279074600ea0b2c4ff07b20d64125824304a605b4048816482db1d840b681a882cb092c129824307b213fc49684770a1614ec26d8095012e02ac13c870f0fd2059425b87eb0fda16ac27e820889b7094c1218cb1003605341d384e48497136c27f83d90495136e1ec84ff125a136c62784df031a066c5ec87d901a300c406844df9c56057c00a8143016a0ca465944db87b2137c715831702c632e40af81b50d5e0e8c1f884db1722287c4a78a8884970c9c12f826d04de0d6412580310401139e05b84e489930f6419386470991139638787ee864f0cac193855a849706a40af801504950c5e1ec84ff125a11dc18b416d95ae05b2271ca27020e2932068c0951936037c6e580d089bf0d6404887ef0e1e025c05a8bcf0e090c7e5a88a1a83eb15941ec81f5063e1ce2119c1f70465011e58a804705b513766f080d089b724ac16d44d78a4e13561088b4a899f15940fa80e50c7e2d0a14ac865110e229a0cbc295032d13261ec8555070611a20f8c00f002a025437b815b04a609e40f88c1a890b2f3c13c8cb119360e2449783a2832f02d461381630176065c59782db87460e22160c48511e60b6c48e82c1124d131e6f08858896b025c1d3854f162a02ea259c1951962075a254cb8f1a82281a242c32d123223ca230c097120e02ea22fcb95049911566da8cb110b10e9e04b825904a631a434d8ca1196209342984359993a15941ec807f03ee1ce4072832b08aa0e9c2b283d903ee039439c807f193a0d620b7c1f70e7215941ec80e500fe32741ac832b039e) (q (ReplayFast.packedGroup 6 0x2e0c293851f07660f6407181d909fe012c02e815703ae0c1c04c80951a7e0aa40f2405d87b200c4071805d00b213245df84111a51012e28f83b307b213fc15886431a7e102c4408ce508c900ee0098015007200c45c185270a3e0f3c23c83d901c6313c0ec84ff04c2097c0cd8d6d049e380c01d83410522016402582b10c860ad41858101063e2a3a025c127030d00ee183830d095204341714039892e00ec00a85df09fe0f6428f80390d6a00c45c18527079e11e40718c4f00e60d3432f804b0286054413c80d102020282039c07f002900ee01c801306822aca01cc4970072004c00a85df00622e0c293851f07b2038c0ec84ff0cd200ec0ab81d7060e2cfc2ad809519ad00ee24b8039002600542ef851f0a4e19a40188b8307b2038c0ec84ff0076095406f8d43060e09e459f8ba880770054627801303b213fc0b282550662351c01d8b8e80730054009852703b2093c183825f04c2098c0188b830a3e0f640718039002a004c127819b160e038414d40398cca0ae42fb83310569005600a801303b211dc27f8073007214cc29b812f0c42183c0538d750b39029e21d8c14807300540398013007203d46ba822480e701cc0098039079e03d400a8b9f078e0ecc0ec80a7017602cc277824081770f641278c271b7e152c4b440a78072004c0ec807301ea00545cf83b308ee0f6427f85310c42183c2ce840b08ca0c9c053816d0481029e00a83d9173e004c01c80f500e60764298862108ee183c2ce840b078e029a059c3d9196202cc23280f708c502ce2088208814f093c61382da80e70f3c01c80910a3e0f1c3924039802a13fc2b281ff033e11dc01c8c3d092e04c201cc013002a07fc0cf81f507b213fc2b2892d193a076423b80390a6230ec310860f19621674205841a8073004c00a81ff033e07d41ec84ff0aca24b40ec8477092e00e419f80a700e602cc321859d0492102c259873b0aa608d2059c92d02ee048c51b40738aca004c64e83a300e5029e0ff819f043a1cb439c403983fe067c0fa83b307b213fc2b2892d008e02cc0a586f7018e033c23240158026077400980a7002a04dc01c81d9107e0f6401b87ff07e5029e01c8013002a11dc1ec84ff03fe15941678c3d1206067c496849705fa0be4145859c8073005405d81370026076427f80390176004c00a813709320584053860f017a1112053c01303b2005405d813702c2095418385fb014e0ad20b0c015192104de00981d908ee13fc6488d750882110c07a8c691a7e114a07ac1d9048e097413481a91a8d00e62998537025e183c64884450b1e0fa41f385e90746216461380390aa2093c277838c81770f6427f8565125a07fc0cf8015187a004c1678d3f013202ce1ec84ff0aca24b40ff819f03ea12cc02340a786463662025c6390c7e34fc658801b013a0fac16e4015878e004c0ec82550096005409785650a3e148c1208d7d1aea1d84277814304f21c141478d2500770b8c1834015802609541e381d908ee0f6427f892d002a18843078527048237c4613859d08360f94588837a802b0f1c1d1801303b214c41ec84ff125a0f1c0258255007601cc10a80150d6a0f8c6a380110712029c5c78291018a09e2053c3d90026076427f83c7009614c40398215002a0f8c6a380110712125c6f0401580260f1c02581d90a6201cc01d825507b20c1c00a876116ca1c14053800f01321052053c3d909fe075c3348b3f0406155200ac01303b20f3c00a83c7009614c4039809107b2029c6a38011071202cc06283008167125c1e383cf1bc208b2039c03b092e0f6427f892d078e0f3c0ec81ff03ea067c0f884b31a8e00441c48047067e0b4413c80c509ba08b2023c1f71851005600983c7009609540ec801506160c3418c80470aca147c1208d7d056a1d8414781430b19011e0098015078e012c0394015802609541e381d907b218842938d7d032e0054023407387b213fc009825503b2373c298830d092e05bc1f180ba80970cc46e383a3165e3462009c013090601cc24b8013079e32440ed8c93164211dc059804b006e35d4209817501ea158c28e85e3058e091207ac3cf1aea126464881db07b213fc29a82111a7e02f61f4842c816701cc24b8013079e11dc1ec84ff03fe1594481819f125a08442ce8b4b013202cc129824d099e32c2059c497079e0f64481821103fe067c23b84ff0aca24b42ce8c9107d2126416d83d909fe159449681db1642004401c815b0dee086431f80e480e7004c1e781db07b213fc1b18c3d0a6608442b18137185e2d140b081430e0a349200bc347147e315a009c07306b2004c00b82bc802701cc1ac8013002f158c1a5401380e60f6400b8013092e126423c835908ee13fc35a8a3f017a04041a58347023a0a4c14a85270cbe18f4050c31f150d01ce0508013002e00c403984ff07b2054405b82ad0166149c26a8013002e00c403984ff07b2038c1218151016e0ab4059860701e902ce129815904860f6407184ff1bce093404c80951a7e05ac2fe8b690c8a0b72039c0b3002e004c24b847700e6147c14a811c80e7005c0398d4301660f6401880e30026125c24c847709fe047405b8295047a05942548527162a10a4122c2c1001901ce05980170062004c0a7807281eb34fc04c801a8167005c00980b308ee125c1ec803101c6147c09784130a42) (ReplayFast.packedGroup 6 0x25fa03ac1e7037205ec5e0406b837a189a026c1111afd00c62588726802b04245d94013888e0742008c4ff0026004402684910d861584427899507c2032c4968c7100d601cc00a863d077200c403a85f10c26075429682b1050a05e203ac04d00260044248899500d6005406583b90c7a107a039c3e103f60dfa035c013009a2a7202ecd75123d016e10d835a80af15d40c4403984d200e2027c50702d500be21d802e809712241e14049847a105a023c1c30ce100e6139804e805f02742064011809a004c4ca8011002a18642b1844f009a004c4ca802f002a158c27f83e1125a004430d803900ae1c8c025804900620e64023890a805f00542b1804d002626540088619089e004c27f8049002a158c01c804b005d015e01c8057002a158c27f804d0026265400886070c26186455388e108ea06ac0ae4057807201340098995002200542b184ff0b92192c1f0872302ee15540c084bc80730134009899500220054303805b00ae02c44cb8b210ac613fc1f08559007201e40eb405780b613fc00980150ac601344ca80110a4e14a424c86070c3618641f08a7b0ff60e7454f875500ad016e0098499073201340098995002200542b180490c3614a402e4049839e01340098995002200542b184ff0092193c02d8c430aaa039423a821702b9016e00a8049009a004c4ca80110c9e158c27f83e10ff501260e7804d0026265400a856309fe0124621892d0e4607dc119819505661c7a02bc7f900d6237469f809900e9012e1e7887a8093004c0258013009a2654008851d0a5208ca01cc0991a7d004600984ff00220f7401c80150ac618f449686b50ff605dc2aa83b90a6212f411181808073004400a85630c7a199200bc0ab1a15004627f80150ac600e429783c700260e64024801509fe158c00880390a5e0ebc35a892d002e011c0ec81cf05ea28fc3834049802a158c27f80390a5e0f1c0098399002e005401c80110ac613fc391802b0a5e0ebc49681e9002a158c33480170056017c0088049029a09d2024c0170056017c6b780150ac613fc01c852f075e24b4391815f028612a2023c19b17de07a201cc017002200542b1801309fe122424b814f0a560f84015831b04b6006c49687fb0bea31a41f68444802f00440ec81cf03b600542b184ff002e055427781530a5e0ebc1f1816d001a0a5c330873501220a6200bc013002207640e781db002a158c27f8017008e14bc1d783c70d6a0e740068091147e0bd44188cb9101e00e404082c50e82205a023c0170026004400a8563009a13fc2448499092e14ac1ce83e10636096c49687fb153e17d4634844507da194c46e807500d5005e0098011039e076c00a856309fe005c29783c7005f0e74210401787c20044295825b002a158c3c2801309fe1fec31c8d3f002205640a783e707da015c0198035057202e2008c0150ac6004c27f86e70a62334c6f38dad079e00bc49684d30c7234fc023805b014e0124039834704c20a245a08e0302b615640088ae5002e01ec6f4832880e700542b1853119a613fc6d6892d0026134c01786391a7e016c0538072809300542b1853119a613fc6d6892d0026134c01786391a7e016c05386e5009a02843298341073233d454f804900d5029e0cd814b02fe0792050c0150ac613fc00980738dca0e6402d80150ac614c4015805f0cd2125c585405d8062242a02dc4ff002a158c3728013073a011c66983cf0841011e00a856309fe36b449685310026334c01786391a7e134c1e78de70dce011c39a805b04660d140fb83f511221c7c5a0807704e604b412483be80b7052c37b81570502027413e8de90169011e2b1853100260d0c023804b81620fd201dc02b01021c6c131827701860a040a38c1c8073342c05a4031801a06dc0de89fe805f13fc1d7851f0ff50056009804d1549004e0098015005e09ac2cd88ef04a2267a017c3d9095a1a2c2f5856109fe1af4496849108ee00bc3a9863d178a13ac63b85ad197213342ce402f8ac20f6427f84ad0d7a1a2c496849116de11dc5f383810c9e0b94125819d178a103c39d40158026158427f84910a5e0f2c4cf80130ac213fc24883d9095a1a2c35e892d08ee00543a9863d0c862f142758c771a1632e41c7840b179e016a00ac0130ac213fc2488d3307b212b434586bd125a11dc00a8639095a0f6401b818f071e2da40e484eb0bb2175413c840f0b3900561ec84ad0d7a19242c9858507b212b401b838f11de2da413181c90d4d004e0098251002a08f41ec80150062038c00987fd079611dc27f89f7182a10dc21a8bb71a7e0c0c29b852f00720c04131802e807309640188039080234342f085c08073072402a8316802b004c128801309fe00ec01c801504ba099c09785c7068d0056009831b002600ec01c83d909fe0d2c0ec8d73002a099407c8940802b13fc01c834b002a109a01cc3cb07b213fc2b281cf08fe30f449686b50dce125c01c83488077269c00983cb08ee0f6427f8d7513ee004c3fe804b1aea00ec23b84ff00ba0d8c0488409176e05d40068259053101766ba801588ee125c00a404b802611dc27f8427092e35d400a403b8716004a01cc47704ba00565db84088027004c00a83b91565005600981d9002a20fc5594015802a00e4293851f092e004c1ec84ff0076177c02586b500e62dcc1a6404b8062)))) (q (q (ReplayFast.packedGroup 6 0x2d0404488e309422ae400883e10032004c0ef86570581014e31b805303c5080e51f89b1068d07d603f83c506de0e5c2eb80c303e20bac1a58939084a24f20f8c3c506de0e5c03f81f103ea030c1018127094e0062101c1f1025a10cc1e28e0e83eb18746cf8431025907c61e28d8303e21bc42608bbc83e30f141b783971b0600ac20c81f10c6e014c0408119181107c653c85d683c7207c412841d1041073e5248043147906ce0018ab883630a0c4e641a3965a0f7c0fb856b06aa355c448808508b611cc11c8ce5034612f20d5c0110009069e08481a0834b06d40ff8001155e2a140e38905143503c62cb8587091203c20c0c593087a06042338462830310f42f981d082cb070452f41478796046424086250bcd00e62bb8018806300340188c85150d00c634486a907a22ae2002c0051562051c01882310062290404588df03c20f6c01c8727156213e403f89e1134607fc0cf8c1f001a069c1508aaf037e06c43528b1b15562acc094833d08f62a1411d81aa80632ac4018814780862a6a067c2b7054205d441d403194362ac40a38003155e033c0ff819f0062049c55540cf80fe00dc5588a8502ca003417380ce82cb01fc4f08109190a1a2434286a916c235dc00484f9037a06cc14e81a51555051e4d18ab1028e000c55783c703022ac40018aaf1482286c08183db056e04740ba81bd0542073c4364147948201fc4f08a1b003a2a14081806316a21a1423c8b611aee3034004817d100a29043a68a1a826f2b040218aa082172a8c0018aa081e728840018a22813f01fc4f3800313d100c61e38d750062088423640579446010c50b404580fe27a402189de800b001402b8001150a0f244d98005008a363c555404594b200340228ab080af2964558810b03ba0034022c70b1481001652c8a1b13462ac44cf8057000a01140008a85013e032e079800c808b001402b8a1b14b2268c558804503022ac401580b7027a070c57886a10b4101164d1899f0196286c5428021005602dc09e8a59001a04240e18c4a800b015c52c8a1b156202444f080db003a00140008aaf150a071c56686890d0a2db45b08cab17922e2c23c8a9b155a04dc39383911a3204846208372800b286c4f0801d1346001402286770d060604051c1c31a79011606d8bc917162a6c6968aac800b278406d8a1b15622a14022810102120014006405794b2286c520805701462abc0e38cc90d1207c450d8a5914822abc66486870d2e1a245ba81c700022a14081800d023a1b2c02381e102fa0cd40158aab104e047c09485430276034c5bd8423095e0e5c2bb889b16a6225a051ca4114b2268c55880a30e160602051c057143629040818a5915622a140a38ab3190a1a24354802b13462ac44cf861b03722bc44a5813d053a076412a801b0ba2351c04a80a2828f286c520810314b22a1464286890d52059202bca1b1482040c52c8ab113c2036c0a38057155e071c0fa8cc880af278452c89a300ae01120a3c091001a047419a87d7180a1f92022ca1b150a32145a8868508f22d840f18045028e00320f5c25500ce07ac34441f58d1207c6558825503d500164f0801d156207641af86dd0dbe1aa45e3800483d7079c5b68b750d5232ac1058af108f218ba0f1c01d03862a145d1894f0d121a0434286a90dc22d840f18a9b07a22bc401b8151148107a61cb8da083ab071410741c980222a2a0d6ca2115fa287a038c7fb09a601c20bac94702ea07420d5cafd155906a60ec8bb8833b0b340e8419b88720744249808e832f1ac4105418781f603fc0c382f2831334f4006418180ae00320bfc07b001905e651a849306a1032e02b80ca80d7041c035416b8b1605aa01cc261007105de1fe851a82df091c254416987be05a20b6c899001905ae2c185890b0a2b420b2c3d10019058605b8bab19b2050c63d415787ae10cc0e8415384aa130408c84c4825f04640974151827a02da0a6c5670031052e31e86c90aae0f041c18a4e828f05f4120413983c22c0a09bc1270e4d04461e68111172d04c61e68b1281a30f840fb803701a21ce2097c3c5091902c608780b081ef0f1407b412384e619aa086c61f08a1038e22c81eb01c62eda07cc2af1aea067c07bc0e5197e1d1420180a114dd03d6319838e802727cc2fc801281cb0fec4b240e187ae0b7a06fcd850daa123c1d040d18ad212b41828556819f02dc1a7821e819709540ec8dc7021a032c3ed893718d20a9c310830a8197095423040c38afa00442bd40bd878a06b468440bb9602081a05cc1c3034102d608c82d881672d641ff810f012e12fa058c8791755029e0e4888281432f7c2ca407b80b6051405b401980f600646638aaa80772df4362401980f62aac55b803b1572006408d8a5b001a079c70286171485027e19a80748033296c50e8ab51572071c0f3817b160a1c4c4f183d3153a0f6c1c980191712354c12b403b9556296c55a809f02362adc00681c5078a269c19a803b13c6060c10786b316c204e201dc3e118b629ec0448cef10ae00ec096409f9556027c1f0800d156e296c50e81c71356269c08481df00ce21d434484bb16da3864684409f956e2aac55a8a5b143a071c05089ab134e05cc1f083750726027c5218cc90d122db42ae40a193c602446318b051b122a7203dc001150d01e60ff8365039e0dd41e38499080a) (q (ReplayFast.packedGroup 6 0x29440e481c7005602ac0548095150e37fc0f28bff09bd00b60e4800b130a260c4ec802d150a046c50781c1003a019434486850d522d84037811907f210045ef80db17922a1c5408205006e112c02780a510721f5c0e58090809f227c00d859d027a0e7c02740779b862a1a037c11b141e00744c2810300db28ec6cb807a805b2a140378983130a072400681bf00e2294419a83e1079a01dc0478a3b022e00b4036408f87c201bc1e6823680ef00340828237147501c66538167079a15ac559406f941e01bc547800d039227640848077150d01be4ec81c9001a06fc1f0801114a202440ef833510060c74037405d853a3364347400b950e01740058a0f022e2a1202ec00b00ba283a036c70910de1f94036817480bb1b1c542402d801a28ec4ec8c0501b6033a005c00b1b8e0034084802c801728ec02e81030015017651d800d020e00b60478a86801701c4545802d14a201840018a8d0382004c4ec801d00c61a145b0868115be1a243548b6d03ee260c0e58a8f0ad60d0c645817d031606545798a810e72017408f8a3b00160a7437f837c811f01c4545802d14a2004c4ec8a8f00ef007403080630d0a2d843408adf0d121aa40018a8d03ee26144c1856b08b6068c1aa8505011e28ec03b800d0396322c07e819915cd01de1f0805100ee1b4c542408f9b2e0d5a038c011151e2a1c3768004805b06e40164053841607240f38a8c805b014c00989d903922a3441e868516c21a24354801d005a2bc202cc6870d2e04ec08f808507be2a1a029c0610026276441e868516c207fc048801d00a6237c5e48a8080a7004c4ec883d0d0a2d8434486a9003a0784670802d801200b2018ca8d0b42014a016c71713b1004e0098031002219045478a8500620044320801300e228ec0168a0f00fe294454581c700b2019c3408adf0d121aa453c800d150e25ec0354071802600c4008864100e22a12046c0d306620032038c013006200443208985070a00ac04b810f03de386c0b04059805a004c01880110c82283c4c2802b02060424542817f147500e608789f4806301fc0188a5b000a004c03f803114a219040168a01004200ac1ef8039001a06f408480690d121a043548adf00a2023c516405191322f5c0354039800a10cc009807f0062294432083cb01a900c6002801300622a34320803900aa003201cc005002600c4546864100a206e4680868115be1a2435480210072023c524403180a206e40188013151e340434486a9129600143208059001a023c326405980262a3c3208055894e051a018c051002600c402a8641151a01d419a8dc700190156002808f00630144002801300aa1bb4009805100aa001454380591492040c0a3803080b306e4680868916ea051c2d0800c80ab06e43208a8b151a28ec081870b00a707ac0064051805a288c0098a0f0c820014047802d13ea004c5078641028e1c2c006403980d6226408f81e1104e2ae2016c013003323645f58a84802700ac009808901d236c458b814f02aa073402c401383d2004c556803908f20dcc1c98bfb076a00b40f485e9003209fc046896b00a20264029405180fe077c02883e1005608040fd871b0656157c02a807080a301440f28ded04f102661c983e1005608040fd871b065601542af8475166d014e0f28052811b00e423c802d03d217a400c801304fe01fc0158a59134606945558dff03ca0234029c25500a6057a046c479001a077c023833502c63704265828d03da240201cc5e9002609fc03f8a1b14b2268c0d28aaf15d21c445e38067199204240658a40805f28040dd8a20805b004c00240198026001413b827f07c20064094802f005a11941d9843d197d00b600c827f025209dc5068089005e004c015802d00aa02345fd83b30132386c13b809b1bd200e41d6409b84ee09bc4f982f1075902660948643146d02361b482af0e8900b606280c904ee09bc131837303ae33d200cc01907660234090802d013637ec07d8d4104de0bb40a489f3015a12bc2c98736811b00641e480131c22047470d407188ea057201cc2ff1a8100661f081e90bd209dc139826304fe01fc6c18bfb1682126c2ef8039078233041de80710032023432d86550abe026404e814f04fa18da04ec07f05d2098c0f48bfb0936177c04e82f71a810276015830b049a02fc31b40998bf60c82046c1e91b062fec13f85e90936004c13185df00720f04038827719820f84015808d16ee2b5463a80c1018e08b2046c27f04ee33041e08bfb005606741f6824d1a8101c61f0807f018601c201cc3e104ee01fc01581d117be02741f780cd15aa151c00c40138026342401584b91a81004e1e2836f072e360c684827f00fe00ac0098271011a106404c80b30072186469b40b3878a360c1b783971a1209b45a0827104fe00ac1f081fb076e157c1e0846f08a218540a04099878a360c0158d0900262aec046c3df1bfe10cc5cd812b128611a42378bbd0b2617a42844013805607d4009808d016604b2046c3c51b06342413f83df086606044a18451173a11bc30a859d013200ac00d824d00a7050c0b7401383ea0f146c18d0900260f7c21986d30dda0604046894280270f146c18a9d078a360c20c81f503e2004c006807f066a296a009c3c506de0e5c6c18d09001a01fc0158203156a014c14684e10b5e177c585826100b2) (ReplayFast.packedGroup 6 0x2af40018abe806b013c0218171138500ce02780431385003e21f812707be01fc6e18065001e00dc01980ff000a07dc3498bbd16a6164c01a83a100be15a401f832500cd00fe2ad8557076a13445fd40359b8601940198037087e00143498bbd0b2e16245a983df024e07dc04288ed0022003c0f9810101fe00d40118ba1089201b425e83550ed61c7438f8a25000a07dc1aa85db002e0f7c00e806300d61a140058b6106de010401f83b502fa034c2ac822f0db61cd2036cdc300ca00cc01b80050d262ef42c981f716a6003c2b4806d06de0ed4039806680db370c002812711da00440058a1b00d70a0c5574067824e10fc07f83df174211240c9818713e501961ab81f70009017e03f80370735009e0e3813e804b070400e8717181a00240138025030a32b40d783150d59017631a833680b3060c5c58c0103a901561088af880a706e40f3817b032d01366c38abe805f014c01740498022324c08b8004805b00440028117002200141e78b6b01d200b46d8836f090e12542478529074200dc17080e2805b00441ff800480570c8429f82b4804300dc07a40178042004c00b800d005a00ac0088641001619e41ff8a1a805700ac009800507fe2fac005896b0c820764024402d804201fc0098017001a00b402683ff000a0044029c1b902c901360da802b0026002c3208011000a046431283cb0e0226ac024c3cb0802089c0bc862502320de422b8437176e11c4055842a805b008400983f1009a008400983ff000a008400983fb07fe00ac1138017001a2aac4d18dff1a8a2904081804904aa00b41578a6f0e8a05142a689d08093268c1f0802b165a020c0248080809b253c005402d80260ffc015822706da0d9c217802d00be02bc26f402d80fe29640be818d027205a2010c017001a27844ad895d0042279c01684d9139a027c1f08283025e002a022c56903ee063c0cc8c29067e0ce40b4402d93d600844f08017001a000400583ff14f1008600b800d004201544f04021802e00344f0895d12b600b402281d9004101164f083bb084d00b61f8895d12b6278400b800d053e11e40168017001a002c0ee89d5139a06e4164402d802e00344f0895b12ba074c008804507b6008607881790982125c1154017802e27844ad895d005a002c02689d5061e27340848021190a1a2434086a915be014c4f38011079601141ed803700a2066c4e94053805a002c00b89e1009a275418781b0809b005c016800b03fe000400889e903ce0cd44f0805303b6013470289d280a707fc000801113d201d44e6402d802e27844ad895d005a0f841e28375008e2fec2458bb703a2044c4f1850701ed011e0b983e106ea0fdc0bb836b0142044a016c01713c20f140168ca718ba027a016c01713c2317400b89d5066a27841ba83c512ba256c4f381c5005a2fec23c848b176e011c3588b5f16ae145a023c9d508d627a2016c01707fe278200bc013002e011c320802c808f011c5f5801307e20ffc005805312d6042405c405380260ffc00583cb17d608f41f8807f09260bec01881a71439013e6ba8996808f2fac00983f100fe280408483ff001600c40d0402d87fe002a00bc02b002600b420183fb002e02240748b17015202bc0534017943600ac03f81ab00a600c431480050026268c5578067008e1a240be8b6d0d522aac11384f70a222cd423c85ff002e013a029c07f14b100c60de81b7140100b600581ab0c81006e1e5802b044e0f6c6ba8d4f02ae08ac255813280170064002800b141e0064546811b079a329c528800d079a1c2c03e8a3a8017006c4ec8031174600b4006801b150a002c20083f900322a3402980591501014e0da898513060f6c0324031805a003400d89d90032002c4c289830d0a2d840298031036a017454083db000a0fe4200806580ca051411581c11515019612a815b1afa0ccc06b86d080bb006c4ec802d001a1a145b08053006200645468059808606e45284053803a2614081806d150900c6018805314a100c63448b75005a003400d8061003207fc04880310fc20464002403183b200c45454053805a00340308019151a002c4c289830086000c5408a8b07b600141fc840101e208aa016c01b13b200645468109005a29440218a8107b600dc27c81bd1a7a1a2434086a915be01640f08087023e01ac0298a3a80b32de40d78151147500b600d89d900c207fc048802c80a701dc542402d81461a245ba81c3066a042410681e101b6016200dc01900160174137826d04be00b403f8a5100562a340dc84f903ce01943448b750d5206bc09e80b7003608a451d80a9020600c4545805302fa06a2032c98513062a14200806f15160764078815280bb01fc528802b151a261401681b903ce01743448a85023201ec0378a3b1516040c0ec8a7703fa21a202ec07f14a22a344c281e709f206e4015898316ea1aa40d7813d016e006c1148a3b0152025408181e5006206a4545402d801a042403f8a5103862a34002805d15c6252a00cc02d00ca00645074065950a00b403f8a510056072403780650d1101be0e389851992019c51d810902fd01960e484f71306261400583f908022f7c016807f14a2071c030802b07c21aa4032889f003616745db813d03a232b4670844d08960a7402e81e1009e33642fe82550bda0cac6e5812c80cb2db44c1898500fe))) (q (q (ReplayFast.packedGroup 6 0x28a016c2e101ba02d2015c017143e2af46ae8acc8053006400b803d00861c9c08f83db0012013c0c18a1f135e009c0008abd00162b34058812f0d0e188c006869701b62152013c019002e00f40218025802231741d1804680330064024800100160ffc1a98a7516b20f3408b8009009e009454f83db050e0642012c049003200040058a7516b2055400b802503060ffc1a9861716b229d408b8beb0012013c1ba811b01ce122c0ac814f001a09f45db83350db2255c598885c804b0ffc1a98b59079a045c5f58009009e003c1ed837509162b3c14384070ce500660d58019006600345578335002e2ab4010c0db00b1005654d8009801200cc00b803d002a002400380490002151400540198002045400540098032001400480210792009c1bb8017007a0e841b783fb06e2006424580251555009e00c8009004200141e4802d12fa213c1fd802500ae2aca012c00900420f240b58019055e267c4d1859c8043006400a8a1a8033002400b803d0a89002600580010356002c0008015115e006450e801512ce25ac00b803d0086002c00083770012370c1cd89f90fcd00660008011002a288c0f380170052040408c8039001a00c45bc86751aed005600b803d06ee008400a801100021b1400540158042005c01480250016000400a80190146340400681b50c4a0ea43904019804a002c00b802902490056012800b0002142c00b8021003a00d400c84c3004e354424f84a3094a012c00a868516c22c6c5e88d0506c207e406c83b0802b00ac00b8d1b002a007c02d800c804f005c37186e90d0619fc68d80151a0a023400f4019806a005c012800b000200f40308043003a0ddc1ce801900aa30ac38c882b02fa1b8c6a680ef04821a0c0da8188804b008400b803d00c2010c1bb8b5918ba00ec23c8d4d004a009c02a8834804f009c0268ac0804f0c240138abc8043001400b801d00c211f4008802e8007000c0104031800600c2017c003005d015e001814c80ab000c3bb4051800625a2023c0030cf500060018000808b000c67940438006024201fc00314a100d60018a608067000c52c402b800625d2012c0030aed008e00181fc803f000c516401980062972007c00314ad001e500800380060044003803307be00140ff819f001e0f5403f80e101bd003e0018011000e001400f800f001600644d28a4a8033000c0088007001600cc00281ff033e0064004800c8033001c00f8061001e0e941ef8017003a06f403486890d021a143548adf16c201440118d7680130f2c17d84930b01001e0078a43000e00240158a86800f001c004c05f0005001e03f80170d021b8400180111572001c55a8719026a2a72003c6851636000c0088005003e15bc0038a87173207e455d83f108f21c52003c0030ade00444d580790009000e01a801f0012018402280070366042c141800b000a0f7c219894309e600141e28009003e018400189c1137a005c00e810300c61a145b086890d5207fc6988025007d001e00f807f00120a0c00c8035009e07fc0cf800702262a6a003c01701b6007c0048283003207dc00e80450206018c34386970df21ce408f813b065a001c5558ab30ad6010c31e885305ae2e32003c01f001201140fb8739023e0a0c00c8035009e007c081800900fe005c00e80630d0a2d843408adf0d122db40ff819f008e1c5c00380ed0756143a022c009003e01840018017006a013c0ff819f003a003c5218a490506006427b81c117ea1a245208b6d08661ccc05e403583fe067c004801f001e01fc1bb8283001600d44b880450226290201ac017003e00740818ca48013015c0028ab7086600d40048a8b078a055c0ff819f1aea0f6c0728b5907fe11bc02a845080af2adc0048a8b006a2abc1e281ff01f100d6004807f03fe067c4dd8a8b026e044c5574009806a07fc049835d00fe005c00f801d001e291c4dd8d1b0d0a2d846bb8bc900462a8455b8009158207dc0688ad51bfe0c4a004c017003e003c5238d1b0d0a2d846bb8009181a05f40818b5108f21d344024035806a005c00f80db001e291c68d868516c2341455083db1aee001c01181030d0e1a5c3408adf0d121aa45a88479137226d413d801d03fe015c39c811f027603ac188805100b9015e1098dee806b005c00f80db001e291c68d868516c2341455083db1aee008c0048b1b0d022b7c34486a9155e00746ab88df1582078427c8051035e00340da89a88057346c00fc065003e00ac079856b144900ae0458131134607fc0cf80710009007e00f802b0069011600781ce806b022c58c8004805700d40ff819f02cd007e0ff819f00fe005c4b5802b00ae011400f806a808b00ac02b8a1700ca2884007896b03fe067c03f80171792287433b86d700ce01140d6806b8016044c50d406793ea27e4006862d023e286c3698a248057289403f801701b6019407981f70e7200dc1ed800f13ea25ac0ff819f0086287431e812906aa116c01584b707820cf407e82d7001a0a84527814b0cce36cc423406583fe01244b5819f144a01940d583cb093a0bea032c049144a004402b807f000a186402f89290269017e0088c5d000901061e5819a801f003c0208aba80870f8431c85070ab501060078aab0086002c0208011001e2534088800f1439010e03f823e8083003c0888439021e369c0d98ab6807f) (ReplayFast.packedGroup 3 0x13c009839508020fe4249801a801b001c37c8b7d0009001e00680091536007400680070032005c01e805103c200bc0198b051559001e00c8a1f000e00740048a17002e00f40c1804311be0784607802f054500760d5800d801a007401f80010012009c007401d8012003400786310032010c0068019000e002400788df03c20f6c01b871b0e4e005c00e80b1003e013c016816c801b005c01e800d16e2005c004800d153e060c00c8a171502000400880531545003600c8017007a010c01280290032005c01e804311be07841ed80370e361c9c004804f0002002c015802d001a0cd40188021144100c619a81b90176)) (q (ReplayFast.packedGroup 2 0x2a041cd80010fba0044689896f1546008c152400b800e005c01e80490002002c01d8005802a000e006800b00020b84024800500861c9c006800b0002004c1e5801107b600240278041008a000c091845d05f6102c249810d190d0016006800b00020aac0024013801a002c0d58000800b004400280070012) (ReplayFast.packedGroup 0 0x18009002e036c005803d0086003c00380050076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24076 : (runProg 6 (evenMask 217) (s24076,get4 s24076 0) p24076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h56 h71 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u47 := (R u48 (R u44 (R u16 Z2442 16) 44) 48)
  have u46 := (R u48 (R u44 (R u16 Z2448 16) 44) 48)
  have u40 := (R u48 (R u44 (R u16 Z2453 16) 44) 48)
  have u64 := (R u48 (R u44 (R u16 Z2454 16) 44) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s24076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4801 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1202,(R (R Z6974 u40 40) u104 104),Z1202,Z1202⟩,(R u74 Z2162 74),Z3167⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z5129,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1398 27),(R (R Z7733 u40 40) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2563 u18 18),Z3372⟩,⟨⟨Z671,Z5461,Z671,Z671⟩,Z1544,(R u101 Z2732 101),Z3789⟩,⟨⟨Z1006,Z6536,Z1006,Z1006⟩,Z1798,(R u57 Z2929 57),Z4324⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4851 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1237,(R (R Z7013 u40 40) u104 104),Z1237,Z1237⟩,(R u48 (R u44 Z2229 44) 48),Z3202⟩,⟨⟨(R u74 Z486 74),Z5180,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u21 Z1455 21),(R (R Z7773 u40 40) u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2600,Z3517⟩,⟨⟨(R u71 Z761 71),(R Z5647 u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,(R u91 Z1590 91),Z2792,Z3835⟩,⟨⟨Z1032,(R (R (R Z6607 u40 40) u46 46) u104 104),Z1032,Z1032⟩,(R (R Z1869 u104 104) u108 108),(R u57 Z2948 57),(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4956 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7371 u40 40) u46 46) u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u101 Z2320 101),Z3247⟩,⟨⟨(R u91 Z544 91),Z5341,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1505,(R (R Z7815 u40 40) u104 104),Z1505,Z1505⟩,Z2646,Z3574⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5765 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1645,(R Z2829 u56 56),Z3881⟩,⟨⟨(R u21 Z1105 21),(R (R Z6623 u40 40) u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u101 Z1901 101),Z2998,(R Z4636 u56 56)⟩⟩,⟨⟨⟨Z247,Z5082,Z247,Z247⟩,⟨(R u91 Z1380 91),(R (R Z7665 u40 40) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2427,Z3312⟩,⟨⟨(R u74 Z605 74),(R Z5404 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1521,Z2688,Z3642⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z6028 u64 64),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,(R (R Z1734 u36 36) u38 38),Z2886,Z4092⟩,⟨⟨Z1148,(R (R (R Z6857 u40 40) u46 46) u104 104),Z1148,Z1148⟩,(R u101 (R u71 Z2000 71) 101),(R Z3103 u108 108),(R Z4753 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4816 u8 8) u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1223 u56 56),(R (R Z6984 u40 40) u104 104),(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u44 Z2179 44),Z3187⟩,⟨⟨(R u71 Z380 71),(R Z5144 u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1421 91),(R (R Z7744 u40 40) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u82 Z2574 82),Z3378⟩,⟨⟨(R u16 Z685 16),(R Z5468 u36 36),(R u16 Z685 16),(R u16 Z685 16)⟩,Z1549,(R Z2748 u85 85),Z3811⟩,⟨⟨(R Z1013 u18 18),Z6556,(R Z1013 u18 18),(R Z1013 u18 18)⟩,Z1813,(R u121 Z2933 121),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4859 u8 8) u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1243,(R Z7033 u64 64),Z1243,Z1243⟩,(R u44 Z2239 44),Z3206⟩,⟨⟨(R u74 Z492 74),Z5190,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1477,(R (R Z7786 u46 46) u64 64),Z1477,Z1477⟩,Z2621,Z3524⟩,⟨⟨(R u71 Z768 71),(R Z5667 u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,(R u91 Z1597 91),Z2797,Z3858⟩,⟨⟨Z1040,(R (R (R Z6611 u40 40) u47 47) u104 104),Z1040,Z1040⟩,(R u37 Z1880 37),(R u57 Z2953 57),Z4544⟩⟩,⟨⟨⟨Z172,(R Z5013 u36 36),Z172,Z172⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7375 u40 40) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2365,Z3260⟩,⟨⟨(R u91 Z554 91),Z5351,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1509,(R Z7851 u64 64),Z1509,Z1509⟩,Z2656,Z3599⟩,⟨⟨(R u82 Z911 82),(R (R Z5779 u36 36) u56 56),(R u82 Z911 82),(R u82 Z911 82)⟩,(R Z1655 u80 80),Z2837,(R Z3992 u8 8)⟩,⟨⟨Z1115,(R Z6698 u64 64),Z1115,Z1115⟩,(R u101 Z1938 101),(R u121 (R u91 Z3029 91) 121),Z4684⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5088,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1384 91),Z7693,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2434,(R Z3316 u112 112)⟩,⟨⟨Z634,Z5415,Z634,Z634⟩,Z1527,Z2693,Z3651⟩,⟨⟨(R u27 Z945 27),(R (R Z6071 u40 40) u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,Z1750,Z2892,Z4148⟩,⟨⟨(R u21 Z1161 21),(R (R Z6861 u40 40) u104 104),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u121 Z2102 121),(R u57 Z3124 57),(R Z4759 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4834 u8 8) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1229,Z6997,Z1229,Z1229⟩,Z2214,Z3194⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z5153 u36 36) u56 56),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1426 91),(R Z7755 u46 46),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u82 Z2580 82),Z3446⟩,⟨⟨Z706,Z5519,Z706,Z706⟩,(R u27 Z1554 27),(R (R Z2776 u38 38) u56 56),Z3817⟩,⟨⟨Z1021,(R Z6566 u64 64),Z1021,Z1021⟩,Z1847,(R u121 Z2938 121),Z4424⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4866 u8 8) u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1248,Z7344,Z1248,Z1248⟩,(R u37 Z2296 37),Z3210⟩,⟨⟨(R u74 Z501 74),Z5313,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1496,(R (R (R Z7806 u40 40) u46 46) u104 104),Z1496,Z1496⟩,Z2630,Z3546⟩,⟨⟨(R u16 Z783 16),(R Z5702 u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u16 Z1614 16),Z2801,Z3864⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6615 u40 40) u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z1890 101),(R u121 Z2975 121),(R (R Z4576 u36 36) u56 56)⟩⟩,⟨⟨⟨Z184,Z5026,Z184,Z184⟩,⟨(R u74 Z1345 74),(R (R Z7644 u40 40) u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R Z2376 u112 112),Z3295⟩,⟨⟨Z560,(R Z5363 u36 36),Z560,Z560⟩,Z1513,Z2676,Z3614⟩,⟨⟨(R u82 Z918 82),(R Z5853 u56 56),(R u82 Z918 82),(R u82 Z918 82)⟩,(R u37 (R u1 Z1666 1) 37),Z2847,(R Z4016 u8 8)⟩,⟨⟨Z1135,Z6770,Z1135,Z1135⟩,Z1958,Z3052,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5092 u36 36),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u91 Z1389 91),(R Z7699 u46 46),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2523 121),Z3339⟩,⟨⟨(R Z643 u5 5),Z5432,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1534,Z2699,Z3668⟩,⟨⟨(R u91 Z971 91),(R (R Z6264 u40 40) u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z1761 u66 66),Z2900,Z4236⟩,⟨⟨Z1181,Z6920,Z1181,Z1181⟩,Z2117,(R u121 Z3138 121),(R Z4765 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4845 u8 8) u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1233,Z7006,Z1233,Z1233⟩,(R Z2221 u108 108),Z3198⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5163,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1430 91),(R Z7767 u64 64),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u82 Z2586 82),Z3508⟩,⟨⟨(R u74 Z716 74),Z5596,(R u74 Z716 74),(R u74 Z716 74)⟩,(R u91 Z1580 91),Z2781,Z3824⟩,⟨⟨(R u82 Z1028 82),(R Z6598 u64 64),(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R (R Z1865 u104 104) u108 108),(R u121 Z2943 121),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4906,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1252,Z7350,Z1252,Z1252⟩,(R u101 Z2311 101),Z3239⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5334,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1501,(R (R (R Z7810 u40 40) u47 47) u104 104),Z1501,Z1501⟩,Z2641,Z3551⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z5721 u56 56),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,Z1634,Z2805,Z3874⟩,⟨⟨(R u21 Z1098 21),(R (R Z6619 u40 40) u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u101 Z1895 101),(R u121 Z2979 121),Z4592⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5058,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R (R Z7661 u40 40) u46 46) u104 104),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,Z2380,Z3303⟩,⟨⟨(R u16 Z582 16),(R Z5376 u36 36),(R u16 Z582 16),(R u16 Z582 16)⟩,Z1517,Z2681,Z3635⟩,⟨⟨(R u82 Z927 82),(R Z5869 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,(R u101 (R u65 Z1703 65) 101),Z2855,(R Z4044 u8 8)⟩,⟨⟨(R u82 Z1139 82),(R (R Z6840 u40 40) u104 104),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u101 Z1996 101),Z3096,(R Z4735 u8 8)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5115,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1393 91),(R (R Z7708 u40 40) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2541,Z3353⟩,⟨⟨(R Z665 u69 69),(R Z5450 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1539,(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨⟨(R u91 Z982 91),(R (R Z6501 u40 40) u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z1787 u36 36),(R Z2909 u104 104),Z4296⟩,⟨⟨(R u71 Z1193 71),Z6928,(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u74 Z2150 74),(R u121 Z3149 121),(R Z4787 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4802 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1206,(R Z6976 u46 46),Z1206,Z1206⟩,(R u74 Z2163 74),(R Z3180 u64 64)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z5134 u56 56),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u27 Z1399 27),Z7737,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2568,Z3373⟩,⟨⟨(R u16 Z673 16),Z5462,(R u16 Z673 16),(R u16 Z673 16)⟩,Z1545,(R u101 Z2734 101),Z3795⟩,⟨⟨Z1008,(R (R Z6538 u40 40) u104 104),Z1008,Z1008⟩,Z1799,(R u121 Z2930 121),Z4328⟩⟩,⟨⟨⟨Z88,(R (R Z4855 u8 8) u56 56),Z88,Z88⟩,⟨Z1238,(R (R Z7014 u40 40) u104 104),Z1238,Z1238⟩,(R u48 (R u44 Z2230 44) 48),Z3203⟩,⟨⟨(R u74 Z488 74),(R Z5183 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u21 Z1461 21),(R (R Z7774 u40 40) u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2606,Z3519⟩,⟨⟨Z763,Z5658,Z763,Z763⟩,(R u91 Z1591 91),Z2793,Z3839⟩,⟨⟨Z1033,(R (R (R Z6608 u40 40) u46 46) u104 104),Z1033,Z1033⟩,(R (R Z1870 u104 104) u108 108),(R u57 Z2949 57),Z4532⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4962 u56 56),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7372 u40 40) u47 47) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2322 101),Z3251⟩,⟨⟨(R u91 Z546 91),(R Z5348 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1506,(R (R (R Z7816 u40 40) u64 64) u104 104),Z1506,Z1506⟩,Z2647,Z3575⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z5774 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1647,(R Z2830 u56 56),Z3882⟩,⟨⟨Z1109,(R (R Z6624 u40 40) u104 104),Z1109,Z1109⟩,(R u101 (R Z1904 u69 69) 101),(R u57 (R u27 Z3003 27) 57),Z4640⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5083,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),(R (R (R Z7666 u40 40) u64 64) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2429 u112 112),(R Z3313 u112 112)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5408 u56 56),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1524,Z2689,Z3644⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z6064,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,(R (R Z1735 u36 36) u38 38),Z2887,Z4104⟩,⟨⟨(R u21 Z1149 21),(R (R (R Z6858 u40 40) u47 47) u104 104),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u57 Z2070 57),(R u57 Z3106 57),(R Z4756 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4826 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6986 u46 46),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2207,Z3188⟩,⟨⟨(R u71 Z382 71),Z5146,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1423 91),(R (R Z7745 u40 40) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u82 Z2577 82),Z3380⟩,⟨⟨(R u74 Z702 74),(R (R Z5469 u36 36) u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1551,Z2753,Z3813⟩,⟨⟨(R u82 Z1016 82),Z6558,(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z1814,(R u121 Z2934 121),Z4360⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4863 u8 8) u36 36),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1244,(R Z7035 u64 64),Z1244,Z1244⟩,(R u48 (R u44 Z2242 44) 48),Z3207⟩,⟨⟨(R u74 Z495 74),Z5195,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1483,(R (R (R (R Z7803 u40 40) u46 46) u47 47) u104 104),Z1483,Z1483⟩,Z2623,Z3536⟩,⟨⟨(R u71 Z770 71),Z5682,(R u71 Z770 71),(R u71 Z770 71)⟩,(R u91 Z1598 91),Z2798,Z3859⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z6612 u40 40) u47 47) u104 104),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1885 37),(R u57 Z2954 57),(R Z4556 u36 36)⟩⟩,⟨⟨⟨Z173,(R (R Z5017 u36 36) u56 56),Z173,Z173⟩,⟨Z1307,(R (R (R Z7376 u40 40) u64 64) u104 104),Z1307,Z1307⟩,Z2372,Z3291⟩,⟨⟨(R u91 Z555 91),Z5352,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1510,Z2662,Z3602⟩,⟨⟨(R u82 Z913 82),(R Z5780 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,(R Z1656 u80 80),Z2839,(R Z4004 u8 8)⟩,⟨⟨(R u82 Z1132 82),(R Z6700 u64 64),(R u82 Z1132 82),(R u82 Z1132 82)⟩,(R u101 Z1939 101),(R u121 (R u91 Z3038 91) 121),(R Z4696 u56 56)⟩⟩,⟨⟨⟨Z287,Z5089,Z287,Z287⟩,⟨(R u91 Z1385 91),Z7694,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u57 Z2490 57),Z3317⟩,⟨⟨(R Z639 u5 5),Z5416,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1529,Z2695,Z3661⟩,⟨⟨(R u91 Z964 91),(R (R Z6072 u40 40) u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,Z1752,Z2894,(R Z4152 u36 36)⟩,⟨⟨(R u21 Z1163 21),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u121 Z2106 121),(R u121 Z3132 121),(R Z4762 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4836 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1230,Z6998,Z1230,Z1230⟩,(R Z2217 u108 108),Z3195⟩,⟨⟨Z406,(R Z5154 u36 36),Z406,Z406⟩,⟨(R u91 Z1427 91),(R (R Z7758 u46 46) u64 64),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u82 Z2583 82),Z3447⟩,⟨⟨Z707,Z5527,Z707,Z707⟩,(R u27 Z1560 27),(R (R Z2777 u38 38) u56 56),Z3820⟩,⟨⟨Z1022,(R Z6568 u64 64),Z1022,Z1022⟩,Z1848,(R u121 Z2940 121),Z4428⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4890 u8 8) u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1249,(R (R Z7345 u40 40) u104 104),Z1249,Z1249⟩,(R u101 Z2304 101),Z3211⟩,⟨⟨(R u74 Z504 74),Z5314,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1498 u85 85),(R (R (R (R Z7807 u40 40) u46 46) u64 64) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2632,Z3547⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z5703 u56 56),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,(R u16 Z1618 16),Z2802,Z3866⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6616 u40 40) u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 Z1891 101),(R u121 Z2976 121),(R Z4580 u36 36)⟩⟩,⟨⟨⟨Z185,Z5033,Z185,Z185⟩,⟨(R u82 (R u74 Z1347 74) 82),Z7648,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,(R Z2377 u112 112),Z3297⟩,⟨⟨Z565,Z5364,Z565,Z565⟩,Z1514,Z2677,Z3620⟩,⟨⟨(R u82 Z920 82),(R Z5857 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u37 (R u1 Z1672 1) 37),Z2850,(R Z4020 u8 8)⟩,⟨⟨Z1136,(R (R Z6771 u40 40) u104 104),Z1136,Z1136⟩,(R u37 Z1970 37),(R Z3074 u64 64),(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5093,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u91 Z1390 91),Z7702,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2525 121),Z3341⟩,⟨⟨Z645,Z5441,Z645,Z645⟩,Z1535,Z2700,Z3670⟩,⟨⟨(R u91 Z973 91),(R (R Z6462 u40 40) u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,(R Z1762 u66 66),Z2903,Z4256⟩,⟨⟨(R u71 Z1182 71),Z6923,(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R u44 Z2119 44),(R u121 Z3142 121),(R Z4766 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4847 u8 8),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1234,(R (R (R Z7010 u40 40) u46 46) u104 104),Z1234,Z1234⟩,(R u48 (R u44 Z2224 44) 48),Z3199⟩,⟨⟨(R u65 Z443 65),(R Z5168 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1446,(R (R (R Z7770 u40 40) u46 46) u104 104),Z1446,Z1446⟩,(R u82 Z2587 82),Z3509⟩,⟨⟨Z717,(R Z5604 u56 56),Z717,Z717⟩,(R u91 Z1584 91),Z2784,Z3825⟩,⟨⟨(R u82 Z1029 82),(R Z6600 u64 64),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R (R Z1866 u104 104) u108 108),(R u121 Z2944 121),Z4472⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4909,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1253,(R (R Z7354 u40 40) u104 104),Z1253,Z1253⟩,(R u101 Z2313 101),Z3240⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5335,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1502,(R (R (R (R Z7811 u40 40) u47 47) u64 64) u104 104),Z1502,Z1502⟩,Z2642,Z3564⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5727,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,Z1636,Z2806,Z3875⟩,⟨⟨(R u21 Z1099 21),(R (R Z6620 u40 40) u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u101 Z1896 101),(R u121 Z2980 121),(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5075,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u27 Z1377 27),(R (R (R Z7662 u40 40) u47 47) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2381 u112 112),Z3305⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z5377 u36 36),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,Z1518,Z2683,Z3637⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R Z5998 u40 40) u104 104),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,(R u101 (R u65 Z1704 65) 101),Z2856,Z4064⟩,⟨⟨(R u82 Z1140 82),Z6844,(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R u101 (R u71 Z1997 71) 101),(R Z3099 u108 108),(R Z4736 u8 8)⟩⟩,⟨⟨⟨(R u71 Z334 71),Z5116,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1394,(R (R Z7709 u40 40) u104 104),Z1394,Z1394⟩,Z2547,Z3355⟩,⟨⟨(R Z666 u69 69),Z5452,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1540,(R u37 (R u21 Z2719 21) 37),Z3780⟩,⟨⟨Z985,(R (R Z6502 u40 40) u104 104),Z985,Z985⟩,(R Z1788 u36 36),(R Z2910 u104 104),(R Z4300 u56 56)⟩,⟨⟨(R u71 Z1194 71),Z6929,(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u74 Z2152 74),(R u121 Z3150 121),(R Z4788 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4803 u8 8) u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1212,Z6982,Z1212,Z1212⟩,(R Z2164 u108 108),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z5135,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u27 Z1402 27),(R (R (R Z7742 u40 40) u46 46) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u82 Z2571 82),Z3375⟩,⟨⟨(R u16 Z674 16),(R Z5464 u36 36),(R u16 Z674 16),(R u16 Z674 16)⟩,Z1546,(R u101 Z2738 101),Z3799⟩,⟨⟨Z1009,(R (R Z6540 u40 40) u104 104),Z1009,Z1009⟩,Z1801,(R u121 Z2931 121),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4856 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1240,(R (R (R Z7015 u40 40) u64 64) u104 104),Z1240,Z1240⟩,(R u48 (R u44 Z2235 44) 48),Z3204⟩,⟨⟨(R u74 Z489 74),Z5184,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u21 Z1467 21),(R (R (R Z7775 u40 40) u64 64) u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2613,Z3521⟩,⟨⟨(R u71 Z764 71),(R Z5659 u56 56),(R u71 Z764 71),(R u71 Z764 71)⟩,(R u91 Z1592 91),Z2794,Z3841⟩,⟨⟨Z1034,(R (R (R Z6609 u40 40) u47 47) u104 104),Z1034,Z1034⟩,(R u37 Z1878 37),(R u57 Z2950 57),Z4536⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4975 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7373 u40 40) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2325,Z3252⟩,⟨⟨(R u91 Z548 91),Z5349,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1507,(R (R (R Z7817 u40 40) u64 64) u104 104),Z1507,Z1507⟩,Z2649,Z3579⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z5775 u36 36) u56 56),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1650,Z2834,Z3883⟩,⟨⟨Z1110,(R (R (R Z6626 u40 40) u64 64) u104 104),Z1110,Z1110⟩,(R u101 Z1936 101),(R u57 (R u27 Z3012 27) 57),Z4676⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5084 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z7688,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2430 u112 112),(R Z3314 u112 112)⟩,⟨⟨Z625,(R Z5412 u56 56),Z625,Z625⟩,Z1525,Z2690,Z3645⟩,⟨⟨Z936,(R (R Z6069 u40 40) u104 104),Z936,Z936⟩,(R Z1737 u38 38),Z2889,(R Z4108 u56 56)⟩,⟨⟨(R u21 Z1150 21),(R (R Z6859 u40 40) u104 104),(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u121 Z2093 121),(R u57 Z3112 57),(R Z4757 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4827 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6988,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2209,Z3192⟩,⟨⟨(R u71 Z385 71),(R Z5151 u36 36),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1424 91),(R (R Z7746 u40 40) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2578,Z3441⟩,⟨⟨(R u74 Z703 74),(R Z5470 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1552,Z2771,Z3814⟩,⟨⟨(R u82 Z1018 82),Z6560,(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z1815,(R u121 Z2935 121),Z4404⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1246,(R (R Z7335 u40 40) u104 104),Z1246,Z1246⟩,Z2276,Z3208⟩,⟨⟨(R u74 Z497 74),Z5205,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1494 u85 85),(R (R (R Z7804 u40 40) u46 46) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2626,Z3539⟩,⟨⟨(R Z773 u80 80),(R Z5694 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1606,Z2799,Z3861⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6613 u40 40) u104 104),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z2973 121),(R Z4560 u36 36)⟩⟩,⟨⟨⟨Z175,(R Z5018 u36 36),Z175,Z175⟩,⟨(R Z1330 u10 10),(R (R Z7387 u46 46) u64 64),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2373,Z3292⟩,⟨⟨(R u91 Z557 91),(R Z5359 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1511,(R (R Z2668 u36 36) u56 56),Z3603⟩,⟨⟨(R u82 Z914 82),(R (R Z5783 u36 36) u56 56),(R u82 Z914 82),(R u82 Z914 82)⟩,(R Z1657 u80 80),Z2840,(R Z4008 u8 8)⟩,⟨⟨(R u82 Z1133 82),(R (R Z6723 u40 40) u104 104),(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R u101 Z1940 101),(R u121 (R u91 Z3040 91) 121),Z4700⟩⟩,⟨⟨⟨Z289,Z5090,Z289,Z289⟩,⟨(R u91 Z1387 91),Z7695,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2516 121),Z3322⟩,⟨⟨(R Z640 u5 5),(R Z5427 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1532,Z2696,Z3663⟩,⟨⟨(R u91 Z967 91),(R (R Z6262 u40 40) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,Z1755,Z2896,Z4172⟩,⟨⟨(R Z1173 u7 7),(R (R Z6873 u46 46) u64 64),(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R u121 Z2109 121),(R u121 Z3136 121),(R Z4763 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4838 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1231,(R Z7000 u64 64),Z1231,Z1231⟩,(R Z2219 u108 108),Z3196⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5155 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1428 91),(R Z7759 u47 47),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2584,Z3470⟩,⟨⟨(R u74 Z714 74),(R Z5538 u56 56),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u27 Z1564 27),(R Z2778 u38 38),Z3821⟩,⟨⟨(R u82 Z1026 82),(R (R Z6570 u40 40) u104 104),(R u82 Z1026 82),(R u82 Z1026 82)⟩,Z1854,(R u121 Z2941 121),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4894 u8 8) u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1250,(R Z7347 u46 46),Z1250,Z1250⟩,(R u101 Z2307 101),(R Z3233 u64 64)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5324,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1499 u85 85),(R (R (R Z7808 u40 40) u47 47) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2633,Z3548⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z5709 u36 36),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,(R u16 Z1620 16),Z2803,Z3868⟩,⟨⟨Z1095,(R (R Z6617 u40 40) u104 104),Z1095,Z1095⟩,(R u101 Z1892 101),(R u121 Z2977 121),(R Z4584 u36 36)⟩⟩,⟨⟨⟨Z186,(R Z5047 u56 56),Z186,Z186⟩,⟨(R u82 (R u74 Z1350 74) 82),Z7649,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,(R Z2378 u112 112),Z3299⟩,⟨⟨(R u16 Z570 16),Z5370,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1515,Z2679,Z3632⟩,⟨⟨(R u82 Z922 82),(R Z5858 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,(R u101 (R u65 Z1692 65) 101),Z2853,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z1137,(R (R Z6821 u40 40) u104 104),Z1137,Z1137⟩,(R (R (R Z1983 u7 7) u40 40) u47 47),Z3089,(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5098 u56 56),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u91 Z1391 91),(R (R (R Z7706 u40 40) u46 46) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2529 121),Z3351⟩,⟨⟨Z647,Z5443,Z647,Z647⟩,Z1537,(R u37 Z2703 37),Z3688⟩,⟨⟨(R u91 Z977 91),(R (R Z6464 u40 40) u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z1763 u66 66),(R Z2906 u104 104),Z4272⟩,⟨⟨Z1183,(R (R Z6924 u40 40) u104 104),Z1183,Z1183⟩,(R u44 Z2131 44),(R u121 Z3143 121),(R Z4784 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4849 u8 8) u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,(R (R (R Z7011 u40 40) u47 47) u104 104),Z1235,Z1235⟩,(R u44 Z2226 44),Z3200⟩,⟨⟨(R u65 Z447 65),Z5178,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R (R Z7771 u40 40) u47 47) u104 104),Z1447,Z1447⟩,Z2588,Z3512⟩,⟨⟨(R Z721 u80 80),Z5606,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u91 Z1585 91),Z2790,Z3830⟩,⟨⟨(R u82 Z1030 82),(R (R (R Z6605 u40 40) u46 46) u104 104),(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R Z1867 u104 104),(R u121 Z2945 121),Z4496⟩⟩,⟨⟨⟨Z141,(R Z4911 u36 36),Z141,Z141⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7362 u40 40) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2316 101),Z3245⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5337,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1503,(R (R Z7812 u40 40) u104 104),Z1503,Z1503⟩,Z2644,Z3570⟩,⟨⟨Z830,(R Z5747 u56 56),Z830,Z830⟩,Z1641,Z2824,Z3879⟩,⟨⟨(R u21 Z1103 21),(R (R Z6621 u40 40) u104 104),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u101 Z1898 101),(R u121 Z2981 121),Z4612⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5077,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1378 91),(R (R Z7663 u40 40) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2421,Z3308⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z5378 u36 36) u56 56),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,Z1519,Z2685,Z3639⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R (R Z6000 u40 40) u104 104),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,Z1712,Z2857,(R Z4084 u36 36)⟩,⟨⟨Z1141,(R Z6847 u64 64),Z1141,Z1141⟩,(R u101 Z1998 101),(R Z3101 u108 108),(R (R Z4741 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u71 Z335 71),Z5127,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u27 Z1395 27),(R (R Z7710 u40 40) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2553,Z3357⟩,⟨⟨(R Z669 u69 69),(R Z5454 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1542,(R u37 (R u21 Z2720 21) 37),Z3784⟩,⟨⟨Z989,(R (R Z6503 u40 40) u104 104),Z989,Z989⟩,(R Z1789 u36 36),(R Z2911 u104 104),Z4304⟩,⟨⟨(R Z1196 u85 85),Z6930,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2160,Z3155,(R Z4796 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4811 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1222 u8 8),Z6983,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2170,Z3186⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z5138 u36 36),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u27 Z1403 27),(R (R (R Z7743 u40 40) u47 47) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2573,Z3376⟩,⟨⟨Z679,(R Z5465 u36 36),Z679,Z679⟩,Z1548,(R u101 Z2740 101),Z3810⟩,⟨⟨(R Z1011 u18 18),Z6554,(R Z1011 u18 18),(R Z1011 u18 18)⟩,Z1811,(R u121 Z2932 121),Z4352⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4857 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1241,(R (R Z7026 u46 46) u64 64),Z1241,Z1241⟩,(R u48 (R u44 Z2236 44) 48),Z3205⟩,⟨⟨(R u74 Z491 74),(R Z5187 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1476,(R Z7783 u46 46),Z1476,Z1476⟩,Z2616,Z3522⟩,⟨⟨(R u71 Z765 71),Z5661,(R u71 Z765 71),(R u71 Z765 71)⟩,(R u91 Z1596 91),Z2796,Z3854⟩,⟨⟨Z1035,(R (R (R Z6610 u40 40) u47 47) u104 104),Z1035,Z1035⟩,(R u37 Z1879 37),(R u57 Z2952 57),(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4992 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7374 u40 40) u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2362,Z3257⟩,⟨⟨(R u91 Z550 91),Z5350,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1508,(R Z7850 u64 64),Z1508,Z1508⟩,Z2651,Z3598⟩,⟨⟨(R u82 Z910 82),(R Z5776 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,(R Z1653 u80 80),Z2836,(R Z3976 u8 8)⟩,⟨⟨Z1111,(R (R (R Z6628 u40 40) u64 64) u104 104),Z1111,Z1111⟩,(R u101 Z1937 101),(R u57 (R u27 Z3014 27) 57),(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5085,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),(R (R Z7689 u40 40) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2432 u112 112),(R Z3315 u112 112)⟩,⟨⟨Z628,(R Z5413 u56 56),Z628,Z628⟩,Z1526,Z2692,Z3649⟩,⟨⟨(R u27 Z941 27),(R (R Z6070 u40 40) u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,Z1749,Z2890,Z4112⟩,⟨⟨(R u21 Z1152 21),(R (R Z6860 u40 40) u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u121 Z2096 121),(R u57 Z3118 57),(R (R Z4758 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4828 u8 8) u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6993 u40 40) u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2211,Z3193⟩,⟨⟨Z391,(R Z5152 u36 36),Z391,Z391⟩,⟨(R u91 Z1425 91),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2579,Z3443⟩,⟨⟨(R u74 Z704 74),Z5509,(R u74 Z704 74),(R u74 Z704 74)⟩,Z1553,(R (R Z2774 u38 38) u56 56),Z3816⟩,⟨⟨(R u82 Z1019 82),Z6564,(R u82 Z1019 82),(R u82 Z1019 82)⟩,Z1817,(R u121 Z2937 121),(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4865 u8 8) u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1247,(R Z7337 u46 46),Z1247,Z1247⟩,(R u37 Z2294 37),Z3209⟩,⟨⟨(R u74 Z498 74),(R Z5264 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1495 u85 85),(R (R (R Z7805 u40 40) u46 46) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2627,Z3545⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z5701,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,(R u16 Z1609 16),Z2800,Z3862⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6614 u40 40) u104 104),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z1889 101),(R u121 Z2974 121),(R Z4572 u36 36)⟩⟩,⟨⟨⟨Z176,Z5021,Z176,Z176⟩,⟨(R u82 Z1344 82),(R (R Z7635 u40 40) u104 104),(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2374,Z3294⟩,⟨⟨(R u91 Z558 91),Z5360,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1512,(R (R Z2670 u36 36) u56 56),Z3613⟩,⟨⟨(R u82 Z916 82),Z5793,(R u82 Z916 82),(R u82 Z916 82)⟩,(R Z1658 u80 80),Z2841,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R u82 Z1134 82),(R Z6730 u64 64),(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R u101 Z1941 101),(R u121 (R u91 Z3041 91) 121),Z4704⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5091,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u91 Z1388 91),(R (R Z7697 u40 40) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2519 121),Z3326⟩,⟨⟨(R Z642 u5 5),Z5431,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1533,Z2698,Z3666⟩,⟨⟨(R u91 Z970 91),(R (R Z6263 u40 40) u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z1760 u66 66),Z2898,(R Z4176 u56 56)⟩,⟨⟨(R u71 Z1180 71),(R Z6882 u64 64),(R u71 Z1180 71),(R u71 Z1180 71)⟩,Z2112,(R u121 Z3137 121),(R (R Z4764 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4839 u8 8) u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1232,(R (R Z7001 u40 40) u104 104),Z1232,Z1232⟩,(R Z2220 u108 108),Z3197⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5161 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1429 91),Z7763,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u82 Z2585 82),Z3472⟩,⟨⟨(R u74 Z715 74),Z5587,(R u74 Z715 74),(R u74 Z715 74)⟩,(R u27 Z1571 27),(R (R Z2779 u38 38) u56 56),Z3823⟩,⟨⟨(R u82 Z1027 82),(R (R Z6572 u40 40) u104 104),(R u82 Z1027 82),(R u82 Z1027 82)⟩,Z1860,(R u121 Z2942 121),Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4899 u8 8) u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1251,Z7349,Z1251,Z1251⟩,(R u101 Z2310 101),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5327,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1500,(R (R (R Z7809 u40 40) u47 47) u104 104),Z1500,Z1500⟩,Z2639,Z3550⟩,⟨⟨(R u48 (R u16 Z793 16) 48),Z5720,(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,(R Z1628 u64 64),Z2804,Z3873⟩,⟨⟨(R u21 Z1097 21),(R (R Z6618 u40 40) u104 104),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u101 Z1894 101),(R u121 Z2978 121),(R Z4588 u36 36)⟩⟩,⟨⟨⟨Z187,(R Z5053 u56 56),Z187,Z187⟩,⟨(R u82 Z1351 82),(R (R Z7652 u40 40) u104 104),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R Z2379 u112 112),Z3301⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z5371,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,Z1516,Z2680,Z3633⟩,⟨⟨(R u82 Z924 82),(R Z5863 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,(R u101 (R u65 Z1698 65) 101),Z2854,(R Z4040 u8 8)⟩,⟨⟨(R u82 Z1138 82),(R (R Z6831 u40 40) u104 104),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R u101 Z1995 101),Z3093,(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5099,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1392 91),(R (R (R Z7707 u40 40) u47 47) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2537,Z3352⟩,⟨⟨Z648,(R Z5444 u36 36),Z648,Z648⟩,Z1538,(R u37 (R u21 Z2710 21) 37),Z3756⟩,⟨⟨(R u91 Z980 91),Z6494,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1765,(R Z2908 u104 104),Z4292⟩,⟨⟨(R u71 Z1184 71),(R Z6926 u46 46),(R u71 Z1184 71),(R u71 Z1184 71)⟩,Z2148,(R u121 Z3144 121),(R Z4786 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4850 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1236,(R (R Z7012 u40 40) u104 104),Z1236,Z1236⟩,(R u44 Z2227 44),Z3201⟩,⟨⟨(R u65 Z450 65),(R Z5179 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1449 21),(R (R Z7772 u40 40) u104 104),(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2594,Z3515⟩,⟨⟨Z724,(R Z5639 u56 56),Z724,Z724⟩,(R u91 Z1586 91),Z2791,Z3833⟩,⟨⟨(R u82 Z1031 82),(R (R (R Z6606 u40 40) u46 46) u104 104),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R Z1868 u108 108),(R u57 Z2947 57),(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4917 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7367,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z2317 101),Z3246⟩,⟨⟨(R u91 Z541 91),Z5340,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1504,(R (R Z7813 u40 40) u104 104),Z1504,Z1504⟩,Z2645,Z3572⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5748 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1643,(R Z2828 u56 56),Z3880⟩,⟨⟨(R u21 Z1104 21),(R (R Z6622 u40 40) u104 104),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u101 Z1899 101),(R u121 Z2982 121),Z4616⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5078 u36 36),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1379 91),(R (R Z7664 u40 40) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2424,(R Z3311 u112 112)⟩,⟨⟨(R u74 Z593 74),(R Z5379 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1520,Z2687,Z3641⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z6026 u64 64),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,(R (R Z1733 u36 36) u38 38),Z2858,Z4088⟩,⟨⟨(R Z1145 u85 85),(R (R Z6848 u40 40) u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u101 (R u71 Z1999 71) 101),(R Z3102 u108 108),(R Z4752 u8 8)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R Z5128 u36 36),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z1396 27),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2558,Z3359⟩,⟨⟨(R Z670 u69 69),(R Z5460 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1543,(R u101 Z2729 101),Z3786⟩,⟨⟨Z995,(R (R Z6504 u40 40) u104 104),Z995,Z995⟩,Z1797,(R u57 Z2923 57),Z4320⟩,⟨⟨Z1201,Z6973,Z1201,Z1201⟩,(R u74 Z2161 74),Z3158,(R Z4797 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24076 ok24076)
