import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s29248 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562781081664) (lf 57349) (lf 57349)) (node (lf 16040452263) (lf 131953476108340) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 882780299124572168) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114357) (lf 999906875724660804) (lf 16712114357) (lf 16712114357))) (node (node (lf 110512261177481) (lf 864777999202385950) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639465) (lf 1144046259633373248) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 8117414146134136815628) (lf 68725987057749) (lf 68725987057749)) (lf 139104664395965)) (node (node (lf 50031738724379) (lf 878307492936286266) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 1062947927746248716) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 999877188910710798) (lf 15504023779) (lf 15504023779)) (lf 3260685)) (node (node (lf 6510092313) (lf 1008923973604081750) (lf 6510092313) (lf 6510092313)) (node (lf 1695949) (lf 1062958375723958342) (lf 1695949) (lf 1695949)) (node (lf 1639378441399517284) (lf 738675006653104154) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178833))) (node (node (node (lf 1204359) (lf 878287699444989976) (lf 1204359) (lf 1204359)) (node (lf 1581225) (lf 1144040758854008934) (lf 1581225) (lf 1581225)) (node (lf 9076798001593970114710) (lf 8781641045777941495816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034745) (lf 8781641079862801956934) (lf 8658034745) (lf 8658034745))) (node (node (lf 13758472325) (lf 837761898996252712) (lf 13758472325) (lf 13758472325)) (node (lf 16711622825) (lf 1144046261780856928) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218653) (lf 999876089399083020) (lf 139103322218653) (lf 139103322218653)) (lf 140203773386943)) (node (node (lf 1946378253) (lf 963877535526600768) (lf 1946378253) (lf 1946378253)) (node (lf 12953559225) (lf 974928) (lf 12953559225) (lf 12953559225)) (node (lf 59930162274341) (lf 129752707727386) (lf 59930162274341) (lf 59930162274341)) (lf 3326235)) (node (node (lf 125905424130181) (lf 131956428857440) (lf 125905424130181) (lf 125905424130181)) (node (lf 15906480325) (lf 7231754255613330292744) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735783) (lf 1153006175592775706) (lf 140203907735783) (lf 140203907735783)) (lf 3178845))) (node (node (node (lf 4630814725) (lf 131954482806808) (lf 4630814725) (lf 4630814725)) (node (lf 1482931) (lf 1135017067730141212) (lf 1482931) (lf 1482931)) (node (lf 16711950537) (lf 8781289767206029213708) (lf 16711950537) (lf 16711950537)) (node (lf 17114816731) (lf 8707863122861712195676) (lf 17114816731) (lf 17114816731))) (node (node (lf 7600842271574514024582) (lf 1116985075893731368) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 68723839311931) (lf 990890333439754248) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 9530114062) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926620958785)) (node (node (lf 120958896808090) (lf 116561655914580) (lf 120958896808090) (lf 120958896808090)) (node (lf 1459221259480481796) (lf 135800021450778) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 129754989428796) (lf 6912794663) (lf 6912794663)) (lf 3440943)) (node (node (lf 31338833158153) (lf 1144039662764933220) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731087) (lf 8707502788712033533960) (lf 7449731087) (lf 7449731087)) (node (lf 1007733) (lf 8707755005684329529380) (lf 1007733) (lf 1007733)) (lf 3309933))) (node (node (node (lf 4764917767) (lf 109964250284060) (lf 4764917767) (lf 4764917767)) (node (lf 1564857) (lf 1144024268192858158) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 7305604284502109274124) (lf 8255168603) (lf 8255168603)) (lf 114852675792889672658288700)) (node (node (lf 10671546515) (lf 109963243511860) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472885) (lf 846753699786547212) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329693) (lf 9445471634152094990350) (lf 70925010329693) (lf 70925010329693)) (lf 9482770504547611443392)) (node (node (lf 122608365592719) (lf 139651399532611) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486466157489772093634) (lf 1112497972765573188) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 14764703824) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 1351821) (lf 1144050657881211000) (lf 1351821) (lf 1351821)) (node (lf 14430150867) (lf 7305604282303086018568) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 7305793462074738245692) (lf 1859763) (lf 1859763)) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 123154967126112) (lf 155655) (lf 155655)) (node (lf 131403384938639) (lf 123158725263456) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 8781532959386884407304) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 8707854102468317904964) (lf 16443547861) (lf 16443547861))) (node (node (lf 7379454317793297612932) (lf 963857191004717086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543129) (lf 1144037464077221984) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 8117450174931155845132) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872513900345000124)) (node (node (lf 10404369013426366930962) (lf 1008908580441292858) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12819325087) (lf 1153019920293822476) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 9445723835731228196878) (lf 15772442787) (lf 15772442787)) (lf 3211535)) (node (node (lf 11208532131) (lf 1035945575126450262) (lf 11208532131) (lf 11208532131)) (node (lf 1679499) (lf 135805658841168) (lf 1679499) (lf 1679499)) (node (lf 139104396091621) (lf 8117414153830718210074) (lf 139104396091621) (lf 139104396091621)) (lf 3293521))) (node (node (node (lf 1335435) (lf 864774700667502616) (lf 1335435) (lf 1335435)) (node (lf 1974465) (lf 1144024266716463128) (lf 1974465) (lf 1974465)) (node (lf 15101255881) (lf 9445795890026731372552) (lf 15101255881) (lf 15101255881)) (node (lf 17249018041) (lf 9445732873716808532038) (lf 17249018041) (lf 17249018041))) (node (node (lf 1216014782356905990) (lf 109964250382376) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4094124059) (lf 1135043461646352504) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811344028) (lf 8191345237617185357836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445881518900173848766)) (node (node (lf 51129237069837) (lf 1026927930309902400) (lf 51129237069837) (lf 51129237069837)) (node (lf 1597507) (lf 15838576691) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 107763145932836) (lf 130307497435301) (lf 130307497435301)) (lf 3178789)) (node (node (lf 3154452519) (lf 1117015865977405536) (lf 3154452519) (lf 3154452519)) (node (lf 15906480269) (lf 8707493781512778776584) (lf 15906480269) (lf 15906480269)) (node (lf 131407411994799) (lf 7231970443788607258660) (lf 131407411994799) (lf 131407411994799)) (lf 3342685))) (node (node (node (lf 11074117765) (lf 1135014318682636312) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 1117024659453181980) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227720) (lf 103363488743436) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9372081034554964132026) (lf 9445795936206219739228) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 9731940489) (lf 1144006673658003496) (lf 9731940489) (lf 9731940489)) (node (lf 68723839311925) (lf 1071955126732570632) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658223678075989245982) (lf 130851414065166) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 141304359002361)) (node (node (lf 1302559) (lf 123158725681248) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1112496871106445348) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143297191) (lf 13153992772) (lf 131407143297191) (lf 131407143297191)) (lf 3506485)) (node (node (lf 11342766245) (lf 1135033563021803622) (lf 11342766245) (lf 11342766245)) (node (lf 16040845519) (lf 90169080578056) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 999889283538616356) (lf 2056437) (lf 2056437)) (lf 3309935))) (node (node (node (lf 13355786375) (lf 1008892087766876188) (lf 13355786375) (lf 13355786375)) (node (lf 1564851) (lf 1080969476167958586) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 8707556834106585333772) (lf 14832853203) (lf 14832853203)) (lf 141304224768237)) (node (node (lf 14429642887) (lf 1008913530995081268) (lf 14429642887) (lf 14429642887)) (node (lf 12685058205) (lf 891789696731340812) (lf 12685058205) (lf 12685058205)) (node (lf 8657838175) (lf 7305793436785970806798) (lf 8657838175) (lf 8657838175)) (lf 3318163)) (node (node (lf 999903581552459918) (lf 1008922874092453972) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8486466157489704943750) (lf 999906881429028932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909419) (lf 17180917840) (lf 909419) (lf 909419)) (lf 3293509)) (node (node (lf 1941645) (lf 711654512695427100) (lf 1941645) (lf 1941645)) (node (lf 14430134419) (lf 8707556831907562078216) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 8707854098070271393852) (lf 8389599349) (lf 8389599349)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 16107307147) (lf 548883) (lf 548883)) (node (lf 1581231) (lf 136352864796792) (lf 1581231) (lf 1581231)) (node (lf 14967038163) (lf 8191246156226359771144) (lf 14967038163) (lf 14967038163)) (node (lf 1040503) (lf 8781713136357328388164) (lf 1040503) (lf 1040503))) (node (node (lf 1171595) (lf 131954482855966) (lf 1171595) (lf 1171595)) (node (lf 12953526453) (lf 1144040762612105318) (lf 12953526453) (lf 12953526453)) (node (lf 123709890978005) (lf 9445615748240659480588) (lf 123709890978005) (lf 123709890978005)) (lf 2089087)) (node (node (lf 120407194837147) (lf 131953878720570) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325151) (lf 12013830180) (lf 17114325151) (lf 17114325151)) (node (lf 6778806309) (lf 9445795893325266255886) (lf 6778806309) (lf 6778806309)) (lf 3326223)) (node (node (lf 55528894308389) (lf 1135024763170685014) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695883) (lf 1062971569863491678) (lf 1695883) (lf 1695883)) (node (lf 9298240007368016167116) (lf 8191237158922709663770) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490133))) (node (node (node (lf 1597603) (lf 954846693215076376) (lf 1597603) (lf 1597603)) (node (lf 16174620817) (lf 1080956280014962716) (lf 16174620817) (lf 16174620817)) (node (lf 14430052505) (lf 6051171644292049518604) (lf 14430052505) (lf 14430052505)) (node (lf 8389615723) (lf 1071977664975962192) (lf 8389615723) (lf 8389615723))) (node (node (lf 87420906365063) (lf 963877533915988008) (lf 87420906365063) (lf 87420906365063)) (node (lf 138001528610971) (lf 1112466082901360648) (lf 138001528610971) (lf 138001528610971)) (node (lf 1826911) (lf 8707863078881247084556) (lf 1826911) (lf 1826911)) (lf 70927023841377)) (node (node (lf 6241624093) (lf 131954483134528) (lf 6241624093) (lf 6241624093)) (node (lf 811075) (lf 15973376110) (lf 811075) (lf 811075)) (node (lf 1062975421309026468) (lf 122056797306916) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326245)) (node (node (lf 11342766215) (lf 1144037463741677664) (lf 11342766215) (lf 11342766215)) (node (lf 6376005711) (lf 5682236760618164142088) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 882795692287361060) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3318163))) (node (node (node (lf 1105927) (lf 878288799225069596) (lf 1105927) (lf 1105927)) (node (lf 11363716797751741530148) (lf 1144046257351671838) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867253129368) (lf 120955675049996) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 68727732019293)) (node (node (lf 14161240211) (lf 1008913530592428078) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187765) (lf 639588120886624268) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612319) (lf 693632413309550606) (lf 140202699612319) (lf 140202699612319)) (lf 141304224751857)) (node (node (lf 4228112399) (lf 126457260564582) (lf 4228112399) (lf 4228112399)) (node (lf 8412670170696942895236) (lf 1112519960850972708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 130855037943876) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424567)) (node (node (lf 12416524425) (lf 136355549569144) (lf 12416524425) (lf 12416524425)) (node (lf 184724396580942) (lf 9127460872) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 8191345250811324891172) (lf 2056439) (lf 2056439)) (lf 3391859))) (node (node (node (lf 13355901063) (lf 1116978478823964700) (lf 13355901063) (lf 13355901063)) (node (lf 1564823) (lf 131954818678848) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 7305649320498383061004) (lf 16846151899) (lf 16846151899)) (lf 139105067049149)) (node (node (lf 3825410057) (lf 131953476067380) (lf 3825410057) (lf 3825410057)) (node (lf 9298023808194401697948) (lf 135799081926668) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838161) (lf 8707745986390446866446) (lf 8657838161) (lf 8657838161)) (lf 3383707)) (node (node (lf 4362330141) (lf 1035944475614822484) (lf 4362330141) (lf 4362330141)) (node (lf 13490495625) (lf 1112519962998456388) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 129757271130206) (lf 16846266603) (lf 16846266603)) (lf 3227975)) (node (node (lf 15906349197) (lf 1035913685866692636) (lf 15906349197) (lf 15906349197)) (node (lf 51132995625029) (lf 8191093033839028895752) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 9445795918614033694780) (lf 8389566549) (lf 8389566549)) (lf 85771571781660)))) (node (node (node (node (lf 1138821) (lf 138548129915004) (lf 1138821) (lf 1138821)) (node (lf 16174669993) (lf 1035953268285292644) (lf 16174669993) (lf 16174669993)) (node (lf 14967038103) (lf 999873890375827464) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 1071965570347958342) (lf 2089207) (lf 2089207))) (node (node (lf 17985282052) (lf 1144001176099864606) (lf 17985282052) (lf 17985282052)) (node (lf 12953526441) (lf 1144052857240010876) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928845) (lf 8707754992490189996044) (lf 123709890928845) (lf 123709890928845)) (lf 141304358887647)) (node (node (lf 8043618172539944263818) (lf 109964250579008) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8657575997) (lf 16577495108) (lf 8657575997) (lf 8657575997)) (node (lf 7315693605) (lf 108861986488346) (lf 7315693605) (lf 7315693605)) (lf 3162395)) (node (node (lf 125905424130211) (lf 1026943869671735392) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794187) (lf 76974940848136) (lf 1794187) (lf 1794187)) (node (lf 13503516619794991923246) (lf 990876586591518746) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3490135))) (node (node (node (lf 2483101701) (lf 1026927927625547800) (lf 2483101701) (lf 2483101701)) (node (lf 434227) (lf 8264979100320919928860) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 639588118269378572) (lf 15101239449) (lf 15101239449)) (node (lf 16980599019) (lf 1153043558988234832) (lf 16980599019) (lf 16980599019))) (node (node (lf 6420178585566483398790) (lf 1026927928699289640) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1126003273486450842) (lf 806229004821676040) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 90169483231246) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969)) (node (node (lf 121508719730843) (lf 1135014321366990912) (lf 121508719730843) (lf 121508719730843)) (node (lf 1859779) (lf 882803943590625306) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 108864268189756) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 15503515783) (lf 1117018065000661092) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 7305550239107557474312) (lf 7449731143) (lf 7449731143)) (node (lf 16175194349) (lf 9445615761434799013924) (lf 16175194349) (lf 16175194349)) (lf 3178861))) (node (node (node (lf 4764803079) (lf 878304192388087836) (lf 4764803079) (lf 4764803079)) (node (lf 1098979476296319140) (lf 1080987067146305576) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869907) (lf 140746884644876) (lf 6241869907) (lf 6241869907)) (lf 70926889492541)) (node (node (lf 5838675991) (lf 1116999921649516590) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 738667308125552652) (lf 16980091067) (lf 16980091067)) (node (lf 9371954918371161129118) (lf 738668409583337486) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506747171700960)) (node (node (lf 87421577519247) (lf 136352865214584) (lf 87421577519247) (lf 87421577519247)) (node (lf 12027664488512300269574) (lf 999902483382517820) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121016361) (lf 122059079008326) (lf 8121016361) (lf 8121016361)) (lf 3195197)) (node (node (lf 163834346553390) (lf 139654084452478) (lf 163834346553390) (lf 163834346553390)) (node (lf 22549364817) (lf 130851011411976) (lf 22549364817) (lf 22549364817)) (node (lf 2056419) (lf 8707863092075386617892) (lf 2056419) (lf 2056419)) (lf 3408249))) (node (node (node (lf 1188972292462395396) (lf 1144000076588236828) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2023575) (lf 9150593972437638709312) (lf 2023575) (lf 2023575)) (node (lf 9224371956933029675162) (lf 8781388846397831544844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224653533)) (node (node (lf 101165338640520) (lf 1135006071473012788) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341791) (lf 1112510063635562508) (lf 4228341791) (lf 4228341791)) (node (lf 17248821469) (lf 8117459183229922230286) (lf 17248821469) (lf 17248821469)) (lf 3326217)) (node (node (lf 6510092319) (lf 1135023663659057236) (lf 6510092319) (lf 6510092319)) (node (lf 745539) (lf 990900781685899334) (lf 745539) (lf 745539)) (node (lf 68726792478821) (lf 140753461313646) (lf 68726792478821) (lf 68726792478821)) (lf 3244363)) (node (node (lf 7449468943) (lf 1008893187614048286) (lf 7449468943) (lf 7449468943)) (node (lf 1531287650685304900) (lf 7305757404690416893960) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7852433461) (lf 8707755023276515573828) (lf 7852433461) (lf 7852433461)) (lf 92368641548328))))) (node (node (node (node (node (lf 155653) (lf 107215269789760) (lf 155653) (lf 155653)) (node (lf 12819226767) (lf 131953878761530) (lf 12819226767) (lf 12819226767)) (node (lf 14832804037) (lf 8117450172732132589576) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 1062957271447371844) (lf 16980549861) (lf 16980549861))) (node (node (lf 6198790635083801870468) (lf 878307491057238046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825639449) (lf 1144030867007455316) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 8781496932788888633356) (lf 53332555767837) (lf 53332555767837)) (lf 139104127525053)) (node (node (lf 10404224882845128286226) (lf 109963646165050) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953575583) (lf 1062926485860220940) (lf 12953575583) (lf 12953575583)) (node (lf 15772459235) (lf 8191345238716696985614) (lf 15772459235) (lf 15772459235)) (lf 3293453)) (node (node (lf 1297089471254331416) (lf 1008923977362178134) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1679555) (lf 1112519963132674118) (lf 1679555) (lf 1679555)) (node (lf 200119438647396) (lf 8117306067439661121562) (lf 200119438647396) (lf 200119438647396)) (lf 3211601))) (node (node (node (lf 1335431) (lf 756688309610414104) (lf 1335431) (lf 1335431)) (node (lf 1384593) (lf 136355549151352) (lf 1384593) (lf 1384593)) (node (lf 15101255893) (lf 8707863076682223829000) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259515448) (lf 9445723866517553774662) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7526974222789667537028) (lf 864783496760524840) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622809) (lf 1080990369707769956) (lf 16711622809) (lf 16711622809)) (node (lf 139103053717661) (lf 1062926485121794060) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099734106334)) (node (node (lf 4093878299) (lf 1008911878976176192) (lf 4093878299) (lf 4093878299)) (node (lf 17248559293) (lf 2023504) (lf 17248559293) (lf 17248559293)) (node (lf 130307497681093) (lf 130852219371546) (lf 130307497681093) (lf 130307497681093)) (lf 3178785)) (node (node (lf 15369412773) (lf 131956428505155) (lf 15369412773) (lf 15369412773)) (node (lf 13758931085) (lf 7305541231908302716936) (lf 13758931085) (lf 13758931085)) (node (lf 132507192058031) (lf 8191345245313766752282) (lf 132507192058031) (lf 132507192058031)) (lf 3195229))) (node (node (node (lf 9463472261) (lf 1116976279800709144) (lf 9463472261) (lf 9463472261)) (node (lf 1532083) (lf 1144024266984898588) (lf 1532083) (lf 1532083)) (node (lf 15101141145) (lf 9445372553860781031436) (lf 15101141145) (lf 15101141145)) (node (lf 17114816699) (lf 8781650099156684619868) (lf 17114816699) (lf 17114816699))) (node (node (lf 79724190736521) (lf 1116999921246863400) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064504349) (lf 999897532694511624) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664186910) (lf 120955809267726) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 14167680482238421467232)) (node (node (lf 990895282651873420) (lf 117661167083606) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940565910645915652) (lf 990890334647713818) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526599) (lf 130854501072956) (lf 131407143526599) (lf 131407143526599)) (lf 3375413)) (node (node (lf 2751766537) (lf 131956831969382) (lf 2751766537) (lf 2751766537)) (node (lf 14966972615) (lf 8781289765007005958152) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 8781541981979301953572) (lf 1007699) (lf 1007699)) (lf 3342701))) (node (node (node (lf 9597689991) (lf 954848892238331932) (lf 9597689991) (lf 9597689991)) (node (lf 1515687) (lf 1080969475765305396) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 693631313797922828) (lf 6376087579) (lf 6376087579)) (lf 114852675792889672121417788)) (node (node (lf 14429642899) (lf 109964250480692) (lf 14429642899) (lf 14429642899)) (node (lf 12953559197) (lf 846775145632071692) (lf 12953559197) (lf 12953559197)) (node (lf 6510338141) (lf 7231970431693979353102) (lf 6510338141) (lf 6510338141)) (lf 9482761497348356702400)) (node (node (lf 855771350710796430) (lf 139651400097918) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7896134315035445444742) (lf 107764152664132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 14898937936) (lf 7449976939) (lf 7449976939)) (lf 3178821)) (node (node (lf 1941669) (lf 1144052853146370172) (lf 1941669) (lf 1941669)) (node (lf 14698586323) (lf 693629114774667272) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 8117450201319434911804) (lf 1728691) (lf 1728691)) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 123158389719136) (lf 286727) (lf 286727)) (node (lf 131404458745999) (lf 125357748519012) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 9445615746041636225032) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8781641078763290329156) (lf 16443547829) (lf 16443547829))) (node (node (lf 7379454317793767399558) (lf 1008913529518686238) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8120705081) (lf 131956697792612) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 8191237151226128269324) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445872513899808129212)) (node (node (lf 10404369013426501148690) (lf 1008913531397734458) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 17114325179) (lf 12013649934) (lf 17114325179) (lf 17114325179)) (node (lf 8634112179769926238370) (lf 8707863079980758712334) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244303)) (node (node (lf 15235063971) (lf 131955757768790) (lf 15235063971) (lf 15235063971)) (node (lf 1695939) (lf 140754065293392) (lf 1695939) (lf 1695939)) (node (lf 16175177957) (lf 7305793443383040573466) (lf 16175177957) (lf 16175177957)) (lf 3342673))) (node (node (node (lf 1597579) (lf 878307490654584856) (lf 1597579) (lf 1597579)) (node (lf 1974417) (lf 6862900449926877265948) (lf 1974417) (lf 1974417)) (node (lf 16711950551) (lf 9445804897225986129928) (lf 16711950551) (lf 16711950551)) (node (lf 1153058410315284664) (lf 8781713137456840015942) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1216014783430647814) (lf 954855489308098600) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4228341787) (lf 1144050660901109880) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976811278492) (lf 8707854071681992327180) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9408965512754617893054)) (node (node (lf 51131384569883) (lf 1035933476740448320) (lf 51131384569883) (lf 51131384569883)) (node (lf 565315) (lf 15839158380) (lf 565315) (lf 565315)) (node (lf 134705543946405) (lf 108862657576996) (lf 134705543946405) (lf 134705543946405)) (lf 3195173)) (node (node (lf 6912548903) (lf 1135030260728823904) (lf 6912548903) (lf 6912548903)) (node (lf 1062970472097415308) (lf 8781280757807751200776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762366017742) (lf 7305757420083579682852) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162463))) (node (node (node (lf 13221601413) (lf 1143997877564981272) (lf 13221601413) (lf 13221601413)) (node (lf 33538930286629) (lf 8264979101420431556638) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008923978503880856) (lf 107761535320076) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072701) (lf 8781713150650979549278) (lf 2072701) (lf 2072701))) (node (node (lf 79724123619464) (lf 1144021519011135528) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723839311901) (lf 1153019920025387016) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025195679) (lf 6051225688587089690638) (lf 123710025195679) (lf 123710025195679)) (lf 141304359002353)) (node (node (lf 2080595983) (lf 125357748478052) (lf 2080595983) (lf 2080595983)) (node (lf 8412670172896167502018) (lf 891811143516471332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846534) (lf 120959433146436) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3522869)) (node (node (lf 11342766217) (lf 1144040758518464614) (lf 11342766217) (lf 11342766217)) (node (lf 14966972559) (lf 103363220307976) (lf 14966972559) (lf 14966972559)) (node (lf 2007267) (lf 1062939679261327396) (lf 2007267) (lf 2007267)) (lf 3342703))) (node (node (node (lf 10134610055) (lf 1008913529384468508) (lf 10134610055) (lf 10134610055)) (node (lf 1466535) (lf 131954818629690) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 9445426597056309575692) (lf 16846135515) (lf 16846135515)) (lf 141304224768221)) (node (node (lf 7895918115861830975622) (lf 1026919680415924276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091061) (lf 891811141905858572) (lf 16980091061) (lf 16980091061)) (node (lf 70925010313297) (lf 882783597659455502) (lf 70925010313297) (lf 70925010313297)) (lf 3416479)) (node (node (lf 999903581552427150) (lf 1008922877850550356) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13490512069) (lf 1112511166905303108) (lf 13490512069) (lf 13490512069)) (node (lf 1007723) (lf 122060555403356) (lf 1007723) (lf 1007723)) (lf 3342661)) (node (node (lf 12684927117) (lf 756690508969213980) (lf 12684927117) (lf 12684927117)) (node (lf 14698569875) (lf 8781343808202534502408) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8781641074365243818044) (lf 8121131093) (lf 8121131093)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 16107724944) (lf 548899) (lf 548899)) (node (lf 1433745) (lf 138551888052348) (lf 1433745) (lf 1433745)) (node (lf 14430134471) (lf 8707754990291166740488) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 990900775847329862) (lf 974951) (lf 974951))) (node (node (lf 1269899) (lf 1116979578335592478) (lf 1269899) (lf 1269899)) (node (lf 12416622761) (lf 136355549610104) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218715) (lf 891789697402585100) (lf 139103322218715) (lf 139103322218715)) (lf 70927023726687)) (node (node (lf 120407194820755) (lf 131954483085370) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581121) (lf 16577232932) (lf 1581121) (lf 1581121)) (node (lf 59930162520101) (lf 90170288537626) (lf 59930162520101) (lf 59930162520101)) (lf 3375385)) (node (node (lf 10773132748219717271556) (lf 1135024766928781398) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1794243) (lf 1071986465699643500) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 891797393983979546) (lf 1957999) (lf 1957999)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 963853892469833752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817425) (lf 8264952078723155656732) (lf 16174817425) (lf 16174817425)) (node (lf 16711868569) (lf 6936615359831718608908) (lf 16711868569) (lf 16711868569)) (node (lf 8389615707) (lf 1153042459476590672) (lf 8389615707) (lf 8389615707))) (node (node (lf 96217938927759) (lf 1008898684836642856) (lf 96217938927759) (lf 96217938927759)) (node (lf 855787295844221082) (lf 1112467182413004808) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 8781650055176219508748) (lf 53332690034775) (lf 53332690034775)) (lf 70927023841345)) (node (node (lf 51131384569869) (lf 1116998270033264704) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 17181335680) (lf 1614019) (lf 1614019)) (node (lf 1099004218327990436) (lf 129753378816036) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457321)) (node (node (lf 15503532199) (lf 1035953271707844708) (lf 15503532199) (lf 15503532199)) (node (lf 7449747535) (lf 6051171642093026263048) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 8117450188125295378468) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342687))) (node (node (node (lf 1006706695) (lf 810733704162213916) (lf 1006706695) (lf 1006706695)) (node (lf 846777897163571364) (lf 8265006128515753967656) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1117015867118911640) (lf 122055186694156) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 68727731888189)) (node (node (lf 945853788618670227) (lf 1035923581135798318) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139101174472891) (lf 1112467182681440268) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 6936714440123032567822) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751809)) (node (node (lf 6375596047) (lf 16107765899) (lf 6375596047) (lf 6375596047)) (node (lf 8412670172895966150788) (lf 882808893070671932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 140750642741316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506487)) (node (node (lf 828755251310133384) (lf 138554572365948) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 22549241934) (lf 120955406614536) (lf 22549241934) (lf 22549241934)) (node (lf 2023651) (lf 8707854084876131860516) (lf 2023651) (lf 2023651)) (lf 3506547))) (node (node (node (lf 13356032135) (lf 1116999920441557020) (lf 13356032135) (lf 13356032135)) (node (lf 2023615) (lf 1144024269400817728) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 738667310071709708) (lf 14967070875) (lf 14967070875)) (lf 141304224719085)) (node (node (lf 1261038683667218440) (lf 131954483036212) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362592315) (lf 990868890009886732) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 8781532962685419290638) (lf 15101321437) (lf 15101321437)) (lf 3178761)) (node (node (lf 6509813789) (lf 131955623551060) (lf 6509813789) (lf 6509813789)) (node (lf 110514207752328) (lf 1153029268759904324) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943843) (lf 130856782774366) (lf 16040943843) (lf 16040943843)) (lf 3293511)) (node (node (lf 129754989887628) (lf 1134992877669023772) (lf 129754989887628) (lf 129754989887628)) (node (lf 64327672045637) (lf 8707601867903835865096) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566517) (lf 891820483728162884) (lf 8389566517) (lf 8389566517)) (lf 107212853870620)))) (node (node (node (node (lf 1204357) (lf 138551552508028) (lf 1204357) (lf 1204357)) (node (lf 12953444497) (lf 131956697333860) (lf 12953444497) (lf 12953444497)) (node (lf 14430036119) (lf 1062924286098538504) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 1153030364848586822) (lf 2023655) (lf 2023655))) (node (node (lf 17985404941) (lf 783718703467708456) (lf 17985404941) (lf 17985404941)) (node (lf 12953526425) (lf 1080987070233313366) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 8781541968785162420236) (lf 139103322218709) (lf 139103322218709)) (lf 141304358887615)) (node (node (lf 8043618171440365453450) (lf 954868683447631936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8657575993) (lf 13289021510) (lf 8657575993) (lf 8657575993)) (node (lf 7852564549) (lf 10335420442) (lf 7852564549) (lf 7852564549)) (lf 3195163)) (node (node (lf 12148088997) (lf 1026943873429831776) (lf 12148088997) (lf 12148088997)) (node (lf 1925259) (lf 5682227753418909384712) (lf 1925259) (lf 1925259)) (node (lf 13503584176538449985582) (lf 999883785980477466) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539287))) (node (node (node (lf 4630585349) (lf 1035911486507892760) (lf 4630585349) (lf 4630585349)) (node (lf 483379) (lf 9298023790048298139676) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 8117206980551277395980) (lf 16711852233) (lf 16711852233)) (node (lf 16980599003) (lf 1071986461069115472) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600770206283894702214) (lf 1035920282600914984) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1126004372998078618) (lf 846775145363636232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451415) (lf 103363622961166) (lf 69825364451415) (lf 69825364451415)) (lf 70926889590881)) (node (node (lf 121508719730829) (lf 1144019867797536832) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 1112496870435356698) (lf 1613893) (lf 1613893)) (node (lf 7449927779) (lf 12617121852) (lf 7449927779) (lf 7449927779)) (lf 3260715)) (node (node (lf 8486285992611741450374) (lf 1135032459752079460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181903) (lf 639585919246123016) (lf 5302181903) (lf 5302181903)) (node (lf 17248952559) (lf 891802891542118436) (lf 17248952559) (lf 17248952559)) (lf 3195245))) (node (node (node (lf 1543626759) (lf 864776899690758172) (lf 1543626759) (lf 1543626759)) (node (lf 1098981675319574692) (lf 1080989266169593896) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8255152219) (lf 6051225687487578062860) (lf 8255152219) (lf 8255152219)) (lf 70926889361469)) (node (node (lf 5838725143) (lf 1135014320159031342) (lf 5838725143) (lf 5838725143)) (node (lf 139100906021021) (lf 806234502648332300) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371950412022486253726) (lf 8117306060842591354894) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506747171700928)) (node (node (lf 105014032031887) (lf 138551888011388) (lf 105014032031887) (lf 105014032031887)) (node (lf 12027736546106338197510) (lf 891820483057057843) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8120999977) (lf 129755660517446) (lf 8120999977) (lf 8120999977)) (lf 3309885)) (node (node (lf 163834346553378) (lf 1135043454868357240) (lf 163834346553378) (lf 163834346553378)) (node (lf 5839167571) (lf 6051225685288554807304) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 8781650068370359042084) (lf 2056403) (lf 2056403)) (lf 3449251))) (node (node (node (lf 110512261111941) (lf 1144021518205829148) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361316282518) (lf 9298167925027583557696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 9445471633052583362572) (lf 1810525) (lf 1810525)) (lf 141304224653501)) (node (node (lf 1269787) (lf 1144013270727770164) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 999876089398845452) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668572) (lf 8191246159524894654478) (lf 140752589668572) (lf 140752589668572)) (lf 3178765)) (node (node (lf 4362313753) (lf 1135023667417153620) (lf 4362313753) (lf 4362313753)) (node (lf 876611) (lf 1112510067527876678) (lf 876611) (lf 876611)) (node (lf 1639378441399517284) (lf 6936714446720102334490) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260747)) (node (node (lf 61027123585039) (lf 1026907586123563038) (lf 61027123585039) (lf 61027123585039)) (node (lf 1531287651155091524) (lf 8117414143935113560072) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16980582645) (lf 8781541999571487998020) (lf 16980582645) (lf 16980582645)) (lf 107213659177000))))) (node (node (node (node (node (lf 286725) (lf 13422952587) (lf 286725) (lf 286725)) (node (lf 16040583343) (lf 109964048859200) (lf 16040583343) (lf 16040583343)) (node (lf 16443482325) (lf 8191237149027105013768) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 1071964470836330564) (lf 16980549845) (lf 16980549845))) (node (node (lf 7379382255801213173892) (lf 109961767116830) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8120639541) (lf 1144031966519083094) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 7305793435686459179020) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131228)) (node (node (lf 10404368998033204142098) (lf 109964250529850) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17114341567) (lf 1071955127001006092) (lf 17114341567) (lf 17114341567)) (node (lf 15772475619) (lf 8707854072781503954958) (lf 15772475619) (lf 15772475619)) (lf 3326221)) (node (node (lf 1297089473536049180) (lf 1026938372113596502) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1794253) (lf 129754385449040) (lf 1794253) (lf 1794253)) (node (lf 139104396091627) (lf 8191093043734633545754) (lf 139104396091627) (lf 139104396091627)) (lf 3244369))) (node (node (node (lf 1597575) (lf 878294296514854936) (lf 1597575) (lf 1597575)) (node (lf 1974441) (lf 139654084034686) (lf 1974441) (lf 1974441)) (node (lf 16711868629) (lf 8781650052977196253192) (lf 16711868629) (lf 16711868629)) (node (lf 17249018101) (lf 8707863110767084290118) (lf 17249018101) (lf 17249018101))) (node (node (lf 1171471) (lf 878307491728326696) (lf 1171471) (lf 1171471)) (node (lf 9150449853405299277976) (lf 1117024664285020260) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344076) (lf 1071933684510752780) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445881521099734106302)) (node (node (lf 6241361947) (lf 1008913531800387648) (lf 6241361947) (lf 6241361947)) (node (lf 17248559289) (lf 14765416540) (lf 17248559289) (lf 17248559289)) (node (lf 125909316706469) (lf 140747824168986) (lf 125909316706469) (lf 125909316706469)) (lf 3277089)) (node (node (lf 8412526037914533249156) (lf 131956429316192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906611405) (lf 8117197971152999383048) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 8707854079378573721626) (lf 140203907735727) (lf 140203907735727)) (lf 3277149))) (node (node (node (lf 11074084997) (lf 1116999920173121560) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 9298167905236374257692) (lf 1466531) (lf 1466531)) (node (lf 16711950489) (lf 84671790792716) (lf 16711950489) (lf 16711950489)) (node (lf 16846250171) (lf 9445732885811436437596) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956877) (lf 1134999474403246120) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 1062947927477813256) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 122055320911886) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14167680482238421270592)) (node (node (lf 990895282651873420) (lf 117661167542358) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111747322053) (lf 999897533902471194) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 140750105870396) (lf 131407143526567) (lf 131407143526567)) (lf 3391797)) (node (node (lf 3825541129) (lf 1117019164512288870) (lf 3825541129) (lf 3825541129)) (node (lf 16040714439) (lf 9445372551661757775880) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 9445624768634053771300) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3211631))) (node (node (node (lf 10134560903) (lf 954870333855924252) (lf 10134560903) (lf 10134560903)) (node (lf 1515671) (lf 1026930678283665460) (lf 1515671) (lf 1515671)) (node (lf 104576584825608357357961242) (lf 8117261023746805940236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852565098911132447113276)) (node (node (lf 10671546503) (lf 963869285632622644) (lf 10671546503) (lf 10671546503)) (node (lf 16980123837) (lf 882803942651101196) (lf 16980123837) (lf 16980123837)) (node (lf 70925010329681) (lf 7305757407988951777294) (lf 70925010329681) (lf 70925010329681)) (lf 3162371)) (node (node (lf 999886538786652302) (lf 963886877818667092) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486430125394151096454) (lf 107760126132292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 15838576720) (lf 8255283307) (lf 8255283307)) (lf 3195205)) (node (node (lf 1548429) (lf 1144052856904466556) (lf 1548429) (lf 1548429)) (node (lf 14295916691) (lf 8117261021547782684680) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 9445615774628938547260) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 125357412974692) (lf 548871) (lf 548871)) (node (lf 1071961176664227982) (lf 126457260146790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 891787498379329544) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 9445723865418042146884) (lf 16443416757) (lf 16443416757))) (node (node (lf 7379454317793767399556) (lf 1035914785042776094) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8120639529) (lf 1144039663100477540) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 8707745985290935238668) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9335178535360133824700)) (node (node (lf 87421711769747) (lf 1035930178205564986) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819226783) (lf 98415820800014) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 8781650056275731136526) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 1017911383462019235) (lf 131955758227542) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794255) (lf 999920075568562268) (lf 1794255) (lf 1794255)) (node (lf 16980517101) (lf 882790194729222170) (lf 16980517101) (lf 16980517101)) (lf 3375445))) (node (node (node (lf 1335443) (lf 109961364463640) (lf 1335443) (lf 1335443)) (node (lf 12953395345) (lf 8264852999531353325596) (lf 12953395345) (lf 12953395345)) (node (lf 15101255833) (lf 78074720927756) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 9445795924111591833670) (lf 2056315) (lf 2056315))) (node (node (lf 1216014783430770703) (lf 954870334661230632) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 94905178124558541550665754) (lf 1144052859924365436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 8781641047976964751372) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2105473)) (node (node (lf 4093878285) (lf 1035935129564659776) (lf 4093878285) (lf 4093878285)) (node (lf 581699) (lf 15838666860) (lf 581699) (lf 581699)) (node (lf 1099008066820260036) (lf 11006509092) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227941)) (node (node (lf 6912598055) (lf 1135030264486920288) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 9445363544462503018504) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017710) (lf 8117414159328276348964) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211615))) (node (node (node (lf 13221798021) (lf 1144021517937393688) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 1080969474288910366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253227672) (lf 108861046964236) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889607277) (lf 9445804944504986124382) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1812127763) (lf 878307492130979886) (lf 1812127763) (lf 1812127763)) (node (lf 68723570810909) (lf 639588116323221516) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 6936669404126758780942) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002337)) (node (node (lf 6375596059) (lf 125357748936804) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 1112497970618089508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 122058944790596) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359031)) (node (node (lf 12416524453) (lf 1144040762276560998) (lf 12416524453) (lf 12416524453)) (node (lf 16040714383) (lf 107761266884616) (lf 16040714383) (lf 16040714383)) (node (lf 2007251) (lf 1071946878650286116) (lf 2007251) (lf 2007251)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 131951865454620) (lf 11208351879) (lf 11208351879)) (node (lf 1466519) (lf 1144024268998164538) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 6936714439023520940044) (lf 14832853147) (lf 14832853147)) (lf 141304224768189)) (node (node (lf 1253401) (lf 1035926879670681652) (lf 1253401) (lf 1253401)) (node (lf 139100905971869) (lf 891789700019830796) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510321745) (lf 8117450176030667472910) (lf 6510321745) (lf 6510321745)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 1026937272601968724) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 1112518863486812228) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 129757136912476) (lf 16040960235) (lf 16040960235)) (lf 3162439)) (node (node (lf 15906349221) (lf 837755302262030364) (lf 15906349221) (lf 15906349221)) (node (lf 8043744303020015894674) (lf 9445426594857286320136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 8707863105269526151228) (lf 8121131061) (lf 8121131061)) (lf 3309953)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349106659448) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1974447) (lf 139651399680126) (lf 1974447) (lf 1974447)) (node (lf 14430134423) (lf 8781541966586139164680) (lf 14430134423) (lf 14430134423)) (node (lf 974935) (lf 999907975236288582) (lf 974935) (lf 974935))) (node (node (lf 1155085) (lf 1134993976845107230) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 138554572865660) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766869) (lf 8117459182130410602508) (lf 139103053766869) (lf 139103053766869)) (lf 115457138711704186634747966)) (node (node (lf 6862900449933387776138) (lf 1144021520219095098) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8657575999) (lf 12617932860) (lf 8657575999) (lf 8657575999)) (node (lf 7852630117) (lf 103364428267546) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 10773348921001831055364) (lf 1144031962425442390) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1925315) (lf 1112519965682810988) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 8117459189826991996954) (lf 69826438324271) (lf 69826438324271)) (lf 3359063))) (node (node (node (lf 1089541) (lf 1008889888743620632) (lf 1089541) (lf 1089541)) (node (lf 1080969475363504272) (lf 1080962877084827676) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 15101239497) (lf 7231763265011608305676) (lf 15101239497) (lf 15101239497)) (node (lf 8389615675) (lf 1062971565098647632) (lf 8389615675) (lf 8389615675))) (node (node (lf 113810124972175) (lf 1008913530189774888) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126004373065261234) (lf 12013600776) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034719) (lf 8781713105571002810380) (lf 53332690034719) (lf 53332690034719)) (lf 70927023808609)) (node (node (lf 103914386186381) (lf 1116999922857476160) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 806234503587856410) (lf 1630403) (lf 1630403)) (node (lf 9003074083391570215076) (lf 130852890460196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162411)) (node (node (lf 15503515811) (lf 131956697292900) (lf 15503515811) (lf 15503515811)) (node (lf 5436465167) (lf 6936615357632695353352) (lf 5436465167) (lf 5436465167)) (node (lf 9372022478413690945710) (lf 8191237164420267802660) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3514795))) (node (node (node (lf 1543577607) (lf 878300893853155356) (lf 1543577607) (lf 1543577607)) (node (lf 9002857885867424759972) (lf 131954818482216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 129751768203276) (lf 1794139) (lf 1794139)) (lf 70926889558125)) (node (node (lf 1237015) (lf 131953073414190) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 12013633548) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 7231862345302922264590) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224686305)) (node (node (lf 52228882915343) (lf 16107765955) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 1112496872717058108) (lf 1630279) (lf 1630279)) (node (lf 8121016421) (lf 13288210502) (lf 8121016421) (lf 8121016421)) (lf 3522871)) (node (node (lf 163831125229602) (lf 138554572824700) (lf 163831125229602) (lf 163831125229602)) (node (lf 184724396580942) (lf 122054918258696) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023635) (lf 8781641061171104284708) (lf 2023635) (lf 2023635)) (lf 3539315))) (node (node (node (lf 1122313) (lf 1134992877333479452) (lf 1122313) (lf 1122313)) (node (lf 1368215) (lf 8412724209487914467392) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 8117306059743079727116) (lf 14698569883) (lf 14698569883)) (lf 141304224719069)) (node (node (lf 10268893321) (lf 1116991672963498036) (lf 10268893321) (lf 10268893321)) (node (lf 4362592303) (lf 990890333708189708) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490653) (lf 9445615749340171108366) (lf 141302345490653) (lf 141302345490653)) (lf 3211529)) (node (node (lf 4362330137) (lf 131955624009812) (lf 4362330137) (lf 4362330137)) (node (lf 745551) (lf 1153057307447263300) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 130857722298476) (lf 16846282987) (lf 16846282987)) (lf 3162443)) (node (node (lf 1433647) (lf 837756401773658142) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 8781388844198808289288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852564565) (lf 8117459212916736180292) (lf 7852564565) (lf 7852564565)) (lf 86871083409438)))) (node (node (node (node (lf 1597573) (lf 139647641542782) (lf 1597573) (lf 1597573)) (node (lf 16174817455) (lf 1135032460087623780) (lf 16174817455) (lf 16174817455)) (node (lf 122609976631495) (lf 8191345235418162102280) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 8191345269503022563398) (lf 2023639) (lf 2023639))) (node (node (lf 147336437276676) (lf 810740301231980584) (lf 147336437276676) (lf 147336437276676)) (node (lf 16711688377) (lf 1117024664016584800) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928797) (lf 9445624755439914237964) (lf 123709890928797) (lf 123709890928797)) (lf 140204578824415)) (node (node (lf 8043618172539877081226) (lf 954870336271843392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11806492703664705601592) (lf 655411) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 120956614574106) (lf 7852564517) (lf 7852564517)) (lf 3277083)) (node (node (lf 15369314469) (lf 1035951068926492768) (lf 15369314469) (lf 15369314469)) (node (lf 8634058124478226382986) (lf 6051162634893771505672) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503584176538181550126) (lf 1062934181703188506) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 1035935126880305176) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 1008916278163537948) (lf 417827) (lf 417827)) (node (lf 14295834777) (lf 8190993956846249820172) (lf 14295834777) (lf 14295834777)) (node (lf 16980598971) (lf 1153051255569743952) (lf 16980598971) (lf 16980598971))) (node (node (lf 7600842263877932630150) (lf 131952670761000) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548349) (lf 891811141637423112) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 107761669537806) (lf 52232909938719) (lf 52232909938719)) (lf 70926889590849)) (node (node (lf 103364630364300) (lf 1144021520621748288) (lf 103364630364300) (lf 103364630364300)) (node (lf 1459221260487139394) (lf 891811142845382682) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6913024071) (lf 120958896275516) (lf 6913024071) (lf 6913024071)) (lf 3309867)) (node (node (lf 1384489) (lf 1135032463510175844) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 8117206978352254140424) (lf 7449862223) (lf 7449862223)) (node (lf 17248952557) (lf 8117459195324550135844) (lf 17248952557) (lf 17248952557)) (lf 3244397))) (node (node (node (lf 2617368583) (lf 878307490923020316) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123072213014) (lf 1080990365681238056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 6936669403027247153164) (lf 6241869851) (lf 6241869851)) (lf 68727329366109)) (node (node (lf 10268893331) (lf 864790093830291508) (lf 10268893331) (lf 10268893331)) (node (lf 12953559221) (lf 738667312688955404) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 8191093037137563779086) (lf 1843297) (lf 1843297)) (lf 9482770506747171569856)) (node (node (lf 122606218076303) (lf 138551888470140) (lf 122606218076303) (lf 122606218076303)) (node (lf 12027736550504384708614) (lf 891820490371940420) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 197920146899044) (lf 130855172161606) (lf 197920146899044) (lf 197920146899044)) (lf 3350935)) (node (node (lf 1342130966965370914) (lf 1135043458626453624) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6107603027) (lf 6936669400828223897608) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 8781713118765142343716) (lf 2056371) (lf 2056371)) (lf 3506553))) (node (node (node (lf 92919001391241) (lf 756691608145297438) (lf 92919001391241) (lf 92919001391241)) (node (lf 1515577) (lf 1117024661869101120) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 7231970430594467725324) (lf 68725718605909) (lf 68725718605909)) (lf 141304224522429)) (node (node (lf 32437673631771) (lf 1144021519816441908) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 1112511163147206668) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 8707754993589701623822) (lf 6913040483) (lf 6913040483)) (lf 3195149)) (node (node (lf 6509797401) (lf 1144030862913814612) (lf 6509797401) (lf 6509797401)) (node (lf 876635) (lf 999907980940656710) (lf 876635) (lf 876635)) (node (lf 200118431989860) (lf 7231862351899992031258) (lf 200118431989860) (lf 200118431989860)) (lf 3293515)) (node (node (lf 11142328850567594819598) (lf 131951999713310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832804051) (lf 8781496930589865377800) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 9445624786226239815748) (lf 16712114405) (lf 16712114405)) (lf 107214464483380))))) (node (node (node (node (node (lf 548869) (lf 13423370384) (lf 548869) (lf 548869)) (node (lf 16040452239) (lf 131954281414720) (lf 16040452239) (lf 16040452239)) (node (lf 16443416773) (lf 8707745983091911983112) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 8191345268403510935620) (lf 16980549813) (lf 16980549813))) (node (node (lf 7379454313395251101828) (lf 954849991749959710) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543145) (lf 1035951073020133472) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 882782498147827724) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513900345131196)) (node (node (lf 10404369013426501156891) (lf 963872584167505978) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325103) (lf 1112519959240359948) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 8781641049076476379150) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 303139) (lf 1035945571368353878) (lf 303139) (lf 303139)) (node (lf 1925325) (lf 135805524607056) (lf 1925325) (lf 1925325)) (node (lf 16175177963) (lf 7231970438291049119770) (lf 16175177963) (lf 16175177963)) (lf 3260753))) (node (node (node (lf 1204363) (lf 810731505138958360) (lf 1204363) (lf 1204363)) (node (lf 1581201) (lf 9150395792063801491480) (lf 1581201) (lf 1581201)) (node (lf 14430150809) (lf 8781713103371979554824) (lf 14430150809) (lf 14430150809)) (node (lf 16712114361) (lf 8781650087062056714310) (lf 16712114361) (lf 16712114361))) (node (node (lf 1215997190170861574) (lf 109962438205480) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1531963) (lf 1117024664419237990) (lf 1531963) (lf 1531963)) (node (lf 8265136760400524181660) (lf 1152998479011381260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445881521099733975230)) (node (node (lf 33537051025421) (lf 1026926277485690944) (lf 33537051025421) (lf 33537051025421)) (node (lf 1153027620231151800) (lf 14899634270) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134706081079493) (lf 103365099356196) (lf 134706081079493) (lf 134706081079493)) (lf 3326241)) (node (node (lf 1368103) (lf 1117015862219309152) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 8190984947447971807240) (lf 14832738445) (lf 14832738445)) (node (lf 140203773485287) (lf 8781713113267584204826) (lf 140203773485287) (lf 140203773485287)) (lf 3293533))) (node (node (node (lf 13221568645) (lf 1134990678310223896) (lf 13221568645) (lf 13221568645)) (node (lf 1466515) (lf 1080989265364287516) (lf 1466515) (lf 1466515)) (node (lf 16711753881) (lf 90169349013516) (lf 16711753881) (lf 16711753881)) (node (lf 16846119099) (lf 8781713149551467921500) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956873) (lf 1135014319756378152) (lf 9731956873) (lf 9731956873)) (node (lf 35738221977629) (lf 1112518859460280328) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424395685918) (lf 129751902421006) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 14167680482238152835136)) (node (node (lf 120958896808076) (lf 123158725222496) (lf 120958896808076) (lf 120958896808076)) (node (lf 125907840344261) (lf 1062947928685772826) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008828350631) (lf 108864805060676) (lf 127008828350631) (lf 127008828350631)) (lf 3473717)) (node (node (lf 10920724715757726105608) (lf 1135033559263707238) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13893165199) (lf 84671522357256) (lf 13893165199) (lf 13893165199)) (node (lf 2023669) (lf 990882084149657636) (lf 2023669) (lf 2023669)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 963877533110681628) (lf 11208302727) (lf 11208302727)) (node (lf 2023609) (lf 1144024268595511348) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 8191048000041778364428) (lf 14967087323) (lf 14967087323)) (lf 114852675792886373586534460)) (node (node (lf 14429708439) (lf 1008905281906409524) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472861) (lf 1112496869495832588) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338129) (lf 8117414147233648443406) (lf 6510338129) (lf 6510338129)) (lf 3252619)) (node (node (lf 999903581552459926) (lf 963886881576763476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 135802840023108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893035) (lf 15972810832) (lf 893035) (lf 893035)) (lf 3227973)) (node (node (lf 1941693) (lf 109961364504600) (lf 1941693) (lf 1941693)) (node (lf 14698602707) (lf 8191047997842755108872) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 8117459208518689669180) (lf 2007157) (lf 2007157)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 126456924602470) (lf 286739) (lf 286739)) (node (lf 1433769) (lf 16107765904) (lf 1433769) (lf 1433769)) (node (lf 12618104419007622332438) (lf 8117459179931387346952) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 8781650085962545086532) (lf 991351) (lf 991351))) (node (node (lf 1155211) (lf 131951999672350) (lf 1155211) (lf 1155211)) (node (lf 8120639513) (lf 131956832010342) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441811996) (lf 8781532961585907662860) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872510601273245884)) (node (node (lf 102815008792731) (lf 1035935129162006586) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325167) (lf 12013748250) (lf 17114325167) (lf 17114325167)) (node (lf 6778806341) (lf 8781713106670514438158) (lf 6778806341) (lf 6778806341)) (lf 3293455)) (node (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 1925327) (lf 1112519964609069148) (lf 1925327) (lf 1925327)) (node (lf 16980484325) (lf 8117450182627737239578) (lf 16980484325) (lf 16980484325)) (lf 3391829))) (node (node (node (lf 1597587) (lf 109964250251288) (lf 1597587) (lf 1597587)) (node (lf 16174817449) (lf 8412426952121298173980) (lf 16174817449) (lf 16174817449)) (node (lf 16711868617) (lf 5682236762817187397644) (lf 16711868617) (lf 16711868617)) (node (lf 8523849851) (lf 1062970465587003472) (lf 8523849851) (lf 8523849851))) (node (node (lf 9961593105864873598982) (lf 963862688562855976) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 138001394393243) (lf 806221308240166920) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976408625308) (lf 9445723834631716569100) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023841401)) (node (node (lf 6241361933) (lf 131954281373760) (lf 6241361933) (lf 6241361933)) (node (lf 680003) (lf 16577822828) (lf 680003) (lf 680003)) (node (lf 1099008066820260004) (lf 120957285662756) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309861)) (node (node (lf 11342766243) (lf 1144037459983581280) (lf 11342766243) (lf 11342766243)) (node (lf 5436465223) (lf 78074452492296) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 7305793448880598712356) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277151))) (node (node (node (lf 882795696314450053) (lf 711654512359882780) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11363716799950966136882) (lf 1144024267119116318) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1117010369560772760) (lf 9395896332) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889607261)) (node (node (lf 10403111059) (lf 963865987097739310) (lf 10403111059) (lf 10403111059)) (node (lf 11658900736126696767516) (lf 806222408020246540) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 140202833862815) (lf 7231817309306648477710) (lf 140202833862815) (lf 140202833862815)) (lf 141304358772929)) (node (node (lf 2080563215) (lf 126457260105830) (lf 2080563215) (lf 2080563215)) (node (lf 8412634141899923931268) (lf 1112510065246175268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 129755526299716) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408183)) (node (node (lf 11342749833) (lf 136355549110392) (lf 11342749833) (lf 11342749833)) (node (lf 184724396580942) (lf 108860778528776) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007219) (lf 1153011673150914596) (lf 2007219) (lf 2007219)) (lf 3359091))) (node (node (node (lf 13355835527) (lf 131954482839580) (lf 13355835527) (lf 13355835527)) (node (lf 1564839) (lf 1026930679088971840) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 7231862344203410636812) (lf 14967070931) (lf 14967070931)) (lf 139105067180253)) (node (node (lf 1677910025) (lf 1035935128759353396) (lf 1677910025) (lf 1677910025)) (node (lf 16980091037) (lf 1112497969007476748) (lf 16980091037) (lf 16980091037)) (node (lf 8657838173) (lf 8191237152325639897102) (lf 8657838173) (lf 8657838173)) (lf 3547567)) (node (node (lf 2080612377) (lf 1035944471856726100) (lf 2080612377) (lf 2080612377)) (node (lf 13490512009) (lf 1071964475467087940) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 130856648556636) (lf 15906726115) (lf 15906726115)) (lf 3211591)) (node (node (lf 15906152589) (lf 109961632940060) (lf 15906152589) (lf 15906152589)) (node (lf 1744981) (lf 8117306057544056471560) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 8781713131959281877052) (lf 8389566565) (lf 8389566565)) (lf 107212585435160)))) (node (node (node (node (lf 1106053) (lf 136352529252472) (lf 1106053) (lf 1106053)) (node (lf 12953444521) (lf 1135030261064368224) (lf 12953444521) (lf 12953444521)) (node (lf 14967038151) (lf 990866690986868744) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 1062958370958999622) (lf 2040055) (lf 2040055))) (node (node (lf 147336437276676) (lf 1135014319085289502) (lf 147336437276676) (lf 147336437276676)) (node (lf 16711622837) (lf 139654084493438) (lf 16711622837) (lf 16711622837)) (node (lf 121510733455517) (lf 8191246158425383026700) (lf 121510733455517) (lf 121510733455517)) (lf 141304358985967)) (node (node (lf 8043492070650799079562) (lf 109964048818240) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575929) (lf 13154803780) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 107762474844186) (lf 7315693637) (lf 7315693637)) (lf 3490073)) (node (node (lf 10773348927598900822020) (lf 1144031966183538774) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1925339) (lf 5239505895649074839560) (lf 1925339) (lf 1925339)) (node (lf 13503584176538450182222) (lf 8707755000186771390490) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3408215))) (node (node (node (lf 872488965) (lf 1008913529116033048) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 900822190524940316) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 7305550241306580729868) (lf 16711950549) (lf 16711950549)) (node (lf 17114833147) (lf 1071978764487606352) (lf 17114833147) (lf 17114833147))) (node (node (lf 113811198828687) (lf 1026913083346157608) (lf 113811198828687) (lf 113811198828687)) (node (lf 9224227824150620029082) (lf 16577003528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 84671925010446) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808577)) (node (node (lf 121506572230797) (lf 1135012668542779456) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 846775146571595802) (lf 1728707) (lf 1728707)) (node (lf 1099008066820014244) (lf 107764756545596) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195179)) (node (node (lf 15503581351) (lf 131956697751652) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 7231763262812585050120) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363565) (lf 8781532974780047196196) (lf 141303419363565) (lf 141303419363565)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 837755301926486044) (lf 2617319431) (lf 2617319431)) (node (lf 1098981675520925874) (lf 1144024267790204968) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376104027) (lf 130851279847436) (lf 6376104027) (lf 6376104027)) (lf 70926889492573)) (node (node (lf 2080579607) (lf 131954482987054) (lf 2080579607) (lf 2080579607)) (node (lf 12685107357) (lf 16577036300) (lf 12685107357) (lf 12685107357)) (node (lf 8265145767599913156766) (lf 7305649321597894688782) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141303956250817)) (node (node (lf 52231030431771) (lf 136352864755832) (lf 52231030431771) (lf 52231030431771)) (node (lf 12027736550504854511682) (lf 891816092325429308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6913040425) (lf 120959567364166) (lf 6913040425) (lf 6913040425)) (lf 3522875)) (node (node (lf 163834346455074) (lf 139654083993726) (lf 163834346455074) (lf 163834346455074)) (node (lf 184724396580942) (lf 129751499767816) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023603) (lf 9445723847825856102436) (lf 2023603) (lf 2023603)) (lf 3252619))) (node (node (node (lf 1188963496369373188) (lf 1135014318951071772) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2023591) (lf 1080987068756918336) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 8191093036038052151308) (lf 16846119067) (lf 16846119067)) (lf 141304224719037)) (node (node (lf 12416393353) (lf 1116999922052169780) (lf 12416393353) (lf 12416393353)) (node (lf 4228341807) (lf 990868891822161932) (lf 4228341807) (lf 4228341807)) (node (lf 17248821471) (lf 891790796914212878) (lf 17248821471) (lf 17248821471)) (lf 3227913)) (node (node (lf 6509813785) (lf 1117009268907638868) (lf 6509813785) (lf 6509813785)) (node (lf 876623) (lf 135802974240838) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 140753327095916) (lf 1941613) (lf 1941613)) (lf 3195211)) (node (node (lf 3154436111) (lf 109961767157790) (lf 3154436111) (lf 3154436111)) (node (lf 1531287651155091538) (lf 7231970428395444469768) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7852564533) (lf 8191246189211708604484) (lf 7852564533) (lf 7852564533)) (lf 107212988088350)))) (node (node (node (node (lf 1138823) (lf 139651064135806) (lf 1138823) (lf 1138823)) (node (lf 16174669969) (lf 131956831551590) (lf 16174669969) (lf 16174669969)) (node (lf 122609976533143) (lf 8707854069482969071624) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 8707854103567829532742) (lf 2039929) (lf 2039929))) (node (node (lf 10537279629) (lf 878300894658461736) (lf 10537279629) (lf 10537279629)) (node (lf 12416524441) (lf 1135039062526099552) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218701) (lf 990868890010124300) (lf 139103322218701) (lf 139103322218701)) (lf 140204578824383)) (node (node (lf 1286173) (lf 963875882702389312) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 1466448) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 122056126218266) (lf 6778560549) (lf 6778560549)) (lf 3293467)) (node (node (lf 125906229469349) (lf 1035951072684589152) (lf 125906229469349) (lf 125906229469349)) (node (lf 14832738501) (lf 6936606350433440595976) (lf 14832738501) (lf 14832738501)) (node (lf 110621361574202983892762670) (lf 1071941381092147226) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 131951597019160) (lf 4630618117) (lf 4630618117)) (node (lf 417811) (lf 131954818383900) (lf 417811) (lf 417811)) (node (lf 16711852185) (lf 8707502790911056789516) (lf 16711852185) (lf 16711852185)) (node (lf 17114816747) (lf 1153052355081388112) (lf 17114816747) (lf 17114816747))) (node (node (lf 7600842271574581174410) (lf 131954482937896) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 35738222026805) (lf 1112497968739041288) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 108861181181966) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889394241)) (node (node (lf 120956816408716) (lf 116561655455828) (lf 120956816408716) (lf 120956816408716)) (node (lf 1459212463387459588) (lf 1112497969947000858) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449927751) (lf 122058407919676) (lf 7449927751) (lf 7449927751)) (lf 3326251)) (node (node (lf 2751782921) (lf 1144039659006836836) (lf 2751782921) (lf 2751782921)) (node (lf 6375989263) (lf 8190993954647226564616) (lf 6375989263) (lf 6375989263)) (node (lf 140753663541484) (lf 8191246171619522560036) (lf 140753663541484) (lf 140753663541484)) (lf 3260781))) (node (node (node (lf 4764852231) (lf 109961632899100) (lf 4764852231) (lf 4764852231)) (node (lf 1515699) (lf 1117024660258488360) (lf 1515699) (lf 1515699)) (node (lf 6376087635) (lf 7231817308207136849932) (lf 6376087635) (lf 6376087635)) (lf 68726792364093)) (node (node (lf 10671562903) (lf 878307492533633076) (lf 10671562903) (lf 10671562903)) (node (lf 106115557138589) (lf 1112479277309526028) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690051153) (lf 8707601871202370748430) (lf 53332690051153) (lf 53332690051153)) (lf 9482770506746634698944)) (node (node (lf 122606218043535) (lf 139651399639166) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821735768159698950) (lf 891820486345408580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 197918938923048) (lf 140750776959046) (lf 197918938923048) (lf 197918938923048)) (lf 3522881)) (node (node (lf 1548453) (lf 1144050654123114616) (lf 1548453) (lf 1548453)) (node (lf 6107619411) (lf 7231817306008113594376) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 9445795905419894161444) (lf 1859795) (lf 1859795)) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 837756401438113822) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362543157) (lf 1135039060378615872) (lf 4362543157) (lf 4362543157)) (node (lf 51133398294557) (lf 7305757406889440149516) (lf 51133398294557) (lf 51133398294557)) (lf 139104664527069)) (node (node (lf 50029859676187) (lf 864793392365174842) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 1062926485121556492) (lf 8523341871) (lf 8523341871)) (node (lf 7181475939) (lf 8781541969884674048014) (lf 7181475939) (lf 7181475939)) (lf 3244301)) (node (node (lf 6510092317) (lf 1144030866671910996) (lf 6510092317) (lf 6510092317)) (node (lf 1486246157188972610) (lf 1112511167039520838) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 200119438647402) (lf 7305649328194964455450) (lf 200119438647402) (lf 200119438647402)) (lf 3342667)) (node (node (lf 11745419407) (lf 1134993977180651550) (lf 11745419407) (lf 11745419407)) (node (lf 14295916741) (lf 7305793433487435923464) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 990899676335702084) (lf 16712114389) (lf 16712114389)) (lf 107214867136570))))))
set_option maxRecDepth 524288 in
private def p29248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c28787ce84fb0a0411c861505f61c4c4cc89ab03220b2412687450dd61c544a384471d7e0364079831504f91c4e17d86bf03023afc223895a85f70e241cc84a51236248c49389370322120469742ab8ff205b430a840b0c2e0e641c880930122097c1308265053a189c1518887088210ec38988cf1236248c41485f901b2239447f82fb1276209c48d85f912460e641c48093094a24dc2408d1d055609f217dc61505f609f2472c093057618f432189370d6224ea467c40b0056009c1cc83ed04ca098412f8615119e03640c089690bf2240c2ec88e5121218f476189ab0d6626ba472c5f90c2a2392481c09305762424472c2f304f91f3e37887cf0b891e563ca8e5e919f0e641c8809301222392389c16d08160e64443843b08820a8c14e826504c21fe414086170722024c04888cf0e26239675f88350d72212c413c6371d9e1a9a389c2610502209c06c82390c2a024c1ed85f901e61c4c38a86f10dd61e543a2878f1cbe093c1fb82bd057e13847598908919f185448d892310520f6c2fc80d901e61c4c38a86f10dd61e543c78e5f09c20fda44ac5010a9d221e00f80190546022440248318fca1d12416c6430d4d209e1328261012602440ba8163110d201676b880484fb0a0411c81c3037e39dc128420d8de21d3412e416d82da10ac413416d8c2e20c431582a3053a05b4217827c82db185c418862b041a05b4212894282db251c30b862b0546112c14e826504c205b430b862b053a245c30b862b04c21ae444a82a31059225606b895f0c6e1a9c269888482db024c0488ebf01ae233c49b88950d7205b426989e2919f1afc48b48c191f21afc46e48318c0220c4472842f11c120c60148601003217f40d285ff0bf61fe41cc8389106210bc21584a5128e24fc460819112952306697848112b522de42586b1108d20ce014801f0d4a1a9c2d285a108323b32418c5fd0bf6172430b87f9130a264441389810d7e1ac448f898b132a0c142ab86a50b42261a413c4411285083614e82a3041a109421b827d923e20cc0c08980841b09f4151829d041a20c44b2891b085606044b4427d852e0a8c14e882711ba2394215818111cd083614e820d0c2622dc13e842f100a2276115895284fb099413080930122247c0ba81631111083614e826304c21fe404888c1113a247c481827d0352233c10685a31315227614e842f113a245a483c58b0a592276217842b0ff2227445b8181128d230644e88c0916f0a8c14e82610c2e20a441d8833085620d475f86b9107e212c31b85a10d4922760d5889d04fa22dc481c26104be024c48382bb0c8618f44ca86b3132123064c3842f129d22de130825f012610bc215894712061ae415d864312bd227614e891f085e245a13ec5f9047209f417982bf04ba1d343788743049d1fe646086170ff222cc44e88a31d8217ec31582a30302208a44ec7f9116622f430b80930052007c14e862b0b92173c2f385fd0bf617fc30088b7118a22ac44e86b10472232418286a70d4a0aec25885a50b42228445d81bb0c6a184c27e827b01aa106445783db1cfe397a3fcc01f0032111422087f901123b5a76fc5fb0c553b76182863701bb03743534edb85ce050a76cc6370bc93b5e048808f019503761cc8391012602440158029003e006426b80dd02c53b5606588149da7024c047813e9da32ebc5ea8155178d3b3e0b184d681d703ac13d4ecd837609ea765c12f18893b26090812518a13b1e049808f178e04845cc47178dda1c5a762c4d302d939661218e589d87090c30c86430bc90956120825484b3090412c4ec1918a228c35f88b29d7f20d442386bf105139663218e589d7b159c2bf47e98fd21e5275dc6370d493ae6236811684a70904129468f8d1e172434542b9848618f415c4eb78c061a3475ac5d90a5d3ace12182b29d63181434645378c3606d4283854c8a6314c42e585369d5f098413781d2955729f455486b315553ab6304852c8d9f1b3c18286a69d570c9418f827a9d53105c1b147b78ed2157c374c6e90f6d39563de87678fae1d9a3a0c04b1ca907f60fe825d0e821f6c3a84365866a0d92753c9df134e1ae44994ea58366154206ec0df01ba135c1cc80329d47024405e4ea1836e14042a64e9f914e15644a74e9d812202ec05e8087010a039c186829f1cb53a6e3f087349d330cac28b803b06811b9e04c86ff0dce1d9c1a04e978a2e15f274ac291064d3a4e38087a58f8e1e92748c32b0a420d02747c32b0a4201041a04e8d8a32070c0ca4e8b8072070c03c473d8dd21cf2744c56d0739065e020832b0682065c743c7690e5f1ec439747378fc61cda733ce670e6d3a16239839c9cc700f473180989d07016403c4e81881a39fe2e287971cfb1f943e8476d8fc21db273dc72b0fc61bd273cc5670af939de12e87430fd21d3273ac1cf010d39ce39a87e10df539c602f80aa8d9b0c4431b86cc9cdf0ddc0eb4e6d8df61c1e3f087069cd71f8438c4e698e36399e3f187089ccb1f043d887029cc7065437f872d8fae1cb2730c5190af9397e1ed840c8d9b186426786cd0d4d39761e485b29cb7186c0d9827a9cb30c2c15d4e578616190c15b41a1879a03020ccc199034200ca72ac3a3069d2a9e0db855294bf2a9c2ab8a5e9ca706cc2a64e51813e051a727c07106d10c7613f82bf0639289e13f8289144d) (ReplayFast.packedGroup 6 0xaec35286a70b42169425884cd10760a3c12b821d05f208ec47f817510fd0876451817510f903ae1cd86370c96186436784f305ca186436784cd043a0c1415d84b10d4a168441d8257051e0be411b823901d60a4446742f98c1e1564469890d130e06a417b825d0ea61bb43cc8e5f12de10d474f416d8c32051406e87cd060a05b415d847b09e60e6c36786a90c5a206410e85a10d1617a417c883b90461d362ac883a85f30be443e86f18ab2223217cc2f91142156448642f981ae0a3c307823b05f21bc444d88bb035a09743a787530dd61bb43e88799114e10d421488ab115e0f6c2e2853d081d1bc6147860f110e1bc43a6825d035606a446948878f1a156474f8435085225bc4c3884787b60fda40cc22710211f3606e87cd13a61af449747cd81ba08ac40c86bd10011cce3e687328d1723142ac89c6851b04fc146439b81260244267816481d71864013801f0d4a1a9c41988e1099e03aa15dc0930486190c15d416d82da0b8c170c229051b209c436416d90e205b411488bc82db037418282111d2a05b212bc0d901ae22220b6c22911aa06a40b680d901ae262c16e888e82db0a34170860f122208ec17b825d0e9a1bc43a189d311e217a4162824e828b037412b8145073605b411488dc87370e6c4598029003218dc4d0858d0d161a1417582ef0c06239c43481a513320644460439b91ca26bc41a88fb1341051612b80dd0d760e6c1728145110d0b9646288fb1179051606e86bb04ae05144238093011e05f409f8874828b0e6c12b8093011e00a400c8637120e0b94170868f0d120514488858f0c0e21b40d289b511e20b0c0c888b6920f0e6c12b88fa920716e434248fb85ca23e62c6868e8737037436086b504ae05b4497893b0b1a18dc34582ef073523d649d86c1135d23b645186190ab2156c495892711d71684280854d04de1a92472c8e5135e1abc4d548e58d761ad44f148e18052007c2d085a5037523764d086bb13a5233e2ac88ec9183024c0478d2f1a2604a462348b78126023c6d68d7b025231b2449c6030d11221e35a822913ad095e12b8389073212942538093011e0bbc09e48438e2e1f7212dc24104b5095e06e8403080a095a41ac6b50d6e248a170c09304860b82389c6370d0d095e1cc83890126023c389813d09560ae412b8843106a21c40be822910d921c6114883e9087024c047813d11ce21a448482c318921fe60908d1484af024c047813d0482095c14887f9106b1ad4360893b125e18dc2c686868ff320d43fc88688e2705a42518713106a21a417287f982f6248a389c6c105ca0e6e414817d10b505a60b488b30d762312155c8310fb105b60b689ab0d7a248a0b6c6bb0d8224da0b4c5590ab605a435d89991342221c4ce416993a626ec44389c681bb024c04787f901ba05b447a82810e2605a4155839b134e210c251813d13b61afc17189329087269c42183990712024c04784a5027a0b9c45b439b908623d411c80930122023c27984a102ca276c44985f3027a035c15e824f11821d12155c713073603741cc838910e20aac25248718886255a1cdc0dd0e2605a404980910942269c1cd82e712663a9c0bc889301be1e561888162873705a4049808f027905a606e88710e26024c04881690736269c0be817302fe210c449893301be09c6181816282d321c41cc83890126024425384f302ca224c0b8879482cb05941388168910f140448348158c323b72389c0dd0126023c09f882710e10b7618882dc82db0374049808f102a21c409f80dd102a21c44ab816d0126023c09e871305da0b7c22184f313b624cc42186b313be221c0498091062205a2460c6eb0e2a03cc03a8ed4916f0604499488782ea224a3afc6ef0ebd205608f80dd12ae05b41cc8389104e129c221884302f61e5640a8795139d209e4438093011e209a443c093011e3b2476548279d9234723cac23312651c4e1cc83890126023c09f813d05da12920b6c0dd02da0e6e21a895685c30c0415942dd812602440738ec482db03744d3860d048205b414882dd13be1ac44ed82e104ad0b76182829105ba0c9a18ac24104ad0bee041837282db24cc0b68843055710f44ab416d8302269a06ec0dd049205b421d88e082db092406e816d0816185c3fc83990722024c04882ab11ce0bec2fe862b04c2099414e88dd11821ae441388fa85f70924473840b0056009c1cc83ed0c2e0e6c01488eb05f618ac12f8261053a237446086b911e223ec31b85e50d4a168428542fb8c2e17242fd88c111f21ac447888fb060a1a942d0855711d90aae124844111c109f630b85fd112a098c31542498c2e180414b862a81bb05b420586170ff20e441c4802b0052007c00c8249055618ac2e585fd0bfe0d4c0d280dd08820d8c4a581911a52155c28b8953129e34cc2dc854a81bb00a412480190c2e0aac31585fd034a17fc2fd85e70b921fe40b6827d05f603744bc896d0d6225cc4be83050d4a16842ab896e81bb1fe40b68617055618ac2f385fd0bf617fc01482490032069417d827d0b92037411489b481bb0e241cc84a50816185c18a844712b61ac44af830501b90c560c88281062a22dc18286a5107e155c2d0883a862b08e430a80d904a234bc3a184e10de21e5217dc38907321294015801906a60a0411c861512d226644d583db032209446978d290e86)) (q (ReplayFast.packedGroup 6 0x24be34d820b0b6124ae0968123026231923dfc37706ea197c3df49278bb215d42a785b4924713bc24542b784860ada48fc6590cbe342248dc3e10bc922de45b88f48f7f1efc2bf47d18fa2171248bc109001e076a488c12302623662486c12318c51b9e01f85170dcd24263d187828f771eec3f1878291ff0e7c47f47459d2e145c3a248ff866623fc252490788121004455490386221a9a47fc409080223aa47dc7e10ec50ad612182b491eb018c0618ea2915f1a6445748f180c6010c061808691db13e425547278eba1c9a475c39d115715d42b985e48e7722ac154873b0e3a041a473c333008e0dc41a748e591c238641de8e1491c30ecc1d88e2691bb00bc1ce48d58d421362469c5cb0bb21a32467c6990b61232631e82b4918b0e74460c3390bc91d663f18758917b138424548ab86ee22aa45dce9b0f7122de0fa81d68e0b1d7438248b38806129a392c7c70e491e8e3f187a28f7f1efc3d2848a915f13dc26c48ab85520762453c46709b1228e233869909ea1362450c08f00c6030c05d489d8262122a44dc12d0135223e01b8098911b187430c84da9113187430c84d4909709ac2f0854c8f6f00ec28f81c30f6e0d0238cc0970df61bf43f087e30e321bd4082800900f120fe1da884b111213b4447839f107e13c4684806f07060e04446489989e23912447c4f1111d225620286270899223e4258d52911b0dac754488989da212c1d7888909e237f2444c84b075e0e7c2788e22910f00dc03c484b9096221c276839f075e355a443c84b075e351a38ec7c70e3922062dd85b0909720fc1d983b509ba13b4425487f808e022243ec66d0cee179243cc06906da0d92425c38507060e0420b84d50d32212c0378ea906d63542425ccf3073e341a421c84b013120fe421883e90eb197c099857f1cca026a438c57f10d320b43d34863848e0914019484f812e212e732857e8f831ec43e0857e90870ec4276839f1ad520fe1d88d4c90771a6436c46ed807e1bb241ac4ed07b120ce732857c905b1ec43e04829871e0e5c26b48278c320c2c41646a78c321a9a411c04706e20d42159c24305651dfe3bf837e903b1d343c14819807e205604c881187a22016382875d0f150ace18482b28def1f5c37b48018fc61eea06ac6ad01a91fd621684da855b08ec15647cd84ca09840b1478f88c6055408247658dd602623a6c7e30ec91d2e3b687b88e8b39541a046f18df6025a377ce6b0df51bb604b833f0dd71c143ae876a85f31dc43eb870a85bb1eac3f0878082db0eec02f809b028b39b405440d5828a0b7406a809301220be427984a102ca08c411787f102da1fd2367c1291a2d0be606a814504623b4c367428d8366153a0a2c2dd028a24bc0498091051a13cc250816505f221b2146c093011e0a3217cc171111d051617c886d0126024441384f302ca051444746cf904e1fc2345cc4b0242345a315c6eb0e8a093a1cdc0db07b6103a16ec0d5073618ac17282dc8c570e6c06a822d1021126e30b8ede8863105c26b439b844a03521c8c3fd0bc90b9630b82a11dbd0b8618785ae85bb26844e786c1125d05a630b82a10c55037630b862a81ab037434586c10d6a05a417080d50122023c1cd82e505ba23242ac855b12be272c4df85010c061624296837101960e4216ec29b060a0b74173832685cb275c4a9843110290b7614d83990712186440a83050c6e109c16e86a505ca129c481439b89360e6a345c2e10d1608a44d0468b81ba0b844598169073618dc4d086190ab2156c4ce88eb133117ae3038258893724bc31b88ec873720d447a439190121ad440e416982d203741708391104e21a435d8874872305a476942e58c320e641c885c90b9e1a9c41984d682d30374170839907121294201840502d10b8606a8443100a007c00c889d010d0aee18582ba84e31bbc3a5424f8472093a10ec6190c6e1a8a0b6c17110010516049808f028a314c0908d1e828b024c0488153029a32da075c7e50f1d035606e814501d6035410e86b70d5e24dc0b6827110ea0e641c484ad104d09c6049808f05c108764f186bd12760874049808f04e20b86171813c84e30e641c484ad104e21e212bc84301e505b621a895a81ab05b4438816d01aa01d40a282f901260244047825704e213cc065816502de1fd2138c14502da0be406a882704af01d4048808f01961fc206ac14502da037414782e105f2024c04880f301aa035c12b8271109d095e0498091003e00644138ec709e602240b2842904ad0b8606e816d028a1c54375878f05ca0be411485eb05c2254c23d842907ee0f6c4c542e582da0514172897307360be625082f88737007c00c88631d8e08cc04142e582da051424d82e505f3024c0478eda85cb10d442f849b104d08de30d8894843b10d44af416d81d6051406e816d0126023c09f821d104e216a10ec08f012604fc35b884b02f621e20b6c093012213cc250816502da1adc4258175113105b6049809102ca216c414816f110103ae0a280dd0c3205b431b80eb043a13cc250839b0d9e223c11b885b02de20a210ec0dd028a05b4075821c846f05d441f421d8c6e22f410e86030b1e1a1210ec55b136903ae075839b0c6e186411b84f309421a8c2d0821d0e9a1bc40ba816f10b5087610e8822846f08dc17286a109f50b962c685be846f03ac1cd86370c32) (ReplayFast.packedGroup 6 0x18c0638e749daf138c76b4f5188ee0e727a7c14909b53d360ad839d02363d2e32282b49e931bd44a78d889e8f052406047578dfe1d9c74c42ad855a1d5c2e24f4584c2059a7a1c14d08c604127a0c4f909493cfe2b481d69e7b01ac036827a92d3056c4b44f3b9e220e7279cc3db081a0fdc07587969e6f1d543cd840d0fa211642444ec588ba052c76281049e6b22ac7424f339cce02b278cc3351e313cc679581830e1b1c943864f2f808a073c0444f2d80e609ea795c3bf02a602a2794c41107d93c9e02f83bb02960484792c0a91cda025a791c5630af93c862b68e8581263a1278fc3090f613c760e18e829e37014c03b4f139e26025a78cc56d13693c5e1df815501593c561dc853f06ad3c4e37583409e2315c42b785e49e1f0d6c0fa85390b5d39c62b481871ce13c364b285e50ae20e72785c7750f593c2619983a107393c1e2b48774928f0e844a34ef7877e3bda4a3c529128d3c161dd853f03f23c0e1ad82f9154d221e4478953110d3c060058e62937f00dc0e18ecf137e221a77fc4750bc93bf61d28591129719fc33789651296179277dc3070f613be64a9888e9def05540544ef5809a14a44d34ef3869e0d341ce85230a4e0f8c23885e49d97011c7654ef180160d6a777c3a51ddb19e42c847e58e061bec39e87070fc93bae1d0836d0a52289a774c04d0a520d4a773cedb06953b9637186e10c6e1aaa771c30b0c861aaa770c5010a9939be737892692770f0449d4de58772379276fc71d06fd3b762b8856f1db70ffc20385e49daf115c2444ed58e0a025a769c76d0ec53b3e28f83409d9b0f940694ecb86da01a40424ec98d321352072c0e101ca00ca763c70701513b1638e870d01513b063258580815f02bc73381d69343012c1d389a09d7f061c0eb4e8587923a1275dc34d1d7318242974ea986e20d32753c06900653a9621383629d43105c1b04e9f8ace1dd274ec38101453a560eb8e7f8e7e1dfa73ec3a30096028a738c1f903ad397e1e3806f03ea030272bc37d0915394e292852b0bc9393e2fe85010a5d388e3e485988fd739ac22e8e2302091d3e3a787ea9c4f39ac22e81091c4700443a84de58a7e0d6a3b9c7c90ee5378e02281cf0105362601b80969af7159c3a84d1580a602a2632c207017d31761e283629277014c497c1f90155249e02980aa91cb0f1c03780c091c3190c18582b491ab05543c788c9801202a2451c1cb03a209ea3f6c3c700de02ea3f2c0ab0016075a3f1c0631d391f862e889268fb70ebc1e947d7879a24ba3eac3c911a90e6e30a839a8fa70f0c754433f86560cfa1a1c32b06850cf6195833c86830cac1a0440d8c2a10323e8c6151cbd188e3078622881f185420746958c221a521afc32d06bd0d5e196835686bb0cb41ae435b865a0d6a3dac5551525093611c824c84a308e41284359865a0d6218ec2f306391ec612188c88ec31d8447247ab879624ea3b0c3af11c11d761e488a28eaf1d843ab474f8fb61d3a39fc75d0e7d1cc63ae87308e431d7439047118eba1c423bac7e30ee91cae3f1872a88cb1ed423247998f6a1e623c8c7b50f211e7e3f287d08ef31f943bc479d8f621fb23adc7b10eb51dc63eb87708ea31f843a840158fc200523bec7e10f5517163ea85c48ef71f4c2e244658f3e11923bcc79d08c90dfe3bd837e8eef1de41bf47758eee0dfa3a9c77d06fd1d463ba837e84bb1d4c12e474f8ea20972372c74f04b900563728014930f0cac28b803b130d2a9e1dd8e70944f011c1a748238666208a146c61b0519278e30c8eba93bf024c75c49db8c363a824ebc61b1d4904660498118822b024c08a411b8126046a08ec09302390da619a836886c30cd41b040b9812202e20d0c0910341030604880c093a70cd472746a38c321a8a4e7c28b144d1aae30c86aa8d4b186435241178126045a1f6c33707d90d36199834c8d53186435440d3848e034a2a7c61b0a9d272e30d8aa68aa7186c2a9454b8c36152a4ddc61b1ca5153630d854c8aa3186c2a84367866a0d9a1b1c33506c5142e19c850a86970ccc1a5435386660d4a1a8c33306a10d3e199834e831b09140c640bf812202fa05dc0910175028e04780a288431874210484b866626ea05ec3cd0179175e2eb884a938f1b44172474186661d023e3c3ef094d1ebe3e387ae937f1d3437a49bb809a0e7c204852b06a526d61e2839c92cb11ac4b246e786561b9a459c39f116510c61e18430935f0e041c684a6935707fc13d47c98f621f224d3c39f13430ccc2018352933b1a4c2cd4999879a265610385ae9323011c1cf833308060dc41a646fd8fc61bf404c406580ca019c13d498b8ac6166a4c3c341130b39542be4981807e260237cc75d0df126061e9808d8f06253c04b408b8116005c046497d8c061a1a4bcc333073e100c026834c92e7197c245496f80b2221a4b6c4f70dc11cee12e85c51cfa1d3a104c3750e7502f6048806d041202f24b4c15904f5259623485e491cb23941db83b91c6d257e07b8082921b04b4486495b8e7a1c7a3aac25d0ec21d5238dc7e30e3524ee048847302ba24ea4abc95718ba04946404957824204bc6c449538dea253e3f186fc92970cdc1ce4947866601341a749439bc6195c6f2493f8486395a49dc117004202ea49bc6410d4d23ee32f857e8e3300dc38c473591f61cd2499c00503ad))) (q (q (ReplayFast.packedGroup 6 0x137424f811920fe35046a780c9018e31546b28cc7025a40841da88108233181483a867f0c061a0408c4493866a26d208cc4a10926127c26e864b02320d4c01a804b1a82359462a812d012e253c3c183d109e60ec46b841198e7613746a0831909e635946b883b107a21e0c3c587590e4e06140a4814d1a420464848c2a7059d1cee26e8d4f1a822f5c0968c55212203146b2873b198d42460968c5509ba05bc2798d651ae20ec41e887810e0e34540628cc68e77014c1da8fdd20c913f627e873a9e9f1a447a7508f82424082846c06f078e0d8a845c29b064d237646e811aa113010c051508786d60d2a155c2ab04a1421674d81d4a1070e7c1a9508180823b3a83fc04706a541f61dd8358a0f70ed41e8507982aa345283bc39f069541d633f86751aed41ce267907186221aa2837d06f19aa145c66f506f8a3e14646784e539ca641b2500ca01140e0afc501506d809a0d4a835c0531d8e01e225cc4b91e7141a633a852ea0cf20741e85065807601da831c03f013141861da80aaa0bf047c254505d8f020f5246ace6b0e0e0efc46a505b8e3a1e1a82cc94f0f060f4a82bc51706813c4e01f8f12a0ab038c01947b786561eda829c0e10065029e02980a6a0a309c42e2504f876a02b2826c54313a5412e1da83d2947320741e94a33946628e41628a448ecb00fc3b2833ea0930e5c1c690478c3618642d5504580a601e2821c07106c939a602990068f1f39a43c74a9394aa2a2c2ad8a92a083158c1d98750828b014c0a248818d32220281fc1490816131a81ec14909ad40ee094845d02093a4e7498488a073115c1d88774a06f10941b150358dfe253c3b38783067e0f441f784dd095112be02f835a895312a41c284aea053253c3839029012d40ce01f8fdea0631a4c262502f853e074a1acc05f06b140b6023836d0fc540ae381870f013240a600080a8a04f159c0ed502580b20d62811c81d067d408601f8096a03f008423681370236277c255830905b21ec274ec085010e037c45148f580863a7447a501d879a3a8a80dc5a3203306dc2a6463b88e6046231cc6390c760e7234ac2ff0d29405e199839f0739405601e85191f79404e16f8326a02301bc1e38ea2a01f17c414482c9049d40360348363085a0212365c6cb061e16944f1500b87620f3c16e84bea0133a644c3876706ee1e141e95007876a0f4c7e780aa917b115c45e500588ce0f241ce500392ca19bc2525001807a02627ffc001012d3ff61bb857c9ff70ecc1e94e5d8d3239727fcc0591fef37947e287da9feb04bc0468fd09f9713e47e54ff38c9612927f8c38f105320a426a83110d4917d602c803b06561bd43b7878300ee0d641e880ef09ce05f404b86ed0dfe3ce43b385f506813fbe25380d108520fb27f6c46d094d3fae0358eaa9fd313d47644fe787fa10147884fe59fc23f8e4028fd09fc300dc7efc12f012d3f7637c83d09d930f247644ec79d8e1bca080c737129e159c3ba809b0132040400281da9edb115c7b64fdb83ea02fa7ecc78307a13f5e2b8856f081210042f24e6d9cda24ea7eac4ed02960ed46f483d09f9f1c443c547eb8fd61e027d8c45d1bdb1d443c04de98f021c1c68a43d79a722f2c69d83af1f6201646f680391e3a1bcc37b876d0f0a37941ac840b1f9e3f441eb84dd09ce13c40f48de89fa7052c0544fd189da0f427e7c0391f9d37c62b385190afa3e8c398c7310f8537be01c8f1d0fb61be637c878a9bdb3ec40f08d269bd337bc6f88ded1bd21a641e4846709a93f3e2b38059075e1f6c3c187810f0a20043b686f70afa3ebe7d7835a9f9b070c7314fcb8cf212927e4c94f1f8f1e0c3ed4fc58ee21e127e1c909091d3f061e584d69f7f20b43c483d29f7b15f473280989f7700dc7dcc7db1f6f201404c4fb58fb639e63c188011cf13ece22e87749f6334ec69c83af18920f4c3c1894f111e2f2a7d7c5571d053e2e19a8f8a9d23010439a8e909f5b159c3a2c32b0e893eae01080889f5311cc0b54fa78ada16c27d2c3bf08c63cac388877e9f47061c0ca4f9d83863e727d0ce230ea53d1e0fa8f469f3f3c2c26042b78c7a0ada7cec0390a323c7473dce7b03293a1e743819485ef0bdc0fe4f9b87723c1a7ccc9ab1f2f057c05d4f958a0217927c9c47108de3dba7c8c05f077602a23bbc7710eed3e3e20d8362907716ec41d48a1879605844504f8d8982102c1b14f8b878a23aa7c4c56703ad3c7e08d8f1f022d3e1e1b787e3878e01a41b287e306c53e16034833506de1f4a7c1c3a7026e028a7c0c65709de123a7bfc1f9154d3df623384171ef20e747bdc50506d13de620b854d06d13d367a689de9eef1df43d04f758956129c30286390bc9169e233841709e60da42d384d48617190c18586a49e63054c2718f309ee711dc23a8f6e9ee315cc76d4f4b87460ccc04780c502ba11cc05d80bf073a00841018f4b02393dbe29185270bc931960628c649edb1e941bf4f6b8de63da63b68de49ecf3b5c79587110f513d963e4870e9ec7100c1b5834c9ec306d4283818c9ebf13cc2524f51808e0ccc1d08a27069a148c76e8f511db53d7607b80f504f5257e451895e918b119c1d284f3094e12ac20283fd0cde3c444624f5b8c0614ba7acc3bd0ea126ae05d89ab1d45378e03180c71bc53d5e27984a69eab057c0b0827a93570c344d54f53808a) (ReplayFast.packedGroup 6 0x45de05d8213018145d61bb83d0a2e7008405d4eff88ee3bfa8b8c33f22df20741ec516d8f0642da8b5c4e7076220428b4c7a511790c563038314a2cf047c26e91659022025a8b1c09922c30ecc82c42558c1609528afc5c90bb214ca8aec3fd0959456e30e80e704f5456614890ee93030ecc4c051578a3e44ea4cec3bd1339414e0318091114601ec82951559ff6454e3c1894f206545461a0881d216d453e0978f12a1f7031c751459586ee1652743c0411d0d389e0958e269d8b049476250f58bf243ea799c1f91e6541d61de9074a03f0e9c80f500d875e3f427bcc36f20193d2e1e18f788b4f0f0c2d3437987963d2a009c01306f1404e1489012a1670a1487a44af877612ba826c5ed216523d61e2904c8187030c47a4f2988de3ca2632c3cd18c926164c28340a127012c8494a538746294a8a6c341103a412a8a5c56903b545268a283d2a28f11b42495145903a0d0285fc7030ad242fa8a1c1f902a63cca8a0c23b047a076a89fc683224544f639e9026a2770d0440e8ffaa27311f42bd513788ae130289ac56909be0cac81c8fd88b2b115c26f8595216e0b7616e84c4a063138481851338c1614b2898c12f204244be4a7873885c30b842d549bb8a0226ea896c6fb206542963c1904a8f8f42943e390208ddb0cac376512b86da289a894c23d047200f40c9512788d63dba892c3af21413d7e2338f5ea24711b409c84aca2430ecc8338ece9ceb011473a511f9eba022288ecfd12237201486e511987860e7239cc3b50f063f42396c72d0e71445e74f8782a22b0ef47d0511380a63caa888c45709153f360c3851f1f99230619b88c08eaf00ec3ab80989e9b006c00e8f4c9be3031480e48eb807237c2248c33308021244475510f80de1f4a886c32d08ae0edc3a8510b8b5e16b418885752213133c3534df1838637c2883c4e707b1127e24483b10f4a127a882c3bf1f193ba61d08ee8a207011c1b6834ca203070c01c8f6a9ec70e7c7b14de9876a37a47e84fed874e3fb2743ce87068143fe0258403212543160a983bf09c6115c86250fd876a3f424abc4571eb116ce03180c7203916b62d9838f0b5918d631a8660925724ac4ab50fb8906211a87cce731f1143de2f9824ea1eb17b412650f38c0e095284ac5ed21290c1e04983069e930ed40a2c1451b11042674d8e6b03b207541be800f02113cce1e08f331ce101e601b80531e9201e2878c50d1e2543be18183269cdf1bec38387030e7a39ba876c297062943ae14b860104a943a61dd8f0ea1cf1eec2bf4307860e3aca872c00d0155202640588090065438e348840b09a943862fe8168a18b431426050df8fb60d643c050dd825e026a86dc6810bc943660378032a0f30efc83c50d78bca22ac19c9004a17b1c1c3c083d29fb7117415490bd001e3f6a14ac29504a543561b783648b3b01bc3c4859d0f920df42cb4ea187863a8253cc41714f1434e02f8de4a1a3081c06290109c4f0aa42b48e269bf30dbc6fc50cf88ba42f2484c909091538466fc8e11219b081c8084ded9bda0f3a02dc05b029e02a2763cec700ed4076103901ca15300dc8544f1d80723c72865c5990f971cfc3e550c980d20d92863c5010a9543163d987110151430e381873d1ce143067db83d29ed70ed402983d30df201e2741c5d90d490dee02c8f6b1d050de61bc801106f642f4154871f8e3e42fe39e81daa17b0aa40958108a1770e9c09b9088a0eb15a483a459d878e1e243c087c90efa131425f8149081603041b481f50a72167285cc6910b3942de26f83b107a920fe1e9883f07b142d61d983b11c1d17d61d785f486a3011c1a850b3850a0942858c3cd00de150c1b24faf80761e0c3c087850e9a1db437b8faf068123761d983d4855f024c23b82af11b90d661dd8358a15f28e482b4f0f80be1c1c3b68f0f01550dfe2b382a906fe1d4c38e873d0212003c81350ad88ba04940824ea980860e8c75450ab8262138c22b8972a15304b404e4fdb9cd63a6c08381d502923f6a853c7bb0af9429601f833e9f1b115c3be870709c63cac0a980511f190d663b6870700be0d64054840b2079428e02989bea14301641ad47c7823e1f1a3b2c7651acd426673b900ea12f04bc76ac48b1daa1ea245bc0d107d91f4e19a836b0fa51d961d78d5d076a332403783b1212e0eb43b28c57018a1fb4751814902ba07d469188b71aa2426484dc1e91ae922de73e811f03ca22da84cd09b21320ddc4c3509f8f061d347674e938dde025a3b2c76521362f623dece9301351d961d78d5d076a332403783350762425c01b8099129e1e0c3e9836b1aa21ef43b28d7507de0f6441a84f11ade35e484ec4671f970e947e5509b875e35741d88f85212d22de1048d428f7b0eb41bb8517130e3a5c84c87b90f7a3a6c3b38341000a00fc84d83b3076a315c45b8cc8a1370eb41bb8d67189e0f0445b8cc0a1332f441d98bd8a12f358c1d98d7287f712042f883faa12b0a143114f2d80e23cb2849c3a306993fb609b8fec80fb01f414f80f8a0ff235437d50758d26165a7eec4f107b129e623383c309a929d609388d494a7012c1a949b580a60ed47ee80768233046483a867f09e2359208cc67f0d0204646a047598a3e3c4a08cc5fb0c0641d408c8319044e088c53c8a750ab6294a39dc3032115127e3c383d0823319fc30286030d02)) (q (ReplayFast.packedGroup 6 0x396c2d9836f0ec2464401f9273013a1c0c37d86ff0e7a1db43b38341210246942b481d71b7614fc778519b89f219e436f40b7871a02dc08e5153a2a6403286dc12f23350eb606380631d460f2c1d686e721b6078c06380631d460eb41e5925903ce4644939803f013a1bfc3b391a70681496637390daa43b165c25d8f149cb7396c0638215141d482e71d8dcb24b2482a72dc0c7243a06f40318ea3075a3d4c01f90c11a5a469c72d522b8d0648aa90ec0c700c6021c00d8ea307960e341d68f53007e16cc90e809910321bfc2738767210234c290ec03f065634b46b39081030e15a43b487630ed6487439e870522960274153926aa41742046e550db9aca482c6b84e73813a39cc79f46718ce2436a44cc4ed11314a8e0978d60a54304bc0908be4a53f46645e541078206041c007837d03b54a768828c22a5330c641675293a5324a4a94dc12f1ad94a66373803f24763592852c94f21494a5e0968d40a52b0ff41f652938dce331a948c467086107260e681c904f527ae4f5855713e123260a588c921594a3e3c18ffaa51b0ebc1e8528b825223521bac37506ee245a944c4eb0cb645fa943c65b11794a161cb84aca5070ecc68652358ad248d2940c03f248149fe0908da4a4fb052c856516fa2de0d020bec17302fa3b1a93dd0b719b9388e29f8e230ed149e60ff82031eb949de0968cbaa4e704b469d4f0f87760f247874201840249ca91ac03f246949d61e5815d017549ce102827aa4e304b40978bfaa4df04bc697526d89ee3b22920c099129e1e0c37d8707076a490468a817720f549ae08f811aa4d31db437d52678552409c0078102a48b39ac92280c0a4cb0ed43c187810f0a253c38386f71b1234540b78f1aa4c711cc27b8430a4c3037c07c525f88f20e7292ec5630e89496e7ac81330de1496639a8f3ea4af0ecc90652558f92494e3c48ffa9cab148472a525183f226728b4c88f026645a4380524f84920692926c06906cd492e2b1857aa493195c2bd4ec780a63b1a923c6190b5949160a48102a48714e49035241911e254c78d523f80d239d291ec6170c321b8291dc3b52181261e2b18986a47300fc91bc3b5215d167e348859ea46b0f04919c1f90fcb1f9404c5023a0460f4a3d8c7b111c21b7a34dc2050d3616b2084c2a9024e0424378459f8a72167a481c94f0e9a1f1a235c335092616c4802846b120548c62528391880a0e42917c06f06c548b609789238cae248a375c03f094a12ac1f7811f0dd548ae236813909552dee8ce8b7aa453207446e5227900a3622912c121011944462719110a4470aa4084522188e6468a90fc5631d2d48766b192091a350b4e18082d30f6146161db9184a42f25a44724e9382423a4c90b521b8ab6291a90cc46d0239485e0908f42a42b180c29a52078766481a909c1010f0548461d88e4aa41f3e146b8520d807e42ba905c4e7103144562319114a4130ef48c252078ac61662434c8690b0548162058149226d3ec62b48fb0a40707d474852018f760f3a7ecd1fb1fb147fe1d98c24a3fb3a7c3b7455f8a7e157a095c65f0256122a8fdc32b1d3d47e60e18fa29cab0d0472a8580a3ef158c1dc8750a3eb0fcc1f88e80a3e70c143544a3994723a3a232c4650ef547c63c18834a3df115c74f50d78cd619d486b4fdb82563f6a8f6c78307b147ae01d90aea3d3053423184c4884b129421286d8a3cf15241b451e582460aa48c051e3876242ba8f0c5390f6d476e8ed86f48317062c28545a7866a169a8efc4111d914776037841706d1476e3a69080a3b30aa45e351d78d3a19222d3c5a720093ebe7d787daa36709d4137818923653a4674891c0a3ab0ba40d25067a0ce3a3a4c2c5211309474e39b8f88a3a3090412281a4a39f118c1bf51cd8a2e26da8e5c003215947261d983af1c5525b634c896ca38f207484051c58d221b6a8e1d0c7151d47062b38ebe930b158c4c24e5f8292397a8cec3c7233945ce1e5815d22e60472244c45d091146fe290880c8e63159c7d187310b0112260928488816300841d3813713be02c40514f6d9eda42aa8dec7a1215546ee27983a708ce04ec25347eb8fd63f428dcc3a7026e11b42564871a156197c438437f82460dfa8dbc42309593e7e22b84e31f3d46d67ba839ca367059c0868032a363429c8835147874e451a8d7c12d030946b627791ab863206128d4c121025e34723fcc12d0ff143ee03190faa34f147c6964f9780d63e5a8d2c51f1b99468e0ae81a1004204728d0c33506e6201a4d5c06d1355467e10180bea33b186c30e806f06d1466e0968d3ca333049c5e346eb813a1bac19f50bf807e049c15490bf013901ee03d808aa32f117422b8be6a32b0ecc1d88e42a3270ebc1d88c10a32300fc8605053899e134c2264e878a3e396e0c38e868fc7186c1b4407b818e404410187ed078e16cc03181d10fc601ec1b283630bae039c72d47e383a2031c808820303fe1fb41e383350b66018c04888630fc6456c1b4861b0a6e414a79fc1871e7d3c361d28f0c9daf04bc76b518f874a16441cb84a4a31b0ebc8c5c0591f5d46262de83cb040e15b44675187a28a441a8c2c4630ea13d6622b85691eb1460e02c8de481ef378c07b8f998796018c0638f98a303118c0a68106a2ff122c1ba83d0a2fb091c121811aa2f70ecc3b2489989ce22628bcc4e507a1) (ReplayFast.packedGroup 6 0x30e0318f5306e2030c0318f53008a03dc06385b303de37e2063c0f7008a018c06381ef1a9d031e1aa804500c6030c18b80c71bc649e479f40f7808a018c061831701ee07842d9c0631ea601141b78c84862f078457240f7818e158c1d980c300c6011407b81e1191614fc4f891070f123bc43c040c7862e030c031804503c2321a061c0631ea60dc406185b30e9e0ecc02280c70ac63fec3c187371a8e40440fa893321811d3e031804503c6353a2d9c9af01850c5e03183711ea503d618b874e8187018c7a983711c45018e06180630b6601145b88a19160e2e248ce8b83075e2d44800894f0f063f444c88b8e80c703d450c8047018e018c19980c30baa174c13b82790122287c5068a2115fa49d40c680d3006528868ce8aef0ad20cb48838783132240e457c4a198186174c2e38a20941b287c0638063018646745068b4d007a2cec5bf83cb24ea43ec50c8b3e967700f474e4a0d81ea031c061861b0a7e0dc45064a2183d20e8c29788e6943f2c8c06140f5818601148ce8b6107722d2407a8ae7143e2dac1e590fb03ea14fc5234a1f808a2d9c0f48b6d233a2d841dc84e7205903d606180451692018c063803d01ea2dac1e5927521f62cec50cc1f5024239ca07ac0c3008a46745b08b490c32174c2e3861b018e14cc29f8a191442287c28c86931a9e16f45ba40c3808a018c2d98091018603d47c38b6e81eb3e647d680c30b6603d462b4f99818616cc69a8fad0186018c06385b3214e35cc7cc826304c20212853c03d018616cc74e8d66a05b159c28c90a7079d3eb60618f97808a16cc6a84e9d9f6e441a061c0c30122018c74e8f878666011c4314e9d808a2c5a72dc45d00260dfa589ce270f0127c6196910723ee1e024ebc12711e300f404e4219a44a441a061c0c313e2011407a8d28818727c402180c701863e1c07a80451a8d030e4f880c301eb031c0f28e7d00c60dc44c888f1028207440e5820f12d202e2061c9f103d201146a789f10a7e0d540f485310086018c06385b30122146410c80c31d4602e41c583cb13ae020c07a826f0aa228624ebc9d7044a2a8a07ac0f502ce043401985371431086603180c70b6607fc10185511eba2a8c10c8082946b13c41ea49f193e2031c589902d189a2c4c03180c7205a011c2d9853f06e2021c4eb8f9693e327c40638b13205a28d44f883b3018e2c4c8168063007a3a7472d8ea3079602644a787831322441c7e88e1c9f2f08945474e9d935e27c662780c7162640b46aa8b130a7e396c06380631d460e0405c902d008e16cc1b88991069e3a7495190c702b604fc4f84e5b818e018c0ff8203010b011c1b880849627011439a8b1318de458c6d84b1380c6031c71183b31cb60f1c8088b130a72435272dce230766011472d8c850a7e2c4c79fc045018e018c75183cb1916321429f832d0766441c3c187890f021f243b68f150ad23e6c25d85969cb7388c02289af1a8d388e0228d48962707d4523c56921963cfa51acd2b135f0ecc860895f80023fda042cf5d010922865238a31032228d23ddc18722951cd6625847d807a34a20ebc7bb1e4501ee23e833c808b01ec0f080450b66075c62b407b8b6601ec69a804580f6011439a81e11a591cd6022804300f60cac03180c70e6a158c0f08b111626257c4508d3092bf441c3c18781207226ba39ac04500f61cd40f08d3291430f2c7cb88a112bd26be9048d2f2176344a21ec95b020501160eb8c4f00f6075c02281ff04062b5c56a91a5188d011672d80450ac601ec0eb832b00c6031c0488ea301720e2c1e5886315ae314c62391071ea6378c3c08f5924123144622815b088610f47ae91b3135d01161d9856300f6075c01a80451f5a07d48f18c771f0a31c471190569f5b075c03180c71d460f2c8f18c769cb71cd40eb8c54965f2cbc595827a92bf257c7cc407b80f62e4e0208fac80f701ec39a85b31ae901ee4c28e5b00861cd406385b3172607fc101807b0aa2455c0c7833b0a62385c29f851f1431480e1e58f9680f7018c0488335233a01ec4318f5c97271cd403180c71d460f2c6b28041172635c272dc1d70b66396c65285b303ae396c39a8cb51d1e1d9c3c2910719660f2c90190fa9cb71cd40eb8e5b079643ec0fa91571d22328a72dc73503ae396c4c28ca29cb71cd40eb89851cb632c24c2c0411309455e0209156a34b3d746f143438ece0d0a7d0c4551f4144ee3c088dca243443488ac781220d1cd60f181e903ae1cd46234ef18f921db490e473583ae16cc77890fb03ea07a439a4ef183d2075c62783cb03ae16cc02081e918ae2e4c6294e5b89ce147c0209229068101ee063836f00f52e561d983b119651cd628f87349727139c890473580820d0439a8f3f18ad2e16097927e875b187422641d79cb6073c0228de303ae0eb410181ff0dce00fc2d98b93170a44ec28691d1165e3d725c2cb85170e3d725c9cb93172a3d7272dc1d7075a07d437385b3007e482c04c86ff129e1d9c3c190811ff637724f5c1211a41075e0f181e7075a07fc2d98e5b06de15440eb8063018e0f2c05d815d007e02543fc813d013a1bfc3b38341041e27aa0ebc3ad03ea396c2d981d706de1d848c8803f1de2359c951809d0e061cf479f8d2c9de31d848c883a50d063bc4891843524553bc61958d631aaa359c68d85690a7e44520ebc3ad03ea)))) (q (q (q (ReplayFast.packedGroup 6 0x47c08e814901361bec3838f91015a2c6c0fc8f1916612c165858ad5164a2b6e88d90fc95933cac0a4867c958b3e645874aaf823a11cc5934a4b8486091c0a4814b02a62ce47a98b6890233cac0548f69158519f6121824716863d4c5c645f594962b6c2fa867d00de1f4c593467d96363fcc56a83af01ee01141218fe5164e2cc45928207073e100c27984671ebe129c8d1811f027a204433e84f1166517d656d8a4b008a2c1458b8b1b0bea2b0c55786e715922b122facad504d609a412f826d0dce454c5938b2f164a0e9423385f4960b2b5458b8045066a0244122824700de00cc02786e703c62caa3e3c5e104d613742788b73082e3b247a545f588f60ebc2fa894f0e9a46343e384dd07a12b260228ac9157a46241d78acb09e22062580c3a51e312bd62dd83230d3213dc36f4aeb8cbe285a56dc045156a07840f4826b04d2097c1368b2f11d62c42525c26904da12c47d6816720d23f04134826d0962059c0228091048a091c5878a4b155e2b6c5649077066a01bc01a803295b70484231814d09ce0ec40228207079a239455e832d15b62bac2d88691098a1eb44a7809a95d70cb42b091850df6026a56dc5b907aa484c5624a4b88c6053427383b10962177413490a715ea2c24575832d01ee2c1410383cd14961a9c56d85b907b2445c5804adb865a16c42d6856d0a722c048fe91249497090c27c8a4b05522b8c0f381df160223ac56d4b098962177413487ed043e2394103821b0d562c141978b012196466c58450cb8d262942853c12122d6362283bc219155d2b260228ac901ee2af27e0c26d04d212c40b38fc120d3031463287ed166203dc58d4fc1808a3f043c191069f83253c7e08ad49f5b0ec40228fad164a42dc3c1894f1f822b5406281e90f4641dc8348b16a0ef115c135826904be09b41958e9f165d41a6135826904be09b473e8135165e42ac58a4ff3808a2ad27f3c207079a15b42dc85ae9f833f8455a4fad808a3d3408f813709ce0ec4408cab515aa20446c44ea7848a091c19a8ea69f3304dc7a64f9788e645ca7b4c1491ea711cc08e46358be618d27a6c46d22f93d0e01f809d217e1bec0078e6b219d194609086508fd704943f54ec1801a410272fc12d0242361a6fcc50d1d821292328ce6b241200447a140c78262031a198c21311c9087e10f87ec865f03dc0228331179e0cc407b8df9065e31341d98fe50ca2158c6ab8037073e119c20184f31ebe22cc325811f109d194601b8e9d1ab10cc66fc806f0fa619441978df9008a0dac5cc8bd509ce441c72f845717a63d8c01a83309cbf01bc1e383650a7248bc20583b30f121e043e4877d240e397c260465180de37e43e98650843f087c4724651865e37e403783c7076615dc048836b245e0d9420585390ca2314c27391070b3a1a4c3c4878118b21f243be920703ea23940a484c1226e11546289017073e100c4bc84f90a0a41dc83484a48ca3011401b865106630f1c1b5922f083601bc1b285770b260e7c2018979066241dc0768ee113b61404297826f11ca17f4301816708a611b426e84ad11ba047c04646518ca23edc46e465189da139c6b5433180de0f1c1b583650a7248bc20d85770b260e7c201897920ee3b844ed85010a5e098c13788e50bfa180c07c816708a611b426e84ad023e23743c4878b0e4e1f240c18e5f240d0cbe6fc80f71aaa313c03787d3163a2c840228bd10676158c6b183bd1e9a35849518fe108ae1bec38087510f4a0cc41978ed7222217c432887cf0f1a0fe27a6c563202a34b402680f71ec6355279fc04d1ec53bc68db84aa9dbf14142a64723830644dc3be87229bf301146fc8bcd008a39ce3738b989bf337e47398c4b1da700dc8b14e739bf2388e1d991ea9bf301145e88c4f0eae35226f1c41314192e3e4b4827b040603025c1ceab1dc92dd632d83190d892c4e92e921f00023da43dc4ae596263f424d7c1211b1d1dbe1c684ac8e970aa42318edf230103de07b876f008a1d2c7fc8b748f7740e48b6474b935e03dc3b780c5077201143a58ff915ca2f3473e8519205a079479184ed17961ee45e98e9b026e47643dd4b7f9e4620b4929474b808a1d2c5b84b7583d22f5a5b8c98517912dbe19286e281ef1dbc02289af17a234b407b81e91ac926be0f0876f935e1dbc6274a0d81a24a523b7c9af008a1dbc5e8482982ba03023b7c9af141a1dbc37381e31ac91dbe01b89af141a20a45918d49163e0e7c4258ef516da460c6b2850d0a4a1dbc2b18965129e20042bd80970c96047c20184ac96db01344d34829935e35848c192691fc10e3e1c784f3082220a21a1c3430dfd2d9e239815d1f812d462de8afc935f01144d78ff917312d360688f2896930e7c425804d21061434292857b12ca3fca232c5ef08c92cfe3c283d095fb13e433c83a5231e3f9c2c84af9874a48aa506ca0d1a5a2b960228ff91791288620184f90b7a19e47e5918f08d2449a506c37b1419287e3259122941b01145cc89af14192866153811c941b01145e849f185521eea499c45d024a248a1bdc03903860dea3a7c65925311d2e02c8de51da63a622d9c00f03b9123e1d380911f0611b409b8f4c862f026437f86f71e3903de02c85630a3237943a5857c818f197c24740c39eb21e8488840638c0e096a022c0631ea60dc47cb80631ea60dc406180451631) (ReplayFast.packedGroup 6 0x29027d7c1211f5d3fce00090ae9fd73c1c3c14fd7807e08627e0d04122753ebe46a86fb211d3eb62b4874a9d73115c75c91bc9f53017c7be4f9b9f8a412a7ccc4730861075e0eb88dc9f1b22ac55d407780ee240c37a45eb8526066c2f54f5d880a3d7a045c08b010e019c7ae4b73915e04a483f4667a3b64112331c6630b82199a556c30302d52aae5b98aab155a2a024ddc06906da011c7658087084e26ec9264f878666148c7864f7d9e563f3c8834f75808e0db403480889a7b04bc69e4b738d222dca31ac2c50c693da604991469bc70cb47cd46d7853a1b5a128c5f904a128362348a0c893311d46f1447d807e11f2058c0170161124624c84909ecf0f0c7be459d877a16727abc3971ee91dde2b4877723053d4e31f839c9ea33e3486286fb1ffd3d36239815d07d13d260fc90609e073e1469f4ef380be1a641e485b10b5607d429c8f029d9b0efc3838751001a3caa75cc32d23ed22061e488809d4f253c8f64e8188b23a02497c001125d3a96895835107023a9273fc3b51cf7471c1e94e578082147c8b74b91829628b2285c5430a152e364a791f097030ed48f54b7d807239ec8224b79a03a02f47f5452f8bbe14ba03dc5170ac60cac400874d0eea01ec925477385f241f2352d0d30ee614fc2b183b90b310c3e2d2830f0d492dce5558b73155b1adc5564b738d5e29fa556c6bd15592da6642805f18690d0e01f8343013916a62d481b71dbd2d8e76b812f1ece1ea400087051fbd2d7609b8b59818a39f2476c67911d9127e26f8457093d2d5e3c390b6969714345294b4788062bf4293852312ca3f2a5a2c46708063d5a281c047144e0d3430485030a5d2d0e2808eda967b0ccc00b801f1de52ce60a3863a966f11cc049833522312cd68af859096673f5c80b4b3181263d42597c1350f552cae39f877e884b13d42338ec90d32104486b8424964f1f4c00b8f62964b057426c4907920e2aea58dd12b1d72440a587c1291b112c2e0da85070a9d2b560a58f90959f026c3818701105a1e94565ce570b011b5e36b80dc84a30a0c128450b8ade142a562c43b206d2b0e070810d1d992b068e98708957b01641d78fae95770ccc1cf9004922f3a8c18680ba915f04a404b43e9879222ba071c3e901c6034a39fc7210e7e245a55cc0fb16c52ad601e923a90eb159c43a4aaf86da48fa525c7b9000a3a6c81340ff876a040438485670132026c0028001000e02a407e80ff1cfe409a080c94f0132001c0804a2b807a40541bb90c093ef01bc1e3836493eb0ed449348c983c614ca123c3c9119d09160488245048e0cd486c48858ada0e9480248638dee3a2a408c6f31d151f1e2b390148beb1aac36c45e1807e3c4c04c811f206909b601f8fb881f717d455d80fa84d3023c56740fb81f62c2a08ac037218104163c190290f0103ee134826d022a03ec0b188630242052c1da809b0df6253c3838e6b11aa1e0c0548f911192002408284550bc20f4494984dd0f8e2d742188b688f8f22144c88b788bc304540a5886302421bec73583b50e0e02a4004810508aa01447c8894f0f0623547a4826904da03ec0b1809501962af456183b507a24a4c4fb836b0f8d045643185e100be20445648115157120462f0805f10c60ed456286fb0e0e02a443185e12526017c5258115155e253c4c8878321fa2d0a33ec3230d1904561da8115023e026c37d894f0e0e1e0c0548f2b029228ac7e8867c82fb00dc93290a507a205f46c445e190c627d42f08ac9157117864fa8863076a1784135826904da045455a86fb129e1c1c3c18ac9157a20440288ad502d6044487e8ac1082e3d2c2798ec91fba2b2a56aca2b1fa22b02408c243048e2042564c03724812ad608f8d89156927d643189f50df62b165578115023e026a557d001166a077c44d8b369457090c123921893eb1c1c1da8243048e27d40548f2b02922c6c5158f85168928ae0a48243048e2aba4fac86304d609a412f826d13ea2cbc00683b504d209b41218247161e3e140b5811d08aa35ea4fac051167a2e040498f870dce2d72431c5e10b9e27d456a808f158a28ac59280c900863a9c0f08ac900a2017c7c3886317022d2c29a91bf16b92b2604780431d4e1c1c1da8243048e02a4795814915922c6e59e8f5316f92b261da870701520524795808f00863a9c56484ed065a2c9c5a38b1b0f061e8c400856703c22cd40f28b370cbe031c2c083ef0a1a14845298b38964f090c123811d08aa11cc3a8856717212b265bc805f15923e42592ca2b076a2c94593805315692c9e3838243048e02a47958149155d2c964fa8b0e94572b145154b1b811e010c7538b43201a2cf258ace7d03ca0502562cad513ea2b12582cb11076a2c22571c7871fa12b3e0218ea694571e0487e8b2493eb09a413680fb02c62b540f289f505522c524fac14b048627d458a8123013e28aa55dc5f504d209b40f48b0501f6058c55d8acf0296079c07d824315c60aa4091813d14552aee55d8b0a910b01a47c3836d11092aee09083b502962aec0f3809b0df61c1c73588d51f2202a4004810305522d647c28b56957704840a58f4904d209b407d81630486032c4fa82a903ce2aea588c7071cd62322582c1e90bea2c12584c7811fa10456134826d0486091c08a8fa922f92c1658283a50486091c56a8b0b161e0ed40498f4d08da)) (q (ReplayFast.packedGroup 6 0x3ca2102c617089107461e3837283973e4c1d0834e811714cc0f1852c810b081444040658192022c0e881cb00ca0212045c04706e2022a219c32b0efd0fee3e690ee861318dc2fd86c90d0d0a8e2fe852c8503236c35e88d8842f34f46248c80834f11cc1e58b2481bf1b4c2e1407d80fa1b5c54b407d8c02299c2ff8a830bf62a64312862700fa037c53981a7057a0b145368301064d037e3008a6700fa28a414185ff150608e42fe8a8d0bf62a640ba82c9201e1d0c3a482710fd21e4427f842b1512120435f866080fb17fc541807d149e17ec54c8445151212042198a850bce128c25c407d8c4a180453385ff1506179c10b807d14e61cec15e824f050249fa03ec5ff1506085c06f85fb1532180453385fd151a09fc126819114ae01f450a421788662a141ed85fb1532111454484810c02299c2f3874904e21e443f390f507ea290c10b86250c02299c2fd8a9906060c245398a6d054618d210bc6270c4a17f4546860114ce17ec54c921f14e60b2415185170cc5069e10b8a610c02299c11c85fd151a2a642f88a290506093c3a1874904e21fa43c887e7034e13fc2158a8909020fec2e085170cc913fe51485f107de2584542844b0c2a0f6c06c87d1081e211c26e84ff07370edc22b8f0b0989069e3f4860114ce0a0c11c85cb14e205dc5488a8908562a1430a839b23b20d540d3854e8947035c06d8a2908662a1210bc5c30b9617f4251821714ad128e5468557152e406c54842a38546111424d8a890d7e2a6215bc4a31d61043e0878309056d4a1616b9054a4ff295c1168a1490ff0dc443f5279a0b2026a935cf2d06d13cf679e80c0a1ef0a0c87b51c7a38e352a538c61314e12a562e485c294e306b48ec41b78b5606dc2d84a6b94e22a541608a6aa4d30dc461a4c4982623122932c3a10699497e585854f067200ca92ec03d24b30ed440a52538ace210a54fca9d153e1af453b524d86de150c864524b8b421b728dac40112ca46d21b0c61d0c360d82920c965080222ac80b416b84ca09840b5523f853e0a842284f939f2640d2919c2910532069215ccf1f0571022622280888cd319a433988c0a45f156c49a463186fa15ea27fc5ef0c6213fc2e2522b876a02a47e790fca07b11cc08b48698cae21a481e501586e23e2619985031d0926561e688ab13291f962b183b503f21f94002800123da3e220e4c1c904691dde2b190148b3324ec38787c90ad207e41e087770b3148a626281f50d2216c2912cf911f9e1f6a90fc2e3064d436627a90d8a43b245c0b3521980e615241b24497879a125a777c50d1ddd484e0648b149ceb01a41b78e7491f7159c47d520b80a61e047a4c7071e91125e24e8497094623fa904c41902c50c5e01e83168923102424845058a0a153a8fec4eb07b1456632f8ed4919f0f242db88ce8b870a7406e424d8be60b2412643f987b60fe22e0c5c10b860fda89ec49d09f50b7e16f9158a1db18048765055821e0aca12cc601052e0962074c0e920a90b6e06c80f2856f0b6c15b46618be2093c3a482710f221f9c1fb85c30cc12d2e1f78b4a9d1f0ed41d98c40919323242c845098ac60f043bf4197830e14842b38e8f0a12065c3b482c5227947de0fc803d0fc93be60298ef91d1541fe83f80988eef00ec49d87090e161d3437b91f706810ee619683b90eed399e7388e67127547e62719136a3ef155c82251f181f62c7a8f6ce6720c1479e2aa8816a3b7134c18880e70d4e176c21051d985fa035c1064f3b8a4e3cea033c067010d26be4d78c88a3a70c1435351b7a36e312a8dfd1a9237e31425c8c1251721471e0928d16a37b0e141c08303060a136a704d1bd1c1146fe0928c44a37b14646d9439987320e4c01947f58fea13ea4d5c277135546de0978d4aa3670ec473d51a587420d4a8d1c46d09491ed63da8a8a8edf0e043b74da59b4a04c46a04da59a82048c6d2519b97ca2e940938bfaa31f0c0c0b3518d80e60f148f351858782158c9195181870e4a128bec90d1a7545ce9268363078a14da8b5c6170c321b628a9d153128635028a9c65b0cb238228a5c3330a59451e19985898b1214b2547c3350a9d1ed63da8a8e94bf297c4e84aa58dce350252fc55b117d296e52d8a5f15491216243848512d529565458a550aae2a3a89dc65f159d06c618082b4817301b40ff80b8835f06c40d751278fb63f1483e503d8cae22f20dcc36106c614040dc85e51dc211dc2ba84929fe73fcc7be4f51877e3d427cdc7070ea202a422a903c9d0f070c7434de580be3e6c6f25119971a40ca88bd18d220d06be0d78032a1f718fc35150d9874a119c33c909d09560fbc08f86ec967b0f0c3e9836b167a01cc76f8ea0a1ab0cac7ac50cf87663f42744c091079a3a227e1ce9b0f7239823cac4ed1f863f42038c0710f29432e1da814b07a63f3c7c840e1904e0c440b2816b126e038408d50778e361cdc933495b855247940c3895b204d1a960fc86a49d6b36a41548d7c9cab172475a45df8bbe176423c4acb8f4620045654aa3807247e245dc567030e160445d81da8a13010472a418d806206342ef85d90a12497a52eceaf0469296e5518a5b0aaa2972551c55b0ab22a8a834c15520d53cee1998f931e75410639f87a8960b0ed458250379f223f3c94650358ada0f2478450298742440a7ffc40b077e04bc7a84a418cbe) (ReplayFast.packedGroup 6 0x8a42508925126208a44948031003a195449a82e5249d195611480630d6a24f4605855512590f763d3808b06720ccc0ef877f0452063c045806312720ccc6a786550cb211ec1c98383067214b4756860b0bfa247425288df126a137435790b30e921e4427983f51a7e34ec1ee83db20151e9e365822901161f0453987a7127129ce114808b00c60ccc53985311252382432b8d4e9d47064417488de94e73a8c031864b0452299c49a86af127a302c496855914e61fea751c33301160ce4151806301160ccc44b91530062007411291d4912f08a449847c18116018c19987c122a63a8c0ef88969d47018c35e864b1c0b08a46c3ca670456205a44bc0630d7e225c4d28c038882255244bc08b0a6a018c35f83331a9e195c6d982251c12266c45c8333003a009411584450386020c60147c18d96022c3d387c1112d338e4de8555150929ce1998335039e29ca44bc06313ba1adc4f282291c0a26b427d84cf112e05d4538844310911696012838b01763a8c2d290729573018c114887b94ce21ce115881a8f831f04435808b0a6a26f419988730a32353a439c3331a5114d619c83330a6921ae045833906660a8c018801d0492069411289d48a6b17f429a47c18d96022c3d3c2ef0d1d1b3619c914a8d9708a4045806310ba1b2c36688730f4e1afc35c887710f617ec31b86848f4f1b3443986cb01160e541c18333071621ac43b868f0bf61a141578d4f1a96345c22e848b0f4e159c3e0486b8d96022c031833310c3353c428c6571a951b36114885d00c61af436086b710ee21ac43d86cd10a205d4410844310c11b2e114885d00c60e4c19c8333066e00941c5802f20aa2ae443986c10d6e21ac43d886f0c321b2c366863723e2030408b88510ce2230449f860710b2215415f8d870296338a6a9d1f10ce20c2255cc22910ba41542fd861706720ccc19b8ab90ce22304876863d10aa354c42c505580c60e4c1c184ab10ee12b435e843710e540de4e889d90d5e275280dc6b513a13cee58b86709e4b0e0c00e822701453c2e267882694bf0ccc34542298452297a605c339066a302a2c6c58d101d297e11388129397297c4db429986720cd413182990a9e173a2e0c5c11895168e19c83350b46272a782c03d10293b1e71689e50d7226b2716c6bf0d6626c2702c6bf0d822772624cc4913ba1b044d64df3872a0e0c19c83330b2207b41074d53857e34da69ec9e10d6627724f1c31113c5320635d892498931af435f89a8981716842a547ef86720cd43f7892c8937126c4e84b698aae22fa592c6190c6e230254cc9350aaa24a2126c27f049925662ac8958951b1204435495386660cd40408372919b25644ae86af12c5231e14088cc8ff72a24463458d92a61fea107c5fd0a65022e04583350672083c2a58063151a08a42c6892d150a272435f89510882267a546c08b041e07a40f182cd15192a461b98893888e020a045c3950706022c2c88893136e15542ab89d111930b9445f4893841e0ce419a854b1385022e031820f066a0ce42a583330116163c2fe8a670442173e4e889c30937156445f420f841e0e2c1ca85b9208e0e0c19c8333066a097c24d82630c4e153c46085ab0c6e232224dc3950706126c06e85fd0b21097e12f85cf01b9083e1c585b9112614e41ca85af13a2156410788be9127079c1998ab907160e542dc904700c60ce419a89c3051a153c52f826304de06dc4db8893064e299a449c39507060ce4015838b129618dc4494a8d86660cd45468a910a7e36bc6f98ab519d12a461998e0519e62ad46db4a85950a2722546c333066a32146478c3516d23c12544c8a50d7a230a542c9c50d7a24b2541c9590ab22542539c37314e324644ac86bd12b929b64ec89d10d6e24c2533c9d513a21af44984a61934a275435d89d094af23a435c88fc949f276435989d49487054c7924a29a0ee1c2246cc2a9020d018e0318c5911b228a41368d6894530cd46af49538ab2205a46dc95312dd1fbe14688a4859b00941c5821504563a8a031c0631ad10ae61c9802f10ba0b3415c893887f7183412d406383d2018a16fc55712a1018e0f081e500c50a5621484da80c70a54115809f10de0a54115822712623514064806306660cd40bd817f02e20b7c6fe8c0b1b7233d41d780391d8d0b7e16f81971c5a40dc68842df9b8a40dc670429580c60e0c00e80a303ca351414a905511b61ffc40182df07f61ff47c182c50d1e206a14ac1e51a8a1fdc3f787ff052a1fd64b08802852b05d415f82948fdf1fdc1c1801d03ca351405188e112c2200c0ba87f5052b1fbc14a87fc92c308a440947f58fee0e4c018801d004a0e2c017817902ea0b2440487ef103612843fa48db8706007405190550ffe0b0415f881b0ffa1a3c87981370f99018e1c1801d004a0e2c06280bb1d46028c0f08211250a079440187ff1a8a0b0415f881b00c61ff246cc3331aa50b8e1c1801d05c6028a44cd0e90f011f9e19991a08eff180c296473b87423cea333c1c30ccd095e06c828f04ae188a36bc7810d9f1c1c332c1f9209d140e1c385028cc70e7c20190868cc3024c2368b008c6b1d9c3c2928c8c0304c494345cb89e245ba2e1c3b122f1138644c8d611ad213846b145c18d9e352a27fc147097328fc10bc21707db04b40988c50871b005c00d841307da0e341b144a38722))) (q (q (ReplayFast.packedGroup 6 0xaba161c13b023e03f412c82810452022c031833310c224e2157cec7127a24e4358892484bf1934498425984b203f430b8339066e14d407e85fb0276047c0458393066600bc343863d023634dc0918d1684b303f42fd813b023e022c1ca838306660e2c3478685055e07942e041c781fa09241148259038e24e407e813b023e022c031833906660cdc140915305e23b0c2ff891d090e352a12cc0fd0bf6093612f8b24838f03f409d811f01160e4c1c18333038e10fc256824d0276047c07e81c7087e0e0c1c984ad066625ec6a58483135a0b5412c41c7838e04ec08f80fd0502022c199824d849a353a140c393070612ac21b84ac849b04ec16583330502250a0e3c13b02f705ec424419b93aa1afc4d240fd81fa0934031802f0276047c1c9819b023608a453382ed14bd03f60e3802f0276047c1c9819b023608a4045806306720ccc49a82c314ce24e46a78c0b0cae1aec542892501fa220c18884cf0d4e17242968a98858708a449a81c705462c9430189290ab615543f741c7805e04ec08f83930336046c114833305ca24c417685c104520b9416188df126a018c49e86af038e24e2161c06304520b9449882ed126a24f435782c312710bb609d811f0706007411580a285cb0bb4031419b80c60b940cd82ed849a0b320cdc06304520b940458935127a1abc49c819b11be071c17642e58452018c19c83371d860b941848c49126a320449c43098276047c04583930706181425382ed85b21a3a172c13b023e0b5472c40fd9202047c1c98383066603f46c784ad02de10e441542d5872600bc08d8f0b022d0b3669e86bd0d6e2792161c02f0276047c1c9808b0336046c52f42b98c3218dc8f888c0838f08a409d811f0666071c69b82c305722402151c333162d093609d808b06660934347828183ca46da12cc333238d09360318333038e0c6469b41c786720ccc19b8b191e75066e303863d05aa1a1a09dc19b04b204ec0c782cd0452022c031833906660a8c29685c90c06299c17288f713ba34f413f824d18160c3c3a38a8505021ccc0e3819d0ff5071e0d68333066a071c4ac807506e50b96045833300c6096411482a3067214b43018a67059a1af443942a38336096409d82cd0f4e1b2c1148063067200c400e8335034a0a3415186bd19c61b0419c8335051a12842ee86548547066c09d8031003a069412c82cd0f4e1b2c03182a3094226a41128670854704ec00e819b0062069412c822900c60894533419b84b20b343d386cb0452022c03182e514ce066c3fd82a30d7a34f46058a8505d2155c4dc42e986720ccc89942a380c60964114808b0d961e9c17482cc8337066c09d42598276022c018801d04b2493c138c33906660a8a12cc24900c6089416681bd1192438409d818f0f4e11ec365886b0d7e23cc4d289b70bee093424e842b0e9225d44c6879107b60fd209dc13b04b204ec16687a70d9608a4045806304e21af4174c87b05cb018c25082ed05c909c609d82cd0f4e1b2c045806305d209c425082e58c0e1c4c1ee42719c0a018a09dc2cd0f4e1b2c114808b00c60ccc17282710612299c6248d4f0f1a277447b8d3d0cb208ac2d2813b1b52064411287fa82770ccc19a813902761cd41128a89032236bc6be8c6f1e4e33523c6c2710612018c16686bd15710c2613882cd0f4e1b2c03184a106121ad64d286718d822742184c063059a09c436587a709420f7430c82e506720cdc8f886710d6a1b0447b878d03220894184478d86660c646d446b593521ad42ad88b48d6b0ce419a828d0bbb15544cf43dd87ba26c435b89a887bb1b0435c89e0861322d436088c284e30b343d386cb0116018c13884a10bf60f742ee830902d222d435c88ca8c9b276435c89a48bbb185c3d38339066e14d612f867087bb09c42fd86cb0f4e128417282cd0116018c1ee85dd05de1a1a1eec5fb0c2e0ce419983370ce22304184863d14ae06446d482bf12161ae448a427184e225743d38393070610ec22084a484e30b9416687a70d96018c1c9838304e20f742898e2d094a155c605843b12a1144e220822b100d0f762f786bf08f623cc4d2842b032212744c6824d12ea0f6c1ee874884e30b942f782cd00c61afc3d3847b0d96144c47989a5085612744c6897507b60fd43c98271201e1114420451385ca17bc16680630d7e1e9c23d86cb01160ccc6a7864d044a227c45a8239093a10ac45688b10c2a0f6c1fa878d0f261f3c138851304990b9616687a70d96022c03182e50d6a14d44de86bf13361f06220894c8d6b0ccc29889bd0d7a26e2172c3390666128417292150cab266c36089b885cb0ce419b86170a6a266c35c8d5313810b36045833305ca14c41148339066a24a444b82cd12721954452828d138e2a644964655845224a416689390d960bbc114922f05ca08a416689390d961e9c25089250caa237c0c8808b0bf61a1c31e8901066600740f98eb5013e3e0a32ac2290116018c30390eb0d0e24d431b86b512790b3644b8229059a24d41128654859b08a40458333112e353c031865905ca1e9c36582cd044a2292166c333066a1f0475182cd1b5d1f061998da921d6064446f42cd866604e409d8ea30e6a35f46378f27059a3352172c1df05c919562ad88a485cb0ccc031822905ca24e40458d4f0cb234da1eec79107e90b961ee87a70d96) (ReplayFast.packedGroup 6 0x244469d42d585aa276216fc2df0dc2018a15cc60316490a064aa810f8456020e403810f0882110c14080830572180c40642b98fea204c15c806305020ce419982e30d6e16244dc42e3a3e20a0459282e31381020e19c8333003a009419a837301060a348f3880e85c7204c1408339228d0ae608782810daa204a141c6170759043e140810f0bf60ae403186d11025043e018802f003a0094404896110060a0440b86c100c6043c3fe82410c0e2c9437082250505043e4b08803102e1b0414090950fbe1d7c0bc831d0fee1ffc087817f0fe50b7e35a89308573202c4b0880305021ae415c881e85ab406c4d242d186720cdc2e789cb0c360b343018ed8859b0ce419a82ab0a950b2e13b826b0cd10b0e4dc855913650abe461855511710a1e2f6828685570e5400e802b004a0e2c0178335036e497c2d542998c2e186436d425793a2263412b8840851f27444e18555136d0a2619c8a8e850f0a14155909482770a3c144893480fb04ec03e893885030a04112881285030a1c40b87e7003a00941404287903601f440982838c3e0ce419a85bb0a961632140c893010d083e19c8333041d05d6234817484fb0e5c7f842718506093a12ec06922e509660228bca84a307941bc4249807e0d0211dc3c5249908e6279929081bf17ec06f422f878a486203ec64b00f908361e2846a838f0eec77941ab89c61c8a0d4c46922b9067e7358fda8337169c7b341758bb60e3a0b4c371166103f61c38f5681c3049c7a140db876628d2044c131235901f606d806300fa0224530823300620074012802f102e1aec40440898112110c06d80e1011208bc199801d004a0cd411982fa81c3022406d819b004a2764182842901fa183c4c6816911e60834809891310de08ec2218841051e03640b7889120e6133c2c980e1014a4074103822d11ae22fc0d482f682d302240b48443108105a607e808900c6066c4ec8429131a022c06d830502d20c9c0f382bd0bd2183c19c833301b243dc3a187490fd21e4421a897507b61f441fb84b10c9e474c0ba85c90a5a26da0b4c07d0532036a07ec07d13a102264aa80db045e01f404488a918162a0a044c07d119a018a03ec16901b60a740cd807d064e0c14161407d82d2110406d819b00fa036c0448f25013e0b8a044c0db02d2067c044880701b605a4012838b0436032c0608a9501f9022600e80250111067e116880682d305a44aa8447087605a40e380db053a066c0b489d9060a0c9c15e89a50be625d4420848121ee1d243c8842f108e26320b4c0db045e08cc40382330666007401283351521036e09d80db00c605a449283930706246421d891d094a12042788d6082d3036c09d816881b704ec49a8063033624f40cf88df0be60a1435d892501b6209c48082c514e210a427d892108f610d448e824f108e1e443a440db8276018c49a86bb124a067c46f82850be608e40cd893d0962133426789211106036c0d58901058a29c412887d10491094609d8935050a18ac3cb4249886a24720d5c0db027624d4307806314ce066c49e8339066e190c761830b061e16844638a8505fa06b412e87990aaa1f4449486091239067e124813b00c6299c0cd893d033e182c6058a991509067e30c82411182299c49a8c0b150a2a64199915f033e15643fd419d833a14c20cdc19b0276018c0d586af126a1a4481b80630d5e08cc40b420d85220c0416883268357066c09d893900c61a4481b82331035066e031819b1806275435889a483371a44031839307060e2c0cd81ab088210ec21789ad094a264c26a84b709de35aa0d5c95d033705ec03186b10336266c0bd87c0833718bc03186b10c22022c2f781ab088e110421d8837085e09244b58983033623a20d5c0630d6206ac4a48437128106ae31780630d6218444a4808b0bde1114124842b105e238c4a2819b87b605d611c851f0a1e414412841698882246209dc063062604ec34886b3055e05d4166413b82d2018c1898a71027605a44ee80630626299c4f28c0b150a15643fd8953103505a609d8169135a05d6220895c82d304ec4ae84470302212209dc0630d7e04ec0ba81ab1d8e066c18785c902d209620d5c175027610dc1068c030882168c4b1842b061e17243168643088a05a44548941129a20bc4a2890512a20a1c0d585f101b218541ed823b05e613f2106c06306720cdc19a90e10bfa09f4222817b149e25d445f8841138610ac76185f1050e184c0d5898d1226036411d82f3058208343a1824f038f09244794175827605d40e3827105020b0e220896285030e541c5833520e61104140827d02f616ba140c955115225342d082de84e311044b180fd0b9205a20e3c0630d7e0ce419a8ec711a2476c17a89830c2a071c1248169051a23a42ff899f047209fc4b581ad1292111c41b80d92131071e031819b04b23b1a0bac13b00c61afc0ba8ec70336234444581c704b309640bd899a84b322d46058557133d071e17a80630d7e0ce419a824902d20a3447485ff133e08e413f896b0c2606b44a4844704b220da0bac1c702e9096680780d71ced05d609d8891088a05d442041c78a2604ea0bdc58b04e104ee03186bd00c60c4c6c340fd86224422045c0630666022c09d811f01fa071c12c82811a9e05ec42889e482f7018c12c82c302761acc0bd80fd00c6071c12c8229088a)) (q (ReplayFast.packedGroup 6 0x1d7427a8ec90292102c05482f9204909de30d924684e3119c279835884bf00e433342578e8210d4529424f9eaa3cf2126c467084a0f24444424382321a1a120c39707d108fe2338fe8847b16dc5a3423390c61e12114c6f9216d086e0998972841f197c2bf87bf240106ce0fc91ed1ce10676229808d08a105fe0fc8e6882f70f4c3c1880111f504ee47086e0802b08f411f8014821f06cc11b40f38cf20e9437585e1072e3bba075cebb144d037e231815509921eb43d9871b0e22042c0048ef68187024c23b8f8a811b182448d408b9f02020e1f783508103017c1dd8ec500063c9a03fc08d01b501f6137822f0d55018e00e89371ea61a9a018c3af00fa1f6a017c1671e7900ae92586e2804b01bc80883c703ea490c1b4401d803a020c11180630062022c36486d1059a0bcc0bd401d810608ac0318281003a17f43668df308761104012401d8502020c4a9801d02f500960128393070612947288082804b0e4c1c184a500620ccc061401d80c6185c018808b067200740158025005e0cd4166925f0a9609ac34b820e80c70a0403f80f3045200c404580df0db610a4199833500c60e0c1ca80810b2205fc30d90c70d2e23042f3844306e601d4356825681bf018c040803101160ce419a85b70a9501fe03180f3045200c404586e318161b72031c22901be0a040418333066a24b4075899f06e601fc03140eb81be2714114892d051600c404586ad01e627242f482810852262431187d901d60fe421a897081e708a404080df043603cc496810f0482090c47782bf121d043e06f80f3021e267c0408031011619cc1c98333071619a4592861d111227344c484b716d5043e06f80f30062022c36a89c281e70204018808b05960a22061c0f31a9502060878333066a0a041b980c30502020c040803101161ab419989cb0a622744479818f050d030e17480c281bf037c01883330276353a06fc0df0b16020c111849a8277043c06f857709360ccc0ce40df8a720a0406f813b055d086e018808b0cf60ccc5a98b550cd1083e31288c0840b00dc0ddc12f1485068e30e820482ff0a8c018c083006205fc040828082ff0bd4140411b875e4a3403ecfc506b500c608d810f050200c422089ca806300c4114807d021e0a6408d8339066a1b8c36f862502f6153c2a5826b0d2e23020bdc9b716d2270a08dc031045201f4356833906660cd408d820f0a660a042f3810f0dc6110c214837300ea095a08dc10f02f60a04018822900fa05fc1c983831e82020c19c8333066e0cd437186db088610a41b98075034614b476181ed03de394408d41a3806208a403e86ad0bce095a0c0d0d50f0105ee0bd8281088200c4114807d0c4a1b340bf839307063d0419c83370dbe37cc76181ef028e046e0178393023505fe19983391d5a00c4114807d050210d421d858b0dc503ce079897b10ee120c4d640f3890a2a3443240c386720cd4147828d1395018e0c0883c8063020c12680f30062030c031822b04bd030e01880f3021e48f40d180f3049a00c408782df0502020c17a80810bf605fc325801d008a06ec36691d105ca19ac217929307260e2c26a82ab0106027c08f8329239a32c465580c3196906ee0dd817f0106027c0f941bb806203cc087923d06720cdc8f8887c81bf0b0c2ad8557138900c604180df046600c206fc22d010500c6079824d0062018c06f82d48063020c8f8828106660cd417b803083232fa460f8b05178100c6192831f07160934041821b01e60e4c01880250322136426a915b059a06ea0c8c33505020ccc16386d3072a020c10d82d3071609342d8817f05020e4c19c802f066a032c0c8811d155a09d412741918da60b9c0a1866b0cea0644460417f81e60934041810f02fe089c16f424f8aa6173a0bfc24f0da6043c0798271134a05fc4984271821e21ba127c10f01e609340418063044e097a0d1d1f10cd1064604180810c36173a079c0f3050211041758607032217ac36a825b0346272a0c8c0f305d60c5403180f305021104126808305220bc208dc11b125621ba09dc953010503ce1408333066a0dcc1408083010201d413b84a1088609342208435085247c407982e70192051a079c0f311be23f409d88f681e7093c3ec87dd10621c5c079413b8d6e018c36a82d081e712840c8813b01e609c406c896683232114412904d03220bcc41c42718bf2020c16c8270849f128404182b90bf209fc09d82850e2a20c412782d9857a394213fc84d108a09fc41542b992ee0bb484a4285857224d44158921050a0b6a15cc9cf05720b6c426827f10890ae64cb898f04ff1adc84a42778502110c114827705b218f421a886510aa217441085f9057209fc13887490e2e0bd403a82db0852219a17ac333066a0dca16cc27705b20a040418333066a0bd4031866d0cd624ac17bc0c906e50bd61408229049a043c2208a6c84ef47c40418229049a0b9413b82f100c50bb64bf89770d6e247213bc24d0daa0aac172828106660cd417682771182180c1b986d50502020c04089ca85db0cd4140833306e60ce419a85530daa0b9414082ed01050bce30183390666163c29642f1845629b216cc393005e046c16c8f1e85db02042e742e58c2e17ec46042c7808a0dca15cc2c7057e2162126c08304560a040418953049a47c415c89ca849b17ec364824c85c7) (ReplayFast.packedGroup 6 0x3e9a147c56d119d095e286835081071434041401583c200541d38497071e0a3c12b8379088a07a41844445957a12421bcc2570922125c00a83a7071e017c7fb8abd17b1095e1bc8015074e125c12b80b109220a3c1c781e919be11145e04379892e124400a83a7071e0a3c0f483790082199c5eb44918922125c14784b6892f005409b8256851f00541d383af071e125c8f5828f1791125e2bb84910a62127412b8015074e0e3c24b80b101ee30246f78db6893b1f6c3c0876d002a095c23683a7071e12441aa8373244a12bc0a48539022e006c051822b04462952248c1e1002a012c0f283a704ae11b409b8f8303d226842868e551f6a121620188b309f2090c25644658afa18cc1ef846486f30de400ac1e1002909fe35085b08383115c26f8909216d005600a81c104fe0114661427f84fe07040f484910a3235b213fcd2f038300541d7827f090a13b47e887830f0a1d3437b90811e3a07a481681c0890b09fc00a83af1fa232e40228bc9231634a213fc015090a09fc26483af1fa21e1437b8f1d03d2095c1d1808f17820c2412880c518ca0f346118e7d02220b2c2b0912084ff12140f48d32802b09fc00a84a5075e3f443c1874d00be3fdc24e9081096f07a46a7449d80be3df412b8d3307520c5200ac27f094a09fc02f82571efa3fdc84d849d002a0e8c0f48bd7202a35c224ec05f1fee0e8c18acd351a660b7c698427f8fb61e0c400827f062a0bb469743158fb61e0c40082ed0fb61e0c40087a30aee34a40f2831484ff09fc02f87db0f0620047fb8f7d0aee095c1d1848505da37545f790151ba112160f287db0f0620043d183af090a13b48168d2684ff1f6c3c188010f460ebc03a8def23d612dc694848503ca349a12bc1e104fe095c6f78d1284af127413f82570fb61e0c400851305da26445ed45139a260a3c68b449d84fe07a469044879322353a13fc27f090e07843ed8def1ff21e0c3c087071a6a2b5465c81e518ca349c0a4812320ed121e13f90cb03c21f6c3c18801090e01141768cb8890f1f6c3c1880105da2f220d6c577035909fe0f48257074e09fc5eb8045071e0794663811f093a350213fc27f198e078407b8d3303ca35d478e8d4118ca1bd409182a902920e5213fc3af15aa1c2438587070e361bdc3b887811e3a434c7ee8d331aea35dc0f5827f1a8247946b844458a3e121a12bc44504ae1f6c3c0870709fa330c56a8d1c899722ac16544b797a637bc697444584ae12dc6a54257875e0cb40f484cb24263f443c184fd0a2634842b38e9f207211541d78fd10f021db4383878310022f1c65b8d1f00b23fe4812922b088a102c0a483c909b60d6434c82571a4a14349244513899613f41d78fd10f0607a4196845d160a3a7c66344fd818a2c5226cc2591769132e0f484b71a2e11741d78fd109961e0a26ac7db099b146473c44cb865a3a7c6a744b783c212da264c045097307a466344b789720ebc25b44b9875e3f443c1918b0e9a42046898bc9160a011465c44b79cf634ba148c05f052112960f48d6c893b052c56a82a9072a1c2224dccf5047e33ba083c14b0552048c08344919f6a124224bcbb71bde3352248cdd3183e121e02c8e8b0dea1cac551448589da1092240c1c30901120e01c814b038641aa240c18716f90c562768d331a4e145c18a44798a2e0cf4400856722723a7a1c1c38319b910be1e4842e88d711c4165445997ea065c5fe44479c1637540cb8dea888b332456a8d2288870f2c41444418b763972219c47324d910be23885750595109618a8b4b018d0fe601d9186862b197c318831487ef09e4139816311190fd627984d687bb2ea45cb809105b50eb68718596873b03dc65a41c18382301a1cac71b0e6e041a1c9c56d1dd90e2e72a838a871f0324844438b89f225f2058c0b11be10e0e0cb8d3e86f3017c7be8dd908ce0f241abc4f321bd0ce61c88fca866f19e48b58afc866b1f2c4ce433389e2139c72643298cfe3d72192c37d12450c7632f8131159507060228cf0835b0cec28b853106e6282a00ad00d0f021c1c553876d224a06b430983af204a1e1437b87830f4637a40a7815100be3df4276832d0072411478d8015038205bc79b4277840e09da18ac65f11390c4e309861506ad0ab622c82ac861f0f24824888886132f0407b8c2685f715ac3ba42f980363eaa0e3d00d0082451208dc56d023630ec17c8f7d0f0232a494681c709e232ba08dcfe70a72046c27884e7195e462465442f980be3df487483c919510bde386808885eb04c40928bdc85e71a4436142f1874216f48e18a268483090444042ed8ace3982157c2af03ce394425c42eb807a3ee2174c3c911310b9e16a847881cb132c26886e0803b007407240e9803a03a20d7c01d035d0b9600e8e8885bf007479042db803a221216cc01d1e190b5600e863885a70074802419b803a066a168c01d1e690b3600e8e84833300740cc42cb803a0e72019c01d00650b1e1e5873a8587159c7e191c085730dc44a342af87420d3c2c58a0e8557147c8a442a38e5a409a14cc73f08650a463c78ef685130aa423181551e2e1c2438d87370512042a147c3af14710a2e46a8780838f15b40e340cd819a47d20e3c5b7038d0a2600781d4850f10f48134285803a212c1cf83cd01220d3c1a68525092e12448da42818a72266213fc05908ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0xabe0498f7305950a1608d80151ac9062e0c6803307d6034a08dc01503d2313a07fc26f046e0b8200ac0151f92062a018c7e517b100563ed87810e0e0a1400a80311efe2f6200ac7db050a1e043b6907d08161e0c4a7811b055e0b1c42582e9002a03ec01883af065a2adc07f8e9f178e116c1688bd4850b00c45d7828500620c92142c031175e3f1c15782c705d2046c0188015075e0d544a791f111360f5c1e680911096013455b828502020fcc5e342c78fb600c41638bd2875b441c61142e980620ba45eb439d929e04a404d432581ee2f62178cbc70252466a08dc3af20b2046c0c5c88f0029046e08d818a858f446c00a426d83ce436a0c5cbcd006300c400a8045058e09b493b403180be0b1c0c58015075e0cb43ed912700621e0c30a853d10021cdc09781211efa159c8a08ebd08ca3a7a163cfc9013600520c5c015008a0ba49498487002a0ba494d82c71322062a163c2e9002a0ebc24b8d6c84db077c157418b802a011417492931a9d046e136801480c3128c2f24015858e379400a818b064a3104030811b13220bc2192c015031603dc62b4061864a00540308c3d0316310424e8015064a0abc0f18c3e864b0c9400a818b01ee323a192c18b002a018407b8325222e32ca163c18b058d0c4e1d2913e80c3046c2798061002a046c233818b075e1f6c3c487810f921db41898c351882257c8574313875e0f2c1898c8f23d60c92189c53f0ac60eb478a4061802a12c40c5811b08f603ec1d78313186a31047fd8ff70f0201843b68f1500024524811851b1e710c4e279846701220e741e583a5065222241658f1102ea0ff484e42d188ce0e7c04982d1120e22da0c5c18b00be00541898f7d18a50d5e7be8cb08627062c1e4811b08ce0d5a0c5c18b055e0ba408d801501220f341ee83df009a31543ed878310020ebc196831287bf01141748015075e103400a83af191a32c45d4918b220d0f7607d811b07ba119c1e682af0fb61e0c40083df08e213cc444447181222aec2b9856110960f3492084f316910f760228015075e0f74206cc4b23d62e621eec2e9023600546468abd07b90c4e74f8455202e1584189857c87e70e7c2368139202e15cc45592411fdd0f7e17483f2862714344d342e983c60aba0c5c0151859046e08d818b00be00547fb8c568237062c02f8015075e0cb408d8f7d05d22bcc57b8cab19521f6c91290070062449c3c187890292053c0a8814b03ea14e42a0840b0f3a14cc3488699195e13c474f83df081a1e5c3cd87790eaa18cc28942e983160ebc7e887810eda12bc29e831320fa1e0c400805f2456053c00a811b1efa0cb41748cb115f6071c2b384711d3d0ba60c583af1fa21e043b684af0a7241f42058707154e07d402f922b0292046c22085330d22062c02f922b075e3f443c0876d05d212ba238c4611d010ba61d78fd10f121e743c188010f4613b400a8c5505d2316208dc4710316017c00a85b9023511c61d78fd10f02062c02f8f7d0ada00542dc90e90792314a235c47320690c9607b84c883170054616818b08d50bce34e87e0831712cc00a8ff918ae0cb41d78015096640343c1818b0f021db485082f318a647bc62a42f38a723f9a0c5c3cd075e40343c0876d214214e481287890f3a1e0c0c582070882102c2768015075e0cb440087a318aa316474f85671266195c22a8c450af605742aa82f309b5062e1e683af201a1e043b690a10a72024407d82af002a15b41928ad71e123ba42948471031512ce2a98015008a30b2230c65d0a2a15ea17dc46105f511ae00a8c5087e7005462a433d8a360fcc19e445b88b641ec3c087070eda3e4425e907c88b712d425984ba87270e942db8392864b2af4625418b83163b6a095c45d02550bc600a8ff71ff2017c5cb42eb8ae211aa0c5c56f03150ba632b86c30d8a15540b883250af50abe1758015188e06f66f781bc838f116c17d41bd837a00541758b98837b14d426a81c7037a11ec02383710b72005415741bd837a017c7fb82eb058f005462b41c7837a14d426a82eb002a0ebc0e3856d058e16e4178855707a20ba464542f189da14d2163cfa90379071e02f8ff705d600540e38c8e837b14d423d84d501f60bac00a81bd058e0cec1d0804705e201145699269187a072c16f91bf027e217a178c04706e249941f7849f185a11ec07d83cd237e2b5c0b442c78a6a0bac00a8045186a071e28f81c6837b157c2b580470a6a135407d82eb002a0d541b8852d24ca143486383ff058e14fc7fd8789008a0bc43748c4309d606f2163cc41160e32cc04882c68ad70bac00a80450992455c61a455f8a6a13542b58047216e1e2437484df05d600541aa83710a5a499428690c718ae06f61b8853f1fee157c5438051037a10e443f456b8a6a42dc3c184df0aae115c17580151bc6323a2accf6f0695155e31a90808a6b0bac29a8553802a2e6229ac2eb002a1f6c3c1874d2102312c4c88c508a5b0e8447344d589aa14b2299c3c909b60e5c2da452d802a0bac62a45138c421b0a264cbab008a310225dc7731f2112763ed87810eda1e243e483af0a7e158c7fb8f150b2e12ec7604315862a344a175cfbb05d5125e7f1809a85d71274175849717920bac4c88d2e893b0ebc88e4497875e11f4860449193222acc5a38bc4888b006c78f437999b601145f743098d22) (ReplayFast.packedGroup 6 0x8a661b91011745062e1148e8a81bf011406f4169a43a02ea06fc2e10316198406f808f1602010c1e2806906de432462e80e31ec20e6206fc2e1031605a406f8661058e313a06fc2e11f0a0f74170818b0cc205a406f8d8118e633647d78dc881bf0b840c5866102d2037c14481e71a750a266688d0118720c2447840df83ce0b840b4818b07ba34ec33083c500d216e41b78c5d0816037c81087030df61cf473581071a35037e6318ca1077e0aa406f82890d220fca1eec3dd05c2062c330816903ce45f21eec40d07ba062c0b48b0d1872100467543dd83ce0b840c58661074a05a403483dd08b6440a1eecd3b1b1a321c1ee82ba881b062c0b4840d132236c2206c2e1031619840b4899119d636346438e01007a41fa145d0850e51062e0f4818b02d20a2c6e38c9f25461d62145c2e11f0a062c0b482e1078a10346398cd91b9200fc1458fde881b05a4206812f189d10360c5851f1e2605a4627418b82d20b84206826903163522206c16905c211946438ceb1b6237fc1e2840c88cb0b841d0910300d2116e1b68c5d084e0b8476582231ee9103601e8fdf05163e14700428b85161bea0b4c1e902d10c961b78c5c85170dbc8824231876a054c27384c0831715b41d4808f0926010c1e2823103160f141b683610395062e2b683a9011e124c02183c500d20db462e822f0836062a118d12b06da0d847b9416985c205a41458231064a079c330840d19961194666440d8242423c7898285129e147c3c18fdd19c10c96118828b05c23e1422d423185c23e14118828b05c205a4330846b19aa333c677803d04310a2e145832508190a2e1708f8505c205a4330840d03ce39fc63b8c5b18da441c091828a881b0b847c2847088030b841e2866108ce0fdc16d83a5220644ac0f384090802148c3fc813d0bca10343f8447185c205a4118846b0cc22ad41da8db51afa054c8838121020911ae4c88168881b1a742dc82131f4d08c60b48991189505a61708f8502d208c4235803f08e2336c2068d0288e300fc81986ff129e1d9c3c18ecf24f511ae118816908b730c48d98c3c82d30b847c2823102d230d466a8ced19de0ff6097803d09da0ec48b2416983ce05a2118c2e11f0a08c41fe845b076a11ac6e88153220e49bc082446b807e147c8c38d6a88cb04b43ac445b98ea46cc654440d8a3e461a1fec23105c244c41e2836f21fa1e0c3c0874d220a420463b423183ce08c21facf6106d108c61708f8504610fce0fa8fa684630fcc62881691c0e36cc0c6c4e724b905a6170836f078a0d8411780fb074205a410b8231005206321f9c0fb05c20f1403484ed07ea0dbc62e836108160fcc0978f511b6a0e8488181690846051c0b28b911b090fce1f98c6e87eb0ed41fa803d1fe90fd627680fb05c20f14034836f18ba0fcc645910522290fce1b783610742440c0b48423042e051c0b28b91145a054c633423180d20dbc62e841308360f141b080fb0742011c8818169084e034c7658f75006608c407d83c50ada411c1f9814310d90fce1d082af22550fae0b590ee872713c42738e2885c303046aa80c1197e079c17080c11a550b8617080c107d600f404c87030df61bfc39e8e6b0ece3b3c1f983931322362c0838de087e700f4897809885c3024c1da80c107d600f404c86ff129e1d9c3c18ecf223a441c1f9899105c10fce0498e1d08d637d21f5c0c103d231321eec7030df61cf4735810687271bec73587030e7a36540838de686bf147c8a285c2864b00fc91d42ab876a00fc15542e185b637da15fc3b1076a33ea142d0f1072503060f481e303ce030400a8285189d0a4627491aa850b0a14049856d074a11b417282d3002a49cc1488cd9007a0b8404e86ff0dee3c744c88bba8523005414886fb06aa0272148c05f002a1c1c7958d62850b030400a8d3b0522318c6c0803d0b7215b4486809d0df61bfc37b828519a2011478e8be2850b1db438383bb00be0a147c88aa70792119c0a481f50b5e14e41af840b07e90a4614880c08577418c04e803d1b610a462b683a505220b4c23383c9002a34ec2dc8c4f024e04f43f8832510a6084c1138fa710b60aec15f885686ab00f46964291802a34ec48691f10b720d5409e8291040e0f340228fa7127e0f741efc5b9040e0f347d383a505ca02442b6802f0726164403184950622469400b81a087bb34ec1b982a9146d0a4600a8cc1002a313c00a8d3b024e358c14888d500061bc2192c3a504b6183433f84ac86131bbc8f242e989de193c24542c78242346a08dcb23163e179207fc77d01670f340a480b306121312060c0151ac2030408d81e30b72005407f91a91a5a00f404b86fb0e0e15b4787828481ff03fc060811b03c60e8402f83bb002a0b7c69692a31ac600f4521428580be00547958ad51b3503fe08d801503ce49cc6a480151e26078c8d340c18aee0a140f182e90182005466c83171775030616381e30b7215dc142801503ce34ec09991f1074202542b68355079a081c1728fa708aa026c38087a5005e1644325848d07de469400b901d0182051c111831109a224dc339825b114234b2017c5b9079a081c2b6904707423f9c0488f93055e03fc11b827504c600ba174c015008a3302170c01519d61d6466c42d18a3e453a163c577050a00540f38d3b0266078c23e80970dfe1d9c6a490811a59)) (q (ReplayFast.packedGroup 6 0x31dc0fa81c48053015c06f8bc900ae00bc1e2856d0b72411c07d8079111e1bec4a787070f0600a4013810b13ea07d42d7854300c200647b1410b81f633742e1823d19c100a601480fb00f216e43308cd51afa27d483c81f5038a36d2014c0fb00f2079c2dc8661111e4a0437f894f1996334c3b38783024e0924142850d19c200a42e18cdc81af054c096829080af037c02b80c1179e037c06b8057173101861e283a50ada3c6477e852712c9009e0f385b90ada0b6c2338029038a009c2938523060e018206bc20d007a00bc330805701f6037c2dc81e701ae055c08583b1078a15b42dc904703ce198407d8099102a1bec2728193032a124494f88d4832b08f45f64193976e2f7c53a8bf682af0f142b690470cc20b6c2338029038a009c0fa830702ae149c291806180c219bc8eb415785c22f7a085d23b177d035e0f3803d05563b3c5d88bb50ed61c144eb405780ae030406b8c4c80af08341148195005e035c1e2856d0b72411c0f383b10cc200e407d859303860a2c11e828f0b861e0c3c2871b0e561cdc37b90451d162b445668c33185e002c004805500ae118c154810b02ae064c0ea824b03f90a3e621906918d50a2e61a906918bd08a68d98195841a035c017803901f616e40f381c3032a0ed40298039208a1bcc38380ab03ea071462941958cc230f46198c2f005207140c382a90a1a07d41458194841b00bc07d807881af035c1d8803909ce205206bcfcd01ae00e401780fb0182223c37f86f7041a070c8228cbe841b024416d83df1bed035e0178b3b01f601e42dc80d7005214340e182059e02221a0e2c2db004e0f142b69047074a3e9c2d7869d0a860ca4030402985b600a401383c50ada411c1d285910cfe19bc28580608153014c05481490471035e80086ff0dee00e40e19045198901e61e2856d0b72411c1d2809100de3f9c10382e5203a150c472846905b2252c77e820d0bfa089c27c802a805f037c0178bc9005e01e406b81c51ba206fc66d41c5805e01e45a780c11b7a03ec0e2801f1b650716017807901ae336c9408c7481af00bc03c8c7501ae441c3c1894f24de362206bc079005e37440608dbd18ea0fcc103918911ca375c0ae8fdd1b0603363c1894f211d01e60178079019a30c406b81bf80a63df206bc0c118e216e463b8c3115be03ec06b801f18dd035e02983b5078a2b6456e803b217a418405481f505fa0a3c7d38c7b0d2213ac8fe89b522de3dac8b8878901ae146c28781c5037e156c1f8879d0eaa1b0c32785c4819b00bc03c80c118e208a40178079018231c463b83c515b22b742dc8207231203fc4728fa718f60e840a4815d099e134c2768fdd18de316c54d87830076117409287a30e3645bc8b882e9215a143c06641bb80a6081203cc02f018201e416e8cd7073236bc1da8053006e0f740dd8dbe87bb0e842b682cd1afe2c3c37d894f0e0e1e0c4fa81f5051e47f46e24399a262335a16ec079005e030401b82dd058e36fa16ed1891b8a3f7c0978701129e1e943c1928903ce36aa059c0b3202101e601b80790762137c40a4079805e44641cc8079078a15b42dc904701f60b7400f8cd4873300bc88c807919ba0b761da8fe480f316e41e2820711ca3e9c0a4869105ba137c22b807885bb3f844a7878323fa34c48c480ff074236e2163c3b11fc900be06f82c7005e2f4a07fc5b9078a0e62017c0ff167600ba03cc3b105ba0f42017c0ff007a00bc1da805303863a2c03c906b0dee1e140b9907a805f03fc163802f1f9a070c1e2856d0b72411c07d83dd07e6007c67643f38b720f142b68091040e46244728fa702ba13447848e0d135e489c7ee43dd878a15b42dc904701f6340c7038091040e3f9c78488e50a8611540a481e721b61c646d1836b05110e6610382e511ca13447d342e182122fda16fc03d01321c0c4a7873d0f0645d475f41298252117438c42c781fe00f45c68fde81ff03fc628428987420abc23b8ee6816702cc47241cb881612fa07fc1cb005e0a240e1919d00de02441e280fb0ada16e41038fe7203a03fc47285b10a72152416387b71916133c34c8f5502ba13b46488c5f23fa11740928a590f0608b415087a314ee2a7435e848a858f3c242688c52851300bc0e580df05122e9c04883c50ada16e410388e50b6213442768f091cae2e82144c02f039608a622b84df076201bc2dc8207203a239405987af16ad072e0e582291d0e440461a4229839600bc1e2856d0b72411c07d82292202007c61e4229839642dc3c286f70072070c8228c2c839700bc06f8b9704522e9c0e58ba10082427c87e41cb878a15b42dc904701f6007e3e9836b002e007c0e5422988ae137c06f8b970b7200bc1e2856d02a608a43c090b684530ed4383877d2452413a017c02f0182355a017c2890452037c16f82c7007a03040178fcd05c100be07d84ed005d0b866fb91891bfa223c4028fdc805f16e41e68091018215b41d08f09005e11540f385910c963b540998d3885bf03fc163c0c1179d0a260608c4c81ff115c26f83b1040e16e40c58051216e40740d080ff0f0108a606f80c10512037c0608229058e00f416f80c11df232fa16fc0c117c22ee445783b516221bea163c2c701820b4460790a319f10b1e16380c105be0e846748ef917fd0b7e16f8c11220233ea163c0c107fa0a26607910119f1) (ReplayFast.packedGroup 6 0xf7e00a9009177106c600a8c36827706c409d43dd86e62a2a074c45301d21142182c6e3060a1b62074c3e101d10f6e00a8c8483770efc0dd4399802a387a1a7c0151ab50976846920511c90676048836b009a0d3c1a6852b0339091603483e507c20974019419da33a09140ce423d8b9a14ba0cec3c700de42344fb8ac50846109c280823d03390d962d48368821f115c09784e30f79019e11b810f00cd0d7e01b9096866f14646da43318a32145c6da431b802a35620ccc8eb1b7d030e0618069084e038c0cc8f74861b198c4ed89f6847b0b5421186d90c7e08f416542f38d1a3ac4295835285c31a4c0fdc6ad05c101fe096807e81af07a406b8d6301ae079c69f81fb025a314a148c03b229107ee06b80271a9a35cc629807f807e01fa0cac47f1e0d035e0f480d703f6079c69d831909d2009c6b3819501ee313c01f812d013a1c0439291af0292355412ac3310fd9065601380d7032a079c69d8d670d260c641d286ad03c60bcc1b28153198107ee06b8d48832b035c0f386ad09f61ab40138d3b063213a40fd8194843b054c889870d052107ee349830c832b009c6b3416ba1aa44b206bc1e901ae0e640b581e7032a03dc0fd80270d2601141d884e50d5a0f540e5833683f70ec427281fb18fd06560528027099200ec1af81e318f105ae0f4831b074a035c356802718ae079c0f1816b0d523b8c87d91f3043a09842c88255032a30cc8a18c6c832b0c640ca416b8d2628940b5822718660c64540416b8d261ab40a9816b06ca0c645704399804e035c6a8839901ee07a41d884e503f632121ccc02701ae35440f4869309ca1ab461a815303ce31f418c830d06ca47cc8398a4c86cb29441f58a808637035c356802709f61394356836503d20ec427283d50f061e8c0f38cad0c02320a06bc39901ad07ee1ea81cb878e01bc34983b109ca0c6a06bc0d70762139401380451aa21a4c07b83d50f061e044a7877d03ce0f6c03783c7039607ec2ce43db9bc242a45ff431b8f02072c2ce877d03f707d429c88e5207e0da206bc3b109ca206406b416b876213941ea87810efa1c1c00a86930d5a3df40a9805b00ba294482784c5098e05ac87781fb08be18542078a810f360c6c3aa40d7876213940f383d50f161c9c65e80d71a6d0e661d884e510310d9634982e1954247cc10e82e1153d0cde1b98a971dc647cc10e8a6a83970f1c03784e5077a1a4c3c487810b3a1f243be8539133a0da41be81ca866b14e406043298ad207e419a8e70861b2a848f98a76860f014c0d942f3a1f61a8c10e8b348497196c12542f1a2ae31da16fc1f905bd0ba601f925a85cb15443da40d981b23acc04982ca85c31aa435182610b92037213fc4f723bd082e1e6820b04fd0b768ce921685b7025417842c587920bca160c4ef16e90afe27c8336851f178c147408d8c3a0232145c3a511d909ae135828a81830f1c06042bb8b761a6a0dec3a50651063e0c781bc8373024c0dc4077806e01da00fc01f16790a3e2ea84a2851709d44d54285857e38541df8cf6849704cc76a42499ca2085c085423d8c3219042f283e707c6113a0c1c183142503a60748420845308a4677814b1b2108a60a9814d199d055e1e2806902ae0dbc117911e841b00ec01f8b9883ab0f14117836103a907f62058f5083ab3cb47c7827a838b281c51186b7144906565348a63058a29fa0c9d0ed0215060e50886af1429055e30e87e282530c4418685b0821728c490d8a4881ff105c26d402783c6009a069c0d30065037e883905b23c9036632382b480530fbc01440c180de27dc214836880f30dac846402783d2009a014c36b2125009e01480271a590186287879e804f00a406080271aa900be0288368804f009c0148c4e804f079c03c80291a7600bc33083c501be15b42dc91f1208e018401380d9007a070c5dd8be31832049c83f40d9805200bc33080611a3634ec01e8127013a1c0c3978fa3016714343314061a3e200bc2dc8079005234ec330806101be30046c68ceb024e061c15d86fb1cde23540fa81c51c0101e601791f100f100be0148c4f00c200a406f802f1802305c0598bbb007a0f142b685b9208e47c404c80d9003e306206cc6fb182e03649458be281b316e48f8836b021502ce1d0803d0b7201bc10382e501fe068422a8c19029204bc7ef84e303ce1c0c37d87011daa34ec39e877d0e4a46bc05982c1030e0ddc0ed402f8052018401780d882170e841e2856d208e024c1578f090b220d3c1a580170c0a0d942a18efe81b300f404c86ff0dee070c8228cc080c70a24784402f8052018c2dc83c5040e3e9c472831102923f9c2a1806f203a02440e18129005e37fc1d080fe80c716e41e282071f4e239418881491fce150c037901d0122018c017c1c3007a026438186fb0dfe1c04397877d0dee1c943d291291d16002c731850d0a3a14440174063840e239407f815d07423632017c1e70d2215b42dc904723e2030469d812d005e0e8478480630b2219cc1118eff028628c2017cdff16ca38042718ed7005e115c1ed84c280c300a46278fcd01be00a45e840578cb6022418c814914320b3a017c45709c64444261818301b2103c3cb81e70f3e194c69d40298182015c6958057005200bc07d807918620ed485e80df00ae00a45ce80fb005e01e461880530b72198462d8ef720c2))) (q (q (ReplayFast.packedGroup 6 0x12ec43a8adb178112ee5cb8ba909730ed40bd42df804e2f62039c2df03ca01ca257c4bb07a9122e26c8b0517b901ce16f81e900e6122a24ac131179501ce2c9807288e313b4238448b89da0ecc238c3d50f061e8c5e58bd521562f5a0dcc1530372125216fc2df08e10e7624583d5007a1e0c1ce8bda85bf13b41b58baf05be251c3f28bd685bf2f2416f8bae87cf0f9c5d9449197e612362b491f689170f543c1894f115e2f1a057c56303f2061c74a800d015d11c65cb8471174e0ecc7e887810e0e07e405580510fa511c61d990b70f02109e38381f921ca3d621ebc49117390a961d98fc1000e459212dc7e5176906e62ca904e80c70d840954029846600a40dc83d700c6083e1b5820e80c708cc01483d7037247c4031832f0926079c62a4063865e164c23d836b221e42342058217028e087c0a480631ff61e0c3c0894f0efa36242448cb080c70dac846841b13ee443c1e3809108f6018c0b3826f0a9a3b7c2ef8f0880c70dac4a383c70742423420989f700de4674048812b0696101c56284271dba096c031854712d227bc1118227054904ae1d085270255087e1b5821f09fd0ad60b3826f0a99036615a864501b10f5e0dc83d702fe12e41b587410a1a13b40eb43d789260b1e0bf8c2c803f0e841b5801e83730ecc0dc82c708e207941eb447183720cbc16343d782f60f5a163c0f7058d074e31481d2858f0b1c0f48d5a858f124c62641b9802a32fc1d9920b1fa1066600a8cbe82573c441574029846600a4095819903720dac62b820f93ee01bc04883a300960784062909301463d8423887ec8373443c1638d72833304ac00a848d193607840f48dc311d638aa095c233005204ac24684d500de37c48878c52831723ac623412b846600a424681b903160054276847b0332083c27e801518c2325c22e88350f061e8c499812b091632742578c7e833300540b781e104a206620c5c18b03c205ba107c1251a31062e00a84ed09be13941078df100a212f40c58d26841f31fc32f820e89cb047c0988b5918fd137e0f288eb18e1131e32b81c08373009c0dc806f1be2131c26f84d5840e135226fd10f19611356276825d8762441c3c0877d06d60972263c1b9004e3f84262910f1ae113164a7916c83730f340138015037238942468c9903c203146f8825103ca37040288d971a82067c40841b9804e12c426281e11be201440dc44c5876200540138fe5193113064758c7889130ec426f9136856f0e8c16a82b708733adc52941b9802a06e2014c0290465007e1e18361003d06e66e0818b1c4905c61d88114827f00346bd40298052032c09f81b902e20ed47f2802700a6005464c83c506d62c146f48f7d18d205246588473082e3a8426d85a1141d06e666484ed002a12fc0138c3f1fc2253c3c1802706d647f485b8a091a2213dc685413f805206e409f8171876a3f9462b413f83720ed4014813f1fca05be00a8c4c827f00a406581b9159247c48808de9188e0524276847b009a04fc0b7817106d6283c50489e7140a16ec27d842d08720a6c1a691bd03a904fe276847b078a0dac50789ef141216ec27d84171d42168426d8473027d06e601481b9091a31020dcc0150372123461b41b9837213040978488898306e42448b8d1b1112264758c30837306e40978c2c8373032c23d836b03720af432f8a0f142616ec47c41b98ace30b401b8a0f0b76213c32b81df1a8900a60dc8fd5005101ce1b587d30e823a840398ee08053005465f84ed106a1e0c3d180290911125e1b590930e820e8c0478ea1085e2d0a0dcd1f1092e06e469180271a4106e600a81b91aba0c560138d5a837313040dc8053074643f47be87850dee3a2c1b58d75128e0c520dcc02700a643f47be87850dee3a2c69981b91ae113066648027198d12fe67f802719f912f6276883509771e0c3d188010849125e24b81310cbe13b4107449783ca07844758d2683730e8c1b583c3082e1d0484983610a560ffc0dc449188ba15a44f8873d00261d4a183ccef060e36d2119c233092e124225bc3c700de106c20b8168896b0ecc0bd4497896e07941d984b4846708cc5e6449588ae3b32119c4bb0922125c25f84bd19e6014c1198494897f23ac25d44bd804e353a25dc49103c234a225ac17b1a6d12ce09582a9208112be3258af4892f12bc60480c5219a009c6038bff065a0ebc276856718ca1eec24b8dec895f12bc0628015096a23ac25944b5818a43346a844b39bf6009c70844af818a00540f08db7219a36ba251c03d2186026224ed001129e1e0c381882d0a323ff47e84497980a11740ae8bde892b43f4679449387663f92248cc4b179a12365c68fe0890f3f3c7fd447fa2c2362204fc5170a6228bc04f89fa88fb005464a4471958600ca235c73d1cd60dd2192c3b1064911a600a8dfa88cb247c673445f802a3572107c20f0f7e0df448483ce88b70054638444f876a0ec461e44218a2e45ba206c0151abd10061cf8df921050ff61cb827f11550fce00a8c9a864b0ed49414305860a17d217fc40b00b903d68828b0880bb01a4192405b877e138c22b90ab00b61e842b18ecc80b7054c22b90ab02621e843d487070efa3b343938f2b00b602b42628565030a017434a82ff01e90fae1d8911c87cf2374402900086cf186c1b343e587623fca1f1d19d16c10f860b2822913f9) (ReplayFast.packedGroup 6 0x28a47e94115803e04540f4818b869e078400a88eb1a55045600f8115018a023c009806f078e40440fa81ff041e352c1d381e5091e07840cd84b706d214e469490b5148e354208ac01f002604540c581be849b005467441bf802a351a0c5c1bf1342143400a818b197e2684126804b03ca100c1d181e908da04dc7c184ad090a07842ec8f5a849b00541268ef51ab509361da80151a32120c695418b802a2dfc6ae4115803e004c8f8811504c232f46a88053049a07840c580fd826e11b424c83a70786105c2798b37203e22247bd80fc849b0ed40b88229090e34520c5cf7d060d05c61d3808f0786105c23383f704720ad416587cd062249ac0b182751dbd04560258f631986012c7b1817f1add00ae01c8d34803f004c8f8801f031600541758115005609340b88df6849b007c0c58015022a47c400982eb005637d4048803709e602644a787831fba20fc6fe85bb049900ae01582ef09ce3532015c20711ca01bc00a83e3079a0244013841702be05748ee918d1eaa353c20b918d0056169c3458d89129e1e0c41f402b935e3624381894f105a1e0c75e8fdd07b2192c70684dd0c523aac01542ef9d4e223a08ac013003e062c1758115006e05f41778e9d06350bbe1cf8207079a13cc23388b305de04f40ae92210faa0362177c39f08ce13cc4598403033b0bbc7af4115804e0dac858819d022a35b41cf84030cc625e47ad912303e50456013836b21620f340488115073e100c331897908da14347ad9017095a158408f88331b1104568878115076235aa0ced10f004e06746b890a71a4106760ce86630a1a114a0ced10f111e253c3c18a2b220e3f7441f8dd11c8a16ec0ce42eb8316005400f801305d60c3401b8ac919da026408a894f07621e0c6778fdd082e126a186cac919d10bae0c58015006e007c0138013061a0e7c201847f159233f45158cd705d641b223fc30d004e198c2868ac9198e114e4478703105a3ff408a430d819600546ab803706d62b2450785bb1a123edc7ee42eb8a1a159c7de418b803e004c6258c5102de009c7b1804d031631520e5ce6b1d36499a00fc01323e2007c18681cb002a0bac6a38d5108a6079c1d283b3078e00541f18037012211fc2368499059615bc2b88f11072219fc8c09167234511fe72f847e84fb0e941e3827c88a70cbc6a742eb9c160ecc1e98783129e46dc6c441cb9912323c07b832f190a32341758c8b09ce0f643c181cb0e5632442de82bf03c614345518c6e85d70e941e38ae704fb024423382eb059615bc27984170722427413e430d803e32f40bf8d50856b13cc53c426199da05fc705401f803e05bc00a8ed31ab906ce00a8c9882fb00546ab401f803e024400991f1078e46740be81b3221e098410f8037073e0a247b1836b0cc6100c0d8804d13ee4234727850111ca3b8420d8f5b04c609bc930816708a6448c26e929722c90a261d9921084c347c48ce83c70122315410fcf6306d6198c201838d0a4e3e1a0d9c17d03663cfc887832f111e253c3c19107043d009692a8024843f28ac6ed41b39e7e0cbc26041b186d60c320bed1f102fa443c8ce8c511ada0e848ca83c700de02441b589f7211a106c20980291e1206c414480630a8e0d2c5c78ac50846098410f84e10365087e2de8b82836700dc40a41b181220f1c1b5919d211a104c0148f09083627dc0f385df056a087a0bec17d221e465408a417d865e32b200fc01302fa007c0df81b3036200dc00a849c836306c40d9c1b3002a05fc64d41b388ce13cc459811f214a362200fc17d002647c40d984b3164e007c68244b3802605f459381b323e205fc00f8e46836706cc2598b27006e458c68344b3964e06cc3f28d6e83672c9c628417d836605bc01b801502fa12768b18cfe82fb0c940be41bf802a33e40bf8e208367004c1928115093a30b41b5897900a606fc65981b318ed0d9e30e8366895f391c0bf8d04893b0c9408a8c3b02fe32b20d1c5230a4e100c1d081a320063dba238c4e71c810f5e1bb8125824a1174259439d878e057423988e509b607d485c40db8396036a014c3a10ae23b742ac40138052004c10c42a5973e2e6c72d8ba884bb389c5f342338262131c02d41b98e0e06e210cc015179d01ce00a8c14802700a41198073041e08cc014807300260864887825d05490b6e4a7871b23963f7a152c06f040e06840a48027174e2e6c5d483b10ace1faa10cc07300de081c0d0815d043209761f58bd4843313b412e8ba6802708cc01482db00e6004c5d5910f07d63092009d10f0026079c16f847b2542465c27682a518462fa40a68219000640ec38e8787219d0b7e1978ba88027443c5ec919709da0ecc197801306d6251c1ce8b9b07ae2e7a16dd1f1046600a403982db00e62f640f3832f17ad0b6e5ec832f17ae13b423d8147042e0f1c8ce83a106d64234209812b0696108c51e401388f62ea46a08be905b615a41548013165501ce8f8807305be127423884af03ca1362257c4af1566197c09881c1092e2efa238c1e5076a12741e2802706d60d8424b8470895f009c5e083b5158e0f147e8878106d6125c94e449d97860ed484d849d03ca2ff224ec4ed095d07561b581d485bf01cc25e82df09aa2f5c56d849d03be2eca26ac4bd05be2e5c5d483b51fa21e0c40082ed03be2e7225ec2df097a2e7c56d8bb4897b)) (q (ReplayFast.packedGroup 6 0x4c19d804f00c20f2c048805500de086462a80ef23ba3d840198077040e23940ae89eb01c6408411f894f0f0603c47ee8dde81e327ac3ac40ef89e6105c5b389eb130101de7e68ddc80c301840f480ef00ee0184009833b03ca0784078906f07f103c61c18d0a81cb039466340ef80c207a403b801300a63df41da91eb1ae101de02a806123e201dc0778027002a05c465f40ef80ee47c4009805500c2119c1d3808f01de13cc00a80f1111205dc188807107be12fa0bbc17119fd03c61e483c319fd03be2c983b302e200548f58cfc80ef01840f4801523e2004c02a806108ce0e9c047807709e603bc1e48889062201c45c08d5a80e313cc23384310b4e01c415a40ef802a05c46ae4077802a47c42c98e2302e2356a030c01300c201dc9498027064a464203bc061002601dc61e83f9063630fc28f81e3186102a632c90e680ef018422780130076014c8578357004e05fc7be8cb280c3015400980612526009c03b8cc9074a119c7fd878309e6240a03bd293074a119c19d83b500a642f468a8149019613cc11c807706e605dc504406184320154009803b00c230fc01383a51d1e005461b902307de427415a823913c63d7a030c21900aa00540bf8061076a42f405440619936009c0d9405580aa018407780f121a2009c1a740f181de0154030801303d2129407882891aea3f440c08d7081e300540628195033e06c407881e91a8238ac8e48ae51b2d06c600a80c506562cbc22f917b1a323ec47e8419f83c206540f280c50fda052480881f500de49d41e581e91b4a35040cf91571a65067e6d3819f09da082482e4195802a065470f8e2103de455c6de419583c235bc062901103fe07d41e5808f06560ecc0ca83a923ba15a429c8edf1f420b2a0cad1571ba503be02a8061002603bc00a81b1032904962b38124832b43440f0830681df004c077803b1c46478c6b9401d80de1fb425b816906d214dc00e415f80de0f1c3f6816901ce0fd400e40ef802606c4077414f9d2234d2078c3cb002a05747cb84730fda02fc4708efb034e136c27b84290856060c6af40ef80c2015400981e503c20054062833b088e26142b18ffb1a4e36f43c1806f20221cdc93a81f503b20aa46c140e59972065c65d406181ca009c0308cc7064e03ba030c0ef01ca009c009815f076a014c85e8d1520c20bf401d832b09da43f40a789b5165a2ca43c180f103ee1d340e386e520460a4419e83f100c1057e5c0801281df0394009802701de402468240ef804e2e046b640e580aa004c0728cc903d20ecc01d90af198d0396072817f00a63df46b940e580260154072801502fe2c146f490fd1aba348c0a48789082e0f0c12f847324c61e7469a84db1af207ac34882c11a850396009805501ca07a425740e5a3d60ed41d98d0680ab47c4009819500aa4464013900901ca0b0c1d88e4081cb40240139293002a387c10388e516f60f340ae815f23ba2e142a490211eaa253c3c184171fba39242dd84f71d923aac31480e480ab004c0ca826d040e009c01d832b002a0ca41b0837511ca13b40a4837715fe2c0c65883b122a242dc28d850f0f061e043c2874d0efa1bdc19f848905f60fc43bd8799081e0154077906486ef00ec2104375802a009c64b83b108ae42dc3c191fb19310d86013803b1956478c6544329804e31540d88015079a009c01d8cab192a47748f58e990a2e14e41bb876922de20b437484dd09e215ec2ae8caf0c96187c41d426d832a009c1368c55064f06c4009431b889e47aa136c195004e004c01d8c3b246e32aa10fc4570771065610c8013032a087c249826c85d70aa41ba426d8eca3f9210fc21f1ade3fec3c1894f04da4082163c3b32321087e723821f1ff50b0e23883d1043f1e0c4a7929b204106560ca801318a2315c00a8c4d0766087c27683d10f024354629421f878e0ecc19591dd082e14e42b48ffb0f061e247d987c9073a31120cac013032a087c88c8ac91a0d087e62b81958766004c01d832b058e3fec3c19023129e40840ca817f19850866804801283633a6440e8834834747c40b8c0fd02e1007e0a984e70dae2372009c01f00262f320c5c4e71efa000492c4013803e004c10c401997461f945dc4013803e004c00c804b1ec62f4a03ec1f90585006600f801317a6006479f807d004e2f5c3e38bc880fb062c0138ba9164e2e9c266910680631cf473588d8803347c4009801f17a600640188baf01220f1c8ce821e806300c41cf836b0806198c59389790a1a068c4fb908d083606c477085011c9e3954472826304de01f47ad816708da448c8d18f41064e13742df8aab1856075c61441a397862efc27383e680632ac45cb8091078e00c410f8ba880630cbc5d54019a3e2007c0098bd3076a00c4175836b1ec6100c3318979002e006401a838d06ce0c6c0d185270a463dbc26e82d90cde1dbc08f91648637124461342eb95622ea45d5836b164e28844a38ba7175a0ca45ce42df8ad24942018c01f00262f4c0188bab03f20b0c0c5cf3f173904565cb82df1755007e00f811505d6062a188c3a7011e0b4c21784f30ae60e447f6418b804e062a186c1e107150c1e4758dbc85d70454013801f00260bac6a78013003e045417581e111d634a2177cac101550bae8f8804b21a23d8c66183c500a60dac1b084971efa35aa130c1230296) (ReplayFast.packedGroup 6 0x2ee40bfc3b5055204da0b1c08f074e01c209bc14b072a1c247e9800b001210f40ed407788ce0f241fb84f5047e1d742dd8699083e10740b190d700ed040e0098025006201fc00a8103026e2f845dc8c1502fe2fe2081cbcb00fe040c5f38bb103d2053e1f28be8820701fc192832b02063094231837f03d2309a081c12302062eba09bd1f10026009401d803102e201fe00a807f21a22f3a03fc1e103d204da018c07f004e00c4012801301e2009c092814e80ff004c012803100fe2f745cf8bb517fa423c0a586cf0df501fe03f8b9b17562e5c0bfc12302070aa40a5810280ff466481086fb1cd61c0c39e8bc71302041c5e14031804a004c03f8027002a00c40bbcba30dce304a018c207004e23940a480f10062053e5cd8ba90552159c28b8745149615f2018d19920421b9c38186fb00622fa2078caa5173d01fe04880150076009400991f101e20f2c09e814f157e231403f414f814a053c08a87f901cf40844a787830dce039a0a7d19d04fa03c60788bdd173e3f5c69f40f181e22eac5f58c2523320652078c32b076615a4078814f1736048c3a5414f89ce0ecc01f919922c903c61d98be7174e049c93c40e79ff6309a01dc02500762f4a017c539005d00ee009832b004a00ec073801501e2053c24a8bcb02ea2ebc32f84ed20f61e0c28b8aca82eb009c5eb414f804e09648688c65182605742b391931eda3042078c02517b2053c01280f11795053e0f480e681e312d45eb40e7804a004c0738ba5007e49c481086ff0ece03c40139057183d03c65d28c2124e22602073c03b004a004c078802701ce053c9498b9e829f009c25d8125804e4a4a073c015040e039c5cf8bf9206601bc26284431a7d039e1038027002a13b40928ba300de110c5d383b101cd049609884ed040e009c8198701129e1e943c1817f004e00540ae88e51826197c8bf40f18076009400980f1024a2e7c938814e824b004c012832b024a05d45d58b97174e15a481c873882eb04c4012814f002504962398125002a2e8c20b801517460f0c5d58b9703f215a474784ed20f61e243c087c90e0e166c7a78664824b04c40a740f1814a00ec012801301e204942648b95226a2e9a092c025002640cc4a7878302ed03c600a83cb08e6057459c88e109b603c420b8ba281e30f2c0ae847309b6455420b807280ff01cc1978c128077009403f803b17ca2fec154817501e22ef41da814b020630840138c1f04c2002c0048286820715a40fc86650e121c6c39b85b3020503c600a8c0f17ca2fec15480c50fda40441598215140500ee03f8025002603c401d80270322060409284b917610496276812483030094245403b804a2f1c009802500fe03c401d8b05178503c600a817504b207a407890d109da304c0928be081e303c45f584b517d103c627680f1024a309a078c45d07660aa42b4829880ff00940ba8013028603c40c0807f17f62f945d28c1d032b0c24810407f82ea0654013817500fd0656052819506562f745f38b9b05d22faa0cac32b032a2e7c5d384c9172a3eb20cad0330df639ac0ca8bfd23ca30920cac3b31fae097469f40f1828600940ba8013033e032c0ca8bfb17ca2ef40a582a901e227a20cac175032a009c0d6419582ea06520cfc0250026067c01381b103b32e943738c1e8363004c012819f004e05d40d6c1ad17361b9c5f441ad89da06b45cf82a507ae2ea20d6c03f20421b9c7fa87030df6350439e8e6b05d5067e1e58175002a06545fd8be5174a303c610803f204201bc15490bf02121bec00781f5248906560ca8b9b22aa2faa0cdc3b31fe90656276819517562ff401f902105523fd4381846b0df5065619583b31f620f420c0c0cb02ca3b444f4407f82fe2e945d384ed232e0ec403f417f8dce408460f84c5184505de27690b723fe0f420bac2f517f6048c5f2414f930230848988bc2826f2f5c5b8845881e7078c5ce40f1856627b2073c45700ff3f645d4407786061b7a030c15d166e01561e5806f082e0d94472403b88ba0ecc03b4025807607a4009805500c2009401d404f874e11b409b8f83088a12aa012c025018a078400a81ad1ab500960f480c5202207d486881e1004a053c6ba4025818a07940f083c700de245c3f6848f009e059c132825301ce3acc80880251a8208541088a00809f031480881ff00de0e9c048819a8077018402a8013007647c4027802701e2005403f876101e60e4c1e887830f121e044a7874d0f921e743be833f06820fbc0ba9021025a079c69c4175802a0e4c0138761192e326c64e869323d231841898c7f06321b1c2aa907481e7009c3b080150b7a03cc64b8aef07f214345a8407f81e2009c0ba817700fe0ccc8bd881880ff05fc06d807f03ce34fa0bfd28f129e408409681e71a8905de01385bd01e60ecc1d88fcd03c6376a0bac0f1004e05d462b8c5901b6314a0bac0f1233a009c0f18b510a1a0fe41788cb281e703cc26e881881e30e94013809108ce0f2c16580f121b213cc0de817511123c42078c16f004e03be8ce827c809f004c027900918aa35c41fc91070f06253c810812d1a82147c0ef8d3280ef0cac7f58ffa809f004c00a8077009e018402a8013043203c407784f3056a105c5b389eb0dda0fbc6ba90cd0d321a740ef813d048612a2078c21918a9013e00a8013009e01de8048d5a809f)))) (q (q (q (ReplayFast.packedGroup 6 0x1c60098371007a07840e780070016011403d807100ba3dd421684ed042e051c51e407180e2005425c8c3680f7004c23e85671f0a3dd4654807380fe14348d84071802a31fa01ec00b002647c40038027008e01c41d1838f01920dc475487412426140c0758eb7007a0b342e9823b0a02350403282bb073244f42708a170cb6103201ec01306e21d04286921301923aa41d1838f023e47c40038027008e140c0758eb7059a174c11d850100ca0aec89e84e100e62bac01e4073802a285c6f38659081901c60058013008a001c013837100e232ac61f81b3076a0f147c280f5196101c6009800b008a004c0398c6d00e2159c28c8f85236234fa039c00700e6004c1b8807b1f0a113c0bd407b89da01ec61b8c31075e40b203dc65f0262004c1da90fd0f2a1e0c1f78257063901ce0098c3b18ea11f428c8f8500ba32a420591b1220e0df43c0877d046101c6636818f18fd00f66a288691a7d002e4c88012800f004c4c88071000e05f401e8007001606640f483b301be05ba005c00b007b001c22f400b800e002c0f283b309da00541ea87830f46200401e8cfd084a339201ec3b309da0f543c18737002a07940f0803d1ce2370201ec3b309da0f543c188010f46005421281d70a3236aa005c007002a00f41d984ed07aa1e04383800b125e3fd2005cb05076613b41ea87810e0e1e243e487830e6e200400a8aed15d232642b184b503f21994230920720c2054429d800b001a3b040ee81c7055900f60178c36800f00f40038013008a00c4192807b1dd601cc0668e43031a3752039c013008a0c9403a80731e0a0de2066c0131dd6007c2468dd080f700f40038013008a00c4192807b1c8211c4682815307aa4a6c082403d800e00c400980cd008a01ec6548c3b195a32ac0a98eeb1e6631d2003c03100f6036c0038013008a00f48148eeb07de039c0878d0c81cf13b45b1925d1bb500f6097806906da343c7258b6307de440c1c081fd06c5001e06d8013008a00c4192800720523bac1f780df025e3fd424f803d19b9001e06d8013008a00c4192807b01ce342c7e88ff50f02001c7ac40e78026011419280df9fa23fd43c080011e91036e00980cd01b6315a03dc03100e2004c06680df00f6390c656818b1a0d01ee06f8013019a00c4038836d00d201ec797807f0a1a039c2b191b10fca340a03dc0ef01be01c43bb807a81df037c00980cd006201c4073cca9003e30ea06fc0710062037c192802f0026033403a84ed1966132422b83d51efa04fc3c040df805e036e009803100e2033427688dd0f02314c0dc8c2c819b0db406487411376424a054c2ed18ed01fe034836d1d4900be276802e80f71f9466d4071808a004a018cf85002500be75390dc804b100c1cf80910796119c2798f5f1166405c325811f0ac2213a00cc46f04fd004e0098019014a00940388031005e005403d402f80620794017407ba52607945d14077876a0f4c3c1874d065611e200cc025002a2f3c00c802500ee2f648688bae80ef0054012802f00e205da039c4ed09ce340a00cc03103ca00540128071005e304c197801880e301c400a8025179d01c601781f1006100fe0138cc8805f00c40128013005e079c03b81e700e100be0188025002600fc0f3802f082e119c936820d00e22ea45d685170b9501c63738bd6805f079c15a869109e6105c195807125262ea45d581151d1e158c7fd83c30f121e043e48f9b005e165a038c417014a2d9c08a86e7184e2fa40668ffa807f00940098071007e39cc0ba403f83b200fc5d48bab022a0ecc87e807b0f0500fe01f86e70336309a038cbd3004e08345cc917b1fe900ee0ae87ec8063009400a8bcf007601c40188025002647c4039807f1ed215840f080a901fa036c5d983e517e1036e02087448153009c0f08bf301fa46cc611407f807601c40188025002647c403981e103d205c403f80a917ea2ecc00f8bf0815314845ec85631e4646c43dc8bbf1d3639c203fcc2717e62f048a18c2280e703141e3848e80e30054012801300e2009c0bb8071004e00c4012801301e2009c039807f17522e5c2b383b51f7e3a5a03fc12500e7009c0378207088601cc03bcba9174e159c28b91b080e7009c0969021129e1e0c37383ac80e30054012801300e201cc1638ba280e301c40128bca80e347c40098025007600c403b807f00e2037c9498bab003e2e9a038c0a500e101fe03f80a917562e5c5d381530cca1c2439b8e7101e502a60969021129e1e0c16380e680ff0e94049846d233a0f1c165856f0ae201fc5d58ba701b60ce45d6407f815240844a7878300fe039e8838c2480ff02a44c04077806200ec012801323e201dc5cf8bfd00fe3504197825a80ef01dc03f80df076a0ad411c869102924a4c5d58ba903f219947b2898a81bf2e5c5e19257178102a60968b9880ff0e9459b856f0786024c15a8499037a186416c4077814a03bc038c115025a039a018c025002600c4081802700e201dc26c8d3f07ca350203bc02700fe01dc5f3814f176101de03f812300ee0ed405482a90ace04da054c02701be308a03bc02706562f045df83b1239d01c608191f10026009401d803100fe0e9c047801500ee01c45fc4077811e0e9c1698561004e01fc00a816317c22ec45f48077076a2fb40548a3482c7023c1d382d30ac201fc00a812302c6) (ReplayFast.packedGroup 6 0x2e134800a83b3176c14741d784c609aa0e7c475116d015e0988056838f102492041c187420aba0dfc3cb049d017e02f8053179d06f61858b38837309d42a69042800f001c1aa411b800e046a0d9c00705c506c600392a2835b001c8be41ab800e49ca0cfc0071221066e0038e3a8333001c5a04195800e2e1a0c8c0071a75063e0038ca4831b001c651418b800e329a0c0c007171505fe0038b8882fb001c60d417b800e372a0bbc0071c2d05d60038e3482e7001c71e4171800e35920b7c007193d05960038e2e82c7001c7194157800e32820a8c0071c71053e0038e02827f001c6a44137800e2c82092c0071ac504560038d66821f001c6b04105800e2f42081c007189d03f60038d6881f7001c59140f5800e2c72079c0071c6d03c60038e3081df001c71f40e7800e346a072c0071b39038e0038d9e81bf001c6c040db800e3662066c0071b41030e0038be28153001c6c9409f800e3862046c0071c29021e0038d5480ff001c606407d800e36ea03dc007192501de0038e1280eb001c5bb4073800e386a038c0071b61010e0038dc88083001c6e7403f800e371a018c0071a5900be0038c72803f001c6e64015800e2bc2009ccc1000f004c0228015000e00fc01840158026011400a82c70026011401881e9000e30b200ac043000f00c40f18007003e0aac00a8031004e34d200fc015000e004c01881e9004e31e41f98f85236632ca00ac007246a001c8ab8013006207a422d8f85003e31da003c013006207a400a8027000e00bc6478dfb1b6e3e140c68e0e805f0ed4017848d005e00541da8031000e004c6d78f851b6a054c8838105025a079c6d4402f806207a40038c6f002600c40f4802f000e3e148a18c8a8063004c0208045252601c4009803100e6032473a834e80e700c462a4071802601140188cc70062004c1da801500e201cc907876709ce2cfa039c0410062420469940718062356a020c031000e353a018c0310dce010400980450087001c65e4041806248e40188041000e062c6a6404180263e1401883b5241a01c201ec3fd0cee1b7a018c031008601cc0f0803d03ca01da01ec041076201ec2739067007a004c03a83e506f100f6098803c80f70af400980c9008a001c1d390bb071e0594072811f02a6027a020c517002601146988041198901de5c98d2680e700c40218013008a314c1f28c2c80e3001c0df4043806201cc0f0807100260054003853100fa01fc1b7804500f642dc3c0804320de146488281b9078a36da021c04300d2032403b407f802601140038ce916b62d7c6fa823303ca378203ec0130192005402180071bee0cc4034807786de286c112808680e30e9c00980070a62010c02280c903ca0e3c85d811f02ca08a44fd833709ce27e427c84a113fe15e41f080710b7e0f147bc4073800e312a01ec65f038100c6018803d00e601f40098f8509da01dc0f28013008a32ec65f8517075e0f3c18e878280fb004c7c2817c80e700f4018807d00263e1403f81e500e501fe0098045000e12e4126407d802a001c0098f851be901ee0038d4a806300c41e480fb08ce004c022803d011e03241d381e5217607841fb807b00fa0ed416985730ac210bc28b83911ebe192c7df858080fb004c02280e480f7004c06483a7011e0b4c2b090bb03ca0e3c08f80451f0a01c600a80071bc233a40bf8d8a808301048a6403d80263e140b74031806200f40f083f300e200ba039c007002a378201ec03d00e200545c98dc280e3145c5bf403d80260114003824d000e11a4003801500fa36ba017c00707b5002e1e288790a8601a41b6836718ba011c04783a30e82424c295824501860232003c007004e004c022802f198e004c038836d007a01a40038c5d00160f14097840b1ea200bc013920e80e300540178315000d002e003802f004e002c6b6402f807a00bc038801300e60db4034804501523cbc4c8807f0a1a159c8d88f851a0501c603d81df00e101ee0398013000e0f1443c8f6100d2011c1b68543004e03ac1c48033070a140c01e8c5d06ce47c42b380cd1d7a15f4325850d06a201ec76d80e30d3e0ac43244073807a00bc03881df00e503361da87c3105a1c143c4902b013605cc1ea4073807a005400587c71b7901c60398071002600f443a83eb1e0501ce009800700e201a41b6803d008a01cc05481cf1e5e26440668ce71cca226a066c567008a15f475e850d08ca0d442dd843f152502a6009803d008a26443e38cda80e701c4009806906da00f405480cd1e5e159c7c280731a7d03364c887c71b5902a6009803d012a01c41b680a9155e264486d8147045628fa054c03d076a004c4c8889b0e06253c416878307aa139c7c282ed1ba101ee20d80a880e30054038803d0026011403d887519c901ee0388adb007901c601e80150016379c44d894f0f06004c00a8045209633e201ec013008a001c013800b007a079403d8cab187e0ed40388f8500ba32c4205845704621ebc57140a99146055a03dc013007a07940228c2d002601c47c2803d03ca01ec2768007008a113c1b883c507aa1e0c3c0880103be4414054407b80e2004c01e81e51f0a002c65491070f06200417681df18e901c601e81e502dd00f60058013008a001c013803d039e07840388cab1a8230fc09881b3076a3e1402e8f751962102c07681530355)) (q (ReplayFast.packedGroup 6 0x47c14582df01f9017602e810e8107115c818408180060452033cfdf03ba1bea02fc1c3003d015e1ff8b4c808f066c07b8176807b0634197818e8033063c07b807a801703cc07b808c800f0c5c043400380be0254100800b004e02940038003032206b400c803d008e015c072817d02963f8438186fb0e7a39ac0934057812a11ec0a181ad01961fc40c880270792197c4f9868f03e608341c283870105011e7c28086807b017c00580070006064404a81ad0032009c04080e521ba05b40a4804701090066100809b0e061bec39e8e6b0032041c02b40198e0e0f2456a827101b5000e01381710016017c003803d00ce0214001814b01cd000e01e91f101ce0b6c384800309ee006434c85bb06460c3c36f867710fa0ff40db8881083223d40fa80a700fd000e00180fc810b04bc040816d0186052401b8fe10df61c0438387a5154e07d412080cd0cae48b41be884280cf002c7c28067010d020e04282868007117409784ef0cae48b476a87a1000639ac93e406780be002c003803d025e05b40a4809b008f020409782010e061bec380882d0e0e1e9455381f5048203347c083ef00ce208a01ec047040200f40b6810f164e021a02bc0db164e02a2023c20123e20f240a4814b0332036c1cf84f308ce100c7af875d09ae1a04066841101aa3e3201ec11f0242036c1cf8b44800f017c100800b004e11cc003803d0322011c041808902fa05dc7f087d3082e1c0c380802108661d6c392805702e50226005803d0322017c003812f08f6025486e87030e021d6c39280890016022c30e84330301022e02f80070402002c01e81910cbe011c097847b012a02940a380cb0126009c8f883c913e61a3c07a81f3070e0832041c05f012a002c023803d0322001c097847b08e6009c1dd808302fa3f840a2870302921d6c59c83e9054e05cc18c865b059d020e02f8095014a002c02380cb007a0644003812f08f611cc013865f02da05241f4868f028e27ca023c201001600f40c8805f000e04bc23d8095004e47c47c2808302ee01d402390dd070e1c0c38080f50eb61c9403980898e9e07c4044408384020dc4005803d0322017c003812f012a009c8f88083032a011c1c380f502e6196c0754083825e11ec04a865f21ba05b4381870102921d6c3d28b39054e0b3c0bc8082807b017c003800b004e05c410091f1011e00f4133827303aa01d201ec08b23e200f40828037048900f627b86990b760c8c01e80f4811f022c0978473020a05b401b814907d20912045c02702e203ec1008371025e47c4023838701ea03f486e84ef0cae1c0456787a50a1a022a003c05f0016023c8f8810f032204b42398093079208041cf84f3164e100c2178889169a394c003809d0df60d64043408f80160804087847309e604e4459405f811e04dc081820108f6484c01391f1001605c407d80e7092e017c1138086826f023c00581370206079407d820107460b342b98191012610bc01391f11db62d345298e530a1a08240be848102f5082632f81bb806200e4082413784020dc4013800b02060e8c0f08f8881eb0a24219404786e2011c04982cd069a10bc7b840eb88f6051c0c8868f13e60a6418c814914762ce481e8301045a422c17c408fa3e2043c013800b079208041cf84f308ce100c7af88890206023c12991bb14a610bc2b9897d0c0600642f240678a1a0a3a032c1210289002e005812480bb06ec082400b80160174082803722261bf4384405d801608044c881b100ca049402e8067010d0176100804706e22d8c1f7834d07023ffc02e406782a605b2032c2011322043a005c2610016040c01381e50322043c092805b826208740b8813701ea016a005c065020a009c100823b00ce0e8c0058b1a80cf01742058261004e055c0c6816f218a003412c4065820a0984136820106e21d041d18047004e47c40f081e5019206440758eb700ce174c03282bb04120972136c07b065a0a140ab826102de115c013826d03190986100826106d643fc0814261840226440138103054a04140f2802701ce05c40c88053050a0982152c403134207947f6830d23710a6617b8f90852304b43a7428f92460df49244289883206da142c0a507760a1213fc0db007e148413f4227865a0eec1134287a4da48241f4427f855222ea13ece9903190826126820902c909b674f8153077e1c243d68f9123f20bfc03d4201804e09b20dbc6990b760f242d881b704023aac314896c84db04fc134c26904d71b9c0b8426984b6097e0b88b930061097627d84e1142d096e0f0810284b30efc0b7856702a63e7a12bceb10871094e04783a705a5093e32f8038849b196432f816280e3145c28c80708437197c04e884f0e020df43d2821a848b03f4121c65724a504061df80e7020241e211fc1871f3908e632f873082030404384423386563e92118c09308da0b2a114c2e70595089e2b381ee844b066c079801f0322256c071421982e200c4073895b0249084628c8aa2841b0b540ed42098cb605ca0fec22714f5031e0f28190810744ec04180c6800b0f040fc9185000a000417741f783f2461400290f921b906ae0d5809c83e305241538b38826b04d40c841ef9f661c247e940398a3200e40e18730803b0f1c00e41eb811e0ada0afc09102bd02be1e080ae83bb0f0421341db809a0bca093c12711b1) (ReplayFast.packedGroup 6 0x2ba05dc237161606948768248813f000413787d701920aea03ac075016e027c8f8803b0176004c00040bb80020e841e3836b00f2104c211812b0695027e0488001016e00ec0f183a1017600ac8f8809f078e0dac03c89f70836104c014812b1e120d2c12a84771db6056c2a38104813f00040058077014a03040c7809f062e007a060c00109c6029407b807b1fc215a437d89a312ad01de00080f101ee01da05dc001005613dc88780bb03ce03b205dc001017303e402340b78b7a16ec03ac02b01fd017e000832f01e100ae000802b0b76017c128807480bf078409f81e904bd0156743817a8057000406281e9005613dc02f8075025a01540f08001008a13dc0b8803b23e23aac074853104f618a405b80c1202240642ec86ab0db6192c0dd40b786e60b9203ac00103d2029410781e103ca002c0238191019e03c4127801e80bf000401d802b09ee137406281e923e2011405290cd017a081c632808f16f225a411a81e50526064403a805f00ee05dc127807c80eb0dcc298817100e2299453782c90375017e0008091065a064405e89690c5205241e681e91cfa0e8c0f581110db60b2c348856100be05d41cd816480bf0824087403b800201d407b827702fd00ae00081e9020e03148f880a50076083c0f0825103ca064405b8b790442002c05c80bb0a1a011c06780f1003e00ac02f8238819f00042b180f710e201da023c047000102ee529843b0e8102e605d854b0172296c72a830481771764469830481733adc52d40b780020244062803b03c203a40f282511cfa012c0f48107008a1ec405b82350176074c05c810d035d02ee37086e31dca1a5c12b40b7800247c410381ff020a033c05b80ba81d300040228203063e297201dc00103d2041c06291f1008a00ec096805501d23aac101823503c23aba02ac001018a02f40eb8381078e0152096c001018a01ac0ac80bb203a1fb41c0805481d3000404880c523e20114755827b0c5202bc3708637025a041480e90cd040e023c00b8023046a40bc074412d80023e5c597813a807700048f8804506e60744037803b219a075c05d89170209042614f82a10899041e2e385d1247a19f48b5410584f63aac3148ee4820304c401b821a8177000403581590175014e32d83bd00a622f207fc00102e203e619781148123024400040f58ca21bc2076c15d034e238459c408588f60212075c1e9020503861e5809108ce100c7c688ff0c06420a06ad19d0a46276c0dc854d0bae239413781c102cd032e0b0919e819315cc2a740c380ea03dc0bf4089811204140778151043e01ca055c3c7233a2cca02ac0ab01ee015403b40ab815603c2057c62916dd026e1db902481270594126827e8103071c1cf8573046101d68ce807480ab000409f809b015601840498081024a0f2c239815d05960154056c0f7010d020686a8763210201fa030c13f015602b42bb847b0b26026c0228105020601747f086fb00c20202056c32f02e102ae04d813f022a009c0b880ab0dce040a055c001004e05c46f880c5002e01fc05181970269026e09f809b022a009c13440a78dce040c03f8197018d026e073809b014b0224082409b827e026c04380a5014e00c2052c13f014a0644070825a814f00041e3859308f642043b1808123c24772052c1e102063f8437f87671d3207b40b8409b81ee0002047c5bb040e0f3480e80bf16f201ac0ad81c8811b04247a38126811714ac1a384ca8113011400040858362040a041c1030242039a040c115024a4354087406781c603dc054405d82e2004e043802701ee0452004c32f01e5001605e82070882433428288808003000400940038b2612c427482e08003000c0008124800700140f0800300120014040805d00ce2c4c09f40698a1a26840384003810e00240028003014a068a000c00102060024258805d0aee078403440678006019c08a40698062020c03480c68107000c08a8e67020901fe0f0803080d3032485d821880cf012c4c88f63020a019c043405b872e15bc2b885852461014613c826701f20a0a004c009021d0046185863a801b10540e740098002040c006808101ce00240f48170801b00440f28191001a0204092810502a6016c79981e3006100460f28191001a02040f480c9024a05c422b81531d72021c0578e7500610036040805d001a3e143528086801b11cc0f281910102017447d880100a10026004800d07820044004c45d0ac60f040f7850900121c8493e401180223b12028c70903f20f04493805080bb01740b8406786f600c202ec1e9000901462b481f907821c243e280ab1efe02b4028807f02920f0c20b83690b3e0192002c10300030204000810500ce1c2c3b880690002041402e810f010200145938599027d0176000805d020901a68c1808680cf0004082893b010101961e180fe80bb02047368fe08003000c08a8001094600c2000c05d021e019402e806906de3e147978125036203b403380011e610196043812f03ee3dfc0b887090572253c810813e80bb264491a813e80a73ddc0414005824a0414002815501020f04032400580a6001408280811cce037a029c125000a041401b80530102039c0808b7302e215a40878ef5046604fa002c12500ba041401b808122261c24387894f0f9202140028170810b021409f8403062606aa042c46d2042))) (q (q (ReplayFast.packedGroup 6 0xec8f881e11be2005c00184fd134208f427980e0801b1ca41084009827a13cc233819d094d001e1328f448007000c00a81028007000c0138007013d000e0008007027e000c373805c8007005407f800d01fa00240018050801301440008091001211b41e383a50596001c0ae858701ad002600680fc800700040018191002a0fb40ae8007027e052405280130012014c02781e301150026000815d000e04fc00a800903c60262009c0f101e6196c8b440078002000c0098019001a00f4003884b00be0e7c1e682310aea1a1c5b68525009a015c1a691a30852283408d405f8002005405c405788060062003c015014a040c003803080270004009803d8122000400c846d002a000c8f8803d01563ba40c880a5020600c485487030e5e02cc551403d803200540018f63009a07ca00cc001012201cc0ad800d23e2000c00a803d004e018402b84fb00be0e840c883ed00320f1c1b5807901b2051c4a3841300c600a41a582cb07f6101c23b8689146501ce0008255003300048f8800d0006005401e802700c2015c02f8191014a01dc04480190016196c22b835e80af024400083a107960574239805716720b2c18580ed052a00a202fc00109ba13840d3815d037900f60008003002a003401e84dd01da138201ec0150006064400680a500be00f40b18101031500f6000800d0006064400a807b00be0934347831900e600f410381fd09f605742218021028e40f2039c003032202940068015063209341f68037013a1c0c380875b0e4a0a440c282a702922ce427d81fc80bf000c0c8801507da0034052818d02e6059401b805f012e115c38181750eb601ca03dc003001a1a3c0c88015010205cc0b2865b00f502060068003002a1a3c0c8824d00f7000410b81470f5613ec2708a44802b00040018191001a01140f481e100f600540b8824d037501ee00081e1018a07a40018191001a04fc040809b0d1e01ea04dc00103c204fc040807103d214c40628003001a011424780b1078e16fc1ee408183c207a402a80a480f7093429880711439000e0f280030205014612a8000803300640004003800202440288003004e0f34052803723e203ec0b8826b027e494c1cf8081143d01460018027014a003401cc0fd002300dc087824302e1000e032800100720184001813900220034838846d23e20e9457c8683062606a47788435086e10148468f1100a208c405a81828073000401c83c70026019604a80fe80730004001813913be00848bb4011800200341e5815d09e60044453400383be0004006800302ba11cc01c820303fe01ec03780651d063d2a03dc001000600e404d807b034d026e000800d0616084c7cb407b8002014401c81ff040605740308473079647c426d8419085609ec19082150426071201cc00108e605742218021023a0b5c08b4003812a000c0f380088007025400684fb09c2079c2df803900f6000c00f407b801a02942df803903f61a4c475819a80a30004006805101dd00e6000800d007203ba03aca9f00ea1afc35d8a7c80eb29fc3608aa880e70004042815d03222ce418c865b21210186061800080bf00dc0999159049605ca028c0f700e5013e02f816480730cbc0b9401596ba0002004c001001205d2006c00d09f2005400080c503ca013a00ac001001a13e40228015027e100c02881030002005409f800d00ea19d433591f100720dac24c86631f2a27da01cc00100c202e40008091014a00dc006846d002a04fc27c88b3023e100c03a86750c9601848f883cd1e9a405c2b088ab141a102c04e87030df620b43b6807b02ee100401c804d00f901ee325809b1d7a05d200ac001001a01d433a866b00c247c405280c1002a00f47a685bb02ae09f43b1876d019201ec24c85e51156150c4cc40c9800247c405283b7204a42842058539141a2652060c06104d502de3738046815f1d5c0b8407582060184006846d00ea027e135813e80eb100c1cf8f4080c3003423691f103d216f47e582bf05160fbc201850d023e04fc1a1810280571d640bd400d800201d4006815d09ee3e6402e400d8056040c006813f00ea018404c816505a205ea04cc32b014a009c0458fe10df61bfc3b3908100863d6400f408b814a3f3401f406180ea01840f1816480c3003401581e300020eac0304075801a00ac0008577075600bc030816e805f02943ab813e801b000401580b700ea3d34045809f005e000404f802b0116003405b80751e9a081c01d91f100f208bc472840b08360b7475581490c52040c052803701321c0c39780af042200fa057c0a5006e0264381872f015e02ee1088042815f029401b80990e021e9437d877d08ae04bc27191110986192c8e2409f801a02dc01581df09fd023e0ef8190811701d40138170801b000405b80751e9a009c01580a506d60034017817b038600ca017c08b005e0292045c001014a022c44786fb0eda070c021803f00fa443402c83b706b61584140408b814a223c37f86f712de01f428c8204806706340b2817711b63f82017c07b047e00ba006c001012202dc03a803b23e2023c026836b013e081c1e6802b03be088c006826300da062479e8033021a044c06882170116064c0d2400d800202dc03a803b23e2023c11181df009a0dac04f8027005602ec4cc83870aea15cc0ed8edb1ca600340e7827b0852) (ReplayFast.packedGroup 6 0x1409280a5000e048401b80970df639ac381873d029a499c04740018002001c04a80030b260cbc009800b002200340724011800202441b589f7000601e425b8413221e0f1c03091f1074200a406a8663045208ac2c8400d8002001c009800b221e025419780a5006e00340ba400b8002164c0308007012a0cbc05291f1006e000c005801102ea003407240118b2601848f8800b027e00540088124802b418c0034011827e164c03091f10016004c38186fb0f9200440488001077a001c19583c723e2000c2b4816b0ea2036c22a83a5059615bc2b883911f96033406b869300b60cd42cb4013815a0002008c007014a00dc006c569024203d2005c005027e0034004800100de001c052803703c6004400580970e061bec39e8e6b0002001c1e580a5006e000c28f80df011a079c0c84011800e029401b83410ed61c140058096801b04fc002804f000e02dc09081e30eb2007a005c00101220f2c00380950006047c0428121118a036a004c065000d00160138171000200140528007006e1d5c012813e800b00142dd8027000e00e40524005804e001c0528005015e04fa002c00b0ae615d41cb8387007647c4003809500063b6c0048001221e021c0008007012a000c04180a5006e009c04b86fb0eda081c00285ad0a72002c1cb805906ba102c9368038800b009c10080050d3205cc0058575007647c42b98edb072e0e1c003809500060294008800989e6002445940058002002c2ba803b23e215cc1008edb0d320e1c2b08207004e02940038037012a000c0028e531e52020c010809703421c0c267882d000e47c405280fd16920042002c005001615d401d91f10ae6080476d8699070e009c7ad8f5f00310016000800b0aea00ec8f8857304023b6c34c8397070e001410383cb06a641b400d80171e5206842f284cf001a000400380a5006e009400c400d812247c40138007014a05cc008811911fd002e0008207004e0f2c00380951332002c009801d001a143411b850111ca443c3bf8015099e04fc75683ab20be3c4a00ec001040e00ec8f8820b002606fc1e5800b0d3a26641238005004e001c04a802d0046141c58581a10fa6105c00a84cf027e0eac37381d902e61794313889502320a6c03a400d8002081c01d91f10416004c0df8027014a001c01b8095000600340e681df003a06440d68017009a02740d0813f0e061bec0a4873d1cd6029c09380e4803b001c04a8003034a077c14b81ad027a042a006c027000e000c00680df0f8e0392006c001000e009c103824702420034887813f0dce00aa006c091004e001c04a80a5001a05dc0bd8059137e070c0a78abb00650036048800d1576006600380a5111e1c0c39780a5000e00dc1088041048600fa009c00101220f2c005869d1332081c123820b007647c4022800304ea098c0368549036a151479e8015099e134c00985e5003a17fc00c8001008a4984225401d800200ec8f883cb00160114103826304163cf426984cf003a4984228401d8122000401d91f113320f2c0058045040e091c131854904163cf40098015036a01b413a800300330dcc1a480d28027134c26785cd01ba4984829845107fe0dca002c001040e00ec8f883cb03ae032c0df8005017e433402282c5002600542b9801d0a9e08d488585ad053a0c848458018803b00041e5829f05420a3488585ad0033134c82984511db60dca00ac00101220f2c16584d10015004e000901d0046005c1e58207017e43340eb8027000e025402283871332002c11b84cf09a6004c0f98321046a042491f834506e5004e0e692330469003601780068017000410385b0800f03ac003825b020605c400580310002000c27e8b93027d002e03f800301ce05c400581e5032200f400a400b800207940c88171018a000c2dd8c651be2052400b801901fa1964034858303961ee2003c0eb0206000406291f1000600340058013078e01bc86887ed03ae05a448b800722b6274c00e815f006a012c02181e5074e0004048813f02e20cac06281d700063b7c03882cb068211543b18225077a35ea021c001012203140098003001a00740af83c70fda001c0eb91f100de245c8ad816913a6434476f854d0bbe0284165401d8122000486880c500060072009c1e10002002c006803b018a47c40018013008e03940bd83cd18ca37c405e8187000e01ac13d812903ca15840c882a90e3e4792009c00100160034001804303ca064411280f70025007e000801f01ee01f2021c001001a00ec06291f1000601141038c65008637c2009c0a912b601f2005c001001a00ec06291f1000601140ba80130016081c6328df103c2010e05e800700d609ec8c78a5c8027024400080c500064344009801d80920072009c001202207d4021815f1d22012c09f400d818e078400981710062003400ac04f014a061c1548014809f00040018066801b00040628003014a40440fa804f01c6048c006404f800202944c3910f027d00f60008123018a40440fa80a5001b488c0064019823e067c1d380a2802b0a8c108401380024344022801306e604fc06281e103ca06440028003014a005404981b302821a3c5208054802b0004868804500260dcc01d91f1040e03141e581d7058a37c4010800518ca032c901827b04a615cc2a785ad2216476c0ec88ab0722189c22440138002)) (q (ReplayFast.packedGroup 1 0x452002c171000e04840528037012e002400580051d26003c381872f0062029400380371d1900160528007024200dc04b87030e5e001405d400b8012) (ReplayFast.packedGroup 0 0x6039c00280270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29248 : (runProg 6 (evenMask 217) (s29248,get4 s29248 0) p29248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h36 h38 h52 h56 h74 h80 h85 h86 h88 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29248 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4006 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1181 88),(R (R Z4834 u8 8) u56 56),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2148,(R Z6840 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2976 121),(R Z7743 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z186,Z4210,Z186,Z186⟩,⟨(R u27 Z1396 27),(R Z5749 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,Z6986,Z2341,Z2341⟩,Z3203⟩,⟨⟨Z628,Z4472,Z628,Z628⟩,⟨(R u91 Z1580 91),Z6090,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),(R Z7147 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩,⟨⟨(R u16 Z796 16),Z4622,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1889 101),Z6590,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7312 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1238 86) 88),(R Z4897 u8 8),(R u88 (R u86 Z1238 86) 88),(R u88 (R u86 Z1238 86) 88)⟩,⟨Z2222,Z6872,Z2222,Z2222⟩,⟨(R u52 Z3070 52),Z7785,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u86 Z292 86),Z4266,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u91 Z1429 91),(R Z5849 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2371,(R Z7011 u104 104),Z2371,Z2371⟩,Z3257⟩,⟨⟨(R u16 Z673 16),Z4524,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u88 Z1643 88),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2560,(R (R Z7185 u10 10) u74 74),Z2560,Z2560⟩,Z3449⟩,⟨⟨Z925,(R Z4658 u56 56),Z925,Z925⟩,⟨(R u101 Z1937 101),Z6721,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2837,(R Z7376 u104 104),Z2837,Z2837⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4108 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2266 108),Z6899,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3143 121),Z7834,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z352,Z4302,Z352,Z352⟩,⟨Z1504,Z6006,Z1504,Z1504⟩,⟨Z2404,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2404,Z2404⟩,Z3283⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4556 u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6264 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u52 Z2604 52),(R (R Z7245 u10 10) u74 74),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3539⟩,⟨⟨Z1003,Z4692,Z1003,Z1003⟩,⟨(R u37 Z1974 37),Z6745,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2915 57),Z7536,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4152 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1379 91),(R Z5550 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),Z6923,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3181⟩,⟨⟨(R u91 Z550 91),(R Z4430 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1539,Z6057,Z1539,Z1539⟩,⟨Z2438,Z7094,Z2438,Z2438⟩,Z3315⟩,⟨⟨Z770,(R Z4587 u36 36),Z770,Z770⟩,⟨Z1812,Z6536,Z1812,Z1812⟩,⟨Z2700,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2700,Z2700⟩,Z3620⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),Z4728,(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨(R u121 Z2093 121),Z6770,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),Z7688,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4022 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1193,(R (R Z4861 u8 8) u36 36),Z1193,Z1193⟩,⟨Z2160,Z6846,Z2160,Z2160⟩,⟨(R u121 Z2980 121),Z7756,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z191,Z4222,Z191,Z191⟩,⟨(R u27 Z1400 27),(R Z5773 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),Z6995,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3207⟩,⟨⟨(R Z643 u5 5),Z4486,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1591 91),Z6098,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2532 121),Z7162,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3384⟩,⟨⟨(R u65 Z859 65),Z4632,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1893 101),(R Z6624 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2790,Z7347,Z2790,Z2790⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4078,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1242 86) 88),(R Z5020 u36 36),(R u88 (R u86 Z1242 86) 88),(R u88 (R u86 Z1242 86) 88)⟩,⟨(R u108 Z2254 108),Z6882,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3097 108),Z7790,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4276 u36 36),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1455 21),(R Z5869 u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2378,Z7022,Z2378,Z2378⟩,Z3262⟩,⟨⟨Z680,Z4532,Z680,Z680⟩,⟨Z1659,(R (R Z6221 u10 10) u74 74),Z1659,Z1659⟩,⟨Z2586,(R (R Z7205 u10 10) u74 74),Z2586,Z2586⟩,Z3488⟩,⟨⟨(R u27 Z941 27),Z4664,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1941 101),Z6728,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2845,Z7512,Z2845,Z2845⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,(R Z5187 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2270 108),(R (R Z6906 u10 10) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3155,Z7841,Z3155,Z3155⟩⟩,⟨⟨(R u88 Z391 88),Z4310,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1513,Z6022,Z1513,Z1513⟩,⟨Z2408,(R (R Z7051 u10 10) u74 74),Z2408,Z2408⟩,Z3291⟩,⟨⟨Z724,(R Z4564 u36 36),Z724,Z724⟩,⟨Z1751,Z6364,Z1751,Z1751⟩,⟨Z2639,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2639,Z2639⟩,Z3569⟩,⟨⟨(R u88 Z1016 88),Z4704,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1998 101),(R (R Z6750 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),(R Z7541 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4162,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1383 91),(R Z5659 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),Z6929,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3186⟩,⟨⟨(R u91 Z558 91),Z4444,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u86 Z1543 86),Z6065,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u16 Z2445 16),Z7128,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3326⟩,⟨⟨(R Z774 u80 80),Z4594,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1817,Z6550,Z1817,Z1817⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3639⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),(R Z4751 u8 8),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨(R u121 Z2106 121),Z6776,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),Z7720,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4034 u8 8) u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1229 86) 88),(R (R Z4865 u8 8) u36 36),(R u88 (R u86 Z1229 86) 88),(R u88 (R u86 Z1229 86) 88)⟩,⟨(R u108 Z2197 108),Z6851,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7766,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4240 u56 56),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1421 91),(R Z5782 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2356,Z7000,Z2356,Z2356⟩,Z3211⟩,⟨⟨Z648,(R Z4498 u56 56),Z648,Z648⟩,⟨(R u91 Z1598 91),(R (R Z6178 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2545 52),Z7171,(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3390⟩,⟨⟨Z898,Z4642,Z898,Z898⟩,⟨(R u101 Z1897 101),Z6678,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2800,Z7357,Z2800,Z2800⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1246 88),(R Z5084 u56 56),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u108 Z2258 108),Z6887,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3110 57),(R Z7806 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z331,Z4284,Z331,Z331⟩,⟨Z1489,Z5956,Z1489,Z1489⟩,⟨Z2382,Z7028,Z2382,Z2382⟩,Z3267⟩,⟨⟨(R u16 Z687 16),(R Z4540 u56 56),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6226 u10 10) u74 74),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2590 u116 116),(R (R Z7210 u10 10) u74 74),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3496⟩,⟨⟨(R u91 Z970 91),Z4672,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1960 37),Z6732,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2856,(R Z7523 u104 104),Z2856,Z2856⟩,Z3756⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,⟨(R Z1331 u10 10),(R Z5309 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2274 108),(R (R Z6911 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3166⟩,⟨⟨(R u65 Z450 65),Z4396,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1527,Z6031,Z1527,Z1527⟩,⟨Z2424,(R Z7060 u104 104),Z2424,Z2424⟩,Z3301⟩,⟨⟨(R u16 Z732 16),(R Z4572 u36 36),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1762,Z6396,Z1762,Z1762⟩,⟨(R Z2645 u116 116),(R (R Z7255 u10 10) u74 74),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3575⟩,⟨⟨(R u88 Z1032 88),(R Z4712 u56 56),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z6756 u10 10) u74 74) u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2935 121),Z7552,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4178,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1388 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),Z6950,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3194⟩,⟨⟨(R u16 Z582 16),(R Z4454 u56 56),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1549,(R Z6072 u104 104),Z1549,Z1549⟩,⟨(R u16 Z2455 16),Z7134,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3341⟩,⟨⟨(R u16 Z780 16),Z4604,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u108 Z1859 108),Z6564,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2734 101),(R (R Z7284 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3645⟩,⟨⟨(R u86 Z1141 86),(R Z4763 u8 8),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2122,Z6801,Z2122,Z2122⟩,⟨(R u57 Z2952 57),Z7731,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z3978 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1234 88),(R Z4889 u8 8),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 Z2203 108),(R Z6858 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7774 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4250,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1425 91),(R Z5788 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2366,Z7006,Z2366,Z2366⟩,Z3245⟩,⟨⟨Z668,(R Z4516 u36 36),Z668,Z668⟩,⟨(R u16 Z1622 16),(R (R Z6196 u10 10) u74 74),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2554 52),(R (R Z7179 u10 10) u74 74),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3441⟩,⟨⟨Z913,Z4650,Z913,Z913⟩,⟨(R u101 Z1902 101),(R (R Z6714 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2829 u56 56),(R Z7371 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5131,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),(R Z6893 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3136 121),(R Z7811 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z347,Z4292,Z347,Z347⟩,⟨(R Z1498 u85 85),Z5966,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,(R (R Z7039 u10 10) u74 74),Z2389,Z2389⟩,Z3274⟩,⟨⟨Z707,Z4548,Z707,Z707⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6254,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,(R (R Z7239 u10 10) u74 74),Z2594,Z2594⟩,Z3521⟩,⟨⟨(R u91 Z982 91),Z4684,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1970 37),Z6739,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u88 Z2889 88),Z7530,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1357 u74 74),(R Z5399 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2281 37),(R (R Z6916 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3173⟩,⟨⟨(R u27 Z522 27),Z4412,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u86 Z1535 86),Z6045,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2432,(R Z7087 u104 104),Z2432,Z2432⟩,Z3311⟩,⟨⟨Z761,(R Z4580 u36 36),Z761,Z761⟩,⟨(R Z1787 u36 36),Z6514,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u52 Z2656 52),(R (R Z7260 u10 10) u74 74),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3599⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4720 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6762 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),Z7558,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4186,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1392 91),Z5735,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,Z6957,Z2325,Z2325⟩,Z3198⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4462,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u27 Z1565 27),Z6080,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2473 108),Z7139,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3359⟩,⟨⟨(R u16 Z787 16),Z4614,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 Z1882 37),Z6578,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2758,(R (R Z7292 u10 10) u74 74),Z2758,Z2758⟩,Z3665⟩,⟨⟨(R u21 Z1164 21),(R Z4777 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6830,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2956 57),Z7738,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z3986 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4008 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1182 88),(R (R Z4845 u8 8) u56 56),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z2154 108),Z6842,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2977 121),(R Z7745 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z188,Z4212,Z188,Z188⟩,⟨(R u27 Z1397 27),(R Z5760 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,Z6990,Z2342,Z2342⟩,Z3204⟩,⟨⟨(R Z639 u5 5),(R Z4474 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1585 91),Z6091,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2519 121),Z7158,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3378⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4624,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1890 101),Z6596,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7314,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1239 86) 88),(R (R Z4898 u8 8) u56 56),(R u88 (R u86 Z1239 86) 88),(R u88 (R u86 Z1239 86) 88)⟩,⟨(R u108 Z2250 108),Z6875,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3075 u44 44),Z7786,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z295,Z4270,Z295,Z295⟩,⟨(R u91 Z1430 91),(R Z5853 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2374,(R Z7013 u104 104),Z2374,Z2374⟩,Z3258⟩,⟨⟨(R u16 Z674 16),Z4526,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u88 Z1647 88),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2573,(R (R Z7186 u10 10) u74 74),Z2573,Z2573⟩,Z3469⟩,⟨⟨(R u86 Z927 86),(R Z4659 u56 56),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u101 Z1938 101),Z6722,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2839,Z7383,Z2839,Z2839⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4110,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5156 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2267 108),Z6900,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3144 121),Z7835,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z380,Z4304,Z380,Z380⟩,⟨Z1506,Z6010,Z1506,Z1506⟩,⟨Z2405,(R (R Z7047 u10 10) u74 74),Z2405,Z2405⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z721 u80 80),(R Z4558 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1737 u38 38),Z6270,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2632,(R (R Z7246 u10 10) u74 74),Z2632,Z2632⟩,Z3563⟩,⟨⟨(R u52 Z1005 52),(R Z4696 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1995 101),Z6746,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2924 57),Z7537,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4154,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1380 91),(R Z5604 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),(R Z6924 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3182⟩,⟨⟨(R u91 Z554 91),(R Z4432 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u86 Z1540 86),Z6058,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u16 Z2439 16),Z7118,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3316⟩,⟨⟨(R Z771 u80 80),(R Z4588 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1813,(R Z6538 u104 104),Z1813,Z1813⟩,⟨(R u37 Z2703 37),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3632⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),Z4730,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨(R u121 Z2096 121),(R Z6771 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),Z7691,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4024 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1194,(R (R Z4862 u8 8) u36 36),Z1194,Z1194⟩,⟨Z2170,Z6847,Z2170,Z2170⟩,⟨(R u121 Z2981 121),Z7757,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z192,Z4228,Z192,Z192⟩,⟨(R u27 Z1401 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),Z6996,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3208⟩,⟨⟨(R Z644 u5 5),Z4488,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1592 91),(R (R Z6102 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2537,Z7164,Z2537,Z2537⟩,Z3385⟩,⟨⟨(R u65 Z866 65),(R Z4634 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1894 101),(R Z6628 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u86 Z2792 86),Z7353,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4080,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1243 86) 88),Z5061,(R u88 (R u86 Z1243 86) 88),(R u88 (R u86 Z1243 86) 88)⟩,⟨(R u108 Z2255 108),Z6883,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3100 u116 116),Z7794,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4278,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1461 21),(R Z5870 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2379,Z7024,Z2379,Z2379⟩,Z3263⟩,⟨⟨Z681,Z4534,Z681,Z681⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6222 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2587,(R (R Z7206 u10 10) u74 74),Z2587,Z2587⟩,Z3489⟩,⟨⟨(R u27 Z945 27),Z4666,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1957 u104 104),Z6729,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2853,Z7513,Z2853,Z2853⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4118,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1318,Z5251,Z1318,Z1318⟩,⟨(R u108 Z2271 108),(R (R Z6907 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3158,Z7846,Z3158,Z3158⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4312,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1516,Z6026,Z1516,Z1516⟩,⟨Z2412,Z7054,Z2412,Z2412⟩,Z3292⟩,⟨⟨(R u16 Z726 16),(R Z4566 u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1759,Z6366,Z1759,Z1759⟩,⟨(R Z2641 u116 116),(R (R Z7251 u10 10) u74 74),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3570⟩,⟨⟨(R u88 Z1021 88),Z4706,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1999 101),(R (R Z6753 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2932 121),(R Z7543 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1384 91),(R (R Z5668 u36 36) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),Z6931,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3187⟩,⟨⟨Z560,Z4446,Z560,Z560⟩,⟨(R u86 Z1544 86),Z6066,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2449,(R Z7129 u104 104),Z2449,Z2449⟩,Z3331⟩,⟨⟨(R Z775 u80 80),Z4596,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u108 Z1846 108),Z6552,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7278 u10 10) u74 74),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3641⟩,⟨⟨(R u86 Z1138 86),(R Z4752 u8 8),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u121 Z2109 121),Z6777,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z7721,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4036 u8 8) u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R u86 Z1230 86) 88),(R (R Z4866 u8 8) u36 36),(R u88 (R u86 Z1230 86) 88),(R u88 (R u86 Z1230 86) 88)⟩,⟨(R u108 Z2198 108),Z6853,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7770 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4242,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1422 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2358,(R Z7001 u104 104),Z2358,Z2358⟩,Z3219⟩,⟨⟨Z657,(R Z4500 u56 56),Z657,Z657⟩,⟨Z1606,(R (R Z6180 u10 10) u74 74),Z1606,Z1606⟩,⟨Z2548,(R (R Z7174 u10 10) u74 74),Z2548,Z2548⟩,Z3432⟩,⟨⟨(R Z904 u22 22),Z4644,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1898 101),Z6702,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R Z7362 u104 104),Z2806,Z2806⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4090,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1247 88),Z5120,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u108 Z2259 108),Z6890,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3111 57),(R Z7807 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z334,Z4286,Z334,Z334⟩,⟨(R Z1494 u85 85),Z5960,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2383,Z7029,Z2383,Z2383⟩,Z3268⟩,⟨⟨Z691,Z4542,Z691,Z691⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6230 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2591 u116 116),(R (R Z7212 u10 10) u74 74),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3512⟩,⟨⟨(R u91 Z971 91),Z4676,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1961 37),Z6734,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2857,Z7525,Z2857,Z2857⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4138,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1354 u74 74),Z5366,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2275 108),(R (R Z6912 u10 10) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3168⟩,⟨⟨(R Z455 u74 74),Z4402,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1530,Z6032,Z1530,Z1530⟩,⟨Z2427,Z7084,Z2427,Z2427⟩,Z3303⟩,⟨⟨(R u16 Z733 16),(R (R Z4574 u36 36) u56 56),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1763,Z6494,Z1763,Z1763⟩,⟨Z2646,(R (R Z7256 u10 10) u74 74),Z2646,Z2646⟩,Z3578⟩,⟨⟨(R Z1039 u116 116),(R Z4714 u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6758 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2936 121),Z7554,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4180,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1389 91),(R Z5716 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),(R Z6951 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3195⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4456 u56 56),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1554 27),Z6077,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2462 108),Z7135,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3351⟩,⟨⟨(R u16 Z781 16),(R Z4606 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6566,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u101 Z2738 101),(R (R Z7285 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3649⟩,⟨⟨(R u86 (R Z1146 u85 85) 86),(R Z4766 u8 8),(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨Z2134,Z6803,Z2134,Z2134⟩,⟨(R u57 Z2953 57),(R Z7733 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1235 88),(R (R Z4890 u8 8) u56 56),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 Z2205 108),(R Z6860 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7775 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4258,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1426 91),(R Z5819 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2367,Z7007,Z2367,Z2367⟩,Z3246⟩,⟨⟨Z669,Z4518,Z669,Z669⟩,⟨(R u16 Z1625 16),(R (R Z6198 u10 10) u74 74),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2555 52),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3443⟩,⟨⟨(R u86 Z920 86),Z4652,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u101 Z1903 101),Z6715,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2830 u56 56),(R Z7372 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5146,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),Z6895,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3137 121),(R Z7815 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z348,Z4294,Z348,Z348⟩,⟨(R Z1499 u85 85),Z5986,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2394,(R (R Z7042 u10 10) u74 74),Z2394,Z2394⟩,Z3276⟩,⟨⟨Z717,Z4550,Z717,Z717⟩,⟨Z1712,Z6256,Z1712,Z1712⟩,⟨(R u52 Z2595 52),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3522⟩,⟨⟨Z985,Z4686,Z985,Z985⟩,⟨(R u37 Z1971 37),(R Z6740 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u88 Z2894 88),(R Z7531 u104 104),(R u88 Z2894 88),(R u88 Z2894 88)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1358 u74 74),(R Z5404 u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2284 37),Z6918,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3174⟩,⟨⟨(R u27 Z531 27),Z4416,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1536,Z6046,Z1536,Z1536⟩,⟨Z2434,Z7089,Z2434,Z2434⟩,Z3312⟩,⟨⟨Z764,(R Z4582 u36 36),Z764,Z764⟩,⟨(R Z1788 u36 36),Z6533,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u52 Z2662 52),(R (R Z7262 u10 10) u74 74),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3603⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4722,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),Z6765,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),Z7559,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3861⟩⟩,⟨⟨⟨Z183,Z4188,Z183,Z183⟩,⟨(R u91 Z1393 91),Z5736,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,Z6958,Z2329,Z2329⟩,Z3199⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨(R u27 Z1566 27),Z6081,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7140,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3372⟩,⟨⟨(R u16 Z789 16),Z4616,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 Z1883 37),Z6580,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7309,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3666⟩,⟨⟨Z1168,(R Z4778 u8 8),Z1168,Z1168⟩,⟨(R (R Z2143 u10 10) u44 44),Z6833,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2973 121),Z7739,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z3988 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4010 u8 8) u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1183 88),(R (R Z4849 u8 8) u36 36),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u108 Z2155 108),Z6843,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),(R Z7746 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z189,(R Z4214 u36 36),Z189,Z189⟩,⟨(R u27 Z1398 27),(R Z5767 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z6992,Z2345,Z2345⟩,Z3205⟩,⟨⟨(R Z640 u5 5),(R Z4476 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1586 91),Z6094,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2525 121),Z7160,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3380⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4626,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1891 101),(R Z6618 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2781,Z7315,Z2781,Z2781⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1240 86) 88),(R (R Z4900 u8 8) u56 56),(R u88 (R u86 Z1240 86) 88),(R u88 (R u86 Z1240 86) 88)⟩,⟨(R u108 Z2252 108),Z6876,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3090 108),Z7788,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z300,Z4272,Z300,Z300⟩,⟨Z1446,(R Z5857 u56 56),Z1446,Z1446⟩,⟨Z2376,(R Z7014 u104 104),Z2376,Z2376⟩,Z3259⟩,⟨⟨(R u16 Z675 16),Z4528,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u88 Z1650 88),(R (R Z6210 u10 10) u74 74),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2577,(R (R Z7187 u10 10) u74 74),Z2577,Z2577⟩,Z3472⟩,⟨⟨Z933,(R Z4660 u56 56),Z933,Z933⟩,⟨(R u101 Z1939 101),Z6725,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2841,Z7385,Z2841,Z2841⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4112,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5176,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2268 108),(R (R Z6901 u10 10) u74 74),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3149 121),Z7836,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u88 Z382 88),Z4306,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1507,Z6018,Z1507,Z1507⟩,⟨Z2406,(R (R Z7048 u10 10) u74 74),Z2406,Z2406⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z722 u74 74),(R Z4560 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1749,Z6274,Z1749,Z1749⟩,⟨Z2633,(R (R Z7247 u10 10) u74 74),Z2633,Z2633⟩,Z3564⟩,⟨⟨(R u52 Z1009 52),Z4700,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1996 101),Z6747,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2929 57),Z7538,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4156,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1381 91),(R Z5611 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2299,Z6926,Z2299,Z2299⟩,Z3183⟩,⟨⟨(R u91 Z555 91),Z4438,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u86 Z1541 86),Z6062,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2443,Z7119,Z2443,Z2443⟩,Z3317⟩,⟨⟨(R Z772 u80 80),Z4590,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1814,(R Z6539 u104 104),Z1814,Z1814⟩,⟨(R u37 Z2708 37),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3633⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),Z4732,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨(R u121 Z2100 121),Z6773,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),Z7696,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4028 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1200 u85 85),(R (R Z4863 u8 8) u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2193 u44 44),(R Z6848 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),Z7758,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z193,Z4234,Z193,Z193⟩,⟨(R u27 Z1403 27),(R Z5778 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),Z6998,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3209⟩,⟨⟨Z645,Z4494,Z645,Z645⟩,⟨(R u91 Z1596 91),(R Z6138 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,Z7165,Z2541,Z2541⟩,Z3386⟩,⟨⟨(R Z878 u85 85),(R Z4636 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1895 101),Z6654,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u86 Z2794 86),(R Z7354 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4082 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1244 88),Z5066,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u108 Z2256 108),(R (R Z6884 u10 10) u74 74),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,Z7795,Z3105,Z3105⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4280,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1470,(R Z5871 u56 56),Z1470,Z1470⟩,⟨Z2380,Z7025,Z2380,Z2380⟩,Z3264⟩,⟨⟨(R u16 Z685 16),Z4536,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6223 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2588 u116 116),(R (R (R Z7207 u10 10) u74 74) u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3491⟩,⟨⟨(R u27 Z954 27),Z4668,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1958,Z6730,Z1958,Z1958⟩,⟨Z2854,Z7516,Z2854,Z2854⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4120,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1329,(R Z5264 u56 56),Z1329,Z1329⟩,⟨(R u108 Z2272 108),(R (R Z6908 u10 10) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3160,Z7848,Z3160,Z3160⟩⟩,⟨⟨(R u1 Z417 1),Z4380,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1519,Z6029,Z1519,Z1519⟩,⟨Z2414,Z7057,Z2414,Z2414⟩,Z3293⟩,⟨⟨(R u16 Z728 16),(R Z4568 u36 36),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1760,Z6368,Z1760,Z1760⟩,⟨(R Z2642 u116 116),(R (R Z7252 u10 10) u74 74),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3572⟩,⟨⟨(R u88 Z1026 88),Z4708,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z2000 101),(R (R Z6754 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2933 121),(R Z7544 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4174 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1385 91),(R Z5671 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),Z6948,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3188⟩,⟨⟨Z565,Z4450,Z565,Z565⟩,⟨Z1545,Z6067,Z1545,Z1545⟩,⟨(R u16 Z2450 16),Z7131,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3337⟩,⟨⟨Z776,Z4598,Z776,Z776⟩,⟨Z1848,Z6560,Z1848,Z1848⟩,⟨(R u101 Z2729 101),(R (R Z7280 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3642⟩,⟨⟨(R u86 Z1139 86),(R Z4756 u8 8),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2112,Z6778,Z2112,Z2112⟩,⟨(R u57 Z2950 57),Z7724,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4038 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u88 (R u86 Z1231 86) 88),(R (R Z4867 u8 8) u36 36),(R u88 (R u86 Z1231 86) 88),(R u88 (R u86 Z1231 86) 88)⟩,⟨(R u108 Z2200 108),Z6854,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7771 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z247,Z4246,Z247,Z247⟩,⟨(R u91 Z1423 91),(R (R Z5784 u36 36) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2361,Z7003,Z2361,Z2361⟩,Z3233⟩,⟨⟨Z665,Z4512,Z665,Z665⟩,⟨(R u16 Z1616 16),(R (R Z6190 u10 10) u74 74),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2552 52),(R (R Z7177 u10 10) u74 74),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3433⟩,⟨⟨(R Z906 u22 22),Z4646,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1899 101),Z6704,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,Z7364,Z2821,Z2821⟩,Z3716⟩⟩,⟨⟨⟨Z35,Z4094,Z35,Z35⟩,⟨(R u88 Z1252 88),(R Z5123 u56 56),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u108 Z2260 108),Z6891,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3112 57),(R Z7809 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z335,Z4288,Z335,Z335⟩,⟨(R Z1495 u85 85),(R (R Z5962 u10 10) u74 74),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2386,Z7034,Z2386,Z2386⟩,Z3270⟩,⟨⟨Z705,Z4544,Z705,Z705⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6238,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2592,(R (R Z7213 u10 10) u74 74),Z2592,Z2592⟩,Z3517⟩,⟨⟨(R u91 Z977 91),(R Z4678 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1962 37),Z6737,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2858,Z7526,Z2858,Z2858⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4140,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1355,(R (R Z5378 u36 36) u56 56),Z1355,Z1355⟩,⟨Z2276,(R (R Z6914 u10 10) u74 74),Z2276,Z2276⟩,Z3169⟩,⟨⟨Z512,(R Z4406 u56 56),Z512,Z512⟩,⟨Z1533,(R (R Z6034 u10 10) u74 74),Z1533,Z1533⟩,⟨Z2429,Z7085,Z2429,Z2429⟩,Z3304⟩,⟨⟨Z739,(R (R Z4576 u36 36) u56 56),Z739,Z739⟩,⟨Z1765,Z6496,Z1765,Z1765⟩,⟨(R u52 Z2649 52),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3579⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4716 u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6759 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2937 121),Z7555,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3841⟩⟩,⟨⟨⟨Z141,Z4182,Z141,Z141⟩,⟨(R u91 Z1390 91),Z5732,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z6953,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3196⟩,⟨⟨(R u108 Z600 108),Z4458,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1558 27),Z6078,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2464,Z7136,Z2464,Z2464⟩,Z3352⟩,⟨⟨(R u16 Z783 16),(R Z4608 u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 Z1879 37),Z6568,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R (R Z7290 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3661⟩,⟨⟨Z1148,(R Z4772 u8 8),Z1148,Z1148⟩,⟨(R Z2138 u44 44),Z6804,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2954 57),Z7735,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4046 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1236 88),(R Z4892 u8 8),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2207,Z6869,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7782,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4262,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1427 91),(R Z5847 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2368,Z7008,Z2368,Z2368⟩,Z3251⟩,⟨⟨Z670,Z4520,Z670,Z670⟩,⟨(R Z1628 u24 24),(R (R (R Z6201 u10 10) u74 74) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u52 Z2556 52),(R (R Z7182 u10 10) u74 74),(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3446⟩,⟨⟨(R u86 Z922 86),Z4654,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u101 Z1904 101),Z6717,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2831 u56 56),(R Z7374 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4104,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5150 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2264 108),Z6896,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3138 121),(R Z7816 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z349,(R Z4298 u56 56),Z349,Z349⟩,⟨Z1500,Z5994,Z1500,Z1500⟩,⟨Z2395,(R (R Z7043 u10 10) u74 74),Z2395,Z2395⟩,Z3277⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4552,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6258,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u52 Z2597 52),(R (R Z7242 u10 10) u74 74),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3524⟩,⟨⟨Z989,Z4688,Z989,Z989⟩,⟨(R u37 Z1972 37),Z6742,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u88 Z2900 88),Z7533,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4148,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1377 27),(R Z5408 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z6921,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3175⟩,⟨⟨(R u91 Z541 91),Z4426,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u86 Z1537 86),Z6047,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2435,Z7090,Z2435,Z2435⟩,Z3313⟩,⟨⟨Z765,(R Z4584 u36 36),Z765,Z765⟩,⟨(R Z1789 u36 36),Z6534,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R Z7263 u10 10) u74 74),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3613⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4724,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u57 Z2070 57),Z6768,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2941 121),Z7564,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3863⟩⟩,⟨⟨⟨Z184,Z4190,Z184,Z184⟩,⟨Z1394,(R Z5747 u56 56),Z1394,Z1394⟩,⟨Z2335,Z6982,Z2335,Z2335⟩,Z3200⟩,⟨⟨Z621,Z4468,Z621,Z621⟩,⟨(R u27 Z1570 27),Z6084,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),Z7142,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩,⟨⟨(R u16 Z790 16),Z4618,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 Z1885 37),Z6582,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7310,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3668⟩,⟨⟨(R Z1173 u24 24),(R (R Z4780 u8 8) u56 56),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2144 108),Z6837,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2974 121),Z7740,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4000 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4012 u8 8) u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1184 88),(R (R Z4855 u8 8) u56 56),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z2157 108),Z6845,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2979 121),Z7754,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z190,Z4218,Z190,Z190⟩,⟨(R u27 Z1399 27),(R Z5769 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,(R Z6993 u104 104),Z2348,Z2348⟩,Z3206⟩,⟨⟨(R Z642 u5 5),Z4482,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1590 91),Z6096,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2529 121),Z7161,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4630,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1892 101),(R Z6620 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u86 Z2783 86),Z7343,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4070,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1241 86) 88),Z4988,(R u88 (R u86 Z1241 86) 88),(R u88 (R u86 Z1241 86) 88)⟩,⟨(R u108 Z2253 108),Z6881,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3094 108),Z7789,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4274 u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1447,(R Z5863 u56 56),Z1447,Z1447⟩,⟨Z2377,(R Z7015 u104 104),Z2377,Z2377⟩,Z3260⟩,⟨⟨Z679,Z4530,Z679,Z679⟩,⟨(R Z1655 u80 80),(R (R Z6214 u10 10) u74 74),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2584,(R (R Z7204 u10 10) u74 74),Z2584,Z2584⟩,Z3475⟩,⟨⟨Z936,Z4662,Z936,Z936⟩,⟨(R u101 Z1940 101),Z6726,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2843,Z7395,Z2843,Z2843⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5179 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2269 108),(R (R Z6903 u10 10) u74 74),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3150 121),Z7840,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u88 Z385 88),Z4308,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1512,Z6020,Z1512,Z1512⟩,⟨Z2407,(R (R Z7050 u10 10) u74 74),Z2407,Z2407⟩,(R Z3289 u56 56)⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4562 u36 36),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1750,Z6282,Z1750,Z1750⟩,⟨Z2636,(R (R Z7248 u10 10) u74 74),Z2636,Z2636⟩,Z3568⟩,⟨⟨(R Z1010 u24 24),Z4702,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1997 101),(R (R Z6748 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2930 121),(R Z7540 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4160,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1382 91),(R Z5616 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),Z6927,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3184⟩,⟨⟨(R u91 Z557 91),Z4442,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1542,Z6064,Z1542,Z1542⟩,⟨(R u16 Z2444 16),Z7122,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3322⟩,⟨⟨(R Z773 u80 80),Z4592,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1815,(R Z6540 u104 104),Z1815,Z1815⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3635⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),(R (R Z4741 u8 8) u36 36),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨(R u121 Z2102 121),Z6774,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,Z7699,Z2946,Z2946⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4032 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1228 86) 88),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u88 (R u86 Z1228 86) 88),(R u88 (R u86 Z1228 86) 88)⟩,⟨(R Z2194 u44 44),Z6850,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7761,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4238 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1404 27),(R (R Z5779 u36 36) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2355 u38 38),Z6999,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3210⟩,⟨⟨Z647,Z4496,Z647,Z647⟩,⟨(R u91 Z1597 91),(R (R Z6170 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2544 52),Z7170,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3388⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨(R u101 Z1896 101),Z6668,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u86 Z2797 86),Z7356,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4084 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1245 88),Z5067,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u108 Z2257 108),Z6885,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3106 57),(R Z7805 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z326 u5 5),Z4282,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1483,Z5954,Z1483,Z1483⟩,⟨Z2381,Z7026,Z2381,Z2381⟩,Z3265⟩,⟨⟨(R u16 Z686 16),(R Z4538 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6224 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2589 u116 116),(R (R Z7209 u10 10) u74 74),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3495⟩,⟨⟨(R u91 Z964 91),Z4670,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1959 37),(R (R Z6731 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2855,Z7522,Z2855,Z2855⟩,Z3754⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4122,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1330 u10 10),(R Z5276 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2273 108),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3161⟩,⟨⟨(R u65 Z443 65),Z4390,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1524 u22 22),Z6030,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2418,Z7058,Z2418,Z2418⟩,Z3300⟩,⟨⟨(R u16 Z729 16),(R Z4570 u36 36),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1761,Z6380,Z1761,Z1761⟩,⟨(R Z2644 u116 116),(R (R Z7254 u10 10) u74 74),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3574⟩,⟨⟨(R u88 Z1027 88),(R Z4710 u56 56),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6755 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),(R Z7545 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4176 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1387 91),(R Z5711 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z6949,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3192⟩,⟨⟨(R u16 Z570 16),Z4452,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u86 Z1546 86),Z6068,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u16 Z2451 16),Z7132,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3339⟩,⟨⟨(R u16 Z778 16),Z4602,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u108 Z1853 108),Z6562,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2732 101),(R (R Z7281 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3644⟩,⟨⟨(R u86 Z1140 86),(R (R Z4758 u8 8) u36 36),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2117,Z6800,Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z7730,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4040 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1232 88),(R Z4887 u8 8),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2201 108),(R Z6857 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7773 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4248,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1424 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2362,Z7004,Z2362,Z2362⟩,Z3239⟩,⟨⟨Z666,(R Z4514 u36 36),Z666,Z666⟩,⟨(R u16 Z1618 16),(R (R Z6194 u10 10) u74 74),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u52 Z2553 52),(R (R Z7178 u10 10) u74 74),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3437⟩,⟨⟨(R Z908 u22 22),Z4648,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1901 101),Z6713,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2827 u56 56),Z7367,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,(R Z5128 u36 36),Z1254,Z1254⟩,⟨(R u108 Z2261 108),Z6892,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3132 121),(R Z7810 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z346,Z4290,Z346,Z346⟩,⟨Z1496,(R (R Z5964 u10 10) u74 74),Z1496,Z1496⟩,⟨Z2388,(R (R Z7037 u10 10) u74 74),Z2388,Z2388⟩,Z3271⟩,⟨⟨Z706,Z4546,Z706,Z706⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6250,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2593 u116 116),(R (R Z7238 u10 10) u74 74),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3519⟩,⟨⟨(R u91 Z980 91),(R Z4680 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),Z6738,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2887,Z7529,Z2887,Z2887⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1356 u74 74),(R Z5381 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2278 37),(R (R Z6915 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3172⟩,⟨⟨(R u27 Z518 27),(R Z4408 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u86 Z1534 86),(R (R Z6036 u10 10) u74 74),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2430,Z7086,Z2430,Z2430⟩,Z3308⟩,⟨⟨Z740,(R Z4578 u36 36),Z740,Z740⟩,⟨(R Z1786 u36 36),Z6498,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u52 Z2651 52),(R (R Z7259 u10 10) u74 74),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3596⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4718 u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6761 u10 10) u74 74),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2938 121),Z7556,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4184,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1391 91),(R Z5734 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z6954,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3197⟩,⟨⟨(R u108 Z611 108),Z4460,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1564 27),Z6079,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2467 108),(R Z7137 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3353⟩,⟨⟨(R u16 Z784 16),Z4612,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 Z1880 37),(R Z6572 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R Z7291 u10 10) u74 74),Z2753,Z2753⟩,Z3663⟩,⟨⟨(R u21 Z1160 21),(R (R Z4774 u8 8) u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6829,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2955 57),Z7736,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4048 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1237 88),(R (R Z4894 u8 8) u56 56),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2214,Z6871,Z2214,Z2214⟩,⟨Z3052,Z7784,Z3052,Z3052⟩⟩,⟨⟨(R u86 Z287 86),Z4264,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u91 Z1428 91),(R Z5848 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2369,(R Z7010 u104 104),Z2369,Z2369⟩,Z3252⟩,⟨⟨Z671,Z4522,Z671,Z671⟩,⟨(R u88 Z1641 88),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u52 Z2557 52),(R (R Z7183 u10 10) u74 74),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3447⟩,⟨⟨Z924,Z4656,Z924,Z924⟩,⟨(R u101 Z1936 101),Z6720,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2832,(R Z7375 u104 104),Z2832,Z2832⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4106 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5153 u36 36) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2265 108),Z6898,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3142 121),(R Z7817 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z350,(R Z4300 u56 56),Z350,Z350⟩,⟨Z1501,Z5996,Z1501,Z1501⟩,⟨Z2403,(R (R Z7044 u10 10) u74 74),Z2403,Z2403⟩,Z3280⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4554 u36 36),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6260,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u52 Z2600 52),(R (R Z7243 u10 10) u74 74),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3525⟩,⟨⟨(R u52 Z999 52),Z4690,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1973 37),Z6743,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7534,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4150 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1378 91),(R Z5412 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2287 37),Z6922,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3178⟩,⟨⟨(R u91 Z544 91),Z4428,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1538,Z6048,Z1538,Z1538⟩,⟨Z2437,Z7092,Z2437,Z2437⟩,Z3314⟩,⟨⟨Z768,(R Z4586 u36 36),Z768,Z768⟩,⟨Z1791,Z6535,Z1791,Z1791⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R Z7264 u10 10) u74 74),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3619⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),Z4726,(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨(R u57 Z2076 57),Z6769,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2942 121),Z7565,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3864⟩⟩,⟨⟨⟨Z185,Z4206,Z185,Z185⟩,⟨(R u27 Z1395 27),(R Z5748 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2336,Z6983,Z2336,Z2336⟩,Z3201⟩,⟨⟨Z622,Z4470,Z622,Z622⟩,⟨(R u27 Z1571 27),Z6089,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2493 57),Z7143,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3375⟩,⟨⟨(R u16 Z793 16),Z4620,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6584,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7311,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3670⟩,⟨⟨(R u88 Z1180 88),(R Z4782 u8 8),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2145 108),Z6839,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2975 121),(R Z7742 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4004 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29248 ok29248)
