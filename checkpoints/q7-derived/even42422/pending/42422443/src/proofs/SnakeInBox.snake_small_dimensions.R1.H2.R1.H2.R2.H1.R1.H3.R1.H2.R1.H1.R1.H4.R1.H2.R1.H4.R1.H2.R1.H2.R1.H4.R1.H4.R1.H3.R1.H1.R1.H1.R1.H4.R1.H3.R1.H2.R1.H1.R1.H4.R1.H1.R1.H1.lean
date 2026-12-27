import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s28250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035935127954047016) (lf 57349) (lf 57349)) (node (lf 11342766245) (lf 9371981927318366765128) (lf 11342766245) (lf 11342766245)) (node (lf 13490512009) (lf 693631310576697356) (lf 13490512009) (lf 13490512009)) (lf 16443547861)) (node (node (lf 6198790635083801870468) (lf 1117019164512288870) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819226767) (lf 98415686582284) (lf 12819226767) (lf 12819226767)) (node (lf 14430036119) (lf 9529720846) (lf 14430036119) (lf 14430036119)) (lf 14167680482238152835136)) (node (node (lf 10671562903) (lf 1135017066924834888) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 1062947929356861476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443547845) (lf 90165322481696) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 53330676293663) (lf 9297996775047603634216) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 639585916024897544) (lf 8523341855) (lf 8523341855)) (node (lf 1639378441399517228) (lf 8781541988576371720240) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3252619))) (node (node (node (lf 873787397950718084) (lf 107214061436974) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128654538801314) (lf 1144050653250650208) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794255) (lf 76974404141068) (lf 1794255) (lf 1794255)) (lf 2040053)) (node (node (lf 918820095555379332) (lf 774704907478728732) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030849705) (lf 135799215751182) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 8781532962685419290638) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 12416393353) (lf 136355549151352) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 107764152664132) (lf 12953526441) (lf 12953526441)) (node (lf 16040911015) (lf 107760730013728) (lf 16040911015) (lf 16040911015)) (lf 3342663)) (node (node (lf 1859747) (lf 9371783753541599313964) (lf 1859747) (lf 1859747)) (node (lf 70922862469153) (lf 738665108095631368) (lf 70922862469153) (lf 70922862469153)) (node (lf 13503516619794991923246) (lf 107760730112068) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408255))) (node (node (node (lf 13221601413) (lf 963877535526600768) (lf 13221601413) (lf 13221601413)) (node (lf 1417357) (lf 891787497708085256) (lf 1417357) (lf 1417357)) (node (lf 5302181903) (lf 7305793435686459179020) (lf 5302181903) (lf 5302181903)) (lf 9372081034554964132026)) (node (node (lf 927837191354318991) (lf 1026907586123563038) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 434227) (lf 90163376324640) (lf 434227) (lf 434227)) (node (lf 8523538463) (lf 1071934785230585870) (lf 8523538463) (lf 8523538463)) (lf 3178785)) (node (node (lf 981871590655615122) (lf 7822194192156302082076) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953542813) (lf 655411) (lf 12953542813) (lf 12953542813)) (node (lf 16711983273) (lf 7231916400593078714404) (lf 16711983273) (lf 16711983273)) (lf 3391829)) (node (node (lf 6641602578041397330052) (lf 8412553062806469427246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 7231916385199915925512) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132507124990128) (lf 15972810832) (lf 132507124990128) (lf 132507124990128)) (lf 138551552508028))) (node (node (node (lf 13355835527) (lf 1117009268907638868) (lf 13355835527) (lf 13355835527)) (node (lf 61027123601455) (lf 1112473779751305228) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698586323) (lf 130851279847436) (lf 14698586323) (lf 14698586323)) (lf 140204578824383)) (node (node (lf 945853788618670227) (lf 1116987275252531244) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 319511) (lf 130849266098208) (lf 319511) (lf 319511)) (node (lf 59930162520101) (lf 7305793443383040573466) (lf 59930162520101) (lf 59930162520101)) (lf 3408175)) (node (node (lf 2214846479) (lf 1080956280149180446) (lf 2214846479) (lf 2214846479)) (node (lf 16980025501) (lf 15972884590) (lf 16980025501) (lf 16980025501)) (node (lf 8255299691) (lf 1071946878650286116) (lf 8255299691) (lf 8255299691)) (lf 3539303)) (node (node (lf 11745419399) (lf 131954281021504) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489772093634) (lf 9127460872) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8121131109) (lf 1026927927893983260)))) (node (node (node (node (lf 548871) (lf 1144021519011135528) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 131955623198804) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490495625) (lf 7305604284502109274124) (lf 13490495625) (lf 13490495625)) (lf 1040503)) (node (node (lf 7379454317793767399558) (lf 138554572824700) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458745999) (lf 12013633548) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430052505) (lf 7231862345302922264590) (lf 14430052505) (lf 14430052505)) (lf 3252619)) (node (node (lf 14429642899) (lf 1135023663994601556) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 135800692932644) (lf 3825639449) (lf 3825639449)) (node (lf 134706081079461) (lf 90168543707168) (lf 134706081079461) (lf 134706081079461)) (lf 3350935)) (node (node (lf 53330676293657) (lf 131952670408744) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 639585919246123016) (lf 17114341567) (lf 17114341567)) (node (lf 132507057823917) (lf 1071953475720052784) (lf 132507057823917) (lf 132507057823917)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 878307492533633076) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 9372081021903331885156) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 738667310071709708) (lf 1925339) (lf 1925339)) (lf 8389615707)) (node (node (lf 1171471) (lf 900805697045331996) (lf 1171471) (lf 1171471)) (node (lf 97318390276241) (lf 1112496869630050318) (lf 97318390276241) (lf 97318390276241)) (node (lf 8255135771) (lf 8707754993589701623822) (lf 8255135771) (lf 8255135771)) (lf 3244303)) (node (node (lf 32437673631771) (lf 7379400274593406222360) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 1062957276212330564) (lf 16711622825) (lf 16711622825)) (node (lf 16175128805) (lf 1071965570347876384) (lf 16175128805) (lf 16175128805)) (lf 3162443)) (node (node (lf 55528088969251) (lf 9298059827641410191404) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115624272048) (lf 74772159660040) (lf 106115624272048) (lf 106115624272048)) (node (lf 140203907735727) (lf 8781713136357328388164) (lf 140203907735727) (lf 140203907735727)) (lf 107215269134347))) (node (node (node (lf 1543577607) (lf 131954483134528) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 98415418146824) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 8781532961585907662860) (lf 16040714439) (lf 16040714439)) (lf 1711438235534573684)) (node (node (lf 97316511015049) (lf 1144001176435408926) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482931) (lf 107756703342624) (lf 1482931) (lf 1482931)) (node (lf 12913288357932064948254) (lf 10335027226) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3391779)) (node (node (lf 1286173) (lf 1080959578549895196) (lf 1286173) (lf 1286173)) (node (lf 16980074677) (lf 129754385449040) (lf 16980074677) (lf 16980074677)) (node (lf 16174882985) (lf 8781442902787499622436) (lf 16174882985) (lf 16174882985)) (lf 3162463)) (node (node (lf 8412526040113556504708) (lf 1026916379263762478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 8707655911099364409352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056437) (lf 130850474541136) (lf 2056437) (lf 2056437)) (lf 878297595049787416))) (node (node (node (lf 40134926082057) (lf 1117010368419266646) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142328850567662002214) (lf 135799081533452) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8043744303020015894674) (lf 1071933685718958092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204243271870)) (node (node (lf 5704491033) (lf 102264245846074) (lf 5704491033) (lf 5704491033)) (node (lf 1515687) (lf 1112485875990003748) (lf 1515687) (lf 1515687)) (node (lf 13134604257418382426180) (lf 108861986488346) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3211569)) (node (node (lf 87421577519247) (lf 9297933719155262193694) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135012671697289372) (lf 5239505895649074839560) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1941739) (lf 11006902308) (lf 1941739) (lf 1941739)) (lf 3309933)) (node (node (lf 1384489) (lf 1080989267780206656) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 129751499767816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389566549) (lf 1144021518205829148)))) (node (node (node (node (lf 1335429) (lf 954870334929666092) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 131955757416534) (lf 12416524453) (lf 12416524453)) (node (lf 647179) (lf 738667307118886924) (lf 647179) (lf 647179)) (lf 2089207)) (node (node (lf 221195) (lf 1144052856904466556) (lf 221195) (lf 221195)) (node (lf 35737416622121) (lf 1062926485860220940) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711852185) (lf 8781388847497343172622) (lf 16711852185) (lf 16711852185)) (lf 3178761)) (node (node (lf 2214797335) (lf 125353990062176) (lf 2214797335) (lf 2214797335)) (node (lf 8120705081) (lf 98418102501424) (lf 8120705081) (lf 8120705081)) (node (lf 1892455) (lf 11811553312) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 10625756967207516225560) (lf 1135039058768003112) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 639585922467348488) (lf 12819226783) (lf 12819226783)) (node (lf 9298240007368016167084) (lf 11812208688) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 131954483036212) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 9372081032898448162936) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 738667313292935180) (lf 15906480269) (lf 15906480269)) (lf 8523833403)) (node (node (lf 9961593105864873598986) (lf 131951865495580) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751733905) (lf 1062947927880466446) (lf 106114751733905) (lf 106114751733905)) (node (lf 8523620443) (lf 1062927584633421838) (lf 8523620443) (lf 8523620443)) (lf 3178773)) (node (node (lf 85232590831888008332066826) (lf 131951596666904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564859) (lf 108863664291910) (lf 1564859) (lf 1564859)) (node (lf 16712081639) (lf 130849266335776) (lf 16712081639) (lf 16712081639)) (lf 3342667)) (node (node (lf 55528357437477) (lf 9371900847131911159852) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 74775380885512) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 1071965570347958342) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107213927612460))) (node (node (node (lf 2617368583) (lf 109964249792584) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 12013600776) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791076936) (lf 8707754992490189996044) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 139105000128748)) (node (node (lf 96766755192972) (lf 1134999474738790440) (lf 96766755192972) (lf 96766755192972)) (node (lf 1482805) (lf 108863664209952) (lf 1482805) (lf 1482805)) (node (lf 70925010214945) (lf 7231862351899992031258) (lf 70925010214945) (lf 70925010214945)) (lf 3227941)) (node (node (lf 2214830093) (lf 864776896805077020) (lf 2214830093) (lf 2214830093)) (node (lf 12953493677) (lf 8590590003) (lf 12953493677) (lf 12953493677)) (node (lf 1080990369708572840) (lf 8781532974780047196196) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3514795)) (node (node (lf 6912548903) (lf 9298276001523035996206) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172895966150788) (lf 107761266884616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023651) (lf 107212585041944))) (node (node (node (lf 9740205152083657170950) (lf 16107724896) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879702671) (lf 806241099718197260) (lf 11879702671) (lf 11879702671)) (node (lf 1531287650685304900) (lf 7305604285601620901902) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 70927023808609)) (node (node (lf 10182981046451145162756) (lf 900825488254632000) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1466535) (lf 1112496871106445348) (lf 1466535) (lf 1466535)) (node (lf 15369789637) (lf 1071941381092147226) (lf 15369789637) (lf 15369789637)) (lf 3391797)) (node (node (lf 104464276209814) (lf 131951999320094) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592315) (lf 6493884492663606050824) (lf 4362592315) (lf 4362592315)) (node (lf 1925347) (lf 7305793455477668479024) (lf 1925347) (lf 1925347)) (lf 3285391)) (node (node (lf 31338833158153) (lf 9298276011418640646208) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 1062924287440945160) (lf 44535120453641) (lf 44535120453641)) (lf 7852433461) (lf 878296496611885096)))) (node (node (node (node (lf 1597575) (lf 1116999921515298860) (lf 1597575) (lf 1597575)) (node (lf 11879653513) (lf 136355548954720) (lf 11879653513) (lf 11879653513)) (node (lf 1679555) (lf 76971182915596) (lf 1679555) (lf 1679555)) (lf 1693423836756623476)) (node (node (lf 1206988891270258698) (lf 900803498022076440) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369129474381430824) (lf 98415686975500) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 136353804877976) (lf 7305793436785970806798) (lf 136353804877976) (lf 136353804877976)) (lf 3178765)) (node (node (lf 3825410057) (lf 131956697333860) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 11812134960) (lf 12953526453) (lf 12953526453)) (node (lf 13208400238163494748198) (lf 107757508788256) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342661)) (node (node (lf 11208532131) (lf 7379508371979579588652) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 693629114774667272) (lf 35738356162593) (lf 35738356162593)) (node (lf 9298240007367613317292) (lf 8781541999571487998020) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3441021))) (node (node (node (lf 9463472261) (lf 107214866743354) (lf 9463472261) (lf 9463472261)) (node (lf 15906250925) (lf 98415417753608) (lf 15906250925) (lf 15906250925)) (node (lf 7449747535) (lf 96766418878476) (lf 7449747535) (lf 7449747535)) (lf 16980598971)) (node (node (lf 113810124972175) (lf 774706006990356510) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855301943827497320616) (lf 882803943590625306) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8523620383) (lf 130851414065166) (lf 8523620383) (lf 8523620383)) (lf 3195163)) (node (node (lf 87421711769747) (lf 6346436651858344083484) (lf 87421711769747) (lf 87421711769747)) (node (lf 16845856923) (lf 16577511494) (lf 16845856923) (lf 16845856923)) (node (lf 16712081637) (lf 1048608) (lf 16712081637) (lf 16712081637)) (lf 3260753)) (node (node (lf 88255274378863047984037892) (lf 9298185928430976794668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 90169080578056) (lf 1859779) (lf 1859779)) (node (lf 16175194349) (lf 13288603718) (lf 16175194349) (lf 16175194349)) (lf 13087408224))) (node (node (node (lf 11208302727) (lf 1135017070347386952) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 1062924286836965384) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580936) (lf 1062926485121794060) (lf 184724396580936) (lf 184724396580936)) (lf 8523833455)) (node (node (lf 221203) (lf 900814493138354220) (lf 221203) (lf 221203)) (node (lf 1098979476296319140) (lf 16576544800) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15504023779) (lf 8707601877799440515098) (lf 15504023779) (lf 15504023779)) (lf 3408169)) (node (node (lf 18144022454287) (lf 9371909845535072895004) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980123821) (lf 15839158380) (lf 16980123821) (lf 16980123821)) (node (lf 1925227) (lf 8707755005684329529380) (lf 1925227) (lf 1925227)) (lf 3539301)) (node (node (lf 11745435815) (lf 131953475715124) (lf 11745435815) (lf 11745435815)) (node (lf 56629748359175) (lf 108860778528776) (lf 56629748359175) (lf 56629748359175)) (lf 2056371) (lf 878296495806578716))) (node (node (node (lf 92919001391241) (lf 131956697751652) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458762415) (lf 891811141905858572) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 792711602964267022) (lf 1761367) (lf 1761367)) (lf 70926889590849)) (node (node (lf 2080579607) (lf 1144019868133081152) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 98417297195044) (lf 2023615) (lf 2023615)) (node (lf 125909316706469) (lf 10335813658) (lf 125909316706469) (lf 125909316706469)) (lf 3408183)) (node (node (lf 35736342749213) (lf 9371720700947792756776) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341791) (lf 76974940848136) (lf 4228341791) (lf 4228341791)) (node (lf 59930565189677) (lf 8781532981377116962864) (lf 59930565189677) (lf 59930565189677)) (lf 3359091)) (node (node (lf 10920688686960707141640) (lf 9371909869724328706120) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 13490512069) (lf 7305550241306580729868) (lf 13490512069) (lf 13490512069)) (lf 16712114357) (lf 900827139132686376))))) (node (node (node (node (node (lf 90119) (lf 131954482937896) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 1144046260170244168) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512009) (lf 6051225687487578062860) (lf 13490512009) (lf 13490512009)) (lf 16443547829)) (node (node (lf 7379382255801213173892) (lf 1135033563021803622) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 76973800554508) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 1062927584633028622) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162371)) (node (node (lf 10268893319) (lf 1144024266179592264) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 1071955128611618852) (lf 1515577) (lf 1515577)) (node (lf 16443547813) (lf 11006148640) (lf 16443547813) (lf 16443547813)) (lf 3391803)) (node (node (lf 35736342732825) (lf 1080969474959999016) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 6051171642093026263048) (lf 12953575611) (lf 12953575611)) (node (lf 1639378441399468076) (lf 891809491833110576) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3375481))) (node (node (node (lf 1089541) (lf 1026927929101942830) (lf 1089541) (lf 1089541)) (node (lf 128655344124076) (lf 1144052852273938528) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925327) (lf 6493992581253686394892) (lf 1925327) (lf 1925327)) (lf 2039993)) (node (node (lf 918828891648401540) (lf 783712106733486108) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751783057) (lf 806234502782550030) (lf 106114751783057) (lf 106114751783057)) (node (lf 745555) (lf 882783600880680974) (lf 745555) (lf 745555)) (lf 3326221)) (node (node (lf 101165338640520) (lf 138554572406908) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526425) (lf 13153894451) (lf 12953526425) (lf 12953526425)) (node (lf 15503777959) (lf 108857020432416) (lf 15503777959) (lf 15503777959)) (lf 3375433)) (node (node (lf 1351717) (lf 1080969475228434476) (lf 1351717) (lf 1351717)) (node (lf 11806208975238511067168) (lf 792708304429383688) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13503584176538449985582) (lf 129755526299716) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3441023))) (node (node (node (lf 13221798021) (lf 107215269396544) (lf 13221798021) (lf 13221798021)) (node (lf 1941677) (lf 891811141637423112) (lf 1941677) (lf 1941677)) (node (lf 909391) (lf 882782498147827724) (lf 909391) (lf 909391)) (lf 2072701)) (node (node (lf 927837191354310790) (lf 131951999713310) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 483379) (lf 98417296834592) (lf 483379) (lf 483379)) (node (lf 12913288357932333449294) (lf 738675003700281370) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3211553)) (node (node (lf 981886983952629915) (lf 9150359765465805717532) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980123835) (lf 1466448) (lf 16980123835) (lf 16980123835)) (node (lf 15369576617) (lf 7305703376888051138596) (lf 15369576617) (lf 15369576617)) (lf 3359063)) (node (node (lf 8412526040113757855906) (lf 9298059828740921819182) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940559313576148996) (lf 7305703361494888349704) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811091) (lf 1048656) (lf 811091) (lf 811091)) (lf 139651064135806))) (node (node (node (lf 13355901063) (lf 1135023667417153620) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 76969236758540) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 9396289548) (lf 14295916691) (lf 14295916691)) (lf 140204511772910)) (node (node (lf 1946361875) (lf 1135001673762045996) (lf 1946361875) (lf 1946361875)) (node (lf 93696104730989123072213014) (lf 130849870561312) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 64328745918533) (lf 107762474844186) (lf 64328745918533) (lf 64328745918533)) (lf 3440943)) (node (node (lf 4228128799) (lf 774706003769131038) (lf 4228128799) (lf 4228128799)) (node (lf 16979959965) (lf 1048627) (lf 16979959965) (lf 16979959965)) (node (lf 16040960235) (lf 90168544067620) (lf 16040960235) (lf 16040960235)) (lf 3178861)) (node (node (lf 15503581351) (lf 1116998268757999680) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 1062924286098538504) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121131093) (lf 131954482839580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878300894926897196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 9150611997831264501844) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646729) (lf 693631313797922828) (lf 1646729) (lf 1646729)) (lf 974951)) (node (node (lf 7379454317793767399556) (lf 139654084452478) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8781505959783715618958) (lf 16577036300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711868569) (lf 7305649321597894688782) (lf 16711868569) (lf 16711868569)) (lf 3326211)) (node (node (lf 10671546503) (lf 117657408634966) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 882803945067020336) (lf 8120639541) (lf 8120639541)) (node (lf 130307497435301) (lf 882802288551657504) (lf 130307497435301) (lf 130307497435301)) (lf 3440961)) (node (node (lf 10625612834976808796184) (lf 1134999473396383784) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 78074452492296) (lf 12819325103) (lf 12819325103)) (node (lf 139104396091565) (lf 96765613834288) (lf 139104396091565) (lf 139104396091565)) (lf 3473785))) (node (node (node (lf 4630585349) (lf 954870335466537012) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 1135043461646352504) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398220994) (lf 90169349013516) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8389615675)) (node (node (lf 25840603750407) (lf 954848892573876252) (lf 25840603750407) (lf 25840603750407)) (node (lf 106114751766673) (lf 891811142040076302) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569883) (lf 8781541969884674048014) (lf 14698569883) (lf 14698569883)) (lf 3260687)) (node (node (lf 32437673615379) (lf 6346436649659320827928) (lf 32437673615379) (lf 32437673615379)) (node (lf 1531963) (lf 1071964475467087940) (lf 1531963) (lf 1531963)) (node (lf 16711999717) (lf 108860241657888) (lf 16711999717) (lf 16711999717)) (lf 3195211)) (node (node (lf 29140078338083) (lf 9371846803936382615596) (lf 29140078338083) (lf 29140078338083)) (node (lf 1597507) (lf 9127067656) (lf 1597507) (lf 1597507)) (node (lf 140203773452463) (lf 1071964472044535876) (lf 140203773452463) (lf 140203773452463)) (lf 107212853870620))) (node (node (node (lf 2617319431) (lf 1116999922857476160) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 74774777298952) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893165199) (lf 882782501369053196) (lf 13893165199) (lf 13893165199)) (lf 1711436586065756268)) (node (node (lf 97316510998665) (lf 774711504548495400) (lf 97316510998665) (lf 97316510998665)) (node (lf 1532083) (lf 107764152565792) (lf 1532083) (lf 1532083)) (node (lf 8657838161) (lf 1062934181702795290) (lf 8657838161) (lf 8657838161)) (lf 3457315)) (node (node (lf 2214830107) (lf 7379508363183486566428) (lf 2214830107) (lf 2214830107)) (node (lf 12550774941) (lf 135805524607056) (lf 12550774941) (lf 12550774941)) (node (lf 16711753897) (lf 792723702961012772) (lf 16711753897) (lf 16711753897)) (lf 3211615)) (node (node (lf 8412526040113757855876) (lf 131953073061934) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7822338331541218279556) (lf 8781442887394336833544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007251) (lf 130857722298476) (lf 2007251) (lf 2007251)) (lf 878300893584719896))) (node (node (node (lf 9740061028098481635332) (lf 1135024766928781398) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594819598) (lf 806234502648332300) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 693632410088325134) (lf 1744981) (lf 1744981)) (lf 70927023841401)) (node (node (lf 5704687641) (lf 1026922979286351930) (lf 5704687641) (lf 5704687641)) (node (lf 1515671) (lf 882795691481915428) (lf 1515671) (lf 1515671)) (node (lf 13134604257418382426148) (lf 8707755000186771390490) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309873)) (node (node (lf 105014032031887) (lf 9371720695450234617886) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135009372759752860) (lf 5682227753418909384712) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 16040943843) (lf 8781713118765142343716) (lf 16040943843) (lf 16040943843)) (lf 3342701)) (node (node (lf 22542605918217) (lf 1117024661869101120) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 130851011411976) (lf 1646665) (lf 1646665)) (lf 8389566517) (lf 878307491057238046)))) (node (node (node (node (lf 1597573) (lf 1026927928967725100) (lf 1597573) (lf 1597573)) (node (lf 11342749833) (lf 131956696973408) (lf 11342749833) (lf 11342749833)) (node (lf 876635) (lf 792710503452639244) (lf 876635) (lf 876635)) (lf 2023655)) (node (node (lf 1155085) (lf 711652313672171544) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 1112518859728715788) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711753881) (lf 738668412804562958) (lf 16711753881) (lf 16711753881)) (lf 3211529)) (node (node (lf 18143619768329) (lf 16107307104) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825541145) (lf 135801497845808) (lf 3825541145) (lf 3825541145)) (node (lf 61029808365639) (lf 1062946276330831904) (lf 61029808365639) (lf 61029808365639)) (lf 3195205)) (node (node (lf 10625756967207516209176) (lf 1144046258022760488) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 693629111553441800) (lf 17114325167) (lf 17114325167)) (node (lf 8855504637150434525356) (lf 1062946277673500720) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375485))) (node (node (node (lf 303109) (lf 1135014320561684532) (lf 303109) (lf 303109)) (node (lf 11879686309) (lf 806221308240166920) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 7231916387398939181068) (lf 1695823) (lf 1695823)) (lf 17114833147)) (node (node (lf 87420906365063) (lf 1116978479159509020) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607913) (lf 1071955127135223822) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510305311) (lf 1071934784022380558) (lf 6510305311) (lf 6510305311)) (lf 3227925)) (node (node (lf 85232590957989897477251082) (lf 7895918118056491204636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16845889723) (lf 135802974240838) (lf 16845889723) (lf 16845889723)) (node (lf 16175128777) (lf 8590589984) (lf 16175128777) (lf 16175128777)) (lf 3178833)) (node (node (lf 55528894308389) (lf 131952938844204) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 6493992579054663139336) (lf 1614019) (lf 1614019)) (node (lf 9372026984762365821102) (lf 108860241739846) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 107214464483380))) (node (node (node (lf 4764852231) (lf 1026930679290298440) (lf 4764852231) (lf 4764852231)) (node (lf 11611185293) (lf 16577003528) (lf 11611185293) (lf 11611185293)) (node (lf 1513262256791076936) (lf 8781541968785162420236) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2089087)) (node (node (lf 96766755192968) (lf 810742500590780460) (lf 96766755192968) (lf 96766755192968)) (node (lf 11363716797751741530148) (lf 5369126944) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6913040483) (lf 7305649328194964455450) (lf 6913040483) (lf 6913040483)) (lf 3309861)) (node (node (lf 10537361549) (lf 8412580074508629049372) (lf 10537361549) (lf 10537361549)) (node (lf 12953493661) (lf 12013535312) (lf 12953493661) (lf 12953493661)) (node (lf 1117019166727536808) (lf 882795695508586532) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3375461)) (node (node (lf 6912532515) (lf 1080969475765305396) (lf 6912532515) (lf 6912532515)) (node (lf 1630279) (lf 8707745983091911983112) (lf 1630279) (lf 1630279)) (lf 2023635) (lf 131954482806808))) (node (node (node (lf 9740205152083657170948) (lf 136352529055840) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040468655) (lf 792710508217499660) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 84671925010446) (lf 14295916741) (lf 14295916741)) (lf 70927023808577)) (node (node (lf 10182981059645284696068) (lf 105562780729408) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1466519) (lf 891811143516471332) (lf 1466519) (lf 1466519)) (node (lf 15369789605) (lf 84670985928730) (lf 15369789605) (lf 15369789605)) (lf 3473717)) (node (node (lf 104464276209806) (lf 1144046257351671838) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362592303) (lf 7231754255613330292744) (lf 4362592303) (lf 4362592303)) (node (lf 2056427) (lf 882802289357127728) (lf 2056427) (lf 2056427)) (lf 3309935)) (node (node (lf 31339370061833) (lf 9372062987713613070400) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 1071931486695702536) (lf 44535120437257) (lf 44535120437257)) (lf 16980582645) (lf 878300894658461736)))) (node (node (node (node (lf 1335443) (lf 1135014320024813612) (lf 1335443) (lf 1335443)) (node (lf 12416524425) (lf 138554572243040) (lf 12416524425) (lf 12416524425)) (node (lf 1794253) (lf 9395503116) (lf 1794253) (lf 1794253)) (lf 13872528070710259515448)) (node (node (lf 9887652997285959254020) (lf 83572548173848) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369129474381414440) (lf 135799082319884) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117010369560772760) (lf 882783597659455502) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3195149)) (node (node (lf 31338296188937) (lf 1117018061578109028) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416622761) (lf 16577331248) (lf 12416622761) (lf 12416622761)) (node (lf 16040911075) (lf 13153894432) (lf 16040911075) (lf 16040911075)) (lf 3162439)) (node (node (lf 1351843) (lf 7822257251347178405932) (lf 1351843) (lf 1351843)) (node (lf 70922862583841) (lf 84671522357256) (lf 70922862583841) (lf 70922862583841)) (node (lf 1957999) (lf 891820486949388356) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 1135014320964337722) (lf 11074084997) (lf 11074084997)) (node (lf 1417381) (lf 806234502379896840) (lf 1417381) (lf 1417381)) (node (lf 5436465167) (lf 8707655913298387664908) (lf 5436465167) (lf 5436465167)) (lf 17114816747)) (node (node (lf 783713206245908614) (lf 900806796556959774) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8855234388183685070992) (lf 891811142845382682) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8523571287) (lf 9530507278) (lf 8523571287) (lf 8523571287)) (lf 3244315)) (node (node (lf 102815008792731) (lf 7379454319987958022172) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845856923) (lf 1062958375723958342) (lf 16845856923) (lf 16845856923)) (node (lf 16175112393) (lf 1071986461069115424) (lf 16175112393) (lf 16175112393)) (lf 3293521)) (node (node (lf 88255274414894044026257412) (lf 9371972904725949218860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 8707601867903835865096) (lf 1613893) (lf 1613893)) (node (lf 132507192107185) (lf 8781713137456840015942) (lf 132507192107185) (lf 132507192107185)) (lf 125357412974692))) (node (node (node (lf 13355786375) (lf 1144024269602144328) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 1071955126732570632) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1071933684510752780) (lf 5839167571) (lf 5839167571)) (lf 69827243663423)) (node (node (lf 679955) (lf 94567664451628) (lf 679955) (lf 679955)) (node (lf 516153) (lf 417824) (lf 516153) (lf 516153)) (node (lf 8634112179769926238370) (lf 7305703371390492999706) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424553)) (node (node (lf 2214846491) (lf 1116978477548699676) (lf 2214846491) (lf 2214846491)) (node (lf 16980123805) (lf 16577822828) (lf 16980123805) (lf 16980123805)) (node (lf 7449976939) (lf 8781541981979301953572) (lf 7449976939) (lf 7449976939)) (lf 3359079)) (node (node (lf 15503532199) (lf 131953878368314) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848834) (lf 8707754990291166740488) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1859763) (lf 878307490923020316))) (node (node (node (lf 110511187435657) (lf 1117018065000661092) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403519221903) (lf 891789700019830796) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839052823) (lf 882783596853854222) (lf 5839052823) (lf 5839052823)) (lf 70926889394241)) (node (node (lf 5838675991) (lf 109960827240520) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 90167940087844) (lf 1368215) (lf 1368215)) (node (lf 16443613413) (lf 792723697592205344) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 53328528793629) (lf 7379508369780556333096) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341883) (lf 8707493781512778776584) (lf 8523341883) (lf 8523341883)) (node (lf 68726792429613) (lf 891809488611885104) (lf 68726792429613) (lf 68726792429613)) (lf 3391859)) (node (node (lf 10920724715757726105608) (lf 131954817892424) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512069) (lf 78074720927756) (lf 13490512069) (lf 13490512069)) (lf 16980549861) (lf 954870334661230632))))) (node (node (node (node (node (lf 155655) (lf 1116999921246863400) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 9298276015816687157320) (lf 11879653543) (lf 11879653543)) (node (lf 1646789) (lf 6493947545257412608012) (lf 1646789) (lf 1646789)) (lf 16443416757)) (node (node (lf 7379454313395251101828) (lf 1144040762276560998) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040452239) (lf 135799081926668) (lf 16040452239) (lf 16040452239)) (node (lf 16711868629) (lf 1071934784021987342) (lf 16711868629) (lf 16711868629)) (lf 3195139)) (node (node (lf 14429659287) (lf 116557897007188) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 1112519960850972708) (lf 4362543157) (lf 4362543157)) (node (lf 15369543845) (lf 1062939679260966944) (lf 15369543845) (lf 15369543845)) (lf 3440955)) (node (node (lf 53328528777241) (lf 9371846801737359360040) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 7231763262812585050120) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091627) (lf 11811815472) (lf 139104396091627) (lf 139104396091627)) (lf 3408249))) (node (node (node (lf 872488965) (lf 1035935128356700206) (lf 872488965) (lf 872488965)) (node (lf 128655344107682) (lf 9298276031209849946212) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794243) (lf 7231862344203410636812) (lf 1794243) (lf 1794243)) (lf 2056315)) (node (node (lf 918828892453732493) (lf 810733704497758236) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132504104607919) (lf 806241099852414990) (lf 132504104607919) (lf 132504104607919)) (node (lf 1007707) (lf 891790796914212878) (lf 1007707) (lf 1007707)) (lf 3162383)) (node (node (lf 1269787) (lf 139654084034686) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 13154312260) (lf 16711688377) (lf 16711688377)) (node (lf 131407143297191) (lf 13288128544) (lf 131407143297191) (lf 131407143297191)) (lf 3408201)) (node (node (lf 24741763391523) (lf 900814489917128748) (lf 24741763391523) (lf 24741763391523)) (node (lf 11806492703664705568800) (lf 882780298318970888) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13503584176538181550126) (lf 130855037943876) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539327))) (node (node (node (lf 1105927) (lf 1026927930309902400) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 1112497968739041288) (lf 15906218125) (lf 15906218125)) (node (lf 647183) (lf 107761535320076) (lf 647183) (lf 647183)) (lf 70926889607277)) (node (node (lf 79724190736521) (lf 1116979578671136798) (lf 79724190736521) (lf 79724190736521)) (node (lf 417827) (lf 90167939727392) (lf 417827) (lf 417827)) (node (lf 12913153246644708950046) (lf 882790193923620890) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3277089)) (node (node (lf 981886983818403986) (lf 9297933718055750565916) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550840493) (lf 974928) (lf 12550840493) (lf 12550840493)) (node (lf 16712081609) (lf 792723699739787300) (lf 16712081609) (lf 16712081609)) (lf 3408215)) (node (node (lf 8412490009117514285188) (lf 9371846805035894243374) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 792708306576998408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 111830139851395718072385586) (lf 1071986461069115472) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 878294296514854936))) (node (node (node (lf 13356032135) (lf 1144030866671910996) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 98415686189068) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 8781713105571002810380) (lf 14698602707) (lf 14698602707)) (lf 1148555360443678910)) (node (node (lf 5704458259) (lf 1135002773273673774) (lf 5704458259) (lf 5704458259)) (node (lf 1515699) (lf 12013535264) (lf 1515699) (lf 1515699)) (node (lf 64328745918501) (lf 882790197950447642) (lf 64328745918501) (lf 64328745918501)) (lf 3522863)) (node (node (lf 2080595983) (lf 1080958479172468766) (lf 2080595983) (lf 2080595983)) (node (lf 864793395117523100) (lf 2023552) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15906726115) (lf 129753378816036) (lf 15906726115) (lf 15906726115)) (lf 3195245)) (node (node (lf 15503515783) (lf 1135012667535917120) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 1071931485487497224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121131061) (lf 1116999920441557020)))) (node (node (node (node (lf 1106053) (lf 878307491996762156) (lf 1106053) (lf 1106053)) (node (lf 11879653541) (lf 9298185950421209350228) (lf 11879653541) (lf 11879653541)) (node (lf 745551) (lf 84671790792716) (lf 745551) (lf 745551)) (lf 974935)) (node (node (lf 106507) (lf 1135043458626453624) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 1062926485121556492) (lf 1450033) (lf 1450033)) (node (lf 16711852233) (lf 738668409583337486) (lf 16711852233) (lf 16711852233)) (lf 3547567)) (node (node (lf 14429708439) (lf 131955757809750) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 1112496871911751728) (lf 4362543145) (lf 4362543145)) (node (lf 134705543946405) (lf 891809487940616224) (lf 134705543946405) (lf 134705543946405)) (lf 3522881)) (node (node (lf 10625756950164884652056) (lf 9298185926231953539112) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 8707502788712033533960) (lf 12819325087) (lf 12819325087)) (node (lf 139104127590573) (lf 129754184122416) (lf 139104127590573) (lf 139104127590573)) (lf 3506553))) (node (node (node (lf 106501) (lf 107214464090164) (lf 106501) (lf 106501)) (node (lf 59926672416805) (lf 1144050660901109880) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480325) (lf 8707601870102859120652) (lf 15906480325) (lf 15906480325)) (lf 8523833451)) (node (node (lf 9961593097067773902854) (lf 85771571429404) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132504104607917) (lf 98415820800014) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846119067) (lf 891790800135438350) (lf 16846119067) (lf 16846119067)) (lf 3293455)) (node (node (lf 50031738740763) (lf 7379508360984463310872) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414197357364863026) (lf 1112519962998456388) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15504023753) (lf 655392) (lf 15504023753) (lf 15504023753)) (lf 3260747)) (node (node (lf 55528894275619) (lf 8412670155297269645356) (lf 55528894275619) (lf 55528894275619)) (node (lf 565315) (lf 1062924286098145288) (lf 565315) (lf 565315)) (node (lf 9372026984762366017742) (lf 13288210502) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107213659177000))) (node (node (node (lf 4764803079) (lf 1135014321366990912) (lf 4764803079) (lf 4764803079)) (node (lf 11879686285) (lf 135798813491208) (lf 11879686285) (lf 11879686285)) (node (lf 16040714383) (lf 891789697402585100) (lf 16040714383) (lf 16040714383)) (lf 16980599021)) (node (node (lf 79724123619464) (lf 900812294115098664) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466531) (lf 107760126033952) (lf 1466531) (lf 1466531)) (node (lf 6510223393) (lf 1071941381091754010) (lf 6510223393) (lf 6510223393)) (lf 3178789)) (node (node (lf 18143888236557) (lf 7379562406379015110684) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980074669) (lf 130853897093200) (lf 16980074669) (lf 16980074669)) (node (lf 1117024664420122824) (lf 7305793448880598712356) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3277151)) (node (node (lf 2751782947) (lf 9150611976940543574062) (lf 2751782947) (lf 2751782947)) (node (lf 8412634141899923931268) (lf 792708309798223880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007219) (lf 15838740588) (lf 2007219) (lf 2007219)) (lf 900827138058944536))) (node (node (node (lf 9740205143286557491204) (lf 125357412614240) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702695) (lf 1112479277309526028) (lf 11879702695) (lf 11879702695)) (node (lf 5704933445) (lf 6051225688587089690638) (lf 5704933445) (lf 5704933445)) (lf 70927023841377)) (node (node (lf 5704687645) (lf 1116994971833925690) (lf 5704687645) (lf 5704687645)) (node (lf 2023609) (lf 882803944261713956) (lf 2023609) (lf 2023609)) (node (lf 13134604253569890156580) (lf 8781541976481743814682) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3326257)) (node (node (lf 855771350710796430) (lf 1080969474288910366) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135012671294636188) (lf 630578716770140168) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16846282987) (lf 1062939680603734052) (lf 16846282987) (lf 16846282987)) (lf 3162479)) (node (node (lf 26940786663433) (lf 1135039060378615872) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453701) (lf 9127854088) (lf 44535120453701) (lf 44535120453701)) (lf 7852564565) (lf 107212987695134)))) (node (node (node (node (lf 1204359) (lf 1035935128222482476) (lf 1204359) (lf 1204359)) (node (lf 101716705222793) (lf 1117018059967332448) (lf 101716705222793) (lf 101716705222793)) (node (lf 12175328519692063621130) (lf 882782497342226444) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2023639)) (node (node (lf 1206980094170578948) (lf 756688309945958424) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369121227842879528) (lf 1071955127001006092) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 136353804878024) (lf 7305703364793423233038) (lf 136353804878024) (lf 136353804878024)) (lf 3227913)) (node (node (lf 2214797321) (lf 136349106503776) (lf 2214797321) (lf 2214797321)) (node (lf 8120639529) (lf 11811577904) (lf 8120639529) (lf 8120639529)) (node (lf 61029808136231) (lf 1071953475719790624) (lf 61029808136231) (lf 61029808136231)) (lf 3227973)) (node (node (lf 1335331) (lf 9298275998224501112872) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 6051225685288554807304) (lf 17114325151) (lf 17114325151)) (node (lf 9298240007368015970476) (lf 108864805060676) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391869))) (node (node (node (lf 565253) (lf 1144021519816441908) (lf 565253) (lf 565253)) (node (lf 1450157) (lf 1112466082901360648) (lf 1450157) (lf 1450157)) (node (lf 5436465223) (lf 7305703363693911605260) (lf 5436465223) (lf 5436465223)) (lf 16980599019)) (node (node (lf 96216999387271) (lf 1134992877669023772) (lf 96216999387271) (lf 96216999387271)) (node (lf 132504104607889) (lf 98415821193230) (lf 132504104607889) (lf 132504104607889)) (node (lf 8523620439) (lf 78073916162062) (lf 8523620439) (lf 8523620439)) (lf 3375385)) (node (node (lf 85232590957988797898440714) (lf 711654509474201628) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1532059) (lf 13288128563) (lf 1532059) (lf 1532059)) (node (lf 16175128745) (lf 15838576672) (lf 16175128745) (lf 16175128745)) (lf 3211601)) (node (node (lf 55528894341157) (lf 1116987273641721900) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 7305649318299359805448) (lf 1630403) (lf 1630403)) (node (lf 9372026984762097385646) (lf 129755660517446) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 107215269789760))) (node (node (node (lf 9597689991) (lf 131954818703432) (lf 9597689991) (lf 9597689991)) (node (lf 15906218149) (lf 1062924286098300936) (lf 15906218149) (lf 15906218149)) (node (lf 184723389923400) (lf 891789700623810572) (lf 184723389923400) (lf 184723389923400)) (lf 8658083951)) (node (node (lf 96766755176584) (lf 837764098355052588) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416622757) (lf 12013142048) (lf 12416622757) (lf 12416622757)) (node (lf 6778806307) (lf 738675006653104154) (lf 6778806307) (lf 6778806307)) (lf 3326245)) (node (node (lf 10537353356) (lf 9371846795140289593372) (lf 10537353356) (lf 10537353356)) (node (lf 16980123829) (lf 8590909520) (lf 16980123829) (lf 16980123829)) (node (lf 1117024664419893416) (lf 891802891542118436) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3391845)) (node (node (lf 6912598055) (lf 1080973873811882036) (lf 6912598055) (lf 6912598055)) (node (lf 56630151028807) (lf 882780302345797640) (lf 56630151028807) (lf 56630151028807)) (lf 2056419) (lf 1135014318682636312))) (node (node (node (lf 84122371432583) (lf 138551552344160) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318524477583) (lf 882803942651101196) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416773) (lf 693632416530776078) (lf 16443416773) (lf 16443416773)) (lf 70927023611969)) (node (node (lf 10182981059645553131524) (lf 131954281414720) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1564839) (lf 1112497970618089508) (lf 1564839) (lf 1564839)) (node (lf 130307497681093) (lf 129752707727386) (lf 130307497681093) (lf 130307497681093)) (lf 3522869)) (node (node (lf 104464276177038) (lf 7379472340983537303592) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362592287) (lf 7305541231908302716936) (lf 4362592287) (lf 4362592287)) (node (lf 1941613) (lf 107763951239216) (lf 1941613) (lf 1941613)) (lf 3342703)) (node (node (lf 89462576903014139050622984) (lf 9372081002112122585152) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1477220814650114056) (lf 639588115048153100) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16712114405) (lf 878304193193394216)))) (node (node (node (node (lf 1597587) (lf 1144021519279570988) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 139654083887200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925325) (lf 1062926485121400844) (lf 1925325) (lf 1925325)) (lf 1693419988264583224)) (node (node (lf 95118293082253) (lf 711654512695427100) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 806229005224329230) (lf 132503030849709) (lf 132503030849709)) (node (lf 136353804779672) (lf 107761669537806) (lf 136353804779672) (lf 136353804779672)) (lf 3244301)) (node (node (lf 10330428900450345598984) (lf 1135032460087623780) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622745) (lf 891820490371940420) (lf 12416622745) (lf 12416622745)) (node (lf 15504007367) (lf 1062957271447273504) (lf 15504007367) (lf 15504007367)) (lf 3211591)) (node (node (lf 15235063971) (lf 8412553061706957799468) (lf 15235063971) (lf 15235063971)) (node (lf 35737953509409) (lf 8707556831907562078216) (lf 35737953509409) (lf 35737953509409)) (node (lf 69826438324271) (lf 13153992772) (lf 69826438324271) (lf 69826438324271)) (lf 3539325))) (node (node (node (lf 13221568645) (lf 900827140743299136) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 806241099449761800) (lf 11611185293) (lf 11611185293)) (node (lf 647239) (lf 8781442889593360089100) (lf 647239) (lf 647239)) (lf 17114816731)) (node (node (lf 927828394321764486) (lf 963857191340261406) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8855301943827497320592) (lf 12013748250) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107619359) (lf 8781713106670514438158) (lf 6107619359) (lf 6107619359)) (lf 3277083)) (node (node (lf 102815008776339) (lf 1080956280014962716) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953542837) (lf 1112518863621029958) (lf 12953542837) (lf 12953542837)) (node (lf 16175112361) (lf 129750962896928) (lf 16175112361) (lf 16175112361)) (lf 3342673)) (node (node (lf 125906229469349) (lf 9372062976718496792620) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 8781388844198808289288) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194289) (lf 1062958372301406278) (lf 16175194289) (lf 16175194289)) (lf 16107724944))) (node (node (node (lf 10134610055) (lf 116561319559252) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 98415418540040) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107603027) (lf 76974404534284) (lf 6107603027) (lf 6107603027)) (lf 8523735103)) (node (node (lf 14161207443) (lf 1026915282704957484) (lf 14161207443) (lf 14161207443)) (node (lf 466967) (lf 1466400) (lf 466967) (lf 466967)) (node (lf 1876069) (lf 792718202181648410) (lf 1876069) (lf 1876069)) (lf 3457321)) (node (node (lf 18144022421519) (lf 1144000075715575836) (lf 18144022421519) (lf 18144022421519)) (node (lf 12148121757) (lf 15972810803) (lf 12148121757) (lf 12148121757)) (node (lf 7315742819) (lf 891802894763343908) (lf 7315742819) (lf 7315742819)) (lf 3408231)) (node (node (lf 11745419427) (lf 9150611983537613340730) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 8781541966586139164680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9224480056518695862450) (lf 954870333855924252))) (node (node (node (lf 110512261177481) (lf 1135032463510175844) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745419407) (lf 1112497969007476748) (lf 11745419407) (lf 11745419407)) (node (lf 12618104419007622332438) (lf 891790796242812942) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70926620958785)) (node (node (lf 5838725143) (lf 131954818285640) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 135800692539428) (lf 2023591) (lf 2023591)) (node (lf 15906676933) (lf 882795691481792544) (lf 15906676933) (lf 15906676933)) (lf 3473719)) (node (node (lf 35736342749209) (lf 9371756729744811786280) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 8781280757807751200776) (lf 4228243487) (lf 4228243487)) (node (lf 1639378441399517284) (lf 108863462883376) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473779)) (node (node (lf 10920724719606218145800) (lf 1144024264971386952) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 110514274869385) (lf 8781289767206029213708) (lf 110514274869385) (lf 110514274869385)) (lf 16980549845) (lf 107213658783784))))) (node (node (node (node (node (lf 286727) (lf 1135014319756378152) (lf 286727) (lf 286727)) (node (lf 11342766217) (lf 9372081006510169096264) (lf 11342766217) (lf 11342766217)) (node (lf 13490495625) (lf 7231817308207136849932) (lf 13490495625) (lf 13490495625)) (lf 991351)) (node (node (lf 7379454317793297612932) (lf 136355549569144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 9395658764) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150809) (lf 78073915768846) (lf 14430150809) (lf 14430150809)) (lf 3227907)) (node (node (lf 10671546515) (lf 1026937272937513044) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 98417297588260) (lf 3825639465) (lf 3825639465)) (node (lf 134706081079493) (lf 1071946878649925664) (lf 134706081079493) (lf 134706081079493)) (lf 3522875)) (node (node (lf 53330676293661) (lf 1026913080728879144) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 7305550239107557474312) (lf 12953575583) (lf 12953575583)) (node (lf 139104396091621) (lf 1062946276331094064) (lf 139104396091621) (lf 139104396091621)) (lf 3424633))) (node (node (node (lf 73733) (lf 1135014320159031342) (lf 73733) (lf 73733)) (node (lf 128655344124066) (lf 9372063007504822370404) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925315) (lf 7305649320498383061004) (lf 1925315) (lf 1925315)) (lf 8523849851)) (node (node (lf 918828892453707908) (lf 864776900026302492) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030849681) (lf 882803942785318926) (lf 132503030849681) (lf 132503030849681)) (node (lf 745499) (lf 108861181181966) (lf 745499) (lf 745499)) (lf 3211535)) (node (node (lf 17044376608787) (lf 1135043455203901560) (lf 17044376608787) (lf 17044376608787)) (node (lf 12416524441) (lf 16577495108) (lf 12416524441) (lf 12416524441)) (node (lf 9076870067985174806694) (lf 1062958370958917664) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490121)) (node (node (lf 29139809902627) (lf 1080973873275011116) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575601) (lf 891787497707929608) (lf 12953575601) (lf 12953575601)) (node (lf 132507192058031) (lf 13154385988) (lf 132507192058031) (lf 132507192058031)) (lf 3309953))) (node (node (node (lf 1006706695) (lf 1035935129564659776) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 74772159815688) (lf 11879686309) (lf 11879686309)) (node (lf 7449731087) (lf 8707745985290935238668) (lf 7449731087) (lf 7449731087)) (lf 14020102025499227619436)) (node (node (lf 97316511015053) (lf 1134993977180651550) (lf 97316511015053) (lf 97316511015053)) (node (lf 417811) (lf 135800692178976) (lf 417811) (lf 417811)) (node (lf 12913288357932333383710) (lf 84667764310042) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3326241)) (node (node (lf 981886983952621714) (lf 9371720694350722990108) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12550840477) (lf 2023504) (lf 12550840477) (lf 12550840477)) (node (lf 16712081577) (lf 96768029491236) (lf 16712081577) (lf 16712081577)) (lf 3424599)) (node (node (lf 8412526037914533249156) (lf 9298113871936450363438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910645915652) (lf 96766150443016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2023669) (lf 129750962896976) (lf 2023669) (lf 2023669)) (lf 878296495538143256))) (node (node (node (lf 1122313) (lf 117660831187030) (lf 1122313) (lf 1122313)) (node (lf 11142112670088899641358) (lf 76973800161292) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14430134419) (lf 1062926486464200716) (lf 14430134419) (lf 14430134419)) (lf 140204511772862)) (node (node (lf 3557007385) (lf 900818891184865332) (lf 3557007385) (lf 3557007385)) (node (lf 1564857) (lf 806241101328810020) (lf 1564857) (lf 1564857)) (node (lf 59930162274341) (lf 891797393983979546) (lf 59930162274341) (lf 59930162274341)) (lf 3178801)) (node (node (lf 2080563215) (lf 9150359766565317345310) (lf 2080563215) (lf 2080563215)) (node (lf 1135012671697354924) (lf 135805658988654) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 16846266603) (lf 130852890460196) (lf 16846266603) (lf 16846266603)) (lf 3244397)) (node (node (lf 8486285992611741450374) (lf 1144019866924875840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 74775381278728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389566565) (lf 1135014318951071772)))) (node (node (node (node (lf 1204357) (lf 900827139401121836) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 9298276022413756923988) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 8781343810401557757964) (lf 876623) (lf 876623)) (lf 2040055)) (node (node (lf 122891) (lf 1144050657881211000) (lf 122891) (lf 122891)) (node (lf 26941189365801) (lf 1062947927746248716) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295834777) (lf 90169483231246) (lf 14295834777) (lf 14295834777)) (lf 3383707)) (node (node (lf 1253401) (lf 1144031962760986710) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 1112497971423395888) (lf 4362543129) (lf 4362543129)) (node (lf 9003074083391570215076) (lf 96762392346656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 10625756967207516225564) (lf 9371972902526925963304) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 8781289765007005958152) (lf 17114325179) (lf 17114325179)) (node (lf 9298240007368016167116) (lf 130853695766576) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 1026927929504596020) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 1144052859924365436) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931085) (lf 8781388846397831544844) (lf 13758931085) (lf 13758931085)) (lf 8523833435)) (node (node (lf 9961593105863866925062) (lf 1026906486611935260) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030833297) (lf 12013649934) (lf 132503030833297) (lf 132503030833297)) (node (lf 137453652033690) (lf 9530114062) (lf 137453652033690) (lf 137453652033690)) (lf 3326223)) (node (node (lf 85231410240267290920763402) (lf 9371846792941266337816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 107764153057348) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023721) (lf 129749620490272) (lf 15504023721) (lf 15504023721)) (lf 3293515)) (node (node (lf 29140078370853) (lf 9298113870836938735660) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 1071931485487104008) (lf 581699) (lf 581699)) (node (lf 9372026984762366017710) (lf 1062958370958999622) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 94567664214060))) (node (node (node (lf 1543626759) (lf 1144021520621748288) (lf 1543626759) (lf 1543626759)) (node (lf 15906250925) (lf 9127223304) (lf 15906250925) (lf 15906250925)) (node (lf 53331750412361) (lf 108861046964236) (lf 53331750412361) (lf 53331750412361)) (lf 16980549869)) (node (node (lf 792713258540826760) (lf 92368641196072) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466515) (lf 135802839924768) (lf 1466515) (lf 1466515)) (node (lf 8657838113) (lf 6493992588950267789338) (lf 8657838113) (lf 8657838113)) (lf 3195173)) (node (node (lf 1946378253) (lf 7822284264148849655836) (lf 1946378253) (lf 1946378253)) (node (lf 16980074653) (lf 135805658841168) (lf 16980074653) (lf 16980074653)) (node (lf 1117024664420122792) (lf 107763145932836) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3318163)) (node (node (lf 3154452519) (lf 9298185929530488422446) (lf 3154452519) (lf 3154452519)) (node (lf 8412670170696942895236) (lf 882780299124572168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056439) (lf 15972958318) (lf 2056439) (lf 2056439)) (lf 954870333587488792))) (node (node (node (lf 9740205152082650513412) (lf 126456924258400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819243183) (lf 792710503654096908) (lf 12819243183) (lf 12819243183)) (node (lf 7852433477) (lf 7231817309306648477710) (lf 7852433477) (lf 7852433477)) (lf 70927023841345)) (node (node (lf 10182836931263069306884) (lf 1135009370343440442) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564851) (lf 882795694904606756) (lf 1564851) (lf 1564851)) (node (lf 15906676963) (lf 10335420442) (lf 15906676963) (lf 15906676963)) (lf 3375413)) (node (node (lf 87421510402190) (lf 9371846796239801221150) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564735) (lf 6051162634893771505672) (lf 1564735) (lf 1564735)) (node (lf 1958123) (lf 1071946879858491428) (lf 1958123) (lf 1958123)) (lf 3211631)) (node (node (lf 26940786647049) (lf 1144046259633373248) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 8781713103371979554824) (lf 40136939708425) (lf 40136939708425)) (lf 7852564533) (lf 131954482855966)))) (node (node (node (node (lf 1335431) (lf 131954482970668) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 131956831207520) (lf 12416589993) (lf 12416589993)) (node (lf 1695949) (lf 891789696731185164) (lf 1695949) (lf 1695949)) (lf 2039929)) (node (node (lf 1206988890263601156) (lf 774702708455473176) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369129474381430828) (lf 1112519959240359948) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 117661972889752) (lf 96766553096206) (lf 117661972889752) (lf 117661972889752)) (lf 3326217)) (node (node (lf 3825475609) (lf 139647641436256) (lf 3825475609) (lf 3825475609)) (node (lf 8120639513) (lf 12013928496) (lf 8120639513) (lf 8120639513)) (node (lf 13208400242012121219110) (lf 96765613572128) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293509)) (node (node (lf 10699552943005363372067) (lf 9372080988917983051816) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1581121) (lf 7305604282303086018568) (lf 1581121) (lf 1581121)) (node (lf 9298226494919463764140) (lf 8707755023276515573828) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3416479))) (node (node (node (lf 4630814725) (lf 878307492936286266) (lf 4630814725) (lf 4630814725)) (node (lf 11879686285) (lf 806222407751811080) (lf 11879686285) (lf 11879686285)) (node (lf 663631) (lf 792710505600253964) (lf 663631) (lf 663631)) (lf 16980599003)) (node (node (lf 96217938927759) (lf 1144000076923781148) (lf 96217938927759) (lf 96217938927759)) (node (lf 7084346957107568115856) (lf 806234503587856410) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510272543) (lf 129751902421006) (lf 6510272543) (lf 6510272543)) (lf 3162395)) (node (node (lf 85232590957989897410068490) (lf 9371657643955939688476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2056379) (lf 13288529990) (lf 2056379) (lf 2056379)) (node (lf 16711999657) (lf 15972810784) (lf 16711999657) (lf 16711999657)) (lf 3244369)) (node (node (lf 55528894275589) (lf 9150611975841031946284) (lf 55528894275589) (lf 55528894275589)) (node (lf 1728707) (lf 738665111048454152) (lf 1728707) (lf 1728707)) (node (lf 9372022478413690945710) (lf 130855172161606) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 109964250185800))) (node (node (node (lf 10134560903) (lf 1117002671837872200) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 1062947927477813256) (lf 130303739076749) (lf 130303739076749)) (node (lf 184724396580942) (lf 9395896332) (lf 184724396580942) (lf 184724396580942)) (lf 8658083903)) (node (node (lf 1204243) (lf 864785696119324716) (lf 1204243) (lf 1204243)) (node (lf 16443154597) (lf 7986610208) (lf 16443154597) (lf 16443154597)) (node (lf 6913024035) (lf 90170288537626) (lf 6913024035) (lf 6913024035)) (lf 3375401)) (node (node (lf 1302559) (lf 963856088607408156) (lf 1302559) (lf 1302559)) (node (lf 12953428125) (lf 16576938064) (lf 12953428125) (lf 12953428125)) (node (lf 1117024664285675688) (lf 108862657576996) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3457381)) (node (node (lf 11342766243) (lf 9371846808334429126708) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 891787498379329544) (lf 56630687899719) (lf 56630687899719)) (lf 2056403) (lf 1144021517937393688))) (node (node (node (lf 84122371432581) (lf 139651063988320) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015240155279) (lf 891789696731340812) (lf 105015240155279) (lf 105015240155279)) (node (lf 134154714497220) (lf 738668406630514702) (lf 134154714497220) (lf 134154714497220)) (lf 70926889590881)) (node (node (lf 10182981059645553180676) (lf 1116998270368809024) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1564823) (lf 90165322604580) (lf 1564823) (lf 1564823)) (node (lf 130307497681061) (lf 130852219371546) (lf 130307497681061) (lf 130307497681061)) (lf 3359031)) (node (node (lf 18144022470681) (lf 8412490009113151242280) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 630578719991365640) (lf 8523358271) (lf 8523358271)) (node (lf 68726792478821) (lf 8707746005082144538672) (lf 68726792478821) (lf 68726792478821)) (lf 3482023)) (node (node (lf 10920724719606218145828) (lf 9371900862525073948744) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1477224663142154248) (lf 7231763265011608305676) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16712114389) (lf 878307491728326696)))) (node (node (node (node (lf 1597603) (lf 954870335063883822) (lf 1597603) (lf 1597603)) (node (lf 102266259734690) (lf 1135043453861691488) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695939) (lf 1071933684510359564) (lf 1695939) (lf 1695939)) (lf 1693423836756623416)) (node (node (lf 774704907479523460) (lf 756690508969213980) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318524493969) (lf 98415820406798) (lf 97318524493969) (lf 97318524493969)) (node (lf 136353670561944) (lf 8707745986390446866446) (lf 136353670561944) (lf 136353670561944)) (lf 3260685)) (node (node (lf 10268893321) (lf 131956831551590) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 1112497972765573188) (lf 16711622837) (lf 16711622837)) (node (lf 16040911047) (lf 1071964470836232224) (lf 16040911047) (lf 16040911047)) (lf 3227975)) (node (node (lf 1368227) (lf 9297996777246626889772) (lf 1368227) (lf 1368227)) (node (lf 70922862534689) (lf 8781343808202534502408) (lf 70922862534689) (lf 70922862534689)) (node (lf 13503584176538450182222) (lf 1062957271447371844) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 954870336271843392) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 882803942382665736) (lf 15906218149) (lf 15906218149)) (node (lf 7449731143) (lf 792710508821479436) (lf 7449731143) (lf 7449731143)) (lf 17114816699)) (node (node (lf 927837190414786694) (lf 86871083057182) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8855301943827363070096) (lf 1071955127940530202) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8523571231) (lf 1062927585975828494) (lf 8523571231) (lf 8523571231)) (lf 3326235)) (node (node (lf 837756402579759250) (lf 6862963500321660567580) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953542829) (lf 108863664685126) (lf 12953542829) (lf 12953542829)) (node (lf 16711983305) (lf 130850474541088) (lf 16711983305) (lf 16711983305)) (lf 3375445)) (node (node (lf 125906229436549) (lf 9372080991117006307372) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910847266882) (lf 738665114269679624) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175177905) (lf 15838576720) (lf 16175177905) (lf 16175177905)) (lf 136352529252472))) (node (node (node (lf 11208351879) (lf 131955624009812) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994319) (lf 806222408020246540) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 129751768203276) (lf 14430150867) (lf 14430150867)) (lf 115457138711704186634747966)) (node (node (lf 14161240211) (lf 131952939237420) (lf 14161240211) (lf 14161240211)) (node (lf 516119) (lf 129754385448992) (lf 516119) (lf 516119)) (node (lf 59930162520133) (lf 96767358402586) (lf 59930162520133) (lf 59930162520133)) (lf 3522857)) (node (node (lf 2214846487) (lf 9372062967922403770396) (lf 2214846487) (lf 2214846487)) (node (lf 16980025517) (lf 15973376110) (lf 16980025517) (lf 16980025517)) (node (lf 8255283307) (lf 11006509092) (lf 8255283307) (lf 8255283307)) (lf 3457383)) (node (node (lf 15503515811) (lf 1080973874617188416) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 891787501600555016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389599349) (lf 107212853477404))) (node (node (node (lf 110512261243017) (lf 1144039662764933220) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452263) (lf 76971183071244) (lf 16040452263) (lf 16040452263)) (node (lf 14430134471) (lf 78070694543374) (lf 14430134471) (lf 14430134471)) (lf 14167680482238421270592)) (node (node (lf 10268893331) (lf 1117002668415320136) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 16577232932) (lf 2023575) (lf 2023575)) (node (lf 15906676901) (lf 891802890870751264) (lf 15906676901) (lf 15906676901)) (lf 3522871)) (node (node (lf 53328528793625) (lf 8412553059507934543912) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341871) (lf 630578723212591112) (lf 8523341871) (lf 8523341871)) (node (lf 1639370194860933164) (lf 8707755012281399296048) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3539315)) (node (node (lf 92919941079177) (lf 9371972920119112007752) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646791) (lf 639588121490604044) (lf 1646791) (lf 1646791)) (lf 16980549813) (lf 1026927928699289640))))))
set_option maxRecDepth 524288 in
private def p28250 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf221e8c3b307a10f3e1d983ce879b0ecc1e64df3889237ca241c61509053c0e2268f029c4f08fc7134ddd876637723b8c061089637fa3a6c7710e993a460468e909e5708cc7124f298e261a4a793c23303893c961d68f1707813c8e10681c49e4311242154e9980763a6278fc219010109d613a83008ee71d3c3b94f1d8466070a78dc4f10a02177278cc6550b45069e0d380ee9d2711347494f1781d201b2057c053011e0ebc34986a70e3a01b403780ad015e0f7407d837d039e1b8a78ac0310462139c3444f0f8c72089202bc0571e1d3c4e0f48f118a221542786c08d1e193c3e02c83009bef156c2d146e39d1e01b41898df684d30b8c37d87890dc609a23adc75b03ed1d9e3b3857e9e170fb40188f0b08a91a5e38486969e1b00b47848f0b8e6a1a6c04a4f0987e21152045c4cb08ad0226044800d01153c1e2b7827304413c160268e8e9bf30b8c2e28df90df1072e10883008387072c00881c29e07017c14380be9e0305a41804ec5887a3b1277fc40b01053bf610d83008dff0b8c38786fe8d731e4435c4efb847a3a9275fc5711d7d13662ab855509b2149a77cc6930d371e4434d4ef78766010c1e64ef5822a01b2779c843109e19c44254ef18c7a378270ace1505353a560128e94931726544c58671132d23e6140830091ef0a146ef48f391f223cc33888f69ddf0a142b782208d6f1adc078878f0d613bb62b985dc9dd708f470e4ee9847a3b9e0cd82249dcb15bc11146ed8e121bb2771c45f0bb93a362b78e8c8ef71dec2e24ee1802e0712765c2850ade3b2a3b2c4dd0afd01ce3b287910e6901c6039800100e11ace3c086b29dbf00b401a8c409dbb1adc3c787108e8f1e243a34edb877215c42154ed98ae615c42ee4ed783163b5635b878f0d813b4e02a80c5017d3ac61428eb09da3015401c80c501091b1e38486c69d9f10ac766c56d0ad61772765c227002e030a764c3b3007a101c1e64ec7852e063c12d815701853b1621b84431b613b0e00e842a9d830cac1124ebf8342089a759c03f1d653af61dc85dc9d7715bc75cc23d1c493ade0cd821e9d6b04540354ead801e051272ac03f03363ab2351c7090d451046208840d1ca93ace11e80a68d8b1dc43624eb18ade16ca757c56f08553ab611e81c09d570304754c0c31d4f015406a4ea5850a15bc7124ea380aa031405e4ea1876610bc020850507993a7e2b782269d3b009404b4e9b883a09f40cf82209d33066c0104e978b7a16c274ac0950d321a6c3c787910d6e1a4c098800500dd3a4e13d80be9d23025c34c878f0d6e053c72a4e8f804a01ba35ec7710d793a360cd82269d1700f40434e8980b60ff41f24e8784763a160cd81c49d07378c04b4e81883239fe16782cd0041378e6f185809cfb147c1fd83e49cf7043c0c4808703d20a6a73cc285017d1bae3a786ea9c9f00c47274e778862029a73ac08d005a054404a4dd183a23742739c02d0136378c2bf47698e9e1da2738c42f014d39be02183ce8cc718443314e398c220e3c71c4e6d807a101c1e74e6b80da1a96352878f0d211cc639884149cd31c4c39a4e678062399604b84531cc71a8c384873c9cc3025c34e806f0d2b1e0434a4e5f8d4e39763c88764865f0b0c094832e9cb70b0c1974e59894e05940984e5785ee0ea272ac0d90261394e72680968e271e443894e519bce1a62727c0950782393635187090e310bee17d816c8f3f1c7c3c086a88f3b182c6e8470d8e1a1c3c3ce47018f3e1c02725c4ef0bb903f607e845b08f9199e308866705ee120a724c387075138ee303830b1c75391e1c985b09bef07dc1718df70dad1bd62ff82d88d1b1a3437a4e458c2218cc33147418f2e1d02721cc17182a0fb460c46f785c6187437b879f0f05390618a86071c811b763bb86dc8f0f1e243c34e4183fa187471fc6dd0eee1e2a71ec3150c0e0b042f281af1c77187416981738de21e120b7c16f05ee05ca361c18d0d361e44361477987120ea23afc7770ebd1a3e34787790b891bc63cb86f09c7318fc3334e378d1e1bdc17146db8f121b6a35ac2e31bee1ad271ac60305b138ce1f68a429c630b2c308863f0bb90b6616482d89c5f102c0424e2d836207da3adc75b0f3e1b5a3a1c79f0e8538ae31986649c532ddc5b983ed16e9389e2b48e2583360882711c19903cd388602080a09c3f095c218803f01451d9e3b387158f021c526eec0411bb90f961da83e49c3b010421780a29c3709240514e19805e08ac04b8e17852a385634d87910dd1076e05e80bf010a020c0868391064e076a709c2730b611a2604b869d0d121c541e14e11875a139c1e14e0f875a139c01b83c29c1b158c2154e0b848a164a704c7170da71d3c3694e0784c63802368c02f0da2025e04680969c0b00dc0f783ef1c0701340374e01811e02ba6ffc271017d37f600b8011043202126fdc323075137e63cb877a8e371e3c38d4df78f3e1bda6fac20b010937ce00f80170a3e0f926f8c053015d37be10980849bdb18cc6f04deb8d3237a63c786a49bcf1e3c35b4de58d721e443534de38ed21d3c35046d183721a743c086d0865b0b0c1964de18c22199a0edc61303b60c026efc44d0185377621783cc8b5718442d58ddb83c6149a6ecc483020a127a182c3051baf0b040da82d29bab085c10283009ba7018c1f44dd189a6145a30cc6070c31) (q (ReplayFast.packedGroup 6 0x40ce01380471dea1a4c34886b91bd21042818c505038d40be020842f205b08dc053502b808210bc814c0cb204f08dc0514f6b81220ebc029815900163daa812c4430b41408e2738fde9bff01546ff4efd840e3bf2810c121023e0c0280fc40b00aa020c0428121023e081c47c830102d602ea13ac0bd04ea02fa80ec3bd1089406e00d80d7038e0b440775019812a1a646f3813181b204c280bc28705120c027d2c19b1f494056195812e91f309f447c4275872209d26fac03b00aa03246fa4dff819237fa809c6930d363d12808c69d1e89403e2828e6e8ddf1bbc169500d8ab61682805c2e702e104c60ad84a7026140261cb82b8834f069c3414fd782a23f5a803c43d07bd40161448eaa9e0305ac7804fd79fae0252801c1d10eb61d42800c6991fff37a47f24ed59daa06327fec017038d3fee71b86d703f93fe62d985290b6d3c861da8f209fef3f740c68ff58d8a1aaa7f9c4fd07913fc601d8083010e082c0684fef80ca0c027f6cde91fbb11147ee441182b210440564feb81b203c27f4c5bf0b253f9e7ec86a69fcb014c2208fdc9fc7014c2208159029a3f860568deb01293f7e2ad857e9e4f066c7934fdd82c202b27edc04700d9393672680949fb31a6c73a4fd78d3a1a5477a4fd5844208940ec838b05153f3e2188fce9fa7147c2a84fd18862095c01f80a69f9f09140534fcd848a02927e5c52307cd3f2611580969f8f068426d4fbd9f7a37c27e2c2291d093f0e13682209f8311140b280b09f7f113473c4f51894e3d42726ce4d07853ef6353869b012d1db606c814f0ed93eee1ef825b0a2216c27dcc5670aca3dea7dbc285044d3ed626e83c29f670ecc216842a9f6307a40374faf8472164a7d3c42d1f4d3eb612d8f418ac611242dc8f409f573d34352806a9f2311147c84fa9833a147426d4f218ac63c827d3c50b1ded3e4e11581ef1f263c123cfc3df0f3e37c27d2c23f03893e8e11581ef1d3a3be47474fa18ad208e41104f9f8452025a7cec4ab0bb93e6e1428e269f33134c0e885170bda3e5e3ae874909d53d460a78f509f2b08ac7028f939df23a72792c7130d2a3c927c8c16501593e3e12280a29c9f11247274f77847e066c1098f769f1b10b427e8f2c9f1737ac6f84f898ad23e1e11c8f709edf00f47b74f8583de38621c7c38f0c7e1992725c4fb1c951ca627587570e513e0e20b84230b250b8e3af82e29e9b111c7a64f818d4e1ae43b64f7f8ac616e42c94f7d84e2389a7bdc47308ea17727bcc1b107853dde01d8f7589fe07127b9c25b1c4d0f4621685070b2e17f41e84f71885a16fc27e85929edf0ff402d80829edb37a40564f6b8d4e02b27b4c60108ed3d9e11b8f069ecb38e42db4f638a3e0f827b0c3cd079611cc30084f10bb93d7e7008f5d8d5a1bac14a4f5b890e0f8a760c1951d813d661108223032a0cac34386bb02693d5e7748e2504b60cac7008de502693d5634587309ea73ca41e14f5181b204c27a7c03f047a027a710c42f1c413d360238e069e6f067479b4f4b8eaa1d723d2c25b01851c1e38387a49e930044110450d89f214342ee416782ce1bfa7a3c409079d3d1601280949e8715bc2248f418a3e16c279fc04701593cf61178e9c9e7709ec0604f39845e3c2279bc4f30a36136a79ac0471c013cce21182209e63112c0308e789e5f1c343244f158896018406141e78a42079a786c69b1e1300b404b4ecb812e00047004eb19c72147c2db4e998426021a748c2631be139f60b2876d000a02b2739c55b04c6168a72cc3ff07c9393e28f83e4842b01843844203840608541804e3b8896018405e4dd9808e1a646e8cde91c011e9e02d83b51d311e0625387808f2f0cac3cac44d1d95065e0cb87288dc7009437141db80aa076a3c8c08d1c9d1e3e0468e728d1300c434447898c2a37623c0c02d1d211dfe21a8f0c8efb10d4784477b8bca38ea3bbc3ad1e2903f630680fc8edb024472c47518c16374228cc60b0a31145e305851687830eb41e043c5875a0f121e3c3ad078d0efe1d683be87870eb41e1461f8c0e187a30dc6070c351876303861c88fb183423e465f8c12197a09bc091026d04be048812e826b024409a4133812204ca1edc3af07b50f7e1d783de8263024409840b1811e02c2169c2c105a502b604780ac87bb0ebc1ee4095811a025204cc08d0131026e046809a8e1f11347584709889239f2383c70f0e0d1b9638786e48dbf1c3c36f46cb8f121b2a345c7090d151b5638486d48d7f1c2435f46af8e121aba37ec7910df9002e3c8800a8d9f1e4436747278ea21c9a0cbc777032d1d5e3bb87568eab1e5c3bd46858f2e1a123a7c7970f291d263cb87548e071e5c381472f8e9e1e9a343c7810d0d1c7e3c0871e8df31e3c37c46838f1e1a0a396c78f0ed91cae3c787488b8b1dfc2e247298efa171220ac72d08291bf639584148df71cbc20a46f98e521052171c6fd05c51b2e37d82e28d931be417141978d96065a342c6c9032d002e342800a8d171a2c00546878d0e002a341c683001537c6220808f1be13cb601e83cc9cdb0ecc7364e2b8c2238aa737c3b31cdd0fa61da83e887c30ed41f04dd3876a374a332c6110cc911a61db846887970ecc1e546698c2219a2070c2cf01c1376e3098dda8a4f184c29343058bde0c121f3c3b507cd0f8e1da83e289b70ee426d43c98766) (ReplayFast.packedGroup 6 0x83c0e0518b852a0c3414b4081810615240404fc9805e3f228c4c2291d49461e10091858a46388a8c1c0950d32379c06c812ea3030c0447c8331043d45fe0f7822b0535442e024910aa207440c274517d80c200828bdc1c90a7a07028bcc2d5042207028bbc25b1d753d767a682631eb93d967b28e9ea1cf10ec6f490e6a1f3111487c51758482029a8b9c4270b6d45c61f89072a2df16a42e0516d899a116244ac1151129453602683f1229945ae22580611c760f8c0ab8479098945368a6877ca2d31a6c39a913aa2cf1cdc34a811500e1448e08a9122a2cb456c22b51638ade16da89fc0610e7644fc3b984130b3d455e8ab8e00a2c3016c0424ef5883a0892352c0471e7e1a9477a515fa2b611520aec04f02ba02b2837d06f00d945761c486689e670934799515b9fb21cd28acc65512053b860068ee0a2af1ab43b985a2a2ab10fc8954f2780763c9a8a9c21f22a3006c0a2514f8876011c22a914da0c601ba8a5c3f10efa418c78251498efa451e39b869520e53d5e11e8f56a28b08ec712514380c2393a284c2550ad244ba27bc50909ee17728a0c4dd038544fe225873b0e661dcc39584c70986055c23c80c307d2096c28885a4a27b10dc22b513b886e115289cc03d079d44de0e8851989a6146274bc44d04f63a5a89ac43908ad3b0e19a8222867312b419c8ec2a09708fc77347298ab615843944fbb89fe10c412b8f7e9e93014c6f4871b1f763802799c0c704e23d24051800d00223ccc05f4f4984e2105c20e8f4920953f362188fcca26701cc2bf513180560fcc1e050439da6410c85a4f4b80620f023cec4d30abe3d2c3ce512f833644b619a8224a25701341ef5129845e025a893c2310afd449627f8590a24707bc0384ef787f63bda890c30d03213f2e0328fca9fdf018c7f7511f885e0f2a88ac02d2229447626784cb1a5d446e03c83270245446673e8698a22f19542cf5115812a444e21a90e4a10b011c21d806d0d2a4212888c0471fad443e023843b20e341c403647898f121252886c04d07de01b2885c04b1c6d44260fb8e3f0c39441e0cd81c89f3f1a6c7cf46f783da1bda882c0e921e13d8e0a690a092a7018422583e2929f11247b1494d929a253c1de8952a20718743a487849d873b0c0a2510187e6114a7fec00d1ff943fe21c8454a1fb11041ee50fb8876114a87cc1651e7d22a645488ab077a22ba482c8fb120a0ef448850f78bc6186a87ac5fd0ca143ce1ca8668a1c7011c837806e826b036401690e3026903fe08180ff004143c61f9802b00d943be0188096a1db10ec7004e6b808e39ac70050eb84fe0a0c18050e989e2146c7e350e78e66115273ecde71bd2111473e47398d7a1ce2872c69b0e6a115224cc6150c1e1262726c0311c99438e35e869f0135438630282d89c570e441c68e9e8f43189c71586490e9e1e8286fc43b0161437621d8454a1b739a422a50d9806a0f0281ec5e52079435e0188e530781435621a8454a1a7184c30885aca1a300a4867c04700dd4336214841b014e004411250cb80c60f92864c04721051a261d68688a18f37a46f84fc19f023f02862c057010d430e34c8096a183156c21c86f89edb011c7b68698a17f055c23c84c8a17b08bc2c050bb890a0f8a85cc05307bd40ce0a59032a16f05341178098a15b1a6c6f490ad0129042e0858101010542d6041808503b2408281cc0392071378e6f1809a87bb014c1ee50b3807a0ff40ed50b1848a42be2b482249cc7398c22b4e8f804a011c79a80ad1d1e01b41be80f9051e073c37150ad800202b2855c41d08360cd4854c145214f006c11250a5809a0f72851ce69078142860188094a06b04540a580d901e21ac46f48de72069427e19a8144a07310c481c509d889a3b4a2ccc5e10c3116462c8841d0b3107760108e7f03ba0c0231ac6350c6e10aa84dc37f0cbd04460af811103194266201805b1c9d425e1f68452a12b0eb41f98688a12715bc79550918c661942847c5e50c3942363188e5aa11717a4324508980c2112c05f4e2b8c4e197a1d2c3930b5238aa1bbc66f06ee0e92843c40f210b1cdc22a5083887611548338e00a103158c2ca50778a5200341f24e118d3a1a6c38a8e1120ee0f0a83fc04303361414791507d805e08c404b507b8b7611342d85079a0be1df270dc03f1c3541de02686930e3a01b403783df0626400a36ec6dd0de541d60fb84eb0e921b62839c0271de941c68318452a0df3db4348506d8c1e153a835c4fd1efd41a67b68732a0cf1abc39e4f6b81b23daa832c15901591b5636a876aa0c71a5c39e5061809a3f5e0128fd6a0bf1c7c39b505d9cc6025282dce63012d4166222816101613b3e1da8ecea0af158c2d950558ade3eda829c00700dd3d4e1f7802b1ea51bee11686faa0a313f42028ddca09f101426e8ddc9f1f10c47c746fb8ab61bec8114e099c1206e2825c0c7209541360f482baa09708dc13880a3017e107400b82209ea738142738f528df71da437d5049806e139c1e3504780a61104056504589020f8a7c6c4091f19410e75183911da53b3e2248ecea083098c058503f8802076e225805b07ca076c1f15029807240a2703c4471c0d40f6185861a9dff031402a80391dfd40ee1ff8e4e8d1b1a341695039819640de12880a28a0f15cc7bd44f589ea141c2ee4f3b818e3cea81ac0470821))) (q (q (ReplayFast.packedGroup 6 0x2f342cf865519e5485e66a86bf8122129c39886bf026143368118bcd0ec53ab6120833502a642ac8668ead014d1c0e6f381308ddb1c0c364413b88960fac03083e50a3a14441f1914301aa316461b8c5b1c7642242ad810d04b60a0447c847f02e2110c2d0876f0eea397437690231852084409d8229225e0b542b99245038504ee2c082970c860e5c11d82d5027530fe5de844b07d6410c62c83eb2286112c8218c5b0ab630dc03083e50a2248ec614844320461d8c396859f0caa31725e6c091242d2ef622583eb00c20f94288914307e630fc91f8bbd17962e8c2668439240244fc32a8bcc973f01841da823d007e066c5cf802111f208440e285030bba03842b99246977b0fcc22583eb00c20f942889143177a2eb45f78439099a480489f865517e12ef68a1806108960f8c1f2851d0b6a14442408bab0ab610e426692010e6a1cec89f8e5d0ee6195481185a104b62efc5cfc061076a08f401f819b246e00822dac479089601845d7848108fe10dc26692010e6a1cec3998e5d0dd61cac92184130ab21314261815702b6030c5cf825b11f2491c5de822d052e0e840bc824102a60cd42da893ea48f08f401f819b1dd2084419d81c5248b140c2ee524380c20ed49208bbd047a00fc0cd8021246e45e447c524189ce08b42bf523f81aa2df45bd8b6d2467422421c855b04b648ca61fc44b07d601841f285112286410c91e8c3d1826133421c9201227e195461f523d8896410c03083e50a22450c91e8c1d18ca10e42669201227e1954633523da47648f42ad84390896410c03083e50a2248fc81187630ed21cb439d859f0caa4804610523f8872112c821806107ca144460884cd240244fc32a8c30a47b112c821806107c611e48a18c1f086e133490087350e761ccc72e86eb0e5648ec617904909ce08b42bf8583082617a426284c302ae058c755825b052e0e843d0523b80c2112c1f1847f0902410c1f285230076084c3d3808701c2048478088f91d5548e672e9022a46f3c5410f813d871a04f40b8504380aa031401c9042a46b01cc9005133a2664802919c5a123da48023bdc5630ef548c602a803b1cfd48be0988cf2857b34b40988cee84ef09dc0608387057948b60a7815119910afe0e18355057d3ec60228fb11dc148ae309861500c20fa2914c439086a2f72913c03120b7416c22a4faf8ad23eba912c439086a34a2911c3f307da2e9a910c4cb1a7d487e30983e8a43b39a48b6521b82622e6290cc437242f129c37c521585a2484e08a9073000a03ba908c5bf2249082610491f8a41f10e421a8db6a41b15a41388222a41715a41388ec2956f0b3c165814483b72adc1f583ed03b6334a904c3ed08a9481e1f690d49f3b12b47ce5205812a480e34d87352403133489e50a78ad2429a56dcadb16812d8e20d84290b2d2b6e56d803102a2025434d873516c6134489e51ff9cc602528fec47f0bb947ee009801f038147e616a81c2a3ef105c2118596a3eb107c01051f38c2a0434180413b86ce04ec1b6506d8c2641b23bdc51f0ef547c60a88e4ca3df38e438751ed8e5a1cca78cc4431e3145068a083c2a3af00c41f68e6921a9382601b8e088c8f19bc3234f6b88823daa7b0c4051ec110460a5841086d339141b44ecb88763b2a09ac14f02690f7601391d6861711041ee4173861605ca83dc5e10c3940d601390348ef709ec83d4685858a1a12160c2c10ef5473e12191cea173110485c512f847644ba874c57121d141fe119907ea11f0c2c847508d86f6423279dc44d1e751d9e3b383c2a09715a4825511f8082447a7e3c5711f8d438618e90e09e6f15ac79b41379bca04da39cc73908ad47ae7348454a3d31a0c348806e9cd339a41e151e7899e195426451e587420a5a8f1c3850515478618c83a89fd313747f451df84260222853c335214e04fa8eec2731d85391e72385aca3b710ec8b251d9807a44e42438086858f10ec1d6808f058e0b1402383f300561154345873c9ce3010473851d7858e0b0408a80eea3ab0ff479650f1809a43c28e9c43507e244aa811c22d2045474611a833104de087a8e7c5690662088a8e6d021010d472e21c9164a3931cd486e51c78e7204c27f6cfed0e65471600f8220a3870fb470751c18d2a44160269104a37f018481d51bd8d361cd48b651bb808e3f728dcc4a3236f1a3c3c986489d7b0edc75e4131829604c2496c0ed125946d60638e92a36710147504feb82963faa8d8c1ef229946be7a48690a35b01ac00381b89db73f9c7ee4507876610ac76d8506a09b096c82651ab8ade16f470951a983de232a8d3c04d20e5469621683f91fe540f62b482209fef00f41fe83ca9c1338241e143dd87de0f72383c4450159197e02a80c91d2517960b08ff68b6b0dec318832d0e0e197a2d7c5b5084616ba0b9c5e502e640f21b4c6691c720e241b4509384e6424a323c6270c8e0dda8d1c62b0c9146862f0919f862a186a0fec06903f91c360e781f68c8f1c3432345e58bca0b4a8cec62b1cb5466e1c98668a33310ec7b6cf6d1e89465e37882d2a2af1d3c3c25013888e455a808c3931bd90c6e0128047202601ba0dec31b0c0606f416c46878d0e4042365c04f00a21b2a8cac0d901e93d262208f48a3271ee401050b5872242d28c8c151031d463e1938300a2cb13348b2509d850a42728c6c03b05aa) (ReplayFast.packedGroup 6 0x43fc0cd87350e26084c01d83bb1dbe29de1e184dd04760712526c7150e6e482209ec0bf083e108c01082270176041e083813c947708ec75246cd806a0f0a2dac055076a16d406280391cfe40fa2dac13b0b6a2a3c61d90990806319487f87350e2648f22dac5b502761b346118e0f213228ea522cc110e07383c01b84e7045a1c5484387668dab156c3b346cd88061b3484c85b5147648f2369c8f91e29174639992008b6b0ed491881db880248ea09dc13b03b60b7c2da8a4d07de2cca2dac3f307da291216fc44b2455076e09d81db168d09ae3b49023213a2d3a0edc6150c260fac02a83e70ba2171c1dd83ed14fa2cf458780c51da2084c2878af509ce08b412088dc82770fac13587170ed2076c16f813b0b6a2d245888a4907de2cc48a183b500c22d3473f9023007e2be22dac13b05be076c13587190d2e1c446f387170b6a1c0c3a28a770da62e5c1f7802b1a461b546aa4b9f845a07bc75a4b9797523ab490d4a779df61d141d68ec51b5a0fbc5f2855b179a3ab45cc45b582760b7c0ed826b0e321a5c38887170da61da42da8dbf07d6450c1d68a771b12156c541c443179a3ab466e4a7787d6450c1d68a770ab6408c2218bcd14ff3ab466a4a779a622f946b0802b0dab07bc273822d1d6916d622583eb00c210ce1f2851d07c6120423f8b9e82770b7c0ed86d5150204ea16fc1db07d6015416f80c500723b4404181e9064e081c10985b5169210ca2dac3eb05be3b440ed82130072015413587170ed216d45888e7f15f2107c8118ed3050a2d322dac3eb05be3b440ed8213040e015401c80c501060c9c0f484338866410a16fc1db0b6a31345408c3718b209ac3888de70e2e1da41f583ad087a0b7c614902318b615645e68c0b0ade1ce22acca811832156439c813118151ce622682851d5601540b581691dfa0cd41138011033e29da16fc43d150230dc60c805507d60b7c0778c0a8b6b01541f583b5089616d482180391cfd16d61f581db04d61c5c3b48c59186e2a048a18c5b204648ec61441db84d61c5439b81db0b6a1ce23a6c45709a22f7a39cd201244516d60ed873907e609ac38a87370e2e1da41f5806108960f8c1f2874d228614742da9201175916d62da9201174516d6240847f0b6a2e7c811920117411d36225806107ca14448a1923e83b71ce43a681db0e9a09ac38a873707764804721474d8e7209ac38a873707d6112c821874d240230723a6c44b07d61ce4821826b0e9a450c51dc7150e6e28ec9008c1294771c5439b87170ed2480460f902318211d361f58739247509ae1358b430e730fac1f983ed0e72295c51e8a391466290c8a183b500c2296c73f803f240228ec91c87348e73176c2e683bb00aa1b3453c8b3b018a00e47688e7f04262bcc28784e70f751b3602a83b5246239fc01c8a8f14e22994535914309ce08b454a92351fbd09ae3a6826b0d9a1ce23a2cdaf07de2f8a39ccdad07de2f82381cbc507de35ea290cf010a421d1236acb7707de3132366c26b07d601545cb80c500723b44821808303d2081c109821b086710cc20b8423089a0b860518229018a015408f902105c236fc1d686fb0d9a343c6c4873919b91b36366819511f2089c1c680ba8d9b139c01b86d5037234c467887030d991bee6b08cd50e723402346c19f03cd157e1448287204115761d686fa882b0e84267818e81df129c0ad809114fe2a0c1d681a30076084c043810f006a052c06c81310d761af46f386b3082a1b0407880ef0aba157c0c5846f08da17141ce868c972f09ac62b4a7b80aa1134142856f1bbe08840b4816b0022067c77e8a77977a021a16fc05507d60b7a4e6c8f905bb066c16e47459e0202dc71144c5a1821cca0e5c201039509ae1f683f30e9a0fac1dd83ad04d638a49118bdb178610dc26692010e661cf439586c71d5a2e5c048815b094e2f3426284c72182156423c865317ba1c3c22682851d7216dc5ef8bb50a620e84824819108d6043c24d426b8e9a09ac0edc0c500720fac8218417014608a4226842308663b4410d8213040e07a402a808307da0eb408f902105c2076c6bf8d811a1a336c39cc55b0d7d076e1f681db1a4e33ac26686e58e7204c20edc05507da1b942ad88f901760e3411381950daa076c67f46d5806e139c81186d50371076e1d681db24022f3439946e59a5233b48e3920085c300e4062901e84d70fb43a683eb0776390c62892010e6a1ae41358131181109ae61a92010e661cac39a8e5d099a10dc1358423089a314c811912f184d09ae61a805504d6408c61382df8076084c0cd8087023e048447c82dd866a08ec10f426b986a29ec53b80a918a60a142b78eab02ae05a40b58efd200a309c82484e7248211bc23684130aba157c2e2868f0eaa131426386e50f061d1423e865305be0b8416e870f0b6e3fe4135861d0a622732802c0550076021c1098055177a0a1c61fc5211c452ef609090211e0240123a6cbbd187e04ec3a68dbea42f1ae409846b7822a04c40a580d90d6d362e1d08dc68e9b112c1f5806107c611e48a183ad242e343c6c4855b08863ab466e809102b6129c20a874d098a133c6c54eb58372001c75a523782b6129c262521788960fac03083e50a3a14441f19143090211fc5cf8dc11d5a485c866c4430ab60eb466390cd1a01485e221855b075a485c81187630e5a)) (q (ReplayFast.packedGroup 6 0x29bc08980d50276166c7818285211202fc7558c35008a10d41358455086a00ac39a87330e6e1c4c38d869522620f0c89590a500de17b40e8845b0f3909ae2cd81a3086a00ac1d6914d0efa1cd439987130e3629c41e1912b0606400a09cc113027604e45228139022603bc09d870316de09ac61790ff0e6e1a5416a844b234e309a16ac1390276044c38180ef16de09ac61790ff0e6e1a5406a87290e0630bc87f87350e761dcc21c802b0e260f0c26e87330ab60eb405f80bd04b609f425d85a10a220b5472c8c26881f46843af878a85ab00ac207426b81de04ec3818b6f01aa11341429089017e309c02291488273044c07780d5027628ec09c8a6316da299c60f802b0872156c87f87350e761ccc38987730e3644c41e185ed09be09ac12d85a10b461c5c16a844b08f6305a38bc113147604e460f855b087204ec0778b6d21fe1cec3b980d504d6096c2d08a6500ba018447c8717182d0b5651d8139183e04ec0778b6d21fe1cec3b981130872156c06a826b04b6168428883ad0e6609f405e82d50e2e396460b47178a2200ac60f90ff0e6a1c4c1e184dd081f45340f486230b82153a16aca651e020f6c600426ba1fe1cd4389802b0786137439b8695047638947d88423017d04e651d811301de035409d813904d60a0413e82d50ab6103c2258716881f04ec09c826b01de03540898a3b04b60a0413e82d521fe1cdc34a873b0e5210e42ad87730b42144472c840e8e2f43fc39b86950e6610e4211871688f7453485285150cb2197423d81f308b637e238bc3ad225e04548788b32881f03bc06a80bd02ae04ec51d813904d60a0413e82d521fe1cf436387370d2a04548788c0518a90b5638b8061089638ec8b68717152a066c39a871304760b541ff91f307c509ae09c8a3b01de035409d9089081e1cdc34a826b0e5301148394717881e1cdc34a91a718a5103e3be90ff18a504e651d811301de035409d83ad14662df421c855b21fe1cd439987130272066c13e823b081e1c5c05e805d05aa23e238bc11301de2df42ad813b075a0b5438b440f884644bc20742d584220b548bc81c300463ed238bca331e022dac1edc091243104e65be80d504d60f6c09c8eaa87b7017c02e90ff0e6a1c4c399855b08720eb438b800d07b51c5e0b5840f979a2daa1edc035078613745198261060109ae05f813988464512089c0ef01aa04ec60e8b7b1876044c61681ef027231948b390fe82732dec616802b187607bc8a68f3118a1044e0778b7b187630745468a9101aa04ec0d1813918ca43fc39e86c70226314471d8157022a30146334261833608ec16a81c8822700ac87f87350e260f0c1e085ed0e6e1a54399871b0e761dcc21c90f122564294289851509d6046c089845b0ea61d6437f87290d1e098432c85a2827311340778b7b183a035409d8285017e4224022914918a103be09d80ef07b62a145a58b1302722bf4707826b0e2d04e601c80c50ba60bfc09c43db81de04ec1ed8b1b16b60b842e982ff10a623dc20784390ece2c1247bc4550e6a1c4c7078afe90a700e4062813980aa08f40cd8f4f0146105c20c8ea3004204e407043db81de0b7c09d83ad152629f421a92090e6a1cec39987130ee6383c53682e1152e156c5e68a6105ba096c78c8a9a85c31134308861303b70a148b140ef82760eb41ed80ef186e361c84e8d890ab623dc6a28e0f15061c42077c3db02760b8407788f710a6102c0ed48538072031420b85db8482028a2acc13119e1076e01c80550776410c2e685db1cfe214c57c40ef85c20f6c09d80ef1852383c38b87692046316c0ed90991899076e1ed80ef18520b8409d8e0f0e2e1da48118c5b0ade1c446f38a81075a10f420585590e722f3460540ef87b62a040ed803b00aa03bc2058dee81df0f6c6268a8118320b8402a843d064e01ec090811f01de27346054b4986ba071a193c03b08163a62170c3db18b22d240628039207e36bc01c80c516920154714909d1b8a10fc2058ed10106410c0f48327040e105c21182e091ef3bfc6758055018a00e4090811f050223da714c40b04263b42675ced308463ae236ac4e70da923de13e8301047a23da30dce3f0c351d9e01b84e7045a1d9a602c3a109a20642601cedd0261214e28784e710a523de74080a287b704ec1ed80c5081623dc2268bbd8b8223f253bc439086a36ea47bc039018a015482187b71cfd0f6e1ed8c5e8b6b015447b420f841e07fc18043db8b6a04ec53b8c3507b6308c57ace0f0e2a1cdc90343db94ee0f6c57a855b050a30f257ac3db0b6a29dc09d8af5042630d421a8c3d24121cd4389825b0e761dcc2d08511006a0f0c26e840b17c92bd614283da94e329c47808bcd18090f6e53b8213081600d42da8c35086a04ec1d692090e6a1cec39987130ee61c6c1e184dd15ea0f6c61e4af58e6a1c4c1098055177929365268e0e94ef04ec57a843524121cd43898e0f14ee30aa25dca6b09763c040488c02897729ac780921918050f6e5f2855b0a220f7c1ed859f000612ec8604c098ab62f3253bcaf5042600ec09d819b086a482439a8713006a29da5f2c5c10aa12ef66ef8c3f17792f760808300977b084c01d80550816021c01a83c309ba066c0e382c91c56408257ac5b502762bd43818c26972f102c8e64af58b6a04ec51d8af518a52cce5e68c0895eb) (ReplayFast.packedGroup 6 0x47047a5475ba312350a1ccc7110e321c6c34b91d31e0a43c418981b120050af6024875f057a024c06a875b0b8a00c453f839908aa1cd439b869b0e261a5404a8f4b220a39d46864a7f811a48a45d18bc314f705447854a77886a38423adcf3114ee166c3bb8a7b176633ec6a1877d086a1d6a53dd1890062025c34d873521aa116468684d11b0529de6898bc905aa35fa15ec04900622a1415e4a7389a236e251ac437244d0af6024875f0062024c06a8a73057a3cc453f822b1ad62a4468242bd857a29dc51a8fc9151a356215ec59b146a3f245dd82bd1ab128d6350869d0d361bac34a873521aa11645ed8d271ab228d40c4917e94e71d7c024809301aa29cc53d8e3b21120e4416f844b00c200c453f822902260ffc29183e311fa120429a8529119a070c14982c911e22b9e18c830094ff45a404b4a7b809229dc01884550e6a1cdc34d87130d2a02547a58a7b22be44146934a7b9cea2eb2539c75f009246fc2cd8a731a4e462401880970d361cd453f4a73886a023415e8f0b02a22eb23afc0490ebe2b9c0188a73237e1ddc200844b00aa0f942888a7b1a9233ec21c84cd22da44fc32a8d4a94e7344c0a88a7295cf01240188a85009244ec39a869b1f9229ec73a8d0494f71d7c537c4010f3b0b7c1da923124751d7e024875f0f3a29bc53d8d0d1522360253dc4350eee02347858a7b02a233ea53dd1d709ba102c01d821317ca2a0c0cc819d0a4d29be018877714de350c6869189237a025a537ca6f00621ddc04990d50e6a1a6c04b822908163a945748ae714f6333a549c4dd0d1129be3bb843500620234785814d14de33ea3cecd131afe054421a8d130062025434d87350f3a114a3afc04900621d7c542d16922511d7e024875f150a349c6dd8a91a2b643fa542c75f14ee01245428a8d811a435478587350d363f240a88d04950b00ec0cd8213150700c48eb90d509ba1cd47cf81c48ebf0124018875f1a4e29fc39a869b1f92025c8c48d5894ff36f4538c4d108b11d7e5388049012610d417082850ade102c53f875f0e720b2c1668e9e8ebf332c66c822b0ebd29fe024803114dd29f601d8dee94e301240188a711a4e0534539d1bd012929c60188a6f086a023486a8f0b0e6a053434d8fc91a0929be7528229149b444c04b475f899a399a377c44317991ade3b48fde873310e421a8d80857b00ac8a6877d03de1d7a09dd13f0caa2dfa092d1ed1bed044e2258e5881df183c24e4049827603bc02481131b0a34b45f08dbf149a049457b8afb14fe045401586b70262052c23786bb14de1a54359839d073241cc909910b0ddd04960928ead19dd049609292170d250496129812500560af408a814b0d7601c4359871503d248548a04a6f82b63b5c0984a698ab610fc37c46fd8ab610fc37e4a4d8056383c273822d03de1c64704869720a51e5e0ab87968227012407780d51832044c61b8c5b18ba17041d0865511ea457449245c587fe2ef2089c04901de2ddc60c80d50276044c0248c590276383c51d8c28886715bc89741138e321a5c839844d008a39e2024c0ef0276044c21b84331a2210cc5348a4d178e115439a873b0e661cdc39e87130ee61a543638d8f0ab600ac1e184df09c644c41d6811508da29bc8398b15163201c4030844b07fe000c024804b099a0f948608511094a167c2e2865d097e448437f4a4d886629a452691bf086e29c477d8cfb1c1e1c5439b91010996345a538c4370b363bec8b6875b8e6a1c4c7078d4300561cd438983c30e6e1a54399871b009a44ac878806f02371d440e8811b0eb529be08a90f11af929368df843314d22f0c21a8efb149a2eca534c4331b1923de8df8d7e8f3b13446c9475f809a10d401587350e661cdc389871b0d2a44c41e1912b1f3201ba219c79d14d21c0c681875f0f3a23dc030803f076a39fc16f844b07fe10ca47bc8f70efa43fc77d8d2891ef1cd43898d2500560f0c26e88f694d31e7469a4a4589ba12ea3cec75f0f3a29a43818a4500c229bc87f903b1acd29be38183ad237e359c2ad84390e662f347568cd694db1bfc22e85c4948b1d7c3ce8a690e0629143be8d5694d345b439b869522463592530c437181129163af8a450f3a1cd439b86950d721c0c08a90f102623ab46694a458f3a1d7c8b68a610896018439b8695022a01c40f78a4508720ffc1f28511099a44fc32a8d6c94c31cdc34a8115146929160f791bf1ad528d6878807103de35624e6c41d1d7123de25d914c90a714441f2479da2da1d7c01587350e260f0c26e87370d2a045425d80708ebf1d7c5d547678e2a1cdc87f475f8ea645b23acc55b0b011d4e39a86b90e533ab438bc1311735196e26e847a897707a423dc03f047a3a1222dc0e50d0509ae2698f970a2d044e077813b02260b7c51a8a6905aa29f209cc04d228d044e07780d50276044c09c826b1846383c38a873708b643fc61e445b9c1e1c5439b92071e6230d2135c0ef02722dc4609813b04d6112c61a82d5809a451c8b6426b834603bc09c8b710056304c08980d5027609ac61e84390ab6115439a87370e261a541e184df0e5210e422a873b0ee629cc53780bf04b616842d1851105aa396461a42d5805610e422a87350e260f0c89885ed0e6e1a54399871b229a4294878851508b603ec08d81f70dae38dc32d868e84d704e40778b7114e6)))) (q (q (q (ReplayFast.packedGroup 6 0x39343c8869909c6137c236871b14d21a0c8aa84a903a6065a024c2bd00923612088c40b14f901260b18111057a0124018809301aa422412d82c522521a843b9843d0ab601840898511204910f60248031057a04440b1809301aa0b1489486a10dd608bc844825b087a34c48f28dc8887b012408881630126035479842c597c634bc08a8e3b02ae054473a869f0d8a113a0b1c2bd1b5a058c024822f087a0fbc34484df09c600c4894869d0d2a09740f690d71ea61a641d684a322521a7434a804d0d321c6c3508769011a156c53490bd22aa1174314860b03ce065e1628196894701241f790d70062013438d808d075a079c342875d0a2e401a22dd0611aa910f608882bd17c109761f78f0483cf116c0364193887a2f320b1c111057a01243a28daf17c601347eb8d2e8223015415e804902c6112c16f840107c60f9424081111a5e2b548df85231a62079c0908a6f03264332088c1630802112c02a83e507c6120416f82bd009200c48df85230ac244a435086990ed2379c088812104ba128c0c9855884bb29bc0b14111806244a435086eb0ed208bc200844b00aa0f9429191bf0a220f8c24082df064e128c12e8f1504b623e48f2830302221e72251caf920462d3212ec157006244a4350876900aa0c9c34f86c50d32379c11785591e020c0c2d18111806244a434f86c50d421dcc34c808d075a139c27184df1ac22bdc57d855b0886054437c859f0b42129425184b10cba09743aa81110d9115661d6868120461562340cd6108861bea0c9cf010da5058e15e8049006215840b18193225234c411786a10ed23f7c81184dd1a0200ec2afc2131d0d079e1938d0120461dac3518fc88327058c15e804900aa158456c8ad50326157c6ef811f02422b6456a822f00aa055c3c08cc702d63c0477e875a8327058c15e804900aa0c9c6808fc902c60af4024805508162b6456a80930d32379c142856f1bbe1ce40ab8f51198d058e0248561045e0af401891290d421da40f385b502c6012401882bd0ac208bc89486a10d3e079c34085b5021e102c362876900aa00ec1098a8509ba3f7c0a88dc9099e0e840c94a85821e44a434e86b301262f94542815120352a160ce85271bb60664582419d8772067401046818092015415e83270b6a08bc01891290d421da40b1c1631fbe37020b1cec5006244a434f86c50d421dcc34c808d075a139c27184df1ac2355457b8afb0ab629a425284a30eaa05440b184151ac5079e02480310ac244a434f86c50d421da411782bd02ae079c087839d0d021e7402482bd0ac2079c3408ec5006244a434f86c502ae043c1ce86a10ed21a6404683ad09ce138c26f8a851ac2355457b8afb0ab629a425291b921792a16205805514fa02dc024803122521a7c3628157021e0e7434c8de7057a0b749174681806244a434f86c50d32379c0ab810f073a047c0908055245e05ac5ab8b531dfa2d5c5a9875b1e010e7626783a10321079e0ab804900621584894869f0d8a1a64350872f0ed208bc02a82bd011a0c9c0f3839d0b473f7c6e4815108290e767628157075a139c27184df1ac2355457b8afb14d2129425187551ac61e1426783a10caa1a040c883170c39079e0248561057a00c4894869d0e2a0154193839d078e055c34f86c50d32379c0a88415245e05ac0b482e103ce2d4c77e41e780aa102c0438089002202dc0f385a30c462d4c78045a388d6127a1cec157006244a434f86c502a21054542416382c6057c25f84b30b460974364839d022e064a582d1f51d552a162738d628f3b3f7c6e4475b850e1a322b0c2bd1b7d12962b084a50df1113e6c5818a857b012415e83eb07e60fb4227875b17862f24030844b07ca46fc288879d179524f62ad808d012e1a8434c869b0ee6430439a893c8f3b024c06a923317451d6e02482bd07d6113c3ad8b05075a00c4589879d0d361cd435087730d3210dc225805507ca14440468b33150a3452599c049057a113c01883eb160a2c4c901879d8062025c118879d1a8d2c4e689815124092c1622782bd07da35f247bc4e7224d1d6e8df8049057a0fb42278d0d006223dc3ad9203012d1d6e118875a95d317ec2874a858ab6430449eca8522691d7e70b9128889f012415e83f307d600c4049844f22521a8434d87730e6a1d7c06a893d00c2112c1f29089237e144412d8a8d24022eba546c43920191d7e0248031089e44a434d87350d421dcc34c82bd07d602341d68055127a112c1f285110ebe10dc22b8a8d237e4882546c55b21822a16258859e927b0124018844f22521a6c39a82bd07da1d7c21b8457099634aa3afc031240644a2227c049057a0fb41f983eb0126113c3af80d517b62eb45f7908900c2112c1f2843904b6144426692010e761ccc3b9872b0b42104c8b5475f80920af41f683eb0ebe08ac49e879d1a0a25268ad9200927b08ac11480551a4e2cec59e8d5900760c9c109819b0382048408f81c511f24604711821f02a214a41a38949051e24f23afc44f009200c404b869b0e6a1d7c21c80490062025c34d873508ae29fe88e84cd1a791d7e9008d3a889f0af41f680490062113c114822b237e3a946ac444f812e1a8434f869b0dd61b1439a91bf089a349c3af844f14fe0e846de4a7f9a4e024c14b825b1d56055c8c8475f88ae13446de43998efe475c86a83990e6e) (ReplayFast.packedGroup 6 0x4ce8df8d06809701441468229009604cc104827115220e647528f2b0336108c10f82dd065633b473a81511fae036434c80451bce2df40614209845209c4104828d1d4a34a416e8517199a053c7a24209824a3492099c13303f345a473a413380a2018416f804b041a08a413891851e2a04cc0bccf1502ae46fc0cd82dd043e333419580d9029e04bc7288f448267083401890ff0e6a1a6c3898f45078613740e182c904123c04916404b80a209c43bb8051051a012c0bc8a910732356c11487770ade3c1c8ee8223002e334c1958ddf029a055c7a286990d36379c39a8133081a11520bcc2290eee0a3467f81250a2e341c7a2856f23ba053c6614125809a00c487f877f0e6a3c9439b404b895201440258a911cea1a6c39a8a711509012e1e9877701520a34018808d075a2b0456284a91a0e10e45bd90ff0e6a1cec39987370d361c4c3b986951e8a0f0c1e084e309be117478b804b024a12943aa41258872156c3ae86e10a322a342cf837f04cd01460188093019a0144092817917122ea43bb8bb703f2025c34c8de9056e3f945eb42b7824a05e45c48031012603340288777176e15e40fcc20d175208a415d82b705ba0e8c5cc8fe317ad05e60928051012603340bc804703f20dd47eb8e9d0eee0a340188ad315ae348c36486e286eb049404980cd00a205e40fc85790062011c74e869d0d2a01bc0f4868909ba1ddc1468af715f615643648b3283f31ddc11481f9041a0aec15b85bd074e3cac0cd8573043e199419e8343038614ec29c89011206239c47f866b02e505e663f83750d0205e4340857987fe1bea0bcc20d18fe08a415d82b707460dd2092c05101260334018812502f21a0c3bb828d006208a42bc820d05760adc86e87350e260f0c26e84e30af6070c1aa88e5120223442a281cf1c82249a2bccba10963456c86e4179824a014404980cd00622e040bc80970d361cd45388b9082f31ddc5c1820d170208a436d82b6824b00c40928683024a10ec3bb805101260334018822902f2083415d85bd21ba0b1c39a873b0e661cdc14e87130ee637a434a83c31d1e15e42278ae282f31ddc0238fd702f10a7621d87350e661cdc34d8de90d2a3d1479f81771fb505e621d8ac1158a2dc2092c051012603341468031024a074c04b869b0a2e1cd414e812502f2083401880970d361cd484a84dd03a60a34258870b14e21d6a385c0970d361cd42de845909a21d12258cb3d190905e601880970d361cd43bb916d18ed0496114812502f2083415b84b10db7066c10f91f109ba19fe19e81c2896331f416e877f029e31aa092c2290eee049410682bb056e0e8e1068f2b0336108c10f833d0386070429d9076824b31dc2548a911921014612d8051024a0e8c5c48bd7175211040298fe71c010e8e1d1825b2222348c2208b12874731fc1bad06119490496028825b024a0dd486e90830e6a014c34d8e75174d0dd65c3843517020a860468a7a824b096c8648051051a00c409281d3012e1a6c28b8735053b31f45388cac824b096c8648051051a04945488273073232aa092d0c9051a321c63e8125073105e63bb8c7720c2322a028c05117c201441ff8093019a2dac0bc41f98eee011c7eb8d0082f31a0465a909304de32cc334915880a30ffc12d8093019a00c4150877702f207e410688cd04b60a3402888fc83f32e840b08b0482f31ddc5c18b91041a23f42de829d171e19fc46c4051854a43748418b0511e21cd40288375061a1a6c0fc80950db605e438583a285430ffc04980cd0542236414e88fc854323f4150820d0452096c86485bd054a23c425888990e6a43fc22c84d119812266018869b0e263d141e181790306137445d889903860c74613c101024512c62de90c9190e049464242a184b643243bb8c9311fa12c4150867f887219fa479c65311e619cc33a89149847308c6d983ef17cd308e1f683f317bd307616582cd044d306632183668e5f0c54884467f8caa156c11480310996305c39a873b0e261dcc39783c31e3215ec12d867f072e0ada60bc4cb08a1302628f903b0892253c39c855508fe140c3118ecd1811302e1398235057130267238fee980308d47834bef89522e1a5f2c09708762f6e34d873501151ade35b86a0979b005c00880829797016c1f34bc98bae19425e1c34904492ef628e8fc69777082c7934bb3808e41ba5bec157025d12c61468c91073212c25bdc08d098b131487f4b71a1ba1ccc39b8de90d2a3a3a5b5c25b088a2c4e0188b1296971a4c3538e8e967b16f439c4b338b7a1ce43718d54962739ac79a86a70d361c4c04a80e907812c1621d90dd20ce02c256cc03103a62a163bb8d6e94ef1ddc6af4a6f84660aea371c0310dc51e761ff88fc824b1954092475b80622e443a290950b36025c26e85170e7232b23a2c1d319811ce61ff8fd28ab300c474e877715ee2bec2ac8d608df7091c46c46e388823842369ce9d1df23f6a364c5591d391a0e21d905a8ab3111c02386990d3a37a434a80ad1c02156403646818eee323232ecf9d028d168e85184548ac3100c8b04125a1fe10e4092455981f20df413286e28a2f00c453b44b1991612a6224851f2355128e03083e2889f1824305859e887b0b7c59c42c5844e3afc77642bd89ba157a0e9c43920b5065e0f482d10385058e0268031011a0eb406c814f012a)) (q (ReplayFast.packedGroup 6 0x195462549999e6626624d2c431206d26666ce88ff1a5a315c4bac3ef20c123fe0648be091e334bc7eb8c5891cf093c90548e59e5241ca46ccf33183d234e1d9803d1cfd233611c920c91770534902489989a2115a405c03d080e40840414791901606cc4094777805a00cc612407380e63f7a3b3c7671c1d1b5601b86d48ebb09c47d0474b807614b237ac6b90e96131a344c413098d197e71a83668193102c13880c900aa37f405f84230a290b060d982c08a2b08d411044d59cc6025a22ecbab029a2e6a1d1c5110745049e093800a82330b448ca405180a2135408c82190b7e00c422e80970d321a7438d8715078613743418d2d081615446e18511217236b426782390eb9117610c85bf0452117469681511cea393434c84dd0e36164420585511b86144485c8dad2132370472284cf096319544fe445d89623ddc21d8229006215a422e84dd078639343888149245a37a485385151d8511766818229043216fc2c88faf0816155c31186f50eee39340da81b112f50c6e4ba81b313310afe12582be839b06cc4694119823232048de8cae834b10d484b41199cea3202028c11917c207340188051012e1a7438a83c321ae0dd41d6828d03490736657811980a21a0c0288118834b17b404b869d0d2a073434c411980621a2404b40518232135402885bf051a0dd45f0831b029e33bc0a48b4504522b6c0188569215647742c98dc109ba111c0d283c2863700c41d6831a8233135402882290126033422e82290b7e10ec1ba8031075a0a3432f83c30782137408c8faf0eef0524855922c88bb00c422e85690292053c5cd8ec3214e096c0ab8b04857f16fc10684ff057e4842028cb8b045200c464081511cea0144726869d191e1a5435981b524251a2634d8735197610dc60b44d586ea36fc34484d506ea12c469a46d3866a454a26ac37509aa32c2345c335028d13561ba8c8309aa39d434d873508a6134465f468986ea1a2c3698bad1cea1a6c39a868917c51b4e3458375008e3f5c69a468b86ea320c73a869b0e6a45b465841cd811a1b4c02390cf0626079c0d481cc863739343c88119812a1a7434a86990bda0234023831b1fb6079c0d88118834b011c01883ad011a1c64389869716963f6c86781a501c61a2a08cc11903991d7620089a48df716fc37d475b89962fb23aac2390b291d1626e8f108d0700c434144d5887210d465e9099195107360e684d520e91c2e0cf82268df713747d746e389a23732370c40307c51b6e13791ce8d9313445f64689a1f613445f8467f82f606145d9465f8e221c646f48697219e413479a45798b7e3e0a1ccd0fd096e411a1bac04b0cfe0dd42bc804b0cfe0dd4025867f0cbe0e6401887771a0e074c680467f8cfe012c1cc8a9317751a06309860f0aa919fe33f85798eee357c1cc8031012e1a6c39a868909ba012c10c823514e215e42de8f07181641b400b8011059a067c1d38b968cff0e64018877718ee1a0c680457987322b62296c2c9059a07021bac20b1bea03245dd853b06e90e66025839900aa03241148dff04e2108c05d8ec30442088c008833102e2040478f43a38ade384a1ccc3a3073214b22acc46b08d10e660258399177514b61d18c811a5a00c40258bbb09ba0f0c28bc7150e6e437228ac1570947096c05843a38462145402583a302a2128c6af43a38462323473a869b0e6a43fc1d145158462340a251c03108bb025422dc69b239110362de827305750e8e6468c9121aa4264645437584e229ba104cdd50575081619a8ec3043e10a48a8419785922b9a099c0970d361cd434c8de908761b4c79f817f21f501460188151022a39d4726869d09ba1a543598071032e484a025c05100962f82028c13300a208141068031012e1a74359869504121a22102c04b14ed01460998777009601441ba81e9041a081410b827107463c5422d43a395fa2be404681571e0233540a684a71d290dd6025813306ea29da1ccc4dd23e10dd6114803102a2393404a84dd0d3a070c34a86b32429099e225819b05ba474410f8171021a128c6e985330a5a19fc15c41638e361a62099c2672126099c0d18051009604cc69181631a62013456b8ad3051a00c404683ad0d12435c04b84e309be1a8434c869d0ed21c6c534869522aa1174782806d0a2a0c4c0fb8d330dae1d64322868e84cf012c3bb8d0082c72b5c1188d01212609c416e8d3102c6331a099c04b00a204cc2548d308267110c09941f984e23c52099c0310266025c35087731a66156c03081130a22445a099c22904623404138819b043e0b7478a832b198e055c0a791828097014402581f902660dd43bb82670062025c34d873514e2424c5df437584ce00c404b869b0e6a29c40e98bf28267012c09990930eee2e82099c04b02660142133c22904ce0dd47528231045202345da856f086a47745ca814d1e150dd6133922922bd099e1188ba1212604ca0fcc1f900a2012c2548133975e10e4018877708aa2e8439a869b04e20b7404a814f1725012e02587770062074c14680970a2e04cc1ba869b0e6a29c41338d5c841313741044375826600c40258097051a074c28b877719fe424c69442b780be30fa133d09509ba083401880970d3a1acc34a820982a2484c0bcc2d11e3904ce018804b012e1a6c39a916d00a2012c01881d30eee04cc138823302f1) (ReplayFast.packedGroup 6 0x1ab46f4869b0dd61ccc04c8297030e115a542c0b514ca297c21d8a85016237a43998ac308ad03062268ddf1d4e030256ec42d09fa163a55fc229125528fe121892b859a0b2c85745db886a3c2a05ac0b502760a3433f803900aa031474085da8cff090455e40b5848204ec14680b5157905d61f98702816b05d417282f102760a3405a821d0cfe0bcc0248acb16522bb451f822d03de048c08a892a8a8708f455e40b5807e19fc16682c9059e094c0e481c10a7a150c05a8021076a0f7442a40b5807e094c16580b5155f028c20e8ee8816b04ec14682cd059602d233fc13b051a19fc1208aaf00aa2af617882ef059a0b2c10f82250ade0a2a52dca5b03de2c0a521ca4303de2bca557c67f059a0b2c70e80b5843e02d40694175859a0b2c858413b962e04ec0ba8adc8cff0ecc0208e7e82eb05d45574125849200fc0924175957e05d473a445b8e6a42b4399417582ea2afc0a6911888530fb4028429d887600941f8829d08b6114c33f8f4482eb0bbc16682f305960b3c55e8175028e10a411a822495ef380412d824d043d2afe5448abf15ee29dc55e4af782a62af216ac3f105a92b1e39991349587134454c4abf82b210ec16682cb046a087c12d80b1157737a42e84a8582c2297a53bc2ef05e60b2c1678a6f82ea04fa4ccc2cd059608e4857474b84661d2a4b9c25b1d3d22ee16682c92061224e1f980508e97082c3a5413b82762b721eec3dd147e0fc458e43dd87e638ca09dcb1705de0bcc1ee81710276031c79d8e3b1126056c55f80db1575224e71d8a7701920b941798123022a224a09dc2ef05e605c406482cd059e2af409d897314ee22ec1da8061004600824b9c2cd0596266209dc15b059a0b2c53d8a6f0bb20bbc09d8f1504f6199454a8a990caa25ca53dc14d24063d1245dc8bb146529de0648a5b01b6290a2d8c27b089a158c2dd85b094df29e406d8a95133309ec74f49758906125a1eecb17059a0f72469c05511a50b6e16d832c91e33f3c024474d829a33a235bd07f1aad099e11886b720f9000e00180092181062e1f983748277062c71d404b8096036c09d8949189d062e1538f148097012c09d91cb00c2112c21c855b07f60f9428884cd226a1cec3b988f0827703245f08c570276036c6d6413b88860184225804b07f60f942888e750d3e1b14350877302a204542ad859f0b42096c78a8157031a062c33a8dc28097099c06d804b0872032409d8b751cea1a6c39a874c8277252409d80c900c210e42ad84550e761dcc0898511222e2dfa09dc43907d6133490080c900c2112c1f285110275012e133843901b625d40258c411cea1a6c39a88991b35012e06483f30096313a4bac8ff0872156c4a4897508aa1cec3b9843900c2044c2888a6f0b3d25d6030844b08720fac1f28511099a4804537913e91ff0fcc21c84550e761dcc064804b0ab60184089851111e3167c3bbc65518c5099e62b82671b3a05442ad8d5f09ce08c43c7426798ae036c1338e7504e21a6416e8de70262339a133c247041a09c41338f148da700940e946879efa2fa2296c3ed06e90a865388dcc82f308c40e9414f94e2318a092c20d0a5903de235911e81b73ccc0928c57024a23fc07b80db024a03241f7804d00963df447840f781b6049406480f720fe2f3a07bc14f02a20454150812501b639d434e86b301ee14146ce40f787d600946ce820d00860f3c235817901ed0a86830814f81b6049483f8d18824b04940a780c916f1053e0a782a1009a0fb453b42a1983604960a780db024a10fc1f682a10192012c7be8bac824b0fb4092414f829e036c34380c920fe2dca343c68701b60fc483f8a848d0f053c06d907f1829053e0a78a91087e032456c8e74829f036c064814f20fe2e920a7c0db20fe1dfc0a7827105ba33120f3c505080a155a06dc0c901b6079c3438d01176e25d46144687887e03241f6868716de304402690730d2a1cdc44c8c308d0f1b4c01883ed0192012c21f8ba11a0a1a1c91341e781b60eec4cc877703ce036c0648b79009a0fb421f90730d2a1cdc44c8c628eef306c0f3c0db03ce1b4e046843f14f5079e06d81e701922eaa0f3c3ed0192012c01b81e71a6a1a1e02683af045202343ae920b032a3324916868683cf013404683ed006e0ebc86b80971cc21a6434e86950e2a0f0c0d4c1a903cd036e3bb80db1abe0324369843f17422dbc0168151012a1a6c39a8899177d1b4e1f8804d0da629dc60846d395220fc421f83af158e2b0c39f822915b634145bd877f094205240a782710da6330a56dca931f723dc239fc02520b5036e3bb8adb01b61bd439f8c1b04622b9a343c0d90d0d2b9e7c48d348e7f1bd460d83f1005210fc82d46f587e2013453b40db9a5a036c62b43dd84e208d419a821e834f056c09884a70de9036e3bb8adb1f12036c1188dbe81b70544014809b0d3a1acc1d7808d009a1a6408a869500d6069c06d83dd0d421dcc6df808d087e0ebc534855b1bc61e3c22785e70c5206cc270868f01ee1cfc2384adb8eee23fc7c480c916f203245f48231175610fc0a8809915b31a6c39a889917d92a4e21684051fe51dde3bb8a93009a26641f88ad9182a045403686950e6e29c46254ad99522346a549c43f01922f3c5d28b731cea1a6c39a889917a92a461f89060950b01348308c4314ef41cc83190fe94df))) (q (q (ReplayFast.packedGroup 6 0x285202fc19f00be04f2499c933126a255c260895c926b12e425b8958926724d449984b5126d03de1f580f6965303145944cbd80a62aea659c3ed0d810dfe21d83ad034e19541bf4cb184ae0712352c4450d4932967238dec8f3f014c220879e992300e406280a2991b05845954103889a01547818083010a0cb4081918e98d710ec38887151bd21c6c39b904721fa12dc2294c6584e63b92557c23d155d18ee31d866298b307641454c558c0a072259ec44d1c192b1e2b4822280d700a4035494b8b921754287492da08e419c0d242b7818a0ada365c14d0d951e8e8608ac68d9739f434c8f628d83014c61641098e020422345c76d1bca43e2316c1570d1501ce03991348b3b013459e437f82b210ec06c814b099a04c473e86bf034e3f0435e86c10c5a0dfc2ce86ab031a426c7ee81170d961e8a494c92901d224b2494c92901d6252a628c4e704cd313621d808d1e1530fe00d814689b3408426c8623218930f6044808500b2408213bc41d04ed0a261448dde987712b42558f1a88c7118c2308144951f06cc5474c37839e0a3c7164c3586760b12617c05b07fa00f47b78085090e14bc5e54c2d9fda45b260bc3af009a0fc48f44abb95763f725f9c02903de380a5ebc03d07fa016c0434b9582b62e524f2c67313c90ade167903e8403080415b4193875e064a346c27f0d1922ee2238e7286f7010c45d410986f60422594c8d32165044e030811295ab15bc594424b8496484237bc0b515a902be22080ae8c0f181c37b4bbf81223d625dbc443227d2ed6007901a976718ec2154ba98d4e1a6c7e446a582c21a921cccde90e360e620d4c1a900dd2e8621d804720d244023cfc5b30b5a096c288879e8e7313740f487389733096c7a14b95826213340a581151da929a61d78a688d070fb43414a39806228e25c9c4071f4d2e1e8ea9139082e3d6a5c1c0c51dd52df602d8a7c96f710247504b7590a6031470f4b73805207bc0374b71808204ea5b7c3f91f4d2dae063804896bf07bc8684b598a0a11ea13bc56d1ec1082612d8eb880bb3a4c02e827b0b7a09dc1044b4b80561a5438a8f79219d04ce012813296931c24006813a967b10d41f8907096773f7c72f8e90966716b47238ef089f313e47bd4b2f88e60f2a595c44720812ca611a91dc962708ec7734b0586820892581cb4903890e4e2d483930cc92c06007801501092bf600b801101092bee7c58fc895cb08ac1178d6495a32b446d149e58cd619c44f24adf8e4e1e32568c231045e3502561cda3186608b461246c382a21b0c73a4ab98092033a55bc05b07ca14bc0424ab182b2411a54ec0c900a12a3e33c817283f70b4c36e81fa8207040408180bc950b159426d4631891a42ea233c2851e810cb605f839101790426318832c81c3119c08480e08e0f011c3834a79816a2c8253bd07923a529d6328836694d7018422583e494cb10ec79a4a5b87e639a488041cd839a237252bc24b041a13fc0e1455587fe147c2aa4a4387e643fc8338f4c84d711bc13542cf859a0b3c1da917c94730fb45264895947e2d62429c0c9009104ee216813a8dcf10147d34181880a0f3209dc4fd07f60f3205ac2f105ca0bcc09d828d016a28fc0c0804910a62b7c59483b311a6035452b86e71cfe010c580821d024607bc44a46e7947e214c0c0813b051a012459488d314ae2b7c373806115222cea429c6e702760a3451f818100920b34164822f10a628e44698aed0076290c35087690426071c26e8fdf0dd22caa521c1811472214c09d828d147e01244698aed2462109456586e7045e026485b8149156e2ae251cc13b0dce08bc51c8f0d0e6928e689d80b502760a3406a86e7045e28fc0c0804907d628e41da80612112112c1f28e7f04b6144401180970d421bac3b98295151a1ba452d8043165528e651c920115a1214e09d86e71f921a6c39a8a6510a628e63be92011471214e4298181016a04ec1468a6501aa42240d186e71f921a84375822f15a2290c14d83a1167d29960c086e90dce04ec1468a3f030201244698acb1f921a6c39a8b2b08722264597485382761b9c7e486a10dd608bc1468a3f0302012412d885311a62b2c8f28b2e90a704ec373825b1c3207bc52846e782760a3451f8181009202d45478a7514ee2a544698a3314ca096c5428a9d14d600a40f78295229a1b9c53c872d00c2112c1fd885315192a7609d80b5147e0a340c0804914ea234c06a823b151e2a1451982cd0592237c54e8ab114d6010c0e44ab1851a0bc417281a303de08744654a9d8a0a14f48d48a6a950b0b341648229045a29ac0218505039129960c080b502760a3451f804914ea234c05a813b051a060453280d51466422416a8a7894ef0604374c2cd059641520c0c0b502760b34165818104b61ba452f82631d3e2a52374ca3f02761ba454f8ab1045e2a1439a869b013242dc0a48a7715392a163749201153d1ba60c0825b02760b3416582631d3e2d7a0c0c13b051a2af41148a8503022a7c21d8ab30dd2115a559c7350e661a6c6f48eca8dd306042658ae483032b0c57d813b051a2af41148a850302115c89a843515662aac57e8fd90dd12bf61468abd04520a5411d8aa303de426451b4afba2b62a12561c13b051a2af41148a850302134455a418188762b0c76580b10d421a6c3758735052e060422b4ac38d4e) (ReplayFast.packedGroup 6 0x6f401181bf025201d416481dd070a102c24a8615187907760de81a30252019c03a835106a60d540ee40bb819202ec1d441dd9146227c45a88ab116622b4450828f039e19dc0fa41bd863a38d4011419982f63ada0cbc4ff0b8105ee1c282a30751050e1c282a5075104a60de802280ef34943a68c4e80eb008c1a88353067a0c7471a81bf00ea07fc0534075863a008c71a81bd0926122c091807700ea04a41a981430ef238d41d483870a0a03cc499414380460c7471a81bd0926048c03b8075025213fc3c941298c1e0e9c15181970a56388a079c89d188902969168c0d0296306a03bc1bf037a183c1a8833d010a078475b4023814a124405290e106a20c7401183a7024601dc105848f032e184c2a9407780760662011c35306a202948708077013e050c19e831d0592008c07981290f0e25143a04129814a438418e803b024503ce03b812880470d4c1a880a521c201dc04f8c391516029430290e108d60d441a9833d063a043c16882c91d6e2c4c1c281e303c223e487584230ae215cc0cb8bfb18c217740ec846308be3a1c60683e90046036462780f31d2237a4358409f807e027a094c35111c223741aa88e3067a1e2a03bc0a521c20c7488d812300ee3a1a084cc5f188a139c61540a5825225641a88353063a04240528123126a04f4622820303ba0d4c1a88109063a048c09e8129126a311460d8959120a23040bd88ae83bb0b6c1a9835102120c74091813d02522a2c4ac814305920e1c0ee8c3912d6231a16dc35306a2042418e8123025224d4052895911ba04f4622820389ce23bc61541dd86a60cf418e82030192003c0b640a5821204a40a1835106a60cf462f809f0b86029209ec039013d0426084831d024601d403b911b0252050c62f835106a6029c20e8419067a3a1c111822505b2006c2e381dc82130c740918077223604242fc8e8705b1042618e812300ce24d488d8959067a0d542a9855703c60ad43bc82db021211c418a813d1416277451385e9127d0c562ef8315130e25fc30d861922ae468a18ac5df062a18743c2874f065e27244e0861b234511c65068a25131a273c2f1832e821315ec0848a05132a2744507828f077a35d2084c5e108e2262c4c089970c3204243c144718bc206c418a872f0c3a271c4e183bd08e10cbe0e7828f1c810b6e1a88353067a0d541d483870ef224e416d832f097226d2197c5e1065e186430e8315131619ac4bc432f8f0a1d3c2f0832f135e266c4d8866b23450cbe3c187010bc20cbc4d4899f137e0ef4846814b1a350cbe3c2874f0f061c04313866b0c8a0ea44d08387065e1222313d1a32116189c4d042db937226b44ce89b712ee259c4dd412992b2050c1a88353067a0d5418e896902520b6c88d89350aae0ad43cc489d82a2346a3ccc7791272024c0a88d1b0f27035442980d085b725644b4812902860c7488d812300ee024c2ab82b511aa3a1c46340bb870e0e1405d420386a20b241d382db05b2171c1018c3c825325a41a8833d06aa04a447088dd11c61e2e46d8677117e455c2cc474196263adc3a08e868f0f2c6c46a8b131d6e1d062b7838503b223e414542db841623b2094c95902860d4419e87870e8208c409483cf137a353c5dd88e882530cf43c382db12d20d4c1aa831d001e04fc49a8ce3118a04a46d347419b460f3c1e485c380223bd216dc78712d2050c19e8355063a0e1c16d89351b450b6e11882db0af6249c48489230bc211c483d831507520acc46844718f161e143ab874109da170c23842db9222246c48388eb05b624723c3c96912b20d4c19e8355120a22a444e8a290af6246c48388eb05b719dc2ef862b23461e643c987870e020b6c87b4a298286054469a49bd9b4608bc6ba496991d217e44ac831d05b200ec4b480791d0d25a62fc835112d125ae10788ec92d30c7447782d8928b2d6c1178a8a9203019c09148d59b1a08c47438d46918f2b9462f822d185522fe47188d511c2177c8d1489d921224741de8900891325ac335896883bb0e140ee41ff883a2c4a0ccc1ff0331050e1a9835111d222740a18488913b00e473b4143863a0d5419e835306a222fc5b18143070e065c2e3904b05b112261a988bf126e2854244889d06aa0d442c882b5063a231a244c35506a222fc49b88e923ee164418e85bf1f1a0ea41c38385128a102c91688ef21c212224a2c0d100ea030a477c21311db3b8453e44c18c2a1302474c31d0245231e1d48385239d22fe1aa8351128a164419e82a5158d04a645f88c7025222b433b88b4918f23bc33b88e8917f22fc33b88c6918b22cc47681291189251e20c84270b2d251618e894385ea0ea21bcc3f3244d0cbe1bc832e9283107c8b948ab9156178c45940bb80aa02ea49fc1090f26468a49cc9451282251c49f89431272259e2f4866b02121e0c8cf44b992ce12e44de472f851e1cba487cadf07e92276456889d097222da464cd1b099a3672244cc63188a315c26084cb0912241245ec03f155d1306260890f119212d445e490f896e12e44874a15870e05c20f0c38503c2065a0ccc1990389256618e840b02451cbe0e7872e9217036c5d344c1922e242c26088be92af08cc75b416d870e05b249bc6110712065a30dc6710cee28a20fac3150c3607d20f1c3850c26078c0cb416d94de05b249ace6d024504f65138a250cda)) (q (ReplayFast.packedGroup 6 0x90415a88d501a223442d480c091ab45741c482b507520bac1ab833f11aa378246dd22d11b6305246ec5ef03f706cc0fd48db8296301a46ac5a90c7a05c40a2801b1d3d234612185c086e70dcc0e7830d1ff516b62b185b90b591a363468b9681df185407748c5806244a2460c43b09a922fe32384f6916f286450d867913c122d67318fc8916710dc26588af9cc644a2456c5b921011be66f4855b0df2002470348ab8c2a184c1f048a99442288c33c89e691472c140534385870a089a16bc2d718fd1e1e213841904b21ac63c1859485af1ac43c383b318f60b5c63b803707861c5439b83b5240e31f2450c78304b2251a358c787076631ec16b8c77006e0ed463e8aa1153e13742738c8318fe10d43c1894704b208a482d8bf485af228416b8bf5047a228c20c801f0026028c35881c49147007c00982491e45227e213801f05b70d1c11242d785ae05cc4518c7885af007c009889f05b60b5c0e3489f87720edc5508a9f113d22963c18255128d228e1d98c7b0f0e014216dc3b318f60ed463e81e904260b6c5c048a187720edc5508a9f0a06227e32385dc8f3311dc2818c548f17162c4244787876631ec1da8c7d07da31fa3c1c64d0c9e3af23b8c19f04fa40f23b5c245086215a42cb8fd1069e412a3b1c153205d1d3632a8f190b4a104c28884c308f22f2a3a5c219046e1032351c22f1fbe1d8c3b58de90d46381c00091288e83016c20180868e6307bc7ae472d87e23e4a380c43b07e6436a37bc569086210aa09bc16521f2129c09b46e99f0243e236ac505080a39ba358c21301a51996110822303420cdc7bd417382e608bc69a46478ae60cdc5894173845605cc27f8d0286db47f44a941738456340c114822b0ad2024c1468e250336412c284922d02aa191c0e181c900760db41a181730cc919fe33f895f0cea256a33fc6730cfa2572332c093051a0354458417381260e942a380d5114a22dc453817311650db62c8836d0642050a323c093045208bc284815520960cdc2b48e25071648b41468349067a16447bb80d5115e22d445385e70526227c2dc85470cca22cc45b83110c8d19161f9804716961aa487646278092034a30ec569209610c47e884ff069e165a27ccddd09f2447a2efc0310bbd0cb619681708b6716cc31e8f7a8a4b019429283e48c37096c30cc2452079177e7a490c28bb30f0c26e82451efd173683392088b8710c4134c245192107c60018fde83d7090470e40ada29e420c22a908503d607c43998de9015a0df407c826880bb113402e457f841a11ea2b8c56904a210c470f8eb32096389c153834f0b29158602691af00dd130685a80bc86ef424c69d4187830e3cbc1bb44b987222f7208ec0fb023912562fc831f05b111c631d8e450b29117e10c856087bb10ec21c8bfc859b0fbc02841ff8ab6111c39841f5814a22c20f0c0531db506f605a8b42834f19540d340f7a06603dc81a4125837a07d4092822903c217020facabf024906f64cc8125045217642e682cd05960b2410f82a514e9049644a80b5024a07d40ff81bd01b6117c5988041059d05ce3398172824b04940fa81ff019206f423880db16622c7457983dd0da911c60fa81bd03fe11c43b8448f889601844a9853307d104960fa81bd03fe049422f44898a5214ec5354471818e117e02586f683ff02d40fa81ff150208dc0fa845f016a07fc54080cb00720b341658ef5014507fe05a845f03ea07fc3a58af883ff06f40fa88950ab60b3416582c9005e08d410f82a503fd117e05a81bd03ea117c5568a491502111c11a82cd0596087c12d84639bb23a7222fc45f03ea08dc0fa82cd05963874153821e88bf02d40de81f5059a0b2c0928aad14922c8444a8af9088e011c2ad84e70afe1d8c6f48af6837b06f405a8b4c865f19ac427431584c6111c7af42db9e123be412e42d18b1619ac426420387e6453a001c4390ec61cb46f482631176381c05884bf000507fe60c8e8283eb06f451f85c083c31ba455e41bd8b7a06f40f086e90cfd078e21d8f5e83c31ba40f08a8114922ab474e80470d3237a422282cd059625cc70041e183c22a6452f8a330876011c0f18de90e66022a0f1c2cd0596078a0f0c1e11b222a9451e843b17b63a720f1c97321d9078616682cb1d3e096c0f08a3714ba10ec559808a83c33a740f086a10d321bac6f4829503d207bc5328aa706f62a8a0f0c3f3146906f60de803b04260b34164823b038106f62dc85bd037a19fc0dfc85311a629e20dec5bd21320b341658e9f0dd2096c0de8a891e121a6c39a81bf167e2aac21d808a837f10d434c869b1bd21cd46f8845709962ad20decb1115022cc457c8afb155904361ca810d1bc2175c24141998e1200341fd894f083a15b41e583cd08be3c6a05dc3f30056011c21d8455210642148a78733039e0c4c6f480bb186d04a68419085229a1ccc0e783131bd207dc05dc0ad0dae027e1be80f91c6d01d61f99084802b00544744059883a15cc7b0401583320052011c0311ca60f1a00ac1bd06a20cf40f0831d01760d4c1a881bd013e008c19e80a514de00540884023863a06f401181bf02520d441a9833d059201d4247819901760214580816d00b224dc0f183a7098230f20f1c3a903c30e1475b4199863a06640de41dd876e0ecc23b4199867a0d440cc4075863a06f41a8833d0332) (ReplayFast.packedGroup 6 0x221a0bbc3b314f205da0f6c88b0ce6221a0bbc177084e007c11c822482ef16fc20c83b70c72392c7d74079911619bc4444023876601e40bb8c4b00462f5420782370efe36820bbc2d7081e008c1da85db03da2fc469e817720c107b62ed840f0046186c03c801f00260ed40f685bf1b22308c06a87b10f6e08ac36b8549150635a20f6c5db0062008c30d842708320ed42c984dd03da1a7438a8c23078507b62ed81ed1b22109c30d84190b2613fc2ca8fc9160e2c243c141ed884e186c20c85950bb6103c0de862d07da014406d81ed0f0518b62ed840f003e1c441f7862c8e23008c5f3462d8eba01422edc2d70c3601e42138419003e0edc54c8a9b18ce23a4207802300f22dfc1f7802b05ae319c30d801f002616fc2dc8c6901aa317421f87b10f6e47ac2a4853b229a06c40e28c3085af1c4420780230766176c6908bd520c2103c01183b305ae176e38885db00460ed431647118bb6186c03c83b3003e004c625871109ba139c7918c308e230ecc03c8c4b081e008c5bf83ef0056176c30d801f07863c1c38a8737076601e4625840f00462dfc1f78c6921fe31722edc40f004601e41d985db189630845bf802b07de013438884dd11ca0f0a388c0790bb6103c6c8802316fe0ecc6258f53186201341f7802b0c36007c00981c503d201bc34a87370efa31722edcd910046186c03c822f0bb518b661183748bb703543d84023876a36e40118d388a2702342ed402380f2318c4a4861b00f2109c20c83b3076e31746d08b5516a22d5c5a9862d1b221b5c3d887930f06206c2ca894709ba008c2f4846d1c9616e429486251b92205428991b68c5b01e462e83b31b4234cc01880c9196a3f8c67980530882109400e81510c5a3f8236bcb53045608bc6b188bf1b8d186e30d807918c5186e477840f045228e46e1440f876a36e20a3c425028d0b5e5ea83f11b4108de1d9807918960544690407980f2370a0c1c34f044905fe16d81c082ef36f41f78bf082db407441f40798766369c03c8d91002605b44d280c704a240e41da8c2302ee05fc6568b9100560134472818282ff01e46c8816d2072094400989a5018e05dc1da8c23087608dc5ef802b03061c4438c87151bd21a5c39b8f3f1fb605fc880423780f236440b6903904a2004c4d280c702ee0ed461186c0830701e46c8816d207209441da8c23084e10640c14177876a308c213841917620b5c015817703073fa41e14177876a31ac695416d8766369c03c8d910832060c70d80cb02ee05b41da8c231b721b0465d418380f236441d9801f076a060c0658da718463d9c6e68d690ece373a0c1c07911d505de20c8013018e409a0b6c0791b2200641da8d2b02da321c8da80db1a7d05b61da8d2b00a6241c03c8d91084e007c11b822104b6420a03cc3b3076a0a340b680791a56348448381770b82012469e82d700a61c0c84191771a1105de1d980791a420ed46958435003e48243998de902ee321c0c185c31761060e1da80791a5610d41d98d2124121cdc34a890700560134702806f1a1207a436b417780a6186c876407991de0ed46dc816d02ee0a342e0859b07da10d490487330e361cec3758049084e106400f801300f2060c45182090452234414b825b1282144485c8cba8413106400980a306ae028203cc16d07da10640098079014602843db836306ba14ec2a485450f821ecc3dd87ad151e1efa03cc177051a0fb402480d304121d443fc821300f21f340be8189125a103c65f4751886a48243998de907da0a340248291052637c44078cbf04a6103e3818c9284130a340bb80490816034a0c1c83d0a7615242998545108a1fdc423884b081e1d420bbc0b5076a2d9445084dd1b7210d41f6803523d505b605a816d16ca1e1a0b6c28d084e0ecc1da890902da34ac6908d3d00920b5c029870321060824684416d921221541468427003e1ef4477804901a601f403d88030fa605b404e881705262c14424416d8832004c00e80a70fc605dc0c187ef10920cfc3a4816c92130ecc6d383b507da36e2483c3b3076a34ac1f68d2091d3164c2ca8f0f1c9507b6213841f11d1059e015914f03da07cc01587010786014c21d877d058e29dc84187330c161d4412f8de90ec2059c79f44bb89ba12ec8a74905841237c236bc01f002613fc658409f813e1b5c0fb49038456416a477c3b31b4d1ac62138419049e1ac2475cd910832004c81348e9a1a62d9a45fcb57076e22fc452475f9bd63a723a4c2eb1cad1b8602d86e08e1b011455d46dd8ad20cd41218c3f0449051e00e81410696051a2f8c335048642a22f5d06721fd0c56117831504c600043af44eb87f6253a169d22d18710ace19082b30ef104160cd823b231904061698101125e0d5c1a8810485a717c419289ab020224bc4c28313140614e40a1853113fe271450081b1186e1b7426986d9140e1d242f3857b09d507ee2f581af03f60b4a36ec35b06aa0416082895483f71b74386410581ce275a080c9fd03f6275c00a8101020a23a20fdc49103f523a647489f883f70c940fd8307130a240c1588e57223507ee0fd89ff0a72280a0fdc9f703f626142f8c547140507ee2f888eb00ce07ec0e88a010a62280a475c3250916048c4fc810113fa23a625b896e8e1b0a3c38648e3880e3a2a470d0e50131235618b907a8f9703b407487ca91a3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fc1ae82db0476071a16dc7bb0045071e011867b038e21c2168c3b3076a36520e3c079087e008c33d83b31a9e151c436882d03661ff20bfc07902fe071c1688547087e205c43c857b0ea10b4603c843f0766368c6a782db113e15ec16887fe85b70ecc6a78079087e1fc424a82d082ff109c00f801302fe109c00f8013038e150416d81c8838f008c33c8643054a109c00f82d7060a200a04ec427013a18ac0c1c363003e060a04ec1c70c56008c446867311220a9416b8427003e0274182c305044106be1dc83b3035e06c4419887d0c06143a182c427003e0e4c31f8224813b008c15282d700f2109c00f87c1013a0abc06885c106963eda0e3c62b0f0e0c141ae81c70bde20cc03c843f10fa0ecc40381b31a9d10fe1dc83b3087d071e276801f00260d742f781c6860b1e1c00f8013060a13b40e285ef8a8e2222276c53911110c16315807907720ecc44f8305087f17d428743058f0e21f440d8427003e20cc2f78305036a1bcc3ab8889044210fc44184d309d91e1e3158079084e007c2f986510c720d8c11247518766368a316c3b90766143c2a091fa8c570a9403c80230fb618ac3f287df0cf619d43f387e90be64242315c2a50fb6008c33e87de8c3719c444343858bee0772152c427003e186c11082a5070a0a8c3de461b870a0a9430d45a7855605ea050c4190026028415580a6870b0a942d3835706a20cfc1c283a9064618b21c2c427003e0e122d3c013003e0a9421384191146109c1d9801f044a0d0419a85a6854b109c20c801f00260a944518241054b1e1c1d98023084a00741528357067e0d640a288db0fce1f9433587e911a21d42152c79100f21e1c15280230c5620643d5881b0cd645bc40e47ab87661eca3c8c2a50032107c3c880bf01860e1c1d482ed05d20c843d547b386b603cc3ec47ab824a004c00c8b9701a91e461528425003a1e441ab833f028a03443a84787884e007c19281430f0e0ab41104787864a050c213801f0f0e0ea2315c3b3084e007c009862b16260cf48bd4791884e4712113c5a9044d1d763f387e50cee1f7a3a8c3b311b61eaa315cad115850a961568427003e0a94110417b82f608820f6c023084e007c110822502f616a41a183250b1901e60f6875100f2008c1dc83b70c560cfc4a384fb1c621632315c427003e090c112458d8b1a18ac43b866b10e918ae338867711211636446888f0cda21ca26ac33d044907b62c6812500f207b40f483b30b16161c26a835505a218aa3a8c58d024a183c3c187b30b1b109c20c858d04861652316c8310fa6039c3f145a791b61f8a2c6c1ed03d2163426a807906aa07b41d98817106206bc576862a8b1b0d6403c45898bfa11da197c7d301d6217a03cc24300f207b4011880d109204940f484270766007c26a8225065e21143a881b115e10cbe1dc83b70a72161c27d884b109a38c419744d5803e004c7ba443f87720ed42d38dda85a31e440d781b1105d05de41e81770a7e0b5a0bbc53b0a7218b203cc3b302ee01e458683b51ae22c2c2c68023084e106468582d1128e163c45088a5045216e46198d411af235cc017843f09a21352168c023076605dc03c8b0d076a35c4585858d03da0e5c0f483b71c960b4429d85391ae618b41f88bc1066e1622168c0230766103c43840798b1a0e5c0f681e902ee008c1dc83b3076e0e8414982d100f21d7427f84fb19fa38c40f78ba50b121fd6444867b10e1162627d84ff0026006429d8589010e0d9c18e82d88ebb0ecc565875080f30e841d98acb00f21d7440185390ea11fce3f988910cea21d23f9c67b0cde21da3d9c5390486251a3c5c7bb111a19f443a475d8ce61fe440e464b86be2f0a2c6c17700460ecc168878316160e8456542d1961a0e8456741ed85a207b4274c60f062328fc3c141ed85a21ecc80881ed09d20b443d9857500460ee41da858d024a16e46ed8311100a22042a488570f060ecc1da8615163e0f5c4344311862219cc43f88850bc2134c881458d884e10642c987f9110d07b627482d10046161c0f682d10b1a13ec21383b9003e0edc718822489d30b443d984e90046109c20c83b70fee1d743258ef30c220e9431985931256392a3aec4e90f160b463d984e900461d743f987f505ae16e4400919b05a12006011875d0fea1fcc40087f91007223c337888c90031ecc3ae802309d21fd440082d68ebb1ecc27480230fee1d7440188018b72466a168c84b109e0b4442447f98cf219cc448858b11151fd621384190a8e15042c744e989d21fbc12187f3884e10642ca853d128d1fbe213801f0f9b0d0c3cdc3590449192e21384190a8e15042c944e98766007c00984e9100604942c585870fe21ffc0e283550fe606d4315caf10f0513a60118807100616e427488050cd6457440444e99006201c2ba8427083214c429c88010b2e1ffc26985e709d21d5c3cd833f0fea18ac32547bb8cf219ec43947b3884e007c3d8c24304411e1e1c182268ebb201c33788088eab18443198ebc8ea3109c20c87830486165a38cc2b30642050c2db47118a82070236bc7f70cf22012316c83d10ae19e442c41778b7e008c21383b3083e05dc30890d3165a1954445461b85561ef22edc02507e23a7434d80ae881f36742688d1a85af22244438679109108de11b887082ef16fc213841902ee1d5211bc8890cee) (ReplayFast.packedGroup 6 0x28440d82b31c7a201a1d2c371014205fc15a83891bf623441d2881b0faa223443e831711aa17843c286f107aa375c41943d582fe2344213801f09a90e960bf837111a20e5e213801f074a08821c9c7dd077a1f821b8c12506e20eac086437186e2051c0928845077a0e4c41f4371824a051c1b8839700461e2c1d5c5fb0ea90e5e092886d077a21741c9c33d02190dc609280230f1619f43aa85fd0bf60e2a1a9c12506a5051e42a8125028e0e4c1b8835386a604321b8c147107a21441b88856872720f4428885b0cea008a0a3c393028e0e5c1c48dfb10aa04943aa85fd0be6127a1cbc39310a20ee41db885b10aa0494011867110ae183c2f985dd0c72109c00f879a8547029c3c94147828e05fa080c2a30201051e151814702fd0e4e05088588717218442b83bd10f50e1616485ff0bb90dc633e802282ff05fc01141ad87720ecc2c3850e82ff0dc40bf87b5070a1ee2096c12d109105fe0d685f30f720dc43da81ad0cea1ef40bf87c2870b19f43df43718fde06b21aec61b10e10d4e2f98754867f17f40ee433d8bfa1d5205fc4c1017d0ce61c5904a821b0434050884c81f7028407d8890835f068c0d7432f8bea18b2187c5690be10c36015910c84fb08f430e405f84fa017a184c03107850c1e2798fa8860b141477b42ef864a1de2143c42d20d50806143820080cb01948c342db88921492050c643014102be01280ae816702cc29042ad87da2a0a0f9c1f30c0d08263408c0883f710e444c4179805e05e20f6c4430949071e1d786fc835b1f04050c1ad0046028411b858d038e109c00f81fb03da0e3c11241fb8046028400f8013003200743df8677232506b60e380230142163411b8425003a0d5c468875d04120cfc0a280a4828f109c00f810185560882050c385020206b442a81c7064a03ec44587790c1e06f435881fb087e091c0a385f5084a0ee41db801d1c620d4c0a280a1014a1f8a0fdc22700f1073e177885c835b124c0e3848d0202007c00981ad10620d442a5853f038a12520d6c32f0203071c07d81cf035a07ec0808493091a1f5c075886483f70c943bc82b50a8a1eda0d6c1c7064a07ec2a281ac839f071c19283eb039e07ec0d6c539024a183c0e380fb00f2109c21281fd106a17dc0d641fb838e050c213801f0a2a1de20e7c3eb038e0c940a1853901f601e40e7846b077a07f4411877905660ab43ff81fb1025073e1f581c7064a050c29c80fb00f2073c24881fd103e1de415982ad0ff620440fdc30703f5073e0e38325028603ec2a381cf0fae1f243e28779060e07ec15687c6839f0c240e38325028614e407d85470a620b6c0e7887f10461de40fd82ad10250b6e4048779056a1eb20e7c30900d223740e781d11049071e08681c70046043416d42d182ca33220e4c539108a01e4248883f077a124c41e41c7909214e44228079070a20fc1de8545107903ee01186530b1a008c07d88890cda21c207dc5450a7203ec43e807910b20ef4431848510ea12d443540fb8a72008c336886d0a8a008c3368609002600641da81c710a2217424884850fa2151c43385310ffa021c07d886f00d20c4c1eb81d1226e29043b086570dfd071e011866d00f20ef442841ad9d7a0cf4320410d80460e5c08686530391062642c811d90c60ef443e410d80461e2c08684ed00461fd40868875021a2244298888310fa01e41dc83b70a8e15144038859077a218c24885f70faa38c40c4883b03a2182c1b882c309221f541878069090a21ac07d86b50239043601183b9076a19ec0d682d1021a1f7c3f987f50b560e4c29c886f0b9221b42a387fd061a07442a28851060a12443e8806911ba20b418f81c705b10436168810d067107f642d887f077a2192086c0230cf60ed43f987f510420434433854700461fd43fe830d039e0a4429885390a8a21bc4368851060a0f5c24885190fa21d8436f81fc86730b44011867b0fea20843f685470ffa0a4401187f50fe60ee41db85310a8a21bc428860b060a12442fb87d11c6203e4034883905860dca182c07900461fd442e853905df0ef4436422790f20ef442f41ad8292109c20c841f044e0b24168860f0bf206b475e82d786720292168c78b00450a961d983b70c0a11da113c0230cf61e2c1c2882d01da2172073c7cb1056039c3e741c98fe6213c426866d1085027604e8848836f0bbc6f641ad9d661252095c12b1de5060e213801f044d05fe3088633024a3af203cc079029210641d9801302fe01e40a48425003a427a0bfd17511b505de213801f06be08920a3c01f00261c440e4412d90e219f4443412b825621dc3398872825719f433a888e813b222c33a887080f318ac04e8427054a01e40c1884c80f30ecc03c817f1a9e0a94095843f108a04b43fb81b3036217ba096c547109104ae1d9802300f205fc6a782d10c860a943d483ab076a212c16b866b1b46213c0bb85350a9214f4423883d108a0f5c1ea83d90af615dc420880d021a0d741a581470fd620a441b8ce3036e06b4095812d1ea905de1528023109619ac42780790766190c16b8da30dae180c42281770a520c1442346038af606cc2f7c80d06ba20a2182c3eb054a01e41d983b7076a14441eb85531082252c333417f80460a940bf82db909619dc421417f82fe071e00f80130a72151c581417f854a212204ec62b013a)) (q (ReplayFast.packedGroup 6 0x306a094c02907e2019c09480cd054a145c15584dd0786346a155c5630b7e00a402683f10b2215e47a4879f0d2201bc0f482bb04f237b2094c5bf009a10d41f8827b089a16c482b851123a61c74390871f0e261a5c39b806f08a607a415c81290b2213741e1840f1a410a8e0f2807502da34941f880670546033415282390b7e00a41f88517055613741e18c1523921a6c44e8f44855700a48a688df03622462152cbf500a231ea151c16d025b04b469b423788aa06a601487350e661cdc3898695078606a41e042278996321a0f2cd2502da01d401481e483ef094414341e595ce0fc421a8d1b1a6a47ac0d7c4310df504a61c48dec824f3ccc0b6407580ea05b483f81af02da0a34692804d086a0fc41d7806715822b14608808d004a07940668c77015e176c34d82291e8a04a46838c65081a3c1c19a81e9032a332409390e2825306bc6088d25158a2b040b6828d03ca31dc012804d086a0fc409490fe83cb05b4692812d1a0e16f422683a314ed06be03a816d1a4a41fc0d74177816a05da0d7cac515820a3402683f10efa1ccc6f48f3318ee420c8238027013f29dc0ea83f1229a4214189809e81cb3e240b6407580ea079460a8cfd15922b340d7816d1a4a10d41f890d5149a1ccc39b8de90d2a3a3c8498c7b025a347a03ac1e5035e05b41468d25086a0fc411380db00a22fd404785a300ea03940fb422783ca340c113816d1a4a0ddc2969093183d089e0f281af02da0a34692857503bd07f606682be83ef01341f883af0efa29dc8a690850e6a0744189800b03ee135c34286d883cb34940b68d03041a346c1f88435005605120efc43507e247ac2d1920714ee453426985ed0e6e074434a907506260c320e7c029086a0fc40e44189899634820b6cd2502da06240e741dd8462416a0e7cd111a6a1df439a869b1e7a306a0d6c5051d0d062669281ad1a4a05b40138189229a07a45ac8d028393139c8f54147828e45320c4c43507e234d468d8d11005605d48a691eb148a340a0b6cd25031205b460d8d110e5a1b9c68141b782e629320b6c1891a4a0fc421a816c835f00940158c1482db346c60d8d11005605b20c4cd25031206b601491b11a21062613e8d0282ef004c0208277085e09ec2268176815b011c21d80290159060e1f991ea82ff15cc332417b848a0a1a0bbc42b085e01042028f611bba18f47fc416d82e6416a0b1c49f021a12720a3c1e9028b196c8f5412d81b63492095c0c912162eba08ec17321dd04363008ee28203419c64640fb82a213348ff40e7a0ba07ea053cea901a1028600981df03ca008204ec0131de22ecc6f0407d87e22fca03cc3fd12a5008e8e981631d3900660128560802701e400980190219007e21a81a520be0f7a00ec02b00e90066050801d0026007c446848d0031007e00e8617035a007c2a4853b054a004c403887d058220ca00fc617002608da00ec01d0026008c11b401d803a05fc213801f02020bba011c01d002605fc46882b50142008c29c85450311008e0508013084e10640d6888d0a9214ec2cb85c10b52008a03dcead02dd008e4038863104e206c0d785e30e5d007607d801380320074009807b0045004e1ad807d003a10640098023067a027430785f306b206f475e80a705921f8a03ec0190a8a01f400e817f0832004c011812b06b20ad4151407d80fa006400e80230256102c1ae407d80321514274801d067a008a03dc09d0a8a04aa00ec01900f6152c0bf807d023a007407382b10631039e313817e80f7007431980e700f618443198227003a47ec096811d084e0ee400f83b506e2153a096c3b907662ba208ec39700f700740bf807b055e17041a6818280f70074319807b01cf17cc328407b803a18443198227003205fc08e807b06c61f8c87a80e6823b04740bf801d0c4d0476011817f055604b200ec611062100660d6817f0142006407d810d05de0ad44444019803206b40bf8427003e0d8c00e832502f5007600c8363035a17cc2138419023a007431983530b26194200ec11d00320cfc00e411d80320d8c0d6860f06c206dc4958782803b03ec011814703fa073c33a835b02d900660de82d7004606b408e85f302ee183c0a3817f084a0ee400983b7003200742ee87550c7205140db81dd063e0d942a382af0c4e021c24881c8836f10fc1978247036d0c7e011809d03bb06b42f981470832004c1ac80a703ba0e4a16bc1ad09d204760d6860f02fe047407d810d05de06f415a86b08593109c20c841f05ad04760bb81ad028e05fc1dc83b7014203ec08682ef05560cbc1b5811d0bee38c20bbc1ad02fe109c00f831f02ee03ec08685a705dd05de0d6860f05920ee41db85f90bba18e40bb41c98392073c33a81fc8567054c7e741b7809205fc20c879301a63acc1298213071506b60db8023067a0acc0db80fb0bf6008c0d6853d070a04aa1c5c36123f50e161ac835523f50d760bf801300460cf415a80d511e2034a19ec35d11150ace159833f036e03ea159c1b701f6051c0db81fd0716109c00f82b30f9a05b2159c673004506de15981b7046d0c660968022844f0ee41db8384836f0c641598147036e0cf41134393814a0e4a18cc319036e0eaa1b8c5ab044108de11b80228633028444482b382fe04941b882b501420e941d5888d056620cc18c8778856704941d5817f11a2) (ReplayFast.packedGroup 6 0x2fa490087350d7201042178023016a059c5f5844d14a610141e680e50e2d059e39a8e5d045a413c7ef411b85aa2ee2037c3ed009a00ac2ce91d300de046c1e140a5804602946598166813f014c87f8733210637a404f904682cf0fb421a8167006e3ccc0e48cb68363372c06d8cb682cf3ccc64740a5814a166c0d8804907da2ee46a38167191d029602480a50363481c39a834f0e26470c5f4407d80fa008c0d89039185616fc7c68c45006e0fb40648bfb00a6086421a840b029e1cd439987130e360f0c3a283de836301f401181b116f20d347c48c44869b0d3c90341df84a207920d8c02303be414409ccbd107e204e40d841df8b7e0a3490383ed0aea1cd4389834d177200ac0ef434f809a0fb48a3434d806e0d161e184dd03650bee8d38b8a836710c42b48e0a8357146c54240a59ace351c1558c8e80fb029403e802303663e3462280b5081616e42b182fb00723e346ba8d4f193a00cc21885b904b23f3c4568da702a60d841ad83a119c6268c4e981ab1ed50afe2688da6836716e40d980d5036f31145bc840507e223f2097c1150b3901f6052807d1f1a311401180391f1a36946ba8d4f0b86327474886a70d7215a41228fcf1d5a0524671803302b203647b58ec1025d01f60528023036e2de46158c3907e201f434a8737029d06de01181b3a0a235d46a78bd107e201f434a8737036329c46d340a5804602940db81b11856481c61c803708160fb439a873b0e261bac1e185b9057e08a463183a113be0a6c1a881b313a90afe26e859118c60e844ef89a706aa06d44ea41b1857e481c01b81b085f711348698294857f102c05a83ed15fe0a543608c8e852b00e4062810284d346c461c420f89a235a20d8c43107da1cd438985d8814b00d401181b7041e0fb421a8269036230e415585a323d62fec26e80a50447134463140a58ad2102c61c8a8b016a090c16487712042318c1d080a51d86466c25840a588d602940aa892923c225320d8c0230362008c205822309a23642111c3ed04461b0464b4223818a23ea0d8c3ed086a0aac90491eb0e761bac26e80390862170c2b482451f9e165c1a782231976096c1d091e503620a62134c023036e318412381a50e6637a439a86b9007210c412c8fcf1922054c65c8cf700a61042123c4d11b9d083e6158d671a8e10c41558269191d06de01183ed240e1cd439b86b90d2a06dc8d38728836f30e46158e0516f1042e0cd810b1c56083c61e402380463492056c4090a0a44e410c8491064e091c770402385f6008c2de81b7015a102410c8681007a02d46008c0b002e0e9c346412b845231947838331002e0afa048c3370449008e17d81b720fe0a54048808d05f6008c0958c811a0641f434c869b1bd21cd48238d3714d212cc89a42a784320a9c136826f09b10bee17d8d10867f184c307855285f70a54048802d086a0bea19ec319095d004e00986f681ff004c07f432f80262cf218fc0131d5d0c6600986348623004c21540218026008217dc8af099634e214ac1b70046049c5d540578812141479b8213052a477c764913911da3ff420d841d068a0c741af80571ef619843204295881229f210dc03d0a0a157a103c1e9040e086c14a8f010f490b5e19a870b1e010b261988281044506de0db8d1a857f086478380110d1906de04883ed036e2a7405641b7812206dc1f68d1a836f10d40db82bf1a150b0612a9124857f05cc44e88e0836f00c40db8d108123024460d42a38e260c22105c24d027a082c45e83471ca907767c08f9081230a8c0f58090824f3e3469a4091824e0a8c056874b0121073e8498d02824f0a8c056809103ba349401c89a500a6346c69b8d3507da1d9c8418d0304b6273481440919a22024415f81ce812302440938d10857f02b401c82a31f1d0aee26e86cc8547008c15180cb17550ad6131908285633bf434642ab9d22419c90342a385463442152c3ed15e90a8e04880d3054a0a8c0e781dd1a4a3ab46648053075e10ec2b78241094e39c40a480d91eae340c0198bbf04b63f02151c2a50122320469b8d35024e10bc5bd8ec90546340a152cf8d00723f3c12c843101220a942b18d251a36320421a83ed006a11548f5873309ba37a42cb8df1069e096c56342a58122049a151c4dd04ef08b40f841dd81223202093d225024e34920e7c0911a4a346c6408d3507da014c381908322ee340a0b6cec909ba07c2094c39105f60a2a093cd1b190234dc2e68e9081233ccc04840e5802630ec13b842a812302440f580e50aea012468d40e5812207ac05685c310a63472056c0231755024601180c5175501d665285ac8047039403a802902da349421a83f10122049c01181dd0b360a341f88a6714c602b45fa40239a4a05b403a80e5024e11340948231004504a60488c1a804704a401141278122039403a8d25024e0fc40bc8c1a824f00a421a83f103ba307a048c16d024e16f40728075005234940e7824d0ec639c466480911ece31940ca8341181607a406c8c16839f073c68d41e5a36a003422680c70b7a0174051841d21a5049e072807502da3494093843507e2079487f87350e6637a438d90a51902023c82384bd038d079614683f115c22b8c0568c84825314448d540e59a6a03940b681e500ea34941f882a3025208a41528c1b00a2346a152c5b10a22474c38e869b1d3a))) (q (q (ReplayFast.packedGroup 6 0xa5c8c5866d0bce061a124c4cb18c504d625381350f2e1e02105c8991b21007e00f8d7500be007c1e980231a9e480c7e441e79522008a00fc05f003e082c44a8249080a2c6c64b81e71b19092602f820b07a609241358fc90d361cd413ed201004509ae7c68d648493007c02f820b112a1014124872d17d2294c0f38b8a849310146b28aff191e079e2b185b9152610b427e8add089a079a105c20b086a0f4c01184cd1a8e00bc111c15123fd083e2658d90841710d41e9820b005e22bc106c4cd0045082e21a83d3004600b410788ae83fb10d41f8802501c5079e18c83cd1ef600440d5414f8996312a00fc05f003e053c6ba8d4f045600bc46081dd8996369a0a7cf8d029e36346a38231005e2f946c841cd89a223020dbc151005a083c8ff414f825e053c7e481ad8d3237a41e98fe50045053e7c688c71ad2132c01688c0826700bc11588c080bf0f4c02f401f82662f1c0a78133003e225402984351772294c5e88be91f9200bc115842d09fa158c2dc86990b1e37a438d8e01208e096c87481ad07d60f241e685fd08e63dec0088639058906b621a8e65096e43f20d4cf7b152504ce0a783f1003e0f4c0d28d8d1aea0a1c1148132834b00941f8843522961df482d8733051e431a0a7c01f025e02a40678c5f0b7206da099c1330045007e0a783d3003e008c21a8bc7177200bc36488ae829f10d41e983f1028e007c099802501c608c46a3414787a6008a071c22f20b501fe03f8cb68017038c0054145835243fa09ccab1242e1a9a097c09301cb0f4c00f40ad815a381206fc05303b902b63498713068901be8498da480bb0fb41f88bd080af2734759401f80be01bc00f802300ba037c5bc821301ca1ccc02b85bd029e0fb462280ad03cd015e54580b501a2015c9038c4481cb3ffc5fd40df80be01bc00f805d00460fc40a78bfb0046014c150405d80be01bc00f805d007603241098f9b009206b4622405d80be01bc00f802305aa2de200fc01f236602d402e83eb07da0fc45e88213164e00fc75d827f0506408408290c480bb014c8bb9082803f46cc05a801f07d60fb41f88c9d164e0a545e8401f803e017406f821302710176849805d01bf3bec64e405d8aea10d40248b8b0056051a00fc02300ba46cc7dd859b03461b8c0298da307da43ec00f87350e661c4c6f48df103aa00d486c826b0785017605a805d1f7632da02ed1b31f76368c5ad807f16d6092402e407f8092368a037c05f004601bc03f80df197a2fea06fc0232366039405a81a501be04bc0a28d750363032c10541459d2237a439981fb1b4d04be09780de827310d40a240df8272014c04783ed0556088c9039083178e294c39a873304b609241068713038e37a438d847b1c4a128455890fd09ba140c76c8b9b08f20efc06f8558834b10d46d283ed039a2fac1098145806a0512072cc9d19720394097c21307da43fc39a8713057611ea072c3ed21fe1cdc34a82fa80ff01bc02f807f01ca1b9c62f40e580be01bc03f8c5f00be01bc03f8c6117f631141558c391eee07f203fd1b301ca008c0978dcb196e368c5f482ab1b1a032c03f8e1b0e6610746f48904825f3ddc09740e587e2019c011812f01ca32da097ce1f0ae2034a037c05f00de008c630812f0aea0d32097cc5f05ae317c266812f054d064e015921c80df46cc0d88575004601bc0c982d51c522f42037c1a31b4a13345ba8049034a2fac14687350e6601bc39b41b1a36609f40d88da280df1c4c38d869500dd0d360c98c450086141437a855f16f10b5e3738c44854f3ddc5bc42a581922faa150c7370d2a45c20d8c0a903620122134c44d063d091e1208c908107020c5e942238556156c21a83ed21fe1cec3b9844f0ece00ac163809e839b00d402983ed20e604543488399221d064e06d8048825f00ac097405f82fe017a053cee5044a0a0c13f81cc80fb0cd411a8ec3044a0a9c6fe405f848e01f402f843500462fec1348b790192214c61c8c45118e029c5458409016a11340648c3900aa008c11184570e761cf437586c70326081c745810f023e048480b80c102ae3014631419384461b9460640a7804631840648c39118e214c6228a8b0326133401e80b5203e102402a80c9226a01cc39d84dd0dd63cb420b841d040e3a2c08f812111f20b5c053420780aa081a0c9cc0d0446156c89a81930e6509a66158bfb04d231841f8856f029e01341f887330e6e1c6c34a91d316e6144474b8c3884d300a40258268848f01f402f8c5e839b40845e640a58196029209ecead18da214c66840a5849a054c09e4083993e03246bb405f804632f402f4081848e115a03fc3ed086a1b8c229405f814a008c1a6805f085e008c7648409223e01fc90087351d5a485c639407f8072031402a808280bf0a8401c80b5054a2c9c64e80c5019235d4116805f0482015406280391922237c20b80811d463b4c05f807f097214ec465831d03990d3601c8c8f018a01544298d4f085e1024764911f01073b44041852f0a7a121c48f88fd07ae2432150ccb7018a214c6d1842f08123b24768853d099a244a0bfccbd004505de3b1815301a638820b3c041085e10147b0817f223d046e7998b8e814b008c65e80a481cb03941f882a081cb014c8a340a5814a008c08d80e505aa294c5c58bd101b605dc5f540e580460b545e38b8b17a2) (ReplayFast.packedGroup 6 0x2b540468019049e0a1c00580e4811b002c6968d5f011a33ba072c0e5023204be2dd823923de319208ccc9b059a2e22072c1bd01bf16ec10c840b0d0209ca056c4fd085a2a4c20283cd001e00440d585fd1ef618e432e403382c20b4200cc00b003202b46ce40198016361401980930b72158c06f8caf01ca2f8406783ef1f2a357c27f823f209644947c185df00320a4c1a188f481cb002c0198d8501be32bc01685631eee357c1158fc91f7a1a6412d8de9028e014c0058f9119dd037e019800b017e33bc91690a10d32379c0988d2c81830154109803b04022e5a05fc563050a051a059cefd172d02b612182868067002c0568d8518ae00cc0bd8d9c8067002c7dd8d5f01662f8401985b90ac638141f786930d221c4c6f4871b1e9206cc6f8830b2172108412284dd09de13ec12d84790a220f1430c8ee50b5e11ac00d84691c6102ce0058039013e33bc06c80df02923f3a053c56304860cd405340ad8b72002c6c28c57195e3eec6af9051006636742e18be107de02b204fc039056502360178fe280fb034c7c7406f87423b1a02ece39209501360628e1c803f10c4648400b80ba007c28280e500de009402683f1003e0174021808d086a0ebc8a5877f08aa416c0f487350e6e08a40e28695032a002a037c05d0166039400f807d00de027c5f5818720fe2f1a04fc05d0166007c36a8a5314a23cdc12e406f803e017404f907f01ca007c059805d00de00b403e8beb0ab60fac2828fa7086a2f1c1179129115e3a0c35086eb0ee60a3a057c26111f2451204fc01f016628ec5c5407d8166007c02e806f07d63e9c5f4406fa22603941e98e750045017605980e5003e068c03e805d07e200940578b23164a02fc6d181fd025e027c03740bf836e01f402e80af01ca06946ba40af817e0394054842907e2007c0d18b19162a1a0c05780bb054502fe0d280e480bb01f405480b301ca2f4402e805101ca313401880b3086a2f1c07180c117d101f603e8c9d017e007c06d806e80fb02fc14680e507da0dd408c817901ca007c0d1807d214104661f680bf01ca0dd4059801f0d0e2e2a05fc0b301ca02fc08c812f9aea07f45e84119854a02fe05f807f0183007c0728509245902fe15080b301ca1dfc5e840b387a6008c00f80b320fe02fc00f80b301ca079c2968435005a39d47f186990d3637a439a8df11132096c16e8ce4817f007c059907f016603940f3852d019210d473a869b0e6a09aa059c0c107a6008c059843501ca007c01d821304f61414105821a81670f4c0bf843501ca079c13e83eb04f6007c282913908d6084c11780990d361cd422b869d0d661a84375812f07a6008c44c802d016602fc02a8ffd023231ca05fc505227211ac01d8e7b1fd633e2059c0230a0a3b2420b821322720dec65d8213067e00ec02a80bf064e39ec08f812109222ed40598553033a0284293427b84f603060bc80e48167405c05980c0854b15d4072843507da00c402480e3192d09ee072827b189a35d413d81e7086a039411780990d361cd422b8c4d03b909ee072843507a609ec0168023012a082e34d8735041509ee0f3843501ca08bc04c869b0e6a0a941f6801f07a6008c44c8ca3005a08bc04c869b0e6a115c34e86b30d421bac3b483eb042600ec02a8e7b054e3f7c26e8bb504f50a9e11780990d361cd444c8a3b1b550a9688a80e484fb08bc470421b9f8a02620f3c01f0436079c13e8da28543144c072429d8cfe254213ec01f0426007c01d80e503360ab213dc19b004109763238f7a83cf3ddc00f41b7803e092c52b81ad8692412a0c2c569028f090c761412b89ea0f22041c2a51971017e1ca8288803f007c02f407d87da10d434c869d0e361a5438a912b04ba43c47a5830903a20c4c26985ed20e9007e0a38e75003e0fb48de401f803e051c21a81b680db323c0648bb8803f01b40d68185003e01b401783d303ce008c7f18231080a06f40418f8d007a2d6c67a8059025601f20f3c06d028e00bc8008096835b0f4c14e8022830b01b4017812f035a03cc04a40839f122fa2036c06d07a6079a036c06d003e020c06d8185080a13f421683cd00222a4c2df80c9037a294c5f58fb9089a09ec19781ab0b6506160a3801f019210d45f48ad920f9020e03680831f1a2e2a041c147196e41f421a869b0e6a226465d406d805e007c21a8147010609f41f8804d193a036c6d285b10a2244ac38e87210e3e1a6c34b8737012a01b40c2845284fb09f40648bd084fb09f404181bd15522e146508273843216fc11c82731f42319415c801700220e0c346427d81b63272041c02f086a020c1f88da304620afc7324083851a020c83e869b0e6a10d444c827d01922f5213ec43504d72264651400b801601b200fc05f003e144c0bcc3d302a2008a00fc26b003e04bc61c401f84d6007c6c7826b1a8e09ac150827d02f200bc6c68405085a13f41e6801115262c5c5e38b1b1f720fc409784350efe416c1698229225905e60bc83f1178d0a861358d4704fa09ac1e980231f1a3634901907c84fb35d4135c05f04d63f2434d873507a609f2147cbed0b8219ec336829b1e26167a135cd4f00be0a3c1e98023152209ac5dc428f886a0f4c011827f899a071e01688ae830f156c117808d086a014c748826316761a9c356901315661a6c72e81c70dd6115c04c87590c5e)) (q (ReplayFast.packedGroup 6 0x341a063c4cb01f9020e0af84cb003205f406380830436082c6c7421b8032092c68a40838996086c1058082843710dc265802305462362063c4cb018e30cc6bc84310caa06b650e825908e1031e26581ad018e082e32a80fd943a09f4334838f22ba198c722839b072a276c31288b701fa25c2063c0c7189106b668f8c150caa10c41288471143905f626581ad0436195450e827d0cd20e3c8ae86631c8a0dbc1ca89db0c4a22dc4b880fd00460ffc4fd83f30416304c63c8ba3013e00ca07ec15b02fa396c00589310e0a122c2488747142203f4504421b9b1e34dc2658c6120720a945f541ad899602d46d28655143a1844334838f0cc6466c1ca85c90baa25c410d865d003606b2041c8d9016a02a4041824f0996064c26e85910c9e193415380c7818e244a153c00b152e314c08983ff0a3a0db2152c43722021ccc6f491bb19710a8e22b81478896018432a84370996051a125c655086e132c01180610896115c0a3c733028e2edc395825b0a223c5485f83e883ab0094111418f82a2116a0afc4cb0032063c32a8a1d04fa19a41c7915d0cc639148cd82f705ea0dbc1ca89db0bae175450d89cb12e20b0c1258f150046120c293839f02be056c5088a17233a18340ea86ec8497132c04982a10417092c2e482e7049e0b64105418f8032063c6d28d8f006210dc2658d3723fe05344738cf6831f024c26580191b4a063c150c0d11225063e04984cb0032093c48980cd043210dc69b815121421a6434f8de90d8a32e40b080b1031e096c80441478896018426584430caa1cec3998bb70ee61cac2888f1907d2104c0a3428f8cd2466c8e742878032370213eca1d22ba27820c3c18704fa19f433a8a2c84fb061c4f7867113d506761ff819d0389080623f83e083ef00940188bce834b389c053c33918b100660d280a7003208040fb427b88422cca0c9c3f3032506b62eb81ac821b185408640918ae6024213cc4430e9908fe266837e841310dc49e41ff811e1be20facc1d0cc907ce2f081f283870a441b941ad8b9e30d20d5c3ff041105fe04781fe8033029c7bb801880eb33a473e8ca680bb05540fa40198b72029c00c823f1f7605fc06780751b7201740d540758b72029c16084ff04aa3e0c03a8537035901d62dc856300e906b62dc80a709fe095416081ad038509ce0118d2284d7184431e85dd08ca118424d426183ce23ea11fc1f70b7211242b1851f00e907de2dc82c1014d079e0fb84cb03cd086e0198c7b02b631ba105c64d06660d9a0dbca19036e286a08cc321023108061a1904a83fb112416d88ab038907de0978dc283cf133c69641df899636120e6ca1d143619bc4f041c59fde411418041b78cd628720d5c8f5124219cc492409d872a02720d2cf9b014d05ae0b58288834722a44f28a1f0cde278a0cec615243d061e50e8a190ce627820bfd093014d04be2668d38814f029c00c812f1b59029e00c80a7025e355a056c64f0bb9029e0538019015a04bc5ec40ad815a09642188019005204bc6dc843709960a1c7bf8d9509ba296a0bccead19c104be05684311e4211242b185b90a3e2cca056c0ad1abe02b400c8dad015a04bc54085b90892158c28f8e4721a640ec1ff80171fde253c311847f0a9a0244725412f88ce02b405384a9019e04bc1158d84825f16e412188de81373be404d40df81aa4222056c0a7015a2ee405680191aae037c6478f411692096c6a78a6507e6439a06fc0ad0032119c6ab40ad814e02b40bc80df14a611242ba88950ac63d042dc851f04b6391c21b812f07d60b6c8a183e521960c045c580450c4638042aa86a7042e1a6c7e48bc6825f10dc5a48bd1005e04bc4818bc6825f1dec02840df82f202b42ba889501be05fc0c3812f1e822d2412d8d7517522992097c44907d622ac2dd812e830f05fc0d184cb1692369a0bfcf4104b605fa06fc0ad01be119c0ce40df82f202b41f9818701be325c0bd8fa2834743ec3998de91f5a29920cecb491939061e3bd8892825f04bc7a0417f94ca19143af417b808a40ea0bcc0ad014e2de401480df17f6011c7a085b91692096c62290ed07e61a9c35487130d2a0f0c39c90ce828f11e426140df88ce02b2031d03b00c6037a097c51f1c9e09e486580df9fde37543118554815b05e400c80ad025e35f47e4869b0e6a44f405fc4cb1b7102b62ba8895014e00642b180bf189e3f2434c869d1bd2379c34a8bd9194e2ce421d8b5f1e7e0fcc0ab85b91b2a2b74056876d19d102fe0538019189e006405f8bd9112635f205fc0190ac635f47c38d94814f426406f90990032355c05385c3213202fa05ec32d017902fe0118179017e00640a38fc90d32379c0988ce8828f051c05340bf817e029a0a3c019019235f2053d099014e037e00c8dac814f006465380a70b72008c04f84cd02de05844b840a78aea225400c80a719162fe406f80d1192a08ac0a340a78032355c2ba88951f1a16e4205817901be034412180230aea225400c80a70456237a053cb0f1ae2029c3658cda82f300646274147992a008c2dc8151195a0e8447a88df06ae22c209bc1cd1b7102461218090823309548fc408d8676392a00cc08d003206f40ef800b195e023400c81f700163674005811907de00ac3528d2c82330064046903900162f82072c0d9026d023600c9093011a002c62b408d8032) (ReplayFast.packedGroup 6 0x9d2197cdcb1a6a0c0c6e64317842e041e2df82fa81030c5c1978437020e359c83e869b0e6a0202197c31700960cbc083c04300c209c40fc819b020e255a13bc6a10d361dcc39a8a8d04ee43fa197cd0320fa1a6c39a81e722690c5e630804b183502060408d36819b002c65380471576349200dc1bd003610dc18b8025019a03ec64040cd808e0c5c0128437019a079c46091ff045208c40a4832f06d2245c55d86551a6d0cbe83f8d68865b2aec681431797f6011c55d8c1a85071854141430f89fa0fe42bc88ab15b5006e00d8f8918be32dc3458cf480370c5c012801b196e06860948d3480370cd411a84370ad21b6c112801b002206841e881e723fe05241878a6f05fe3e7218bcf8918bd0c5601987068617132c0974303828e07ea180c6551b2101a647d889b00d2233a095c42d0ace3ee409542fb87f6469427e84850aad0bde20e83f9165d0bd622483f9115616f428f81991c8e018a171ccab003232a205ec44b00c2120405e42dda126002c6a642db801612a4620428b947e090c2b48185066a089400d819f03420a2c8f182f905ce0e4436e865d0836193c32f859685b3408c72f8b2a85af14d429e8e89082e475215cc00b1b720ae46ab42d5848e3ce210dc4cb04350b461178247012d0b360f48fa4848f1a841238698858b171c2e9847709310b0e3268594858315a41218fd4857f002c6be42bb8016365a15cc4cb1169086e10d8456856f002c65342ad801636da0d2c1a51f490aae25387a28527133464b8293178d0a8600a8d90852705845d0428f9ede016c1fe82a08507184c1f3427da132363a13bc3eb0a2229aa12acce114c23662123c6eb0ee637a4027417f845a08bc6124165894e05940bf42038056080a0d5c29113c103b626680ec8253011c55d410984261d02080cf4d20ce44d207fd0991b51005600a8dcc81db040489a4015848e00546d340b18016366a051c0a303a2426465040a39b32427464c40159b86042402480ed0016005431380a31716329c1f9879c814702d401f8437047a02c412780a303562eac20e81611d72230c7568128802b0eb400580151902329c90090990e6632e42ad83db1d5a31ca00ac213007e08f40cd8e5501621d0407f80151d5a05bc019896512c20a4c4b640b1801610dc692920102c21ccc6f48c8d016245dc6db424f8056056c1f984ba81db01246e180ed049e002c6ab8bb9191e0fcc0238a4321062e646b3424f82ea2fb2076c0491b86002c0768d57191e340c90087331bd2323484c8d6681db10dc11684e701da426413b845700e61cd43998cb91a6e39743898de90e56058489985832092437c20985e904be1e8426340ed89ce00dc116800b1a4a329c26692011576058439a873d000e1b3c38986c70376412407580ed031906ae1ff81ab042207f675d828303f907de0058c4083e3002c6ca41099b860a8c12a81f7048e09f4024824f051e04245fd88c703e20a9684c8c60851f095413e805b0f260442127c27d009209540fb8437045e00c482d83eb051e42646e78c51049d0a3e02d879314f909560fb827d00920a3c5bc8bfb07e6290c023825518c10a3e21b822f00620de43ad88ae84fb091c6d341f783ee091c1478d9d2132315c13e90ef0d421da46af90231b810a3e0fb805b048e100c53e87931b3907fe15681fe83ef091c6d0804918ba07dc89486991bd22f84657828f088a3cd45cc8dc0850f002c6da42479b9a0a1c15582a51b86008c900800b0e6610bc123807584823ab4738814900e90a1e152842f0556475426e8b291b862dec84c82771fee47541fe83d300ce0eec4fd83f50e4e1e3414384910a822f5a13bc4cd1a0634dc13b8c8085570aac1528dc32366008c900800b0e6a1cdc367869517b2355c116802903de10146ee811509ba46b2156c8bb097e2caa155c2a51b860aac069817702de230c0198c8117162e5463942ab87a60a946e183bb07f604bc6ee911f14d6254c4fd852f0a56121c4c48a1912620c5c30f8069121d0a961558c6285430a8461782a48557370c1178f0d0e6a480469c42a5890e0a948ea42a78016313a152c41707c5093e647824f1acd0a8e0058db885433fdc20b803d07fa2adc1e74107820e0082147cde91e9a32ba143ca190b32187c8478a13060638d44ec427d845a08bc614427b9ef639ba13cc40316f909565cc908284a311cc18283fb0a3e112427582db115612142aa821d05ca3b3c0cc827a849f0c540f48263045e1a8c26e85510a222a343b787750d361abc76541d180720ada027c22f0ab6098c22386a3062a381c45d8e911656462c2d081d1226e013c1c082e282ff2cac357817e835b0fe44a941a98aca159c0d44183803206b472284cb143a19540418f8d0306002c48980d516e236da0d6c0830ad22b720c1cf890105056e015818281fb00c407340c788f214441f34083810603f400c82870caa133c06340fd8106079c00c8d310caa031e1478a1c810700640d680830caa031a041c083035a0e8407e828d099600644f087491d5a28544b8815b19ed092e31d86630c7a0c420d6c20b0caa03f426580190359086e39d87330ee61cac13c41ad886206b2105c0191a6d05f6731811c81fb020c14684cb00320a8407e9201018e1cd432a869b1cea318207ec4cb004603f40afc147226903f621b84cb183e05cc45a89b304aa)))) (q (q (q (ReplayFast.packedGroup 6 0xa340248b8a811700740c581bd011603e40c9824d03c903e6045818b003a013c08d408d806203ea00ec08d051a01c4313802b07e6056c38083c3008e10ec1638203003a11543998de921da3cfc12f80f903e6079c13089130a8a24520afc56f1d623a320adc08d02b605d4038828d0092002c01583f3009e32e46538c8f086e038c22a91eb17f61cdc26e903b0d2a094c7d8415b80e2056c046404f809e3ab40af81c9038a06bc1d68165173507260af828d00e201240e441c580e206bc5f4415f809e3ab40e2815f035e0eb40e4808f17361d6c15541c9835e2e2a0e2c15f009e06bc03881c51d5a2e720e2c071035e2e3452a8a59047e2eb20afc15f009d06be0278071011a0a340248a4302b63ab42ad83f321fe1ccc52183ad0dde31ca0adc28d077601fa027c15b00e2022c1468049009e2da40768b6c809f01c4027808a82b7166c03883f3011a290c87f828d00161cd406a80490d36056c73a811c82b717145fc404f851a2ae40ad8049087200c45c58263009e01c45f4404fa2521a8434c86eb0ee637a40e28a4f009d056e005828d00920fcc521815b19522fe411786d282b70fcc146859b0b8901c6038815b17561d4c900415f9e66062a0adc01900e22fac0388b79011610e403880310eb647fc45a81af08b903a6265815e815f1424145407180e20234057800b003236dc21c815b09ba1dac1f990ff0e6e1a54011800b2246355a057c07103920a9a038c1c9011a00640e780af039e074c11481c9011a0a3401583f3003210e487f8a4302b6168c39b869517f601f4008803f191e07bc0da807101d20ffc2b482c1044a24ec1a3897a83a707240468019039e02bc0e781c9011a0a341f980190872290c0ad84dd17f60964218807d0ad2004401f85970582192c64783ff063502be65c80af18c2006410181ef049e359a0e7c43707e615d444a815b09ba06cc046828d039d06ce2b4824308960b7c21880130366165c5de848f0c6e119405641c98392023400580191b6e024c005802b07e643fc0e9873504561a6c7a280770a12054467f41c98126023414680d507e607220e7c0d503930ffc13041c58c12182c2d2408b811a2de400d808d006210dc04541af8a122ee20d4c4d108a1064e0058bee831702345e340fd82a203f46c8408d811a006c0c58049052634420c5c00b011a006c00c8d111afa363c0d4829281771334113408d811a3ccc05d801b0316002c2548ca683170fcc023818b185a073a0c5c43b00560fcc00c80470392077a05dc08d003602ec0c58cb7190206bc0c9418b87e632e4640819309ba1d9c2bf8c8e8177006c1f98047011a0714057818b03be02ec2b88c2d1a05077e6168d348317011c1f9824f031507166168d3683171d9c19640bb808e023c1f983ad046d02be21d843919710236046801b015e00640c5843704c902be04684a9054d023605d80af003606f40ef8275011a16fc00583bb010636e2046c5bf0896002c21e81f9119a08e43b8838d07fe0714311895305d6085c2ab847f011a05c213acdcb0872099669a8a7f22021cd434d81512141077e057801b18be16fc1dd81448177006c1f9805118c2006c1f98051003602bc5fd8c5f0176011c21c83f31ee617ac70040bb97f6011c04780bb185505160418c6281770fcc1d68144815f006c057818b054d02be00d80af11fe062c63040af8036062c630801b03160f742ad83f321fe1cec3b9844f0e6637a439a8e5d005647ac26f84e30b460eb45438bfb011e011c101801d01763cfc87684c5062616041be80f904ca18a4536401b815e006c5e341a986063642057c01b1aea006c0578275001608546be40af815e09d400d8d8f001635f41fd8b711bba29ac2948d11020f0c0c15040af84ea006c0058d7d042a006c0838043001635f458d8275060a0fec282841d12a612040de80ae820f006c6c782751a8e0b6c6c6842d1b1e30e40058d7d0896009458d81bd07f64694535851d03523dec18884ad1b220b4c0ef810685b709d400d8c39001635f483e827784ee037e12d80de84eb006c64b8047157634420b3cabb0002230200dc16700362f420b3c01b02ce07560058bd882cf006c0de81d505ea3ccc0b38b7117d1059e5f58bab0d920fe46ee84dd17562e2c21c8a53226a01cc399822902ee37a45cd816702b2128a0eac1bd00360bd45bc802d17d610e4045cbab02a21d6c8ff401b80363ccc045412980163262045c08b003502fe2df80828117022c64e81291a3502c67568ce28117022c6408b950ec631ca045c763008e2aec020842f1992036481681490dd1006e00d80bf011602c48df800b004629ec56a8ce08163006c05f808b042a008c266843703a9022e05f801b04ea12a40058c9908760b6c34d8735011602c216dc0190016365c83e82dc84eb02fc00d81bd04e90aa60238eda84eb002c00c82f5194e36d413a800b004a2f946dc42758462424c6ab40bf803602fc16d40e7842a313a05fc1bd05ea0a9a00dc01b01ce369468d804b017e368a073c01b188a039c079cca11a3e05840a8919881cf31140128d1b1b4e03cc07340bf8b7e020c6d340818252305200dc01b01023e241438275001636dc35b800b20fa1a6c39a80bf226909d662780db18c10206040801a820f10e48ff4081837a020416f844b00c20fec4a9832f062e041c240830f0552) (ReplayFast.packedGroup 6 0x2f2a009c4370aea0a3400682a10996115c39a869b1e7215d4146800d0542000c5948c610606306a006c00307fa29ac03c805b0a6a14a48ec4003803a000c5e8800d00061d6a006c437003a006c00681c70026000c0ea4013802601c40018b78802b1cec39987731bd207fa009c00300fa2de2001c0150006002c62780030026101400a8069086e007400d828d019e009c28f84490e1213ac86588ab008a01fc2828305201e1074242854d0aa604940e5804f0cc2092438c89170b6e115c479825b0e6637445ff407f804e000c0098709008a101422488ab1be6147c00a801d003600342ba808b1512231c615819900fd022e001801500d22fea03fc1ef0116078a034c00b002a000c01380e70025009e0018015054e000c00e801b004e005400983fb00d20c148078417083a22ac183807f01220924080409194be097203fc003002601a4182841d060e0fec20b88ab201e005454a825c80d3003400e801b002a000c013857500d200540018c6080d3231c615873117f5009e00a80030016313c00180150492000c00983fb14d6144400a8437003a006c006828d08ae1cec3b98c6101be2a32001c01d0016009c0018069193210dc6cd84cb08ae1ccc6f490f902f101a60018027003a006c14683ff00fe00fc034851f089237cc100823d0a8607f431182111caa0c743cc849e80d3007400d8027000601a404881dd0201024600e8da480ff000c013807f012200741ff843b01f237a439981dd08ad024600e801b001a3224651822d03de10dc26584570e761bac14d83a118f501fe001807f001a007400d8d4f045a07bc7ae8da480ff009c0018069803a3272001c027019a007400d802707f6000c275842f223e0a346ee850104a2121c29e80d303ce01a2001c02707f6377426e801d0036003414680d31c3a3884114814900fe156c7ef91330006320203fcd371972045426680470bc9009e013801d001601fc6ca40819a3e03a4690407f87fe009c00e84371a36254c23c801d099a4804399872b246e02c2013c01d0036002c00684052366377426e807d04e6480439a87370d9e1a540138b9f1aad01f62028ddd0a0213c488f842f0082003400e801b051a15d4030844b05be044c16789530c623d8429484870632141c150826b099606da027c6d51e6e3dea00ac02501260054151801d003622cc0064015801a007400d8015045e0094027830b1181013e01288b319750056009800d003a006c01282150aea0a342e088b30541004e00e801b0016003403e8013003a006c00a804f17ee011c03f83eb0122020462440918876312c265811a81032fdc0a7810080ff0ad48418c4904b611240af404f801a007400d8f3d0d3237a41178025002a013c1f5807f01f2043203fc01d0036003403f8025012101fe79e86991bd200947a6810c802b005400e807f237e312203fc00d003a006c1178025002a10dc04a873e802b007403f800d0ab610e42cd801d003615d414680251e7a08bc36988af1d061a841f5877314d614442cf866d0029004e00e801b00160034009807d988200944598d9a8027004c00e801b001a0a3406a80e501e601f40408bf680fb3cf434c869b1bd21cd403e83eb01f2480463d40f381e63122072d08901ca096c7c28285189104364598ca281cb46fc6a8409587d6450c048c8b31b5501f68b48f3c802700342ad8439003a006c0bf800b002631046a680251e7a22bc74186a10dd645fc33d8d9a802700342ad8439003a006c0bf807d002600a40f78f5d17ee3cf44578e830d421bac8bf867b194501f6006801d00360a3403e8c2504ee3cf203ec01d00fa01fe0748c4a80fb00a4006855b0872166c00e801b02fe15d41468f3d115e3a0c35086eb22fe19ec00ac5c10541004e6128c8915de2bac1238f3c801b002c0068db5003a004c006905103e1004e00986e7001a007400d800b189e006476282b88027003400e81f0801b00345f4801516e200340094015801a00545b78012802b003400a801d00362e2c5bc8bb90eb604ca00ac895001a2fa400983f914d60b7c09d91a50a3a00440484013803a2f42006c00d00260054038c01d00360a3412080d31c39004e009815a802b004c006801d0036112c16f8895051a01c41fd842f008237745358953079613c428085290a56043428384870632005413581e7036d01c6054828d00fd004e0068013003a006c146824516e215a4756807d002208941958c9d01ca338a009c00d112a112c009807107d629ac4a984650896004c21882450ad23ab40d984af0a520b0a038cb71003200746d288c908b2051c6d3400d803a006c03881a1112a00346228019051a02a40578da5004a011c70386a70d3648b404a4071803a01c400c8da3042a32da038c89500e232dc0b2889500e2317c1fd8a6b0a3a0b7c44a81751aca007400d828d01be3e120bac6470a0a09ea0b2c89500e2056e00e8da280e301c4006c3fb027613f48d2800d00222ef4141809181223dea038c01d188a007400d802500e21cd434d809502b60592038c01d00e1059674e822b1a9d056e28488da80e3369489a801d03b9013e8b48e9c803b00740388bab00162f640278beb02b60fac3868e4e82b7013c00e8beb00e22eac0058bd902f630b208dc4570e6637a407cc4490ade40ec28f8df3008a43b4045c25b1ec901c600e80710116)) (q (ReplayFast.packedGroup 6 0x340018027004610dc2008001000e015c02a844b07ca14445648acd001608bc0338cfd005e3f2407186a10ee640ec1fa8d1f0e46156c13382090b3e139427083b10cb21a3a02bc00d18f6013e21b827e804f001c000800d0006009c06489491a15009e006843722ca31ea00ac00d0006342c0648c7a800f0004054809300060054003802701a209e2013c003000e005400dc05b0806013a003c01b0002001c018801d887603ea00dc003002a000400390990062340c6288070800f0004003801b099a059a00dc01b005e2f940068d208037003467e4007800210ec0068231000e33f200ac00123b6008a003c161031e4802000c003004e02d40008007002a000c034801a802b000c0008213004e00540b092010e6637a486f825b047a395475b834700ad005605a80030046001e01c840300b60a0c10987a71d5a03847e586e1172e108c1988ee88003000c0138001002a0074003885324021cd43998e5d00ca01b484c8cb880db009c0008015000e000c034c00b10a6329a032c003075a00342ad902307b604f2003c003003a002c00680070146002c9008733045a000c006859b00ca03140e882411d5a1ebc12a4065801a327200ec00300460744640401580020074001800910a6325a004c00d1ae9001e0068003191207446a64001803a009c00a84cd02c22aec900800700021cd4399873d0d9e1c4c6f486c721be0024076806500da08b4034406d8016000c6b390991aad0196013801d002a002407681610016133405482411d5a05bc032822d12c5019600680031a9a42646a84009802a48043998abb0012000c032827d057d01962ad83db1d5a337a00ac003004642646888d370876003400a91351a360194681406989ce06ec0dc9049052203ac0c84065811e0b64259855c803b000c01381b100ca000c0648027019600e422f80690046329c00180a507da01b48e18c03003901b6001806700d901a600180cb0072117c064800d025101960018027019600e422f821900462aec0228e2e809f0a0c02740278006009c4298bfb0006019415282a680cb000c60d840b02c2133421b855b226a2aec39d8733008a1dcc39582a70eee017e2cf80c70991013e01d8109037a066c8e8902104da0192013c00d1889007670787150e6e000c065803908be03246388435035231d200dc00d03e1004e0fb800d801a0064009801b003a009c53f8437116a28ec6b240138006004c0058027001a006484c8d7e8037002c00d401d8016009c00680190006006c6da8b2918bd006e013801d001a166c00d82e2804f006c00180b5001a01a4049800b004e01542048b39009e355c80780c1064e0a2402f816b070e12446dc81e700ee055414e404f8006009c00680690016008c027822f089a01547e486a10d3e1bac362815114e601bc6dc406980060034153909d004f002c653801d80360074005800d003236d200ec01b0006004c05480270126034400e800b016a003401e804f045e2ce420380691aae08ec219810b117205646744069803a002c013804f045e00bc09b404f8016004c6be402780360a9c00e80a9001601d42e8401d8036008a009c00d1802067c00b8013000606f401e8409043216f43408b968037000c84c800c802708d41988c64801b0034156800d241e004c00e800b0006083400d85c3189d006e00180c91afa22d400d401d8016003400980270006008c266801c804f003400180130192483c6be8db5189e008c001803d14e608bc00188b500e60af46ab401d818a10bc02a803d08123b24042853d1225004e00682b7055a000c7c6801280372e4c6ab4013801a002c59a8b371b6a004c6be801b05aa313a00dc00b167202d4001842f0036355c203864709f1006e001822d02d9004e00680230016000c8158c4f1cea1a6c39a81fb1b7100360018f8d003a004c6e58d35001a00740098dcb009e363469a8cb701a2323400d8de905421ccc0fd400d801a041a00ec0030026049c0018f8d003a004c00180c9196e058453f83fd00b60864745810f0d850076001806900263e3462f4013803a004c2ba8027041e013c068801b0542363c64b8d110caa05844b890f31439013e1478002804f007405a800300b60ff40348079004e013c6b3402780f234dc00e8cb902c213345b0800300d231845ae843700b60ff4033907d04621a6434f8de90d8a05747ee90df0432001c745810f004e064426e81c30da101e60018069003a02d41fe805b00f2013e7f880270466013a03cc01d00f201ec6408d03005e08c45f28d3880f701e400e800307fa016c10c8e8b021e009c26e8267191e13340b086c280f3156c0018069003a016c1fe8c1b17f609240b0920115761ccc0048de90dde437c606825b00f208647454079a4021cf43638003021e009c0c684dd029201cc114820480e308c45f28d3e809f0ff402d8283007a066c323804f05ee1432034c3fd01963774617911e809f0ff402d82831f860884137880b20420a7c745402780b60ff45c3401d8026000c0648437001a363c00180c9041e115c2ba81470541004e001828d0026009c1468013003a15d400183fd1bba006c26e82a1099601cc1168b7b191e03b4681401d80260a34001801d004f0344147401d80260a342ba801b0542132c65c8d3702c201ec4b8401b80060ff488f8ddd00b60b5c2948e8b090e) (ReplayFast.packedGroup 6 0x140008009002a01a401840159cea1a646f48015000100760088b96802b061412d905880030004002c00900f9000600e8e750d421da434e8edb00a6022c01480050d660544016809301520114271804700a21e4c000805704f20052023c3bd014603c407a8725022e465a022c01d1cea3b6c029869d0e2a0c2401683c708da111c34c8de902ba1cac05187230e8611f402290590156479a022c01d1cea1a7438a83091db6014c05187250e9e1a843b4808b075a00b41e3846f0ab61a6402286490af9011604781ec8053156c47b401d855201c2004c01d00123e340274009804e00b4023804500b201cc0a881150052002404a81ef00d500a60228091008a01cc08a80590052002a039c027019601cc22380cc80b3011400e8027019d01167c4801d804e022c03b8071003a39d434c8de92376009c03b807120fe002c1188e750d421da42ad804f008a1d947364045804e01dc0388e75037a034c01e805904321a646f48447046a029c0fa825b04de38040228b96816b0244038808d01163ce434e86b300ee156c0a8822f0f1e1374024807d007a00b40368feb08d63d1a04dc8b106c6248a031d02b011900d631e8f60804f01c4013803502c211140a88f6d009d00d603880271db6014c05a4027806a02340388027062a1a9c35c80e4804f019c01380a902ed00d604d808d1d5a01c402d813900d900ae29e90d2804f01f401a802700e203640404027837a019c01583eb07de016c04884490a3e432c10088ab0b7a009c1738e47024615b42b58ecd0c42018c2a6402b80561a9403840d9822a05848dd8ff5073900d603e8035013601c40f0805a806b023404d807100b600d42b782411d5a014c220806d01b2052c0ac90651ed61a9c0ca86b9202a0892072c13100d9026e84c804e80d708ac04d806a819f02a406740e3867a0c7a070cf9d059604fa060c5cb179102ee19e8310816b426402d406580e602ec06080a500f2091c08e40318d960192000c0b50062000200ec02d0039033e021850b03490336131817308c501a62df80830d9601a2053c19f1f85018e0778162804f16f4031401d819a033c04882d101150006013801d00020b4405340df822a00a6014804703de3eaa000c001148d034e0008b4681a3000462d40cf80022d12066c0011681032e0008d30818f00045a940c180022b4a05dc00115ad02d60008b76816300045a740a780022f8a052c0011a5d028e00083f6813f00046b9409580023622048c0011b0902360008c56811700046df40818002370a03fc0011b3d01f60008d9c80f700046d040798002346203bc0011b8101d60008dc880e700046874071800234b2036c00119dd01a60008cf280cb000466e405f800236c202dc0011b59015e0008d7a809f00045f0402780022f1200ec001149500560008d44801b0004680400b8002357a004c0011ac1001e0008c42800732bc000c0031292002410580008007002400080190006001c00581d118c1002e0058003000e002400080190039001e00480070002006465c4009809e25240278009087200340f3817c8013000c01380c9002a013c07e8008802b000c01380c91a210026001802701920022006c003009e10e40038001001a00547bb8cfd031222d2013c04f0872001c00080031eee009c2668057116a323a02bc057000e325a02bc001000e16fc0c18cba804f00040018f77009e10e4003805b004e015c63b405b8002001c2df8183190d015e05d88b4809f000c02b804f03a20004003805b24021cd435c809f026231ca02dc003009e015c0e880071901015e0018001009e170c0058007194d013e153804f18360c0c631404f800e2fea013c00718f100762e18c52800f00040018f77000d006e16682988027412c713819b068e029c0e04007800e476c003801b099a10ec00984570e66000c01c800100323f3c0a48e7d056633da009c01b0026001c05480010032480439a86b902620a2c607401b800e03b400380130876000c10784570e761ccc3b9872b057e016c20081610602006a009c0130002001c21d800d003a00dc01385bf010604bc11140278006000481c800d0b7e051200ec013000e10ec0468003000240e46154013800200640068da5000e004c013802f0039009e003800b087600340018d4d00b6100426681612402009c32a8d528027001c00180012072003462584d10026016c21d840102c219540fd80278e761ccc3b9872b00371a2402f4007800e006c013843b03ce05f46884027800216fc0068023810634e200dc00d1a35001e0038001003234dc0018023080210ec6888263004e34e2003c003000240e400685bf01063082000c0010006001c4298cb70036013c000800300ae42640768dca80af0004143404f809e252400d404f8002363400580010006013c01c80cb08be36d2027c00118bd009e10d80028037000469a4007800200340038c4712923472003c00d0002001c0018d1d0016365c0e88c9f01da03fa003c001001a000c01c8d770196117c15d4001886e0004003808d004d001e00080270006214c00380930046006c63c8793118a1a8484c82790ed232148118c768037000c00080270046214c003804f003631da027c0230006016c81d8c511909009e02b8001009e009a02bc00d0002009c00380570046020403280270002001c51d805680cb))) (q (q (ReplayFast.packedGroup 6 0xa41c18033002e087c026c003048200d2004c325001100f60cd823b007900fe030824a8057013c4c4401f864a00aa007c65501a1000e0078019000600bc00080710742045401f8005011a01c40a88019005e08ac0058e270a12055402e88a7009a04640a1400f811600bc00f808d045e000c46f800f005900fe46b805b112d003e0078017007d007e02380031c3a01f2001c24300ce011c03e8e21011a000c01688b102a201c2001c067008e01f4710808d0452000c02b801e80cf090c033834b0007000c01f4067829200b41ab8066800f001c038406791ea026c33d891280cb0bb417c802a80c7018c0e6867b0cea28ba031c1cd13de19b44f6404b8a3a012a030c09d1c7200da02dc05306462402027c9830cf6264201ac0670069009e03380268043008402740258c22009200ec031003901662b482430b25006e023807c8007000c00d4057826a006a004c0091c910156164801a80a700243a4405180120bba026c009032d012e535801a8093254c00d404780360024024404585be006a01fcfbf003500f68c0801a80771c3c00d40399d36006a01bc795003500d600480d48067030c00d4031889a006a017c009012100b600485c0805700241d440298502006a013c0090439008e05c801a8043031400d401d83b6006a009c00905d2250a007ceef003500360d1800d0cee19c433e89f4801b003433a867b146100364f8866d13e5002600d80210012029400c85bf025a003c01140098036004c0108cc9037a00241388027025a112c030811303f2148c0ab801d033a0e344ab800d04621e02013c01b0012004c0108cc921260034118813480430084009806c804b006c01a82688043006c064804f001205340129018801f006c1fc8013035a02f423f844b001e06f4216812b1f6613f405d858f055e2d8a004c00901190076175900a802b22dc00a867b0cee27aa00ac9ed0cfa28aa009c01315aa002400a400f801e006a00ac08b003601c40258076801f10f406d80b080133ccc00d4005a0a20014218864d0ace09642cb85950036122400d85c3009e3ab400740058ad2006c2188259000a0b7c1ff895314d611fc28e80090b26165c09280ac801314a47258083018d00160048004801f01f4038805b01ca045435d86950619001600c80771d8a01c403680050101002600d85c304b210c41598153001e00447e680150956002400e853b0106020200ec5930b2e0494299864f09b6177417f82ed02460b12004c4ab0012164c2cb81250c9e16240148f9d09b614c43c44009895613ec2778f690012185417f82ed0246125a00ac31101720502004c4ab1f3a03847b482f305ca309c4ba40078002013c00d801910a601f400381bf011a101c1708294800f013c00d80c901220064045804f0036015400c885300fa101c01e844d000e054400486a10dd61a74359869f002a1b14016846b045e01b47f58e7b00de020200ac04f000e006c00c885300fa11cc0df847501a63b3402a816b007a16d4142833502d21c2c05940098036005404c4007803a002400d80210032214c003807902a2002400d80c900420064429809f003a001c03f822f01321a7c362801b0b6a055c064801910a6027c03c841500f500860338000803b006c00e85c310a5007603e80098012006c469803d00aa019c00080d3089a16d42b78409079e00741ca82b0803f0cd4036401d91a600f402a8ff9016e040c01580848013006c02a8e6d080e047c4718541093d000600080768007005c82a400180120244000804f0192000a004c04f003a15d42ad8009003e00ec00d885300fa01c45c1808d02a20af43c7401f8aea0a342cd801f003606f40698853001601f4046840b00e23f2435086990d3a1da43758de70d663f7c26e8f2d082e008410380e480430234038885300fa054401e840b079e11ac7968417005e034c0de8055010e043c08f8121092203c447c8553016a035c06180a11e01007e00085750006031442981eb00f900760008003009e0084004808b00fa009c062808d21de1a843758031018a023403890ef0d421bac00e801f052d007606981bd04b6015412191cf0ee2007481e403180e207a400f829a804f102c02a81110016009c0f4803700e2170c04680971c321a6412d8de7030a0392013c0d3037a2bf4044811f024215a447c87b080433e340454009801201c400fc3a10101006e000800280130004027800300120056114828d0092022c03e822f009a0232004c0550452002411581bd01a6002c0388647020a1dc40cd803b1c4e39d48c0802104b61a8406e86eb09ee006a004c229003e0232000c015004e000403b8071001201f4756806d01ca03dc35e804f0d56018c6468090801300540388009004e01dc2ad8445075a1afc756806c80530bfc176812301dd0026004801580020232004c00901160054009c01301010056038802700ee02446468091002a013c01c80710d4e1ae415980e4802b009c03b80df00e10026005808b0002023401380a90011004e7c480be8013095c70f8fd1007e15a475c904b00260d1c14f8e54800b133c0d3400180020014054828d0012009c018806500521a646f480af002900c600080051cea1a646f48c8c8053047403c4015800a00040198b2a800b009c0658161004e032c73a869f0d8a0544000841500e90006013807700e2) (ReplayFast.packedGroup 4 0x232007c02f001e195403e8f9500bd0036004842d09fa10141e68011001a16142c5800b002e007632a8076802f00bc0098003001207bc4bc898f036a192c4be401587fe012c024847f0bba049417d802880273914004400380123914001400d885a13f402c4003801a000c00f8013065200d4002802d030d004e00f802703ae076417882fd0012000c01a80050482030400d8039043e0cdc78d8041030100361908013004e007a004c00d00ca004c004832100a606f400f803d004d0036019802f001a0e84038400d801200342a4853d008e07a4045802f00fa3774046822f002d003600d800d005e00240f480150a8237744f689e9011a022c2bd80179c2a3ce2006c40500350026001801d0012005c0068003002a049401a8005003600b4020842f0049005e00b801f0012000c0268035000a006c7388341006e00b40f3915d036d007e00e8002802f000c00b801d8042001a00bc38700a6005c7568170802f00d40014009802e00240198003002e008c00d8007085e00fc00e801e805707bc0054017802e38e401781e700a200cc01b919b005a272c0d5802a800f000c01a80068067000c00c8005006a0002014c0830035005e00b801d807614c400e40178002005c00fc001000600d4002802d00c5005e00b8423003e013402a4017803e)) (q (ReplayFast.packedGroup 2 0x142ff8002800b000400280330036010c88340058066000400485fb0007191c32840018002002400c80c10062001c00d8ead085e038a000c0010006004c002802d005e00740158992800b003400580450009002e004864f0c9a000c00a800d000b002c00480050052162c0178013000607bc00789790456) (ReplayFast.packedGroup 0 0x81000208ec01980010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28250 : (runProg 6 (evenMask 217) (s28250,get4 s28250 0) p28250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h56 h74 h80 h85 h94 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R (R (R (R (R Z2485 u80 80) u104 104) u110 110) u111 111) u128 128)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4296,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1019 116),Z5782,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z1853 108),(R Z6917 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z188,Z4700,Z188,Z188⟩,⟨(R u85 Z1188 85),(R Z6070 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2205 108),(R (R (R Z7076 u46 46) u80 80) u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3289 u56 56)⟩,⟨⟨(R u91 Z544 91),(R Z4866 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z6390,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u116 Z2581 116),(R (R Z7403 u80 80) u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3589⟩,⟨⟨Z787,Z5361,Z787,Z787⟩,⟨(R u27 Z1572 27),(R Z6733 u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7658,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4396 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5851 u112 112),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R (R Z6945 u80 80) u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R Z295 u69 69),(R Z4753 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1234,(R Z6112 u80 80),Z1234,Z1234⟩,⟨Z2276,Z7135,Z2276,Z2276⟩,Z3378⟩,⟨⟨(R u108 Z611 108),(R (R Z4898 u8 8) u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1425 91),(R Z6538 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u116 Z2627 116),(R (R Z7452 u80 80) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3651⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5453,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1626,(R Z6779 u80 80),Z1626,Z1626⟩,⟨(R Z2829 u56 56),(R (R Z7747 u104 104) u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5993,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u37 Z1971 37),Z6992,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3155⟩,⟨⟨(R Z350 u69 69),(R Z4778 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6293 u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 Z2401 47),(R Z7172 u128 128),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3469⟩,⟨⟨(R Z666 u69 69),Z5093,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1529 94),(R (R (R Z6605 u46 46) u104 104) u110 110),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u116 Z2688 116),Z7502,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3708⟩,⟨⟨Z930,Z5526,Z930,Z930⟩,⟨(R Z1734 u38 38),Z6819,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z7806 u46 46) u104 104) u110 110),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4612,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1157,Z6040,Z1157,Z1157⟩,⟨(R u121 Z2096 121),(R (R Z7025 u46 46) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3252⟩,⟨⟨(R Z455 u74 74),(R Z4810 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1374 27),(R Z6341 u80 80),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2548,Z7353,Z2548,Z2548⟩,Z3538⟩,⟨⟨(R u47 Z733 47),(R Z5204 u56 56),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u94 Z1545 94),(R (R Z6667 u46 46) u110 110),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u37 Z2714 37),(R Z7544 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3792⟩,⟨⟨(R u91 Z979 91),(R (R Z5734 u56 56) u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1812,(R (R (R Z6857 u46 46) u104 104) u110 110),Z1812,Z1812⟩,(R u57 Z2948 57),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4312,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,(R (R Z5798 u56 56) u112 112),Z1026,Z1026⟩,⟨(R u116 Z1860 116),Z6923,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z192,(R Z4716 u56 56),Z192,Z192⟩,⟨Z1194,(R (R Z6078 u46 46) u110 110),Z1194,Z1194⟩,⟨(R u108 Z2258 108),Z7085,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3322⟩,⟨⟨(R u91 Z554 91),(R Z4874 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),(R Z6400 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2585,(R (R Z7410 u80 80) u128 128),Z2585,Z2585⟩,Z3613⟩,⟨⟨Z796,(R (R Z5399 u56 56) u112 112),Z796,Z796⟩,⟨(R u91 Z1586 91),(R Z6740 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2792,(R Z7665 u104 104),Z2792,Z2792⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4428,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5862,Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z6951 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z300,(R Z4758 u8 8),Z300,Z300⟩,⟨Z1239,Z6132,Z1239,Z1239⟩,⟨(R u37 Z2296 37),Z7142,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3385⟩,⟨⟨Z621,Z4911,Z621,Z621⟩,⟨(R u91 Z1429 91),Z6558,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u116 Z2674 116),(R Z7459 u80 80),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3661⟩,⟨⟨Z887,Z5471,Z887,Z887⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6785 u80 80) u104 104),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2841,Z7766,Z2841,Z2841⟩,Z3930⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4540 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,(R Z5998 u104 104),Z1133,Z1133⟩,⟨(R u101 Z1996 101),Z6999,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z3181 u30 30) u46 46)⟩,⟨⟨Z385,(R Z4783 u8 8),Z385,Z385⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6309 u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u47 Z2407 47),(R (R (R Z7301 u46 46) u80 80) u110 110),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3479⟩,⟨⟨Z671,(R Z5111 u56 56),Z671,Z671⟩,⟨(R u94 Z1533 94),(R Z6618 u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2692 116),Z7510,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3750⟩,⟨⟨Z934,(R Z5566 u112 112),Z934,Z934⟩,⟨Z1759,Z6826,Z1759,Z1759⟩,⟨(R u121 Z2931 121),(R (R Z7817 u104 104) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4068⟩⟩,⟨⟨⟨Z161,Z4640,Z161,Z161⟩,⟨(R Z1170 u21 21),(R Z6044 u80 80),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2112,(R Z7036 u128 128),Z2112,Z2112⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u10 Z472 10),(R (R Z4842 u8 8) u112 112),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1380 91),Z6356,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2562 u52 52),(R (R Z7364 u46 46) u110 110),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3546⟩,⟨⟨Z761,Z5220,Z761,Z761⟩,⟨(R u94 Z1550 94),Z6713,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3816⟩,⟨⟨Z989,(R Z5739 u56 56),Z989,Z989⟩,⟨Z1817,(R (R Z6871 u46 46) u110 110),Z1817,Z1817⟩,(R u57 Z2952 57),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4336,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1030 116),(R (R Z5819 u56 56) u112 112),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1881 37),(R Z6932 u80 80),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4732,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,Z6091,Z1206,Z1206⟩,⟨(R u108 Z2265 108),Z7093,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3351⟩,⟨⟨(R u10 Z566 10),(R (R Z4883 u8 8) u112 112),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u27 Z1401 27),(R Z6462 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2594,(R (R (R Z7428 u46 46) u80 80) u110 110),Z2594,Z2594⟩,Z3632⟩,⟨⟨(R Z802 u8 8),(R Z5413 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),(R Z6747 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2801,(R (R (R Z7677 u46 46) u110 110) u128 128),Z2801,Z2801⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4456 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5872,Z1114,Z1114⟩,⟨(R u101 Z1941 101),(R Z6958 u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z324 u8 8),(R (R Z4764 u8 8) u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1244,Z6158,Z1244,Z1244⟩,⟨(R u47 Z2385 47),(R Z7149 u104 104),(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3412⟩,⟨⟨Z640,(R (R Z5038 u56 56) u112 112),Z640,Z640⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z6570 u104 104),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u116 Z2678 116),(R (R Z7466 u80 80) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3670⟩,⟨⟨Z896,Z5480,Z896,Z896⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6792 u80 80) u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2855,(R Z7774 u104 104),Z2855,Z2855⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4564 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,(R (R Z6006 u46 46) u110 110),Z1137,Z1137⟩,⟨(R (R Z2032 u38 38) u56 56),Z7006,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4797 u8 8),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1307,(R Z6314 u80 80),Z1307,Z1307⟩,⟨Z2455,Z7310,Z2455,Z2455⟩,Z3491⟩,⟨⟨(R u10 Z682 10),(R Z5141 u112 112),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u94 Z1537 94),(R (R Z6625 u104 104) u128 128),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u116 Z2696 116),Z7529,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3763⟩,⟨⟨(R u27 Z945 27),Z5584,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1763,(R (R Z6842 u46 46) u110 110),Z1763,Z1763⟩,(R u121 Z2936 121),(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4660 u56 56) u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1177 85),Z6054,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2138 u44 44) u46 46),Z7059,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3270⟩,⟨⟨(R u10 Z481 10),(R Z4849 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1384 91),Z6364,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u116 Z2570 116),(R Z7375 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3564⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z5294 u56 56) u112 112),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u27 Z1554 27),Z6719,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7643,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3823⟩,⟨⟨Z1003,Z5750,Z1003,Z1003⟩,⟨Z1825,(R Z6882 u128 128),Z1825,Z1825⟩,(R u57 Z2956 57),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4360,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1034 116),(R (R Z5847 u56 56) u112 112),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1890 101),(R (R Z6938 u80 80) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4741 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6098 u128 128),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7128,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3372⟩,⟨⟨(R u10 Z579 10),(R (R Z4890 u8 8) u56 56),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1421 91),(R (R Z6471 u46 46) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2618 u52 52),(R (R Z7445 u80 80) u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3641⟩,⟨⟨(R u65 Z859 65),Z5433,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1614,(R Z6771 u104 104),Z1614,Z1614⟩,⟨Z2805,Z7739,Z2805,Z2805⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4488 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1125 85),(R Z5970 u80 80),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1961 37),(R (R Z6976 u46 46) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z335,(R Z4769 u8 8),Z335,Z335⟩,⟨Z1249,Z6254,Z1249,Z1249⟩,⟨(R u47 Z2392 47),(R (R Z7161 u46 46) u110 110),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3443⟩,⟨⟨Z645,Z5073,Z645,Z645⟩,⟨(R u94 Z1483 94),(R (R Z6580 u46 46) u110 110),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u116 Z2684 116),(R (R (R (R Z7478 u46 46) u80 80) u110 110) u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3692⟩,⟨⟨Z906,Z5497,Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6800 u46 46) u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2886 116),(R (R (R Z7786 u46 46) u110 110) u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R (R Z4024 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4584,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1141 94),Z6019,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7013 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u47 Z3225 47)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4803 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1357 u74 74),(R (R Z6320 u80 80) u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u121 Z2516 121),Z7317,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3509⟩,⟨⟨Z726,Z5171,Z726,Z726⟩,⟨(R u94 Z1541 94),(R (R Z6662 u46 46) u110 110),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2700,Z7536,Z2700,Z2700⟩,Z3783⟩,⟨⟨(R u91 Z967 91),(R (R Z5634 u56 56) u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1775,(R (R Z6850 u46 46) u110 110),Z1775,Z1775⟩,(R u121 Z2941 121),Z4132⟩⟩,⟨⟨⟨Z184,(R Z4680 u56 56),Z184,Z184⟩,⟨Z1183,Z6066,Z1183,Z1183⟩,⟨Z2170,(R Z7070 u80 80),Z2170,Z2170⟩,Z3277⟩,⟨⟨(R u27 Z518 27),(R Z4858 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),(R Z6370 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2577,(R (R (R Z7387 u46 46) u110 110) u128 128),Z2577,Z2577⟩,Z3574⟩,⟨⟨Z780,Z5326,Z780,Z780⟩,⟨(R u27 Z1565 27),(R (R Z6725 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2760,Z7650,Z2760,Z2760⟩,Z3833⟩,⟨⟨(R Z1012 u52 52),Z5767,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u108 Z1846 108),Z6892,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2976 121),Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4300 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,(R Z5785 u56 56),Z1021,Z1021⟩,⟨(R u116 Z1854 116),Z6918,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2981 121)⟩,⟨⟨Z189,Z4704,Z189,Z189⟩,⟨(R u85 Z1189 85),(R Z6071 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2222 u111 111),(R Z7079 u80 80),(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3317⟩,⟨⟨(R u91 Z546 91),(R Z4867 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1394,Z6394,Z1394,Z1394⟩,⟨(R u116 Z2582 116),(R (R (R Z7405 u46 46) u80 80) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3591⟩,⟨⟨Z789,(R Z5369 u56 56),Z789,Z789⟩,⟨(R u91 Z1580 91),Z6734,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7659 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3858⟩⟩,⟨⟨⟨Z35,Z4400,Z35,Z35⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5852 u112 112),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z6947,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R Z296 u69 69),(R Z4754 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1235,Z6114,Z1235,Z1235⟩,⟨(R u47 (R u37 Z2287 37) 47),(R Z7136 u128 128),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3380⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z4899 u8 8) u56 56),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1426 91),(R (R Z6545 u46 46) u110 110),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u116 Z2630 116),(R (R Z7453 u80 80) u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3652⟩,⟨⟨Z883,(R Z5460 u56 56),Z883,Z883⟩,⟨(R Z1627 u30 30),(R Z6781 u80 80),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2830 u56 56),(R (R Z7756 u46 46) u110 110),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4528 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5994,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z6993 u104 104),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,Z3158⟩,⟨⟨(R Z352 u69 69),(R (R Z4780 u8 8) u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6294 u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u47 Z2403 47),(R Z7293 u80 80),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3470⟩,⟨⟨(R Z668 u69 69),Z5099,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1530 94),(R (R (R Z6606 u46 46) u104 104) u110 110),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u116 Z2689 116),Z7503,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3716⟩,⟨⟨Z931,Z5549,Z931,Z931⟩,⟨(R Z1735 u38 38),Z6820,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2926 57),(R (R (R (R Z7807 u46 46) u104 104) u110 110) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,(R Z6041 u80 80),Z1158,Z1158⟩,⟨(R u121 Z2100 121),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u10 Z460 10),(R Z4811 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u27 Z1377 27),(R Z6343 u80 80),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2558,(R (R Z7356 u46 46) u110 110),Z2558,Z2558⟩,Z3539⟩,⟨⟨(R u47 Z734 47),(R Z5215 u112 112),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u94 Z1546 94),(R (R (R Z6669 u46 46) u110 110) u128 128),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u101 Z2729 101),(R (R Z7545 u104 104) u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3810⟩,⟨⟨(R u91 Z980 91),(R Z5735 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,(R Z6860 u104 104),Z1813,Z1813⟩,(R u57 Z2949 57),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,Z5804,Z1027,Z1027⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6924 u104 104),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z193,(R Z4720 u56 56),Z193,Z193⟩,⟨Z1199,(R (R Z6080 u46 46) u110 110),Z1199,Z1199⟩,⟨(R u108 Z2259 108),Z7086,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3327⟩,⟨⟨(R u91 Z555 91),(R (R Z4876 u8 8) u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),Z6454,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2586,(R Z7424 u80 80),Z2586,Z2586⟩,Z3616⟩,⟨⟨(R Z798 u8 8),(R Z5401 u112 112),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z6742 u46 46) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2794,(R (R Z7666 u104 104) u128 128),Z2794,Z2794⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4436,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,(R Z5869 u56 56),Z1107,Z1107⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6953 u46 46) u110 110),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z317,(R Z4759 u8 8),Z317,Z317⟩,⟨Z1241,Z6134,Z1241,Z1241⟩,⟨(R u101 Z2320 101),Z7143,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3386⟩,⟨⟨Z630,Z4937,Z630,Z630⟩,⟨Z1447,Z6562,Z1447,Z1447⟩,⟨(R u116 Z2675 116),(R (R Z7460 u80 80) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3663⟩,⟨⟨Z888,Z5472,Z888,Z888⟩,⟨Z1659,(R (R (R Z6787 u46 46) u80 80) u110 110),Z1659,Z1659⟩,⟨Z2850,(R Z7768 u128 128),Z2850,Z2850⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4544,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,(R Z5999 u104 104),Z1134,Z1134⟩,⟨(R u101 Z1997 101),(R Z7000 u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z391,(R Z4784 u8 8),Z391,Z391⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6310 u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u47 Z2443 47),(R Z7304 u80 80),(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3483⟩,⟨⟨(R u10 Z672 10),Z5117,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u94 Z1534 94),(R Z6620 u104 104),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u116 Z2693 116),(R Z7511 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3752⟩,⟨⟨Z935,(R (R Z5568 u56 56) u112 112),Z935,Z935⟩,⟨Z1760,Z6827,Z1760,Z1760⟩,⟨(R u121 Z2933 121),(R (R Z7840 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4072⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4644,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1174 u21 21),Z6046,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2117,(R Z7053 u80 80),Z2117,Z2117⟩,Z3265⟩,⟨⟨(R u10 Z475 10),(R Z4843 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1381 91),Z6361,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2563 u52 52),Z7367,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3550⟩,⟨⟨Z764,Z5221,Z764,Z764⟩,⟨(R u94 Z1551 94),Z6715,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u101 Z2738 101),Z7564,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3817⟩,⟨⟨Z992,(R Z5747 u56 56),Z992,Z992⟩,⟨Z1818,(R (R Z6872 u46 46) u110 110),Z1818,Z1818⟩,(R u57 Z2953 57),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1031 116),(R (R Z5839 u56 56) u112 112),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1885 37),(R Z6934 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z247,(R Z4734 u8 8),Z247,Z247⟩,⟨Z1212,Z6092,Z1212,Z1212⟩,⟨(R u108 Z2269 108),(R Z7094 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3352⟩,⟨⟨Z570,(R (R (R Z4885 u8 8) u56 56) u112 112),Z570,Z570⟩,⟨(R u27 Z1402 27),(R Z6464 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2606,(R Z7431 u80 80),Z2606,Z2606⟩,Z3633⟩,⟨⟨(R Z803 u8 8),(R Z5414 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),(R Z6764 u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2802,(R Z7686 u128 128),Z2802,Z2802⟩,Z3873⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4464,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 Z1122 85),Z5954,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1958,Z6972,Z1958,Z1958⟩,(R u121 Z3132 121)⟩,⟨⟨Z331,(R Z4765 u8 8),Z331,Z331⟩,⟨Z1245,Z6162,Z1245,Z1245⟩,⟨(R u47 Z2386 47),(R Z7150 u104 104),(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3415⟩,⟨⟨Z642,Z5065,Z642,Z642⟩,⟨(R u94 Z1477 94),(R Z6572 u104 104),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u116 Z2679 116),(R (R (R Z7467 u80 80) u104 104) u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3689⟩,⟨⟨Z898,(R (R Z5490 u56 56) u112 112),Z898,Z898⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6794,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2856,(R (R Z7775 u104 104) u128 128),Z2856,Z2856⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4568,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1138 94),(R (R Z6008 u46 46) u110 110),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7007,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3211⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4800 u8 8),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R Z1329 u30 30),(R (R Z6317 u80 80) u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u57 Z2490 57),Z7311,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3495⟩,⟨⟨(R u94 Z705 94),Z5142,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1538 94),(R (R Z6626 u104 104) u128 128),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2697 116),(R Z7530 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3775⟩,⟨⟨(R u27 Z951 27),(R Z5604 u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1765,Z6845,Z1765,Z1765⟩,(R u121 Z2937 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4664 u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1178 85),Z6055,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2145 108),(R (R Z7062 u46 46) u110 110),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3271⟩,⟨⟨(R u10 Z483 10),(R (R Z4852 u8 8) u112 112),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1385 91),Z6366,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u116 Z2571 116),(R (R Z7376 u104 104) u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3568⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5309 u56 56),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u27 Z1558 27),Z6721,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7644 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3824⟩,⟨⟨Z1006,Z5751,Z1006,Z1006⟩,⟨Z1831,(R Z6883 u128 128),Z1831,Z1831⟩,(R u121 Z2973 121),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4364,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1035 116),(R (R Z5848 u56 56) u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1891 101),(R (R (R Z6940 u46 46) u80 80) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z272 u38 38),(R (R Z4744 u8 8) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6100 u128 128),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2273 108),(R Z7129 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3373⟩,⟨⟨Z582,(R Z4891 u8 8),Z582,Z582⟩,⟨(R u91 Z1422 91),(R (R Z6472 u46 46) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u116 Z2621 116),(R (R (R Z7447 u46 46) u80 80) u110 110),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3642⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5445,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1616,(R (R Z6773 u46 46) u110 110),Z1616,Z1616⟩,⟨Z2806,(R Z7740 u128 128),Z2806,Z2806⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4508,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5974,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u37 Z1962 37),Z6979,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z347 u69 69),(R Z4774 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1250,Z6258,Z1250,Z1250⟩,⟨(R u47 Z2394 47),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3445⟩,⟨⟨Z647,Z5078,Z647,Z647⟩,⟨(R u85 Z1493 85),Z6590,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2685 116),(R Z7486 u80 80),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3694⟩,⟨⟨Z908,Z5498,Z908,Z908⟩,⟨Z1712,Z6803,Z1712,Z1712⟩,⟨Z2889,Z7794,Z2889,Z2889⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4588,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z6022,Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R Z7014 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3226⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4806 u8 8) u112 112),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u27 Z1363 27),(R (R (R Z6325 u46 46) u80 80) u110 110),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2537,Z7334,Z2537,Z2537⟩,Z3510⟩,⟨⟨(R u47 Z728 47),(R Z5175 u112 112),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u94 Z1542 94),(R (R Z6664 u46 46) u110 110),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u37 Z2703 37),Z7537,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3784⟩,⟨⟨(R u91 Z971 91),(R (R Z5689 u56 56) u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1786,Z6853,Z1786,Z1786⟩,(R u121 Z2943 121),Z4148⟩⟩,⟨⟨⟨Z185,Z4684,Z185,Z185⟩,⟨Z1184,Z6067,Z1184,Z1184⟩,⟨(R u47 Z2188 47),(R Z7072 u80 80),(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3280⟩,⟨⟨(R u27 Z522 27),(R (R Z4861 u8 8) u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),(R Z6371 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u116 Z2578 116),(R Z7399 u80 80),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3575⟩,⟨⟨Z781,Z5342,Z781,Z781⟩,⟨(R u27 Z1566 27),Z6728,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2771,(R Z7652 u104 104),Z2771,Z2771⟩,Z3835⟩,⟨⟨(R Z1013 u52 52),(R (R Z5770 u56 56) u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1847 116),(R (R Z6895 u46 46) u110 110),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2977 121),Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4304,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1022 116),Z5786,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6920,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2982 121)⟩,⟨⟨Z190,Z4708,Z190,Z190⟩,⟨(R u85 Z1190 85),(R Z6072 u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2252 108),(R Z7080 u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3319⟩,⟨⟨(R u91 Z548 91),(R (R Z4869 u8 8) u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z6396,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u116 Z2583 116),(R Z7408 u80 80),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3593⟩,⟨⟨Z790,Z5381,Z790,Z790⟩,⟨(R u91 Z1584 91),Z6738,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2781,(R (R (R Z7661 u46 46) u104 104) u110 110),Z2781,Z2781⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4404,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5860,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z6949,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3105⟩,⟨⟨(R Z297 u69 69),(R Z4755 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1236,Z6122,Z1236,Z1236⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z7137 u104 104),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3382⟩,⟨⟨Z618,(R (R Z4900 u8 8) u56 56),Z618,Z618⟩,⟨(R u91 Z1427 91),(R (R Z6547 u46 46) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2639,(R (R (R Z7455 u46 46) u80 80) u110 110),Z2639,Z2639⟩,Z3653⟩,⟨⟨Z884,(R Z5466 u112 112),Z884,Z884⟩,⟨(R Z1629 u30 30),(R Z6783 u80 80),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2831 u56 56),(R (R Z7757 u46 46) u110 110),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3886⟩⟩,⟨⟨⟨Z88,Z4532,Z88,Z88⟩,⟨(R u85 Z1131 85),Z5996,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z6995 u46 46) u110 110),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,Z3160⟩,⟨⟨Z380,(R Z4781 u8 8),Z380,Z380⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6295 u80 80),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u47 Z2404 47),(R Z7297 u80 80),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3472⟩,⟨⟨(R Z669 u69 69),Z5100,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1531 94),(R (R (R Z6607 u46 46) u104 104) u110 110),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u116 Z2690 116),(R Z7504 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3718⟩,⟨⟨Z932,Z5550,Z932,Z932⟩,⟨Z1736,(R Z6821 u104 104),Z1736,Z1736⟩,⟨(R u57 Z2929 57),(R Z7815 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z6042 u80 80),Z1167,Z1167⟩,⟨(R u121 Z2102 121),Z7034,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u10 Z463 10),(R Z4824 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1378 91),(R (R Z6346 u80 80) u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2559,(R Z7361 u128 128),Z2559,Z2559⟩,Z3543⟩,⟨⟨(R u47 Z739 47),(R Z5218 u56 56),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u94 Z1547 94),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u101 Z2732 101),(R (R Z7554 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3811⟩,⟨⟨(R u91 Z982 91),(R Z5736 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1814,(R Z6861 u104 104),Z1814,Z1814⟩,(R u57 Z2950 57),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1028 116),Z5805,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1879 37),(R (R Z6926 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4724,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,Z6089,Z1201,Z1201⟩,⟨(R u108 Z2263 108),(R Z7087 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3339⟩,⟨⟨(R u91 Z557 91),(R (R Z4879 u8 8) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z6456,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2587,(R Z7425 u80 80),Z2587,Z2587⟩,Z3619⟩,⟨⟨(R Z799 u8 8),Z5406,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),Z6745,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2797,(R (R Z7675 u46 46) u110 110),Z2797,Z2797⟩,Z3863⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4444 u112 112),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1108,(R Z5870 u56 56),Z1108,Z1108⟩,⟨(R u101 Z1937 101),Z6956,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z3116 57)⟩,⟨⟨(R Z322 u8 8),(R (R Z4761 u8 8) u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1242,(R Z6138 u104 104),Z1242,Z1242⟩,⟨(R u101 Z2322 101),(R Z7144 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3388⟩,⟨⟨Z634,Z4981,Z634,Z634⟩,⟨(R (R Z1469 u21 21) u30 30),Z6564,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u116 Z2676 116),(R (R (R (R Z7462 u46 46) u80 80) u104 104) u110 110),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3666⟩,⟨⟨Z892,Z5475,Z892,Z892⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6790 u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2853,(R (R (R Z7770 u46 46) u104 104) u110 110),Z2853,Z2853⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4548,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1135 94),(R Z6000 u104 104),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z2000 101),(R Z7001 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u94 Z3193 94)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4789 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6311 u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u47 Z2444 47),(R Z7305 u80 80),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3488⟩,⟨⟨Z673,Z5138,Z673,Z673⟩,⟨(R u94 Z1535 94),(R Z6622 u104 104),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u116 Z2694 116),Z7522,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3754⟩,⟨⟨(R u27 Z938 27),Z5574,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1761,(R Z6828 u128 128),Z1761,Z1761⟩,⟨(R u121 Z2934 121),(R (R (R Z7841 u46 46) u110 110) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4084⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4652 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1175 85),Z6048,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u10 Z2126 10),Z7054,(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3267⟩,⟨⟨(R u10 Z478 10),(R Z4846 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1382 91),Z6362,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2565 u52 52),Z7368,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3551⟩,⟨⟨(R Z771 u80 80),(R Z5264 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u94 Z1552 94),(R Z6716 u80 80),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u101 Z2740 101),(R Z7565 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3818⟩,⟨⟨Z995,(R Z5748 u56 56),Z995,Z995⟩,⟨Z1819,(R (R (R Z6873 u46 46) u110 110) u128 128),Z1819,Z1819⟩,(R u57 Z2954 57),(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5840 u112 112),Z1032,Z1032⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6936 u80 80),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4735 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6094,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R u108 Z2270 108) u112 112),Z7109,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3353⟩,⟨⟨(R u10 Z576 10),(R (R Z4886 u8 8) u112 112),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1403 27),(R (R Z6469 u46 46) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2613,(R Z7432 u80 80),Z2613,Z2613⟩,Z3635⟩,⟨⟨Z830,Z5415,Z830,Z830⟩,⟨(R u91 Z1598 91),Z6765,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2803,(R (R Z7735 u46 46) u110 110),Z2803,Z2803⟩,Z3874⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4468,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5956,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1959 37),Z6973,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z332,(R Z4766 u8 8),Z332,Z332⟩,⟨Z1247,(R Z6166 u128 128),Z1247,Z1247⟩,⟨(R u47 Z2388 47),(R (R Z7151 u104 104) u128 128),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3432⟩,⟨⟨Z643,(R Z5066 u112 112),Z643,Z643⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R Z6577 u46 46) u110 110),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u116 Z2680 116),(R (R (R Z7476 u46 46) u80 80) u110 110),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3690⟩,⟨⟨Z901,(R Z5491 u112 112),Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6797,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2857,(R (R Z7784 u46 46) u110 110),Z2857,Z2857⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4576 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1139 94),Z6017,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z7008 u128 128),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u47 Z3219 47)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4801 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u94 Z1344 94),(R (R Z6318 u80 80) u104 104),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u57 Z2497 57),(R Z7312 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3496⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5156,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u94 Z1539 94),(R (R Z6627 u104 104) u128 128),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2698 116),(R Z7531 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3776⟩,⟨⟨(R u27 Z954 27),(R Z5613 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1771,(R Z6847 u128 128),Z1771,Z1771⟩,(R u121 Z2939 121),Z4116⟩⟩,⟨⟨⟨Z172,(R Z4668 u112 112),Z172,Z172⟩,⟨Z1180,Z6062,Z1180,Z1180⟩,⟨(R u108 Z2157 108),(R Z7067 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3274⟩,⟨⟨(R u10 Z484 10),(R (R Z4855 u8 8) u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1387 91),Z6368,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2573,(R (R Z7385 u46 46) u110 110),Z2573,Z2573⟩,Z3570⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5317,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u27 Z1559 27),Z6722,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2753,(R (R Z7646 u46 46) u110 110),Z2753,Z2753⟩,Z3825⟩,⟨⟨Z1010,Z5752,Z1010,Z1010⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6886 u80 80),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u121 Z2974 121),Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4368,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,(R (R Z5849 u56 56) u112 112),Z1036,Z1036⟩,⟨(R u101 Z1892 101),(R Z6943 u80 80),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z287,(R Z4751 u8 8),Z287,Z287⟩,⟨Z1231,Z6106,Z1231,Z1231⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z7131 u46 46) u110 110),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3375⟩,⟨⟨(R Z590 u44 44),(R Z4892 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1423 91),Z6534,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u116 Z2623 116),(R Z7450 u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3644⟩,⟨⟨(R u65 Z866 65),Z5448,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1623,Z6776,Z1623,Z1623⟩,⟨Z2821,(R (R (R Z7742 u46 46) u104 104) u110 110),Z2821,Z2821⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4516,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1127 85),Z5982,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6980,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z348 u69 69),(R Z4776 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1251,(R (R Z6270 u46 46) u110 110),Z1251,Z1251⟩,⟨(R u47 Z2395 47),Z7170,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3446⟩,⟨⟨Z656,(R Z5084 u56 56),Z656,Z656⟩,⟨(R u94 Z1527 94),Z6592,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u116 Z2686 116),(R (R Z7487 u80 80) u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3696⟩,⟨⟨Z924,Z5507,Z924,Z924⟩,⟨Z1726,Z6804,Z1726,Z1726⟩,⟨(R u116 Z2892 116),(R Z7795 u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4596 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,(R Z6026 u128 128),Z1155,Z1155⟩,⟨(R u57 Z2070 57),(R (R Z7015 u104 104) u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u47 Z3231 47)⟩,⟨⟨(R u65 Z447 65),(R Z4807 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1365 27),(R (R (R Z6326 u46 46) u80 80) u110 110),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2541,(R Z7335 u104 104),Z2541,Z2541⟩,Z3512⟩,⟨⟨Z729,(R Z5177 u112 112),Z729,Z729⟩,⟨(R u94 Z1543 94),(R (R Z6665 u46 46) u110 110),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u37 Z2706 37),(R Z7538 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3786⟩,⟨⟨(R u91 Z973 91),Z5695,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,Z6854,Z1787,Z1787⟩,(R u121 Z2945 121),Z4156⟩⟩,⟨⟨⟨Z186,Z4688,Z186,Z186⟩,⟨(R u85 Z1186 85),Z6068,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2194 u44 44),(R Z7073 u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3283⟩,⟨⟨(R u27 Z531 27),(R (R Z4864 u8 8) u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),(R Z6372 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u116 Z2579 116),(R Z7401 u80 80),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3577⟩,⟨⟨Z783,Z5351,Z783,Z783⟩,⟨(R u27 Z1570 27),Z6729,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7654 u46 46) u110 110),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3839⟩,⟨⟨(R Z1014 u52 52),(R Z5773 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1848,Z6899,Z1848,Z1848⟩,(R u121 Z2978 121),(R Z4288 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4308,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1025 116),Z5788,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1859 108),Z6922,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z191,(R Z4712 u56 56),Z191,Z191⟩,⟨Z1193,(R (R Z6077 u46 46) u110 110),Z1193,Z1193⟩,⟨(R u108 Z2253 108),(R (R Z7081 u80 80) u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3321⟩,⟨⟨(R u91 Z550 91),(R Z4870 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),(R Z6398 u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2584,(R Z7409 u80 80),Z2584,Z2584⟩,Z3596⟩,⟨⟨Z793,(R Z5397 u112 112),Z793,Z793⟩,⟨(R u91 Z1585 91),Z6739,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2790,(R Z7664 u104 104),Z2790,Z2790⟩,Z3860⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4416,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5861,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z6950,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z298 u69 69),(R Z4757 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1237,Z6130,Z1237,Z1237⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7139 u46 46) u110 110),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3384⟩,⟨⟨Z619,(R Z4901 u8 8),Z619,Z619⟩,⟨(R u91 Z1428 91),(R (R Z6548 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2646,(R Z7458 u80 80),Z2646,Z2646⟩,Z3658⟩,⟨⟨Z885,(R Z5469 u56 56),Z885,Z885⟩,⟨(R u94 Z1634 94),(R Z6784 u80 80),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2839,(R (R (R Z7758 u46 46) u110 110) u128 128),Z2839,Z2839⟩,Z3891⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4536,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z1132 94),(R Z5997 u104 104),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1974 37),Z6998,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z3180 u30 30)⟩,⟨⟨Z382,(R Z4782 u8 8),Z382,Z382⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6296 u80 80),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u47 Z2406 47),(R (R Z7299 u80 80) u104 104),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3475⟩,⟨⟨(R Z670 u69 69),Z5101,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1532 94),(R (R (R Z6608 u46 46) u104 104) u110 110),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u116 Z2691 116),(R (R Z7506 u46 46) u110 110),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3719⟩,⟨⟨Z933,Z5557,Z933,Z933⟩,⟨(R Z1737 u38 38),(R (R Z6823 u46 46) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2930 121),(R (R Z7816 u104 104) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4064⟩⟩,⟨⟨⟨Z141,(R Z4624 u112 112),Z141,Z141⟩,⟨(R Z1169 u21 21),(R Z6043 u80 80),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2106 121),(R Z7035 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u10 Z471 10),(R Z4828 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1379 91),Z6354,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2560,(R Z7362 u104 104),Z2560,Z2560⟩,Z3545⟩,⟨⟨(R u47 Z742 47),Z5219,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u94 Z1548 94),(R Z6712 u128 128),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u101 Z2734 101),(R (R Z7555 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3813⟩,⟨⟨Z985,(R Z5737 u112 112),Z985,Z985⟩,⟨Z1815,(R (R Z6862 u104 104) u128 128),Z1815,Z1815⟩,(R u57 Z2951 57),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4332,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,Z5814,Z1029,Z1029⟩,⟨(R u37 Z1880 37),Z6930,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4728,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1202,Z6090,Z1202,Z1202⟩,⟨(R u108 Z2264 108),(R (R Z7089 u46 46) u110 110),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3341⟩,⟨⟨Z565,(R Z4882 u8 8),Z565,Z565⟩,⟨(R u27 Z1400 27),Z6460,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2592,(R (R Z7426 u80 80) u104 104),Z2592,Z2592⟩,Z3620⟩,⟨⟨(R Z801 u8 8),Z5407,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z6746,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2800,(R (R Z7676 u46 46) u110 110),Z2800,Z2800⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4448,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R Z5871 u56 56),Z1111,Z1111⟩,⟨(R u101 Z1938 101),Z6957,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z323 u8 8),(R Z4762 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1243,(R (R Z6146 u46 46) u110 110),Z1243,Z1243⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R (R Z7146 u46 46) u104 104) u110 110),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3390⟩,⟨⟨Z639,Z5020,Z639,Z639⟩,⟨(R Z1470 u30 30),(R Z6566 u128 128),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2677 116),(R (R Z7465 u80 80) u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3668⟩,⟨⟨Z894,Z5479,Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6791 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2854,(R Z7773 u104 104),Z2854,Z2854⟩,(R Z3991 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4552,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 Z1136 94),(R (R Z6005 u46 46) u110 110),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2016,(R (R Z7003 u46 46) u110 110),Z2016,Z2016⟩,(R u94 Z3202 94)⟩,⟨⟨(R Z402 u104 104),(R (R Z4792 u8 8) u112 112),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6312 u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u47 Z2445 47),Z7308,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3489⟩,⟨⟨(R u10 Z676 10),Z5139,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u94 Z1536 94),(R Z6624 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u116 Z2695 116),(R (R Z7525 u46 46) u110 110),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3756⟩,⟨⟨(R u27 Z941 27),Z5575,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1762,(R Z6840 u104 104),Z1762,Z1762⟩,⟨(R u121 Z2935 121),(R (R (R Z7842 u46 46) u110 110) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4088⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4656 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1176 85),Z6053,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u10 Z2137 10),Z7058,(R u10 Z2137 10),(R u10 Z2137 10)⟩,Z3268⟩,⟨⟨(R u10 Z480 10),(R Z4847 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1383 91),Z6363,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u116 Z2568 116),(R (R (R Z7371 u46 46) u104 104) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3563⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5276,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1553,Z6717,Z1553,Z1553⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7566 u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3820⟩,⟨⟨Z1001,(R Z5749 u56 56),Z1001,Z1001⟩,⟨Z1822,Z6881,Z1822,Z1822⟩,(R u57 Z2955 57),(R Z4240 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4356 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1033 116),(R (R Z5843 u56 56) u112 112),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1889 101),(R Z6937 u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3052⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4736 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6096,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z7112 u46 46) u110 110),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3359⟩,⟨⟨(R u10 Z577 10),(R (R Z4888 u8 8) u112 112),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u27 Z1404 27),(R (R Z6470 u46 46) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2616 u52 52),(R (R Z7433 u80 80) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3639⟩,⟨⟨(R Z852 u21 21),Z5417,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1606,Z6770,Z1606,Z1606⟩,⟨Z2804,Z7738,Z2804,Z2804⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4472,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1124 85),Z5958,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z6974 u104 104),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 Z3137 121)⟩,⟨⟨Z334,(R Z4767 u8 8),Z334,Z334⟩,⟨Z1248,Z6238,Z1248,Z1248⟩,⟨(R u47 Z2389 47),(R (R Z7160 u46 46) u110 110),(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3441⟩,⟨⟨Z644,Z5072,Z644,Z644⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z6579 u46 46) u110 110),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u116 Z2682 116),(R (R (R Z7477 u46 46) u80 80) u110 110),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3691⟩,⟨⟨Z903,Z5496,Z903,Z903⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6798 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2858,(R (R Z7785 u46 46) u110 110),Z2858,Z2858⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4580,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z6018,Z1140,Z1140⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z7010 u46 46) u104 104) u110 110),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u47 Z3221 47)⟩,⟨⟨Z406,(R Z4802 u8 8),Z406,Z406⟩,⟨(R u94 Z1351 94),(R (R Z6319 u80 80) u104 104),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u57 Z2503 57),(R (R Z7314 u46 46) u110 110),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3508⟩,⟨⟨Z724,(R Z5165 u112 112),Z724,Z724⟩,⟨(R u94 Z1540 94),(R (R Z6628 u104 104) u128 128),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2699 116),(R (R Z7533 u46 46) u110 110),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3780⟩,⟨⟨(R u91 Z964 91),Z5616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,(R Z6848 u104 104),Z1773,Z1773⟩,(R u121 Z2940 121),Z4120⟩⟩,⟨⟨⟨Z178,(R Z4672 u112 112),Z178,Z178⟩,⟨Z1182,Z6065,Z1182,Z1182⟩,⟨(R (R Z2168 u74 74) u110 110),(R Z7068 u80 80),(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,Z3276⟩,⟨⟨(R u10 Z485 10),(R Z4856 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1388 91),(R Z6369 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2574,(R (R Z7386 u46 46) u110 110),Z2574,Z2574⟩,Z3572⟩,⟨⟨Z778,Z5321,Z778,Z778⟩,⟨(R u27 Z1560 27),(R Z6723 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2758,Z7649,Z2758,Z2758⟩,Z3830⟩,⟨⟨(R Z1011 u52 52),Z5760,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6891,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u121 Z2975 121),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5850 u112 112),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R Z6944 u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R Z294 u69 69),(R Z4752 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1233,(R Z6110 u80 80),Z1233,Z1233⟩,⟨(R (R u108 Z2275 108) u112 112),Z7134,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3376⟩,⟨⟨(R u108 Z600 108),(R (R Z4894 u8 8) u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1424 91),Z6536,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u116 Z2626 116),(R Z7451 u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3645⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5452,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1625,Z6777,Z1625,Z1625⟩,⟨(R Z2827 u56 56),(R Z7745 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4520,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1128 85),Z5990,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1970 37),(R Z6981 u128 128),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z349 u69 69),(R (R Z4777 u8 8) u112 112),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1253,Z6286,Z1253,Z1253⟩,⟨(R u47 Z2398 47),(R Z7171 u128 128),(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3449⟩,⟨⟨(R Z665 u69 69),Z5090,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1528 94),(R Z6598 u128 128),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u116 Z2687 116),(R (R Z7488 u80 80) u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3707⟩,⟨⟨Z929,Z5508,Z929,Z929⟩,⟨(R Z1733 u38 38),(R Z6805 u128 128),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2898 116),(R (R (R Z7805 u46 46) u104 104) u110 110),(R u116 Z2898 116),(R u116 Z2898 116)⟩,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4608 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1156,Z6030,Z1156,Z1156⟩,⟨(R u121 Z2093 121),(R (R Z7024 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3233⟩,⟨⟨(R u65 Z450 65),(R (R Z4809 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1372 27),(R Z6338 u80 80),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2547,(R (R Z7337 u46 46) u110 110),Z2547,Z2547⟩,Z3515⟩,⟨⟨(R u47 Z731 47),Z5191,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u94 Z1544 94),(R (R Z6666 u46 46) u110 110),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u37 Z2708 37),(R (R (R Z7540 u46 46) u104 104) u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3789⟩,⟨⟨(R u91 Z977 91),(R Z5713 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,(R Z6855 u128 128),Z1788,Z1788⟩,(R u57 Z2947 57),(R Z4164 u112 112)⟩⟩,⟨⟨⟨Z187,Z4692,Z187,Z187⟩,⟨(R u85 Z1187 85),(R Z6069 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2198 108),(R (R Z7074 u80 80) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u91 Z541 91),(R Z4865 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),(R (R Z6380 u46 46) u110 110),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u116 Z2580 116),(R Z7402 u80 80),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3579⟩,⟨⟨Z784,Z5357,Z784,Z784⟩,⟨(R u27 Z1571 27),(R Z6730 u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7657,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3841⟩,⟨⟨Z1018,Z5778,Z1018,Z1018⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6900 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2979 121),Z4292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28250 ok28250)
