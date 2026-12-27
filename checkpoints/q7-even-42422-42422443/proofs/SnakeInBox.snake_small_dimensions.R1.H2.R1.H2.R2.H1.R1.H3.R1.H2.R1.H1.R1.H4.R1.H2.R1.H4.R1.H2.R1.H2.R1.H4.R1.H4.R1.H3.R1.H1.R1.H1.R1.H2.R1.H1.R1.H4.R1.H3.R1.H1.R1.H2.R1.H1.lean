import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s40495 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 7231817308207136849932) (lf 57349)) (node (lf 125906229436579) (lf 16107536451) (lf 8781532987974186729532) (lf 125906229436579)) (node (lf 98531217821735768226848834) (lf 131952669949980) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8855504637150434525356) (lf 136355548954720) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9740061028098481635332) (lf 3514795) (lf 7231817309306648477710) (lf 9740061028098481635332)) (node (lf 7449468971) (lf 1116994971498381370) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 131956696973340) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 12013699092) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 837753102903230488) (lf 936830091722571796) (lf 29139004497941)) (node (lf 1564823) (lf 131955758227542) (lf 1564823) (lf 1564823)) (node (lf 1007707) (lf 9150395800859894513704) (lf 1007707) (lf 1007707)) (node (lf 9445872513900345131196) (lf 13960110160) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 837756402512576650) (lf 900806796221415454) (lf 129752707727386) (lf 837756402512576650)) (node (lf 139101174472877) (lf 6862900447727854010392) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604257418382426180) (lf 9298194936729743179822) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3416479) (lf 7674584199774221926408) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335429) (lf 3350935) (lf 846753699786473484) (lf 1335429)) (node (lf 1368103) (lf 963877534318641198) (lf 114362363281476) (lf 1368103)) (node (lf 114362699776136) (lf 1035923578652311580) (lf 114362699776136) (lf 114362699776136)) (node (lf 140203907735727) (lf 74770213584904) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 352267) (lf 3260781) (lf 999877188910399502) (lf 352267)) (node (lf 4362461225) (lf 1035933476740448320) (lf 4362461225) (lf 4362461225)) (node (lf 14698586323) (lf 756691605259616286) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 1153006175592538138) (lf 2040055) (lf 2040055))) (node (node (lf 7822230218758660702340) (lf 131951596429336) (lf 1153002877057810452) (lf 7822230218758660702340)) (node (lf 8120639513) (lf 138546787385355) (lf 8120639513) (lf 8120639513)) (node (lf 6510256157) (lf 8486529186987256873000) (lf 6510256157) (lf 6510256157)) (node (lf 141304358887615) (lf 16577839214) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302559) (lf 94569275416616) (lf 8781532974780047196196) (lf 1302559)) (node (lf 4228243487) (lf 6862999526919656341528) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 1144013269855109172) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 103363220307976) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3539273) (lf 8707745985290935238668) (lf 2483101701)) (node (lf 1384489) (lf 900818890849321012) (lf 1062971565098647622) (lf 1384489)) (node (lf 1695883) (lf 102261024309276) (lf 1695883) (lf 1695883)) (node (lf 132507124990160) (lf 1153057303420731400) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9961593105864873598986) (lf 3408249) (lf 1071934784022298638) (lf 9961593105864873598986)) (node (lf 93089501971846011145191444) (lf 1026930679290298440) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416725) (lf 9150422816960100646942) (lf 16443416725) (lf 16443416725)) (node (lf 8389615707) (lf 122052099334186) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253401) (lf 95662008287260) (lf 90170288537626) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 131956831969382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418591) (lf 131954281644096) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808577) (lf 5682236760618164142088) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12819095695) (lf 963862688562855976) (lf 140748495257636) (lf 12819095695)) (node (lf 8657575999) (lf 1026904284635856920) (lf 8657575999) (lf 8657575999)) (node (lf 7449960547) (lf 9150611983537613340730) (lf 7449960547) (lf 7449960547)) (node (lf 3195163) (lf 8707800026287440527368) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 130851279847436) (lf 13221666949)) (node (lf 58827026554915) (lf 1135006071473012788) (lf 9445795929609149972560) (lf 58827026554915)) (node (lf 6376005711) (lf 1026937269984591900) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 936847138313863182) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 3309953) (lf 6936669407425293664276) (lf 1204243)) (node (lf 516153) (lf 1035944471856726100) (lf 516153) (lf 516153)) (node (lf 16711868617) (lf 783720904437121064) (lf 16711868617) (lf 16711868617)) (node (lf 8389615725) (lf 16577495108) (lf 8389615725) (lf 8389615725))) (node (node (lf 101715094446217) (lf 126453166161948) (lf 882790194058133530) (lf 101715094446217)) (node (lf 35738221977629) (lf 1144050657881211000) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329681) (lf 136355549380728) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224686273) (lf 7674512142180183867400) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15235063971) (lf 95669055479854) (lf 129749620408362) (lf 15235063971)) (node (lf 1859779) (lf 86867861291036) (lf 1859779) (lf 1859779)) (node (lf 1639378441399517284) (lf 9298113886230101524552) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227941) (lf 78074720927756) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548869) (lf 3408183) (lf 84671790792716) (lf 548869)) (node (lf 125906229469349) (lf 138550008963196) (lf 1071960072789737532) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 98967589650460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1144050653250650208) (lf 1957999) (lf 1957999))) (node (node (lf 9740205152083657170948) (lf 3457381) (lf 8707556835206096961550) (lf 9740205152083657170948)) (node (lf 7449468943) (lf 1144016569262653498) (lf 7449468943) (lf 7449468943)) (node (lf 184723389923400) (lf 1135033558256893980) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712114357) (lf 738675004706947098) (lf 16712114357) (lf 16712114357))) (node (node (lf 46732801155093) (lf 900827138058944536) (lf 7231970434992514236436) (lf 46732801155093)) (node (lf 2023575) (lf 1135024766928781398) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 9298023796645367906344) (lf 16846151899) (lf 16846151899)) (node (lf 1153060609204256956) (lf 1071971067906097203) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8043618172539877081226) (lf 963877533244899358) (lf 936838887815594020) (lf 8043618172539877081226)) (node (lf 1135012671898730676) (lf 774711505085333528) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 130307497681061) (lf 837768493180338228) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178761) (lf 9445471630853560107016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3547567) (lf 999876089398771724) (lf 1335431)) (node (lf 6912598055) (lf 1035923581135798318) (lf 122058944790596) (lf 6912598055)) (node (lf 745539) (lf 864790088797028380) (lf 745539) (lf 745539)) (node (lf 140203773255855) (lf 882803942382665736) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1155085) (lf 3211631) (lf 846754799969337358) (lf 1155085)) (node (lf 20401618984) (lf 131954483134528) (lf 20401618984) (lf 20401618984)) (node (lf 14698569875) (lf 1135001674701570078) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 936838887815667748) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 1134990678310223896) (lf 8781587009179482718228) (lf 1677910035)) (node (lf 16711622837) (lf 139647305891936) (lf 16711622837) (lf 16711622837)) (node (lf 1567305452923551772) (lf 1144046258022760488) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 140204578693311) (lf 5682227753418909384712) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 52228882882575) (lf 783718698635870248) (lf 1062939679261245476) (lf 52228882882575)) (node (lf 12953575599) (lf 8486313005409049673752) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012120989734) (lf 864793389479493690) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391763) (lf 8191237149027105013768) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 9395814412) (lf 4630618117)) (node (lf 3825541157) (lf 963869285632622644) (lf 15972810822) (lf 3825541157)) (node (lf 1794187) (lf 1116994970222805020) (lf 1794187) (lf 1794187)) (node (lf 1007733) (lf 98415686270988) (lf 1007733) (lf 1007733))) (node (node (lf 13892837519) (lf 3506553) (lf 8707800029585975410702) (lf 13892837519)) (node (lf 103916265447589) (lf 1117002668079775816) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470535) (lf 963857188119035934) (lf 52232641470535) (lf 52232641470535)) (node (lf 8255266875) (lf 882808893070671932) (lf 8255266875) (lf 8255266875))) (node (node (lf 1261021641035644936) (lf 107214866432028) (lf 84667093303322) (lf 1261021641035644936)) (node (lf 855787295844221082) (lf 1135033563021803622) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245099679) (lf 109962706288712) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889394241) (lf 7231763262812585050120) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122608365592719) (lf 1026913083346157608) (lf 12616957994) (lf 122608365592719)) (node (lf 11806492703664705601592) (lf 1134990677303361560) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255266859) (lf 900825485033406528) (lf 8255266859) (lf 8255266859)) (node (lf 3375389) (lf 8707863076682223829000) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 6051198666989325418510) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 864793392365174842) (lf 130857722298476) (lf 10994736881380117200906)) (node (lf 7449731143) (lf 1026938369496236060) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 9530433550) (lf 1859763) (lf 1859763))) (node (node (lf 82814444134824463330082835) (lf 83572212072472) (lf 84672327663636) (lf 82814444134824463330082835)) (node (lf 516119) (lf 1117009265149542484) (lf 516119) (lf 516119)) (node (lf 14295834777) (lf 94569275064360) (lf 14295834777) (lf 14295834777)) (node (lf 8658067517) (lf 114357195898950) (lf 8658067517) (lf 8658067517))) (node (node (lf 1253513) (lf 16106676252) (lf 8707745992987516633114) (lf 1253513)) (node (lf 11658630518499585720348) (lf 756688302966538264) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6913040483) (lf 1144050656337707128) (lf 6913040483) (lf 6913040483)) (node (lf 1157564759124410560) (lf 8781316786604770230280) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 55528088969251) (lf 107214867365946) (lf 13959299114) (lf 55528088969251)) (node (lf 11953868501719538221060) (lf 1116979577059786780) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104396091621) (lf 1135039060915486792) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195179) (lf 6051198665889813790732) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548871) (lf 3522871) (lf 6936714439023520940044) (lf 548871)) (node (lf 125905692565637) (lf 810743599766863918) (lf 130854501072956) (lf 125905692565637)) (node (lf 44535120453641) (lf 116559775957020) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538450182222) (lf 9298276032309361573990) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13490004101) (lf 3424615) (lf 738668408912248846) (lf 13490004101)) (node (lf 131403384938639) (lf 954868683447631936) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 1135043453861691420) (lf 16174948559) (lf 16174948559)) (node (lf 16443547861) (lf 98416626024474) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840616371454885892) (lf 963877532842246168) (lf 7674728321559367811092) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 125357412614240) (lf 3825639465) (lf 3825639465)) (node (lf 1126021967331868826) (lf 9371846801737359360040) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457138711704186634747966) (lf 16577708126) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 33537051025421) (lf 1026927928028200990) (lf 1071946878649974820) (lf 33537051025421)) (node (lf 1564735) (lf 756688306724732952) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 9297996781644673400884) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178765) (lf 936823494652805128) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1152998479011069964) (lf 1597579)) (node (lf 11342766215) (lf 1116988374428614702) (lf 140750642741316) (lf 11342766215)) (node (lf 1695949) (lf 1026919677798285340) (lf 1695949) (lf 1695949)) (node (lf 9372026984762365821102) (lf 936823494652878856) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 107761669537806) (lf 1206980094170578948)) (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 7852433477) (lf 810734800788160542) (lf 7852433477) (lf 7852433477)) (node (lf 1693423836756623416) (lf 11006828580) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5838725143) (lf 86870746972188) (lf 129752305074196) (lf 5838725143)) (node (lf 16711622825) (lf 131956697751652) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 837768498280611892) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 630578719320277000) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399830) (lf 837761898996252712) (lf 114360215797796) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 8486340027006813945880) (lf 12819325087) (lf 12819325087)) (node (lf 135255434215590) (lf 9371846811632964010042) (lf 135255434215590) (lf 135255434215590)) (node (lf 3277077) (lf 936823494653034504) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 8191291194421656813580) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 1026919680415924276) (lf 1153052355081388102) (lf 10920724715757726105608)) (node (lf 15906513101) (lf 131954280759324) (lf 15906513101) (lf 15906513101)) (node (lf 811091) (lf 135799081844748) (lf 811091) (lf 811091))) (node (node (lf 14026924173) (lf 3391869) (lf 8781650056275731136526) (lf 14026924173)) (node (lf 103915996881045) (lf 1144024265844047944) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038163) (lf 131951999320094) (lf 14967038163) (lf 14967038163)) (node (lf 16980598971) (lf 12617932860) (lf 16980598971) (lf 16980598971))) (node (node (lf 1261038683667202056) (lf 109964249595932) (lf 1071941381091835930) (lf 1261038683667202056)) (node (lf 1126004372998078618) (lf 136355549569144) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144036915530088654) (lf 963886880033259604) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304359002361) (lf 8707502788712033533960) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1581215) (lf 131952670761000) (lf 999906875724562474) (lf 1581215)) (node (lf 17248559293) (lf 9150620972045170425880) (lf 17248559293) (lf 17248559293)) (node (lf 16846266603) (lf 131954281021504) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 130851011411976) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3293533) (lf 666610814874189838) (lf 9597689991)) (node (lf 130304812884109) (lf 954865384912748602) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 1144031961552699420) (lf 7449731087) (lf 7449731087)) (node (lf 8121131109) (lf 693635714461679636) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 756688309610414104) (lf 6936714443421567451156) (lf 10403111059)) (node (lf 1564857) (lf 1144030862913814612) (lf 1564857) (lf 1564857)) (node (lf 117661972889752) (lf 6641611585233067819048) (lf 117661972889752) (lf 117661972889752)) (node (lf 141304224768237) (lf 573491) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 32437673631771) (lf 138547794247708) (lf 1062934181703106586) (lf 32437673631771)) (node (lf 106115557187765) (lf 963853888912588824) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772459235) (lf 8412553062806469427246) (lf 15772459235) (lf 15772459235)) (node (lf 3162371) (lf 7231817306008113594376) (lf 3162371) (lf 3162371))) (node (node (lf 10773348921001831055364) (lf 116559776407636) (lf 14898937898) (lf 10773348921001831055364)) (node (lf 125908377247941) (lf 810740295393411100) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104396091565) (lf 1117009263874277460) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211569) (lf 666609715362562060) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 8191093036038052151308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 900815592314437678) (lf 1062957271447289924) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 810743593928343580) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735787) (lf 806221308240166920) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7379454317793297612932) (lf 3441003) (lf 846754799298101262) (lf 7379454317793297612932)) (node (lf 130853629116558) (lf 105562445185088) (lf 130853629116558) (lf 130853629116558)) (node (lf 1080978823360118984) (lf 6641584558137745408030) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 991351) (lf 1112503467505221658) (lf 991351) (lf 991351))) (node (node (lf 117110136316053) (lf 1026927927625547800) (lf 936830091722801172) (lf 117110136316053)) (node (lf 4362543129) (lf 16106913859) (lf 4362543129) (lf 4362543129)) (node (lf 8389353557) (lf 1035920280117837864) (lf 8389353557) (lf 8389353557)) (node (lf 141304358985967) (lf 15838666860) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1946329101) (lf 1116999920575774750) (lf 882795691616272420) (lf 1946329101)) (node (lf 8523358271) (lf 131952939302936) (lf 8523358271) (lf 8523358271)) (node (lf 1062975421309026468) (lf 954862083492184116) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293453) (lf 1071931485487185928) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 882782497476739084) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 837768496066019380) (lf 1062963868517138502) (lf 11745419399)) (node (lf 1679499) (lf 1135006070465789980) (lf 1679499) (lf 1679499)) (node (lf 132507192107217) (lf 12013600776) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 25840603750407) (lf 3473779) (lf 936826793187917838) (lf 25840603750407)) (node (lf 1466531) (lf 954873085252239432) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 9297969747952281223198) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315284664) (lf 114354578415658) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671546503) (lf 11543863324) (lf 6936714446720102334490) (lf 10671546503)) (node (lf 33539064422427) (lf 1135032463510175844) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825498701855) (lf 131953878990906) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841401) (lf 8707493781512778776584) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12819095707) (lf 900812293779554344) (lf 122056797306916) (lf 12819095707)) (node (lf 17114325151) (lf 900803494800850968) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 131953878368314) (lf 7449976939) (lf 7449976939)) (node (lf 3473689) (lf 1071931485487415304) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 9445669791436188024844) (lf 10000375941)) (node (lf 101166412513444) (lf 131953476067380) (lf 129756331606096) (lf 101166412513444)) (node (lf 15906480269) (lf 131954817695772) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 12013633548) (lf 2007267) (lf 2007267))) (node (node (lf 1155209) (lf 3441023) (lf 8781713106670514438158) (lf 1155209)) (node (lf 9002857885867424759972) (lf 116557561462868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 9150611968144450551838) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 135802839941188) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253527) (lf 6442680331) (lf 8191201130125690634266) (lf 1253527)) (node (lf 68723839311931) (lf 139654084452478) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144036915261587614) (lf 16107536480) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304358969537) (lf 6051198663690790535176) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 2885984291) (lf 1134999474403246120) (lf 1153029265336860714) (lf 2885984291)) (node (lf 565315) (lf 783713199668314140) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 1117024661869101120) (lf 1941613) (lf 1941613)) (node (lf 3457315) (lf 639588115719241740) (lf 3457315) (lf 3457315)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 9445399576558056931342) (lf 11208351879)) (node (lf 129754989961356) (lf 1026927929907249210) (lf 129754989961356) (lf 129754989961356)) (node (lf 16040845519) (lf 136347495694364) (lf 16040845519) (lf 16040845519)) (node (lf 8389566549) (lf 135799618715668) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 783709907374686232) (lf 90169885884436) (lf 1220629)) (node (lf 1564851) (lf 1026938375871692886) (lf 1564851) (lf 1564851)) (node (lf 136353670561944) (lf 6862999535715749363752) (lf 136353670561944) (lf 136353670561944)) (node (lf 141304224719037) (lf 135805658841158) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85232590957989897477251082) (lf 878294296917508126) (lf 114359544709146) (lf 85232590957989897477251082)) (node (lf 139100906021045) (lf 131951596109848) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 1035923578652721198) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 8707556831907562078216) (lf 3260675) (lf 3260675))) (node (node (lf 99517145063587) (lf 125355869429860) (lf 15972810794) (lf 99517145063587)) (node (lf 8412670170696942895236) (lf 963862685005709340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497500845) (lf 131955757416534) (lf 130307497500845) (lf 130307497500845)) (node (lf 3326257) (lf 9445399575458545303564) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 693631313126834188) (lf 90117)) (node (lf 99517413531813) (lf 16107724972) (lf 9445615774628938547260) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 1116985074618007580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368015970476) (lf 138554572243040) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9740205143286557491204) (lf 3539297) (lf 693632412638461966) (lf 9740205143286557491204)) (node (lf 3154436111) (lf 1116999922454822970) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412361) (lf 1117018059967332380) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980582645) (lf 9933086740) (lf 16980582645) (lf 16980582645))) (node (node (lf 46731190542357) (lf 878304192119652376) (lf 999880487445282836) (lf 46731190542357)) (node (lf 2023615) (lf 1117010364661170262) (lf 2023615) (lf 2023615)) (node (lf 745499) (lf 8486340035802906968104) (lf 745499) (lf 745499)) (node (lf 1153060609606975676) (lf 13959618640) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 981871590588432522) (lf 900827138461597726) (lf 130852219371546) (lf 981871590588432522)) (node (lf 139100905971885) (lf 711652310450946072) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426148) (lf 1135039059170656302) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3514795) (lf 8191093033839028895752) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597573) (lf 3440961) (lf 882782497342308364) (lf 1597573)) (node (lf 3154452519) (lf 95666840535086) (lf 8707800059272789360708) (lf 3154452519)) (node (lf 745551) (lf 131953072652316) (lf 745551) (lf 745551)) (node (lf 140203773485231) (lf 98415417835528) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155211) (lf 3309933) (lf 9529802766) (lf 1155211)) (node (lf 167130062766120) (lf 1035935129564659776) (lf 167130062766120) (lf 167130062766120)) (node (lf 14295916691) (lf 8486258965512056012830) (lf 14295916691) (lf 14295916691)) (node (lf 2089207) (lf 90163376373796) (lf 2089207) (lf 2089207))) (node (node (lf 954862087049461892) (lf 131954482806808) (lf 8191291198819703324692) (lf 954862087049461892)) (node (lf 12953526453) (lf 138547794247776) (lf 12953526453) (lf 12953526453)) (node (lf 8389402653) (lf 9298185926231953539112) (lf 8389402653) (lf 8389402653)) (node (lf 141304358756543) (lf 17180917811) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 17044242358287) (lf 94569274826792) (lf 936838887815823396) (lf 17044242358287)) (node (lf 8523341871) (lf 7896017195049270280216) (lf 8523341871) (lf 8523341871)) (node (lf 61029808365639) (lf 9150620987438333214772) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260687) (lf 8781496930589865377800) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 8781532961585907662860) (lf 4630585349)) (node (lf 2751782949) (lf 900827139937992756) (lf 1071978764487606342) (lf 2751782949)) (node (lf 1794243) (lf 1026922976333217820) (lf 1794243) (lf 1794243)) (node (lf 1153054011731837136) (lf 806225706555179020) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 81605370723245044522893318) (lf 3424633) (lf 1152999578522927118) (lf 81605370723245044522893318)) (node (lf 93091568025198314593337380) (lf 1035937874786959432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 9297996769550045495326) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 417834) (lf 8389615675) (lf 8389615675))) (node (node (lf 13745439023113) (lf 107214061027356) (lf 8781388854094412939290) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 1117019160754192486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 1116998272247857216) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023611969) (lf 6051171642093026263048) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14966579343) (lf 963877533915988008) (lf 8781713118765142343716) (lf 14966579343)) (node (lf 4362575929) (lf 1035911484024815640) (lf 4362575929) (lf 4362575929)) (node (lf 8255299691) (lf 9150620990736868098106) (lf 8255299691) (lf 8255299691)) (node (lf 3277083) (lf 8781587002582412951560) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 140746884644876) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 1135014320561684532) (lf 9445804936808404729936) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 131955623100444) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1112503466699915278) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 3342721) (lf 7231817312605183361044) (lf 1812111379)) (node (lf 466983) (lf 1035944475614822484) (lf 466983) (lf 466983)) (node (lf 14430052505) (lf 837764099965665320) (lf 14430052505) (lf 14430052505)) (node (lf 8389615677) (lf 1062957276212330564) (lf 8389615677) (lf 8389615677))) (node (node (lf 10268876937) (lf 126456924258332) (lf 7674728324857902694426) (lf 10268876937)) (node (lf 68723839311925) (lf 1144052853146370172) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838161) (lf 138554572636284) (lf 8657838161) (lf 8657838161)) (node (lf 141303956250817) (lf 8191020976244990836744) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1017911383462019235) (lf 107214062059566) (lf 130849266253866) (lf 1017911383462019235)) (node (lf 1613893) (lf 1026907583170199580) (lf 1613893) (lf 1613893)) (node (lf 200119438647396) (lf 1117002666804510792) (lf 200119438647396) (lf 200119438647396)) (node (lf 3309861) (lf 8781289767206029213708) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 8707556834106585333772) (lf 90119)) (node (lf 125905424130181) (lf 138551552737404) (lf 114361826410556) (lf 125905424130181)) (node (lf 1646665) (lf 102266124582940) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 1144052852273938528) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268778631) (lf 3539301) (lf 738668407033200654) (lf 10268778631)) (node (lf 25841409253391) (lf 1144021520219095098) (lf 25841409253391) (lf 25841409253391)) (node (lf 184724396580942) (lf 136355548954652) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980549861) (lf 84665818234906) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190509573) (lf 954846693215076376) (lf 846758098504220692) (lf 46731190509573)) (node (lf 9076653869361316282518) (lf 1144031962425442390) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 7822320299542938452008) (lf 14967070875) (lf 14967070875)) (node (lf 2089087) (lf 1071971072536854608) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 86870747512862) (lf 999889283538305060) (lf 15944730714125)) (node (lf 1135012671898730668) (lf 6641584554839210524696) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 125909316706469) (lf 8412553066105004310580) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211529) (lf 846751500763217928) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3178821) (lf 9395585036) (lf 1597575)) (node (lf 6912532487) (lf 131953073414190) (lf 8781650085962545086532) (lf 6912532487)) (node (lf 876611) (lf 900818886352863260) (lf 876611) (lf 876611)) (node (lf 9372026984762366017742) (lf 882780301741817864) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1206980094170578948) (lf 3285391) (lf 103363622961166) (lf 1206980094170578948)) (node (lf 1466419) (lf 1116998270033264704) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 7895990176750040891422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756623476) (lf 936847139790258212) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 9445669795834234535956) (lf 2080579607)) (node (lf 12953526441) (lf 139651063988320) (lf 12953526441) (lf 12953526441)) (node (lf 1567320846489042972) (lf 9298275998224501112872) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 140203773386943) (lf 630578717441228808) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52231030431759) (lf 878297596123529256) (lf 1071946878650204196) (lf 52231030431759)) (node (lf 12953575583) (lf 7896044216647034552344) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526567) (lf 1080973874214535226) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490067) (lf 107761266884616) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 1062926485121712140) (lf 2483200005)) (node (lf 2751766537) (lf 98962489376779) (lf 17180917830) (lf 2751766537)) (node (lf 1925259) (lf 1135009369000722460) (lf 1925259) (lf 1925259)) (node (lf 958547) (lf 135799081615372) (lf 958547) (lf 958547))) (node (node (lf 7600842271574514024582) (lf 3539321) (lf 8781587005880947834894) (lf 7600842271574514024582)) (node (lf 103916265447573) (lf 1117002671837872200) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 9298122870339612098590) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114833147) (lf 1112496872717058108) (lf 17114833147) (lf 17114833147))) (node (node (lf 1261038683667218452) (lf 105562444922908) (lf 936833390257455130) (lf 1261038683667218452)) (node (lf 1126004373065261234) (lf 1144040758518464614) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699612319) (lf 131954818515016) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926620958785) (lf 639585918575034376) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8191210140077751713934) (lf 1026927928699289640) (lf 1071960072789655594) (lf 8191210140077751713934)) (node (lf 12953575613) (lf 8486529178191163850776) (lf 12953575613) (lf 12953575613)) (node (lf 109412288176133265261609002) (lf 1080973874617188416) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490077) (lf 8781650052977196253192) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3178845) (lf 666610812995141646) (lf 1543626759)) (node (lf 103915460010125) (lf 878307492936286266) (lf 140753327095916) (lf 103915460010125)) (node (lf 5302181903) (lf 1035945568885194780) (lf 5302181903) (lf 5302181903)) (node (lf 9224480056518695862450) (lf 16577052686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 83567380234264) (lf 8707556838504631844884) (lf 10134659219)) (node (lf 319511) (lf 1117009268907638868) (lf 319511) (lf 319511)) (node (lf 16711852185) (lf 131952939434024) (lf 16711852185) (lf 16711852185)) (node (lf 8389566573) (lf 135803645329478) (lf 8389566573) (lf 8389566573))) (node (node (lf 1515673) (lf 16107724828) (lf 8781532969282489057306) (lf 1515673)) (node (lf 11658900736126696767516) (lf 783709901133414424) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7181492323) (lf 1144052855360962684) (lf 7181492323) (lf 7181492323)) (node (lf 1157564759124345024) (lf 9445399573259522048008) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 55528894308389) (lf 105564660129856) (lf 1062963868517138474) (lf 55528894308389)) (node (lf 11953940559313576148996) (lf 1134993975837704220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057823949) (lf 9372062992111659581512) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309867) (lf 666609713483513868) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 7231862344203410636812) (lf 286739)) (node (lf 125906229436549) (lf 878304193596047406) (lf 140750105870396) (lf 125906229436549)) (node (lf 44535120437257) (lf 11543511068) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503516619794991923246) (lf 1135043461646352504) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11342651529) (lf 3457383) (lf 7674584203072756809742) (lf 11342651529)) (node (lf 131404458745999) (lf 954870336271843392) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 1144050653250650140) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 84670381867034) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190675) (lf 83572212629528) (lf 107762072190996) (lf 99516071190675)) (node (lf 3825639449) (lf 126453166162016) (lf 3825639449) (lf 3825639449)) (node (lf 6510305365) (lf 954855486422417448) (lf 6510305365) (lf 6510305365)) (node (lf 115457138711704186634616894) (lf 1153057309192093790) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1946378253) (lf 1035914785042776094) (lf 846766894597242916) (lf 1946378253)) (node (lf 4362592315) (lf 8486258962213521129496) (lf 4362592315) (lf 4362592315)) (node (lf 134705543946405) (lf 864790090944610356) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 999873890375516168) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3293509) (lf 7231970430594467725324) (lf 1335443)) (node (lf 15503532199) (lf 1116999921649516590) (lf 8781713136357328388164) (lf 15503532199)) (node (lf 1679555) (lf 1035926877187244060) (lf 1679555) (lf 1679555)) (node (lf 9372026984762097385646) (lf 936847137911209992) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13758734477) (lf 3359091) (lf 8707745986390446866446) (lf 13758734477)) (node (lf 417811) (lf 1144019867797536832) (lf 417811) (lf 417811)) (node (lf 5704818709) (lf 8412526032412612132894) (lf 5704818709) (lf 5704818709)) (node (lf 17249018101) (lf 16577232932) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429659287) (lf 107212987154460) (lf 130851816718356) (lf 14429659287)) (node (lf 16711622809) (lf 1117018061242564708) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 864790096044884020) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 7674476113383164837896) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777367054) (lf 878304193193394216) (lf 8707800041680603316260) (lf 10551960982613777367054)) (node (lf 17114325179) (lf 9150422813661565763608) (lf 17114325179) (lf 17114325179)) (node (lf 135255904018598) (lf 8412670162993851039802) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375385) (lf 999873890375745544) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 114358605185036) (lf 10000343173)) (node (lf 92919941079177) (lf 1026927929504596020) (lf 122059750096976) (lf 92919941079177)) (node (lf 14027432077) (lf 1135012667535654940) (lf 14027432077) (lf 14027432077)) (node (lf 679987) (lf 936847138179645452) (lf 679987) (lf 679987))) (node (node (lf 1171593) (lf 3416479) (lf 129751902421006) (lf 1171593)) (node (lf 134702859460773) (lf 1144024269602144328) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134423) (lf 1116979577060327454) (lf 14430134423) (lf 14430134423)) (node (lf 17114816747) (lf 1071960073394044988) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893333) (lf 116557561364508) (lf 1153006175592464410) (lf 10268893333)) (node (lf 1548349) (lf 138554572365948) (lf 1548349) (lf 1548349)) (node (lf 1004422578034032798) (lf 116559776055380) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304359002353) (lf 8781289765007005958152) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1581209) (lf 131954482937896) (lf 13153894442) (lf 1581209)) (node (lf 17248559289) (lf 9298194924635115274264) (lf 17248559289) (lf 17248559289)) (node (lf 16040943843) (lf 1116998268757999680) (lf 16040943843) (lf 16040943843)) (node (lf 3490079) (lf 140746616209416) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 7674512145478718750734) (lf 10134560903)) (node (lf 103365704188044) (lf 963872584167505978) (lf 103365704188044) (lf 103365704188044)) (node (lf 14966989007) (lf 125351037239324) (lf 14966989007) (lf 14966989007)) (node (lf 8121131093) (lf 81367283351572) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161207443) (lf 878294296514854936) (lf 7231862348601457147924) (lf 14161207443)) (node (lf 1515687) (lf 1144030866671910996) (lf 1515687) (lf 1515687)) (node (lf 136353804877976) (lf 6862972514117985091624) (lf 136353804877976) (lf 136353804877976)) (node (lf 141304224768189) (lf 1466438) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 32437673615379) (lf 138551552344092) (lf 1071941381092065306) (lf 32437673615379)) (node (lf 106115557187757) (lf 83569326391320) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789603) (lf 9150422825756193669166) (lf 15369789603) (lf 15369789603)) (node (lf 3195139) (lf 693629114103578632) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927598900822020) (lf 116561320181844) (lf 1071978764487606314) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 837761893560287260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507057627309) (lf 1135023662652194900) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244337) (lf 7674512144379207122956) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 90169349013516) (lf 1106053)) (node (lf 8412526037914533249156) (lf 900827139535339566) (lf 1071964470836248644) (lf 8412526037914533249156)) (node (lf 114912455598217) (lf 837765192095219740) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735783) (lf 806225706286743560) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 106507) (lf 3178861) (lf 882783596853936142) (lf 106507)) (node (lf 130854635823246) (lf 107215269396544) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839167571) (lf 6862945487022662680606) (lf 5839167571) (lf 5839167571)) (node (lf 1040503) (lf 10335182874) (lf 1040503) (lf 1040503))) (node (node (lf 810731505810817156) (lf 1035911486507892760) (lf 9932685332) (lf 810731505810817156)) (node (lf 8120705081) (lf 16107724896) (lf 8120705081) (lf 8120705081)) (node (lf 6107602973) (lf 131952670408744) (lf 6107602973) (lf 6107602973)) (node (lf 141304358985951) (lf 15972810803) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 4093878293) (lf 1134993976845107230) (lf 7674728330355460833316) (lf 4093878293)) (node (lf 4228341807) (lf 1135001674298916888) (lf 4228341807) (lf 4228341807)) (node (lf 1099004218327990436) (lf 9298122882434240004148) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326221) (lf 1152996279987814408) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3227975) (lf 7674728317161321299980) (lf 1089541)) (node (lf 15503581351) (lf 878304193998700596) (lf 1071971067906097222) (lf 15503581351)) (node (lf 1695939) (lf 864793387331960860) (lf 1695939) (lf 1695939)) (node (lf 141303419363537) (lf 16577003528) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9961448981879698046982) (lf 3506547) (lf 999877188910628878) (lf 9961448981879698046982)) (node (lf 1466515) (lf 963880284506996808) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 837756398552432670) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 114361222430762) (lf 2056315) (lf 2056315))) (node (node (lf 14429708439) (lf 13087637532) (lf 738675005982015514) (lf 14429708439)) (node (lf 67624059232283) (lf 1144039659006836836) (lf 67624059232283) (lf 67624059232283)) (node (lf 69825364451415) (lf 1135009372222488634) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841377) (lf 8781280757807751200776) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 14966579355) (lf 900827139132686376) (lf 8781650068370359042084) (lf 14966579355)) (node (lf 9371810785588751483038) (lf 9371846792941266337816) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7315742819) (lf 1116994970223116346) (lf 7315742819) (lf 7315742819)) (node (lf 3490073) (lf 1152996279988043784) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 122055186694156) (lf 11074117765)) (node (lf 92919873962120) (lf 131954483036212) (lf 130855843250256) (lf 92919873962120)) (node (lf 1062963875027648652) (lf 1117002666804314140) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007251) (lf 9396215820) (lf 2007251) (lf 2007251))) (node (node (lf 1712269) (lf 3473791) (lf 9445795893325266255886) (lf 1712269)) (node (lf 9002857885867424759956) (lf 116561319559252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150857) (lf 9150620975343705309214) (lf 14430150857) (lf 14430150857)) (node (lf 16846119099) (lf 936856486645727300) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876937) (lf 9328918556) (lf 103364428267546) (lf 10268876937)) (node (lf 33539064504349) (lf 1135043454868357240) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371950412022486253726) (lf 136350985551968) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358904001) (lf 666607514460258312) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 2886000675) (lf 1135014319756378152) (lf 114354578571306) (lf 2886000675)) (node (lf 581699) (lf 810734797835190300) (lf 581699) (lf 581699)) (node (lf 68726792478821) (lf 1135039060378615872) (lf 68726792478821) (lf 68726792478821)) (node (lf 3522851) (lf 639588117598289932) (lf 3522851) (lf 3522851)))) (node (node (node (lf 747680011046158471) (lf 3375457) (lf 6051225688587089690638) (lf 747680011046158471)) (node (lf 1062952877763625100) (lf 1035930178205564986) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972559) (lf 138546787385372) (lf 14966972559) (lf 14966972559)) (node (lf 8389566517) (lf 936830091722645524) (lf 8389566517) (lf 8389566517))) (node (node (lf 29138736029715) (lf 878297595049787416) (lf 8781388850795878055956) (lf 29138736029715)) (node (lf 1466535) (lf 1035945571368353878) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 7084360464600666636328) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 140754065293382) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85232590957988797898440714) (lf 810734803673841694) (lf 8707800036183045177370) (lf 85232590957988797898440714)) (node (lf 139100906021037) (lf 1116976278524887064) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162520133) (lf 131953073061934) (lf 59930162520133) (lf 59930162520133)) (node (lf 3293443) (lf 9445426594857286320136) (lf 3293443) (lf 3293443))) (node (node (lf 125905424130211) (lf 125357413204068) (lf 17180917802) (lf 125905424130211)) (node (lf 8412670172895966150788) (lf 92365419511836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127393965) (lf 9150621006130030886998) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375413) (lf 6051225687487578062860) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 7674539165976971395084) (lf 155653)) (node (lf 95119098552453) (lf 136350985707640) (lf 12617039932) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 1134999473395925020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298226494919463764140) (lf 139654083887200) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9740205152082650513412) (lf 3375461) (lf 7674539167076483022862) (lf 9740205152082650513412)) (node (lf 7449468967) (lf 1135009370007896122) (lf 7449468967) (lf 7449468967)) (node (lf 1513262256791076936) (lf 1135032458745249820) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16712114405) (lf 16577101844) (lf 16712114405) (lf 16712114405))) (node (node (lf 29138736029701) (lf 864774700667502616) (lf 9932455956) (lf 29138736029701)) (node (lf 1368215) (lf 1117010368419266646) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 1080966176425066536) (lf 6376087579) (lf 6376087579)) (node (lf 1153060609606910140) (lf 16577593424) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 981886983952621706) (lf 954849991749959710) (lf 8781713113267584204826) (lf 981886983952621706)) (node (lf 864795044787683500) (lf 8412426949922274918424) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 13134604253569890156580) (lf 1144046258425413678) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3547567) (lf 90169080578056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138823) (lf 3506497) (lf 76970511908876) (lf 1138823)) (node (lf 6912548903) (lf 107214061436974) (lf 8781587035567761784900) (lf 6912548903)) (node (lf 876623) (lf 1135002771930857500) (lf 876623) (lf 876623)) (node (lf 140203773452495) (lf 846751500763291656) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1171595) (lf 3342701) (lf 1062927584633110542) (lf 1171595)) (node (lf 20401471528) (lf 131954281373760) (lf 20401471528) (lf 20401471528)) (node (lf 14698602707) (lf 1080956280149180446) (lf 14698602707) (lf 14698602707)) (node (lf 2023655) (lf 846766893926080548) (lf 2023655) (lf 2023655))) (node (node (lf 954862087250813060) (lf 1116976279800709144) (lf 114359142055956) (lf 954862087250813060)) (node (lf 12416622761) (lf 138546787385411) (lf 12416622761) (lf 12416622761)) (node (lf 8389304349) (lf 9150620980841263448104) (lf 8389304349) (lf 8389304349)) (node (lf 140204578824415) (lf 17181335680) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 34636696870927) (lf 107213927809064) (lf 999889283538534436) (lf 34636696870927)) (node (lf 8523341855) (lf 810731502253277208) (lf 8523341855) (lf 8523341855)) (node (lf 13208400242012121219110) (lf 1135039059573309492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293455) (lf 882780298453483528) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 936825693676290060) (lf 1409392645)) (node (lf 22542605918217) (lf 954862086377865268) (lf 1153043558988234822) (lf 22542605918217)) (node (lf 1925315) (lf 1035930175722176540) (lf 1925315) (lf 1925315)) (node (lf 140753663541456) (lf 806229005090111500) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745222791) (lf 3449251) (lf 8191291195521168441358) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 131954818244680) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 9371846796239801221150) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523833435) (lf 1466410) (lf 8523833435) (lf 8523833435))) (node (node (lf 31337759285257) (lf 98965375057948) (lf 9445471640749164757018) (lf 31337759285257)) (node (lf 105016045559963) (lf 1117019164512288870) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664121374) (lf 1135012670757371968) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590881) (lf 639585916695986184) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 14966841503) (lf 92368305651752) (lf 882808885621522474) (lf 14966841503)) (node (lf 8657575997) (lf 131951596666904) (lf 8657575997) (lf 8657575997)) (node (lf 7449960491) (lf 9298194943326812946490) (lf 7449960491) (lf 7449960491)) (node (lf 3293467) (lf 9445669789237164769288) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3473751) (lf 9445795892225754628108) (lf 1105927)) (node (lf 10994736874783047434250) (lf 1144013270727770164) (lf 129757271130206) (lf 10994736874783047434250)) (node (lf 5436465167) (lf 1135023662652096540) (lf 5436465167) (lf 5436465167)) (node (lf 2056403) (lf 9529876494) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 13087014923) (lf 7674539170375017906196) (lf 1812127763)) (node (lf 466967) (lf 131955623551060) (lf 466967) (lf 466967)) (node (lf 16711868569) (lf 900814494748966952) (lf 16711868569) (lf 16711868569)) (node (lf 8658067565) (lf 1112519962998456388) (lf 8658067565) (lf 8658067565))) (node (node (lf 12416393365) (lf 16106356747) (lf 8191237158922709663770) (lf 12416393365)) (node (lf 68723839311901) (lf 1144052856904466556) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088922192) (lf 139654084264062) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1157564759124410608) (lf 81372987424776) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1351717) (lf 98967590363188) (lf 140746078863402) (lf 1351717)) (node (lf 55531042054213) (lf 1035914782559158300) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057873125) (lf 1135017065582428232) (lf 132507057873125) (lf 132507057873125)) (node (lf 3457321) (lf 9445372553860781031436) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155655) (lf 3473719) (lf 9445426597056309575692) (lf 155655)) (node (lf 99517413499013) (lf 139649520590974) (lf 122058407919676) (lf 99517413499013)) (node (lf 44535120453701) (lf 105564659515420) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833839) (lf 9150621013826612281444) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11342520455) (lf 3359079) (lf 6936714440123032567822) (lf 11342520455)) (node (lf 61026049810447) (lf 900825487919087680) (lf 61026049810447) (lf 61026049810447)) (node (lf 184724396580936) (lf 138554572242972) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980549845) (lf 846761396367941658) (lf 16980549845) (lf 16980549845))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 103364025614356) (lf 46732801187861)) (node (lf 1515577) (lf 1144031966183538774) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 900812290893873192) (lf 14698569883) (lf 14698569883)) (node (lf 70927023726687) (lf 1153035865829670992) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 33537051025429) (lf 107212987695134) (lf 11006197796) (lf 33537051025429)) (node (lf 1135011022429913260) (lf 6862945483724127797272) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134706081079493) (lf 8486340042399976734772) (lf 134706081079493) (lf 134706081079493)) (node (lf 3227913) (lf 882780298319052808) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3195205) (lf 1062926485121482764) (lf 1204363)) (node (lf 11342766243) (lf 131953072824366) (lf 129755526299716) (lf 11342766243)) (node (lf 876635) (lf 963869282075574300) (lf 876635) (lf 876635)) (node (lf 9372026984762366017710) (lf 98415418064904) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 147335430619140) (lf 3309935) (lf 882783596988366862) (lf 147335430619140)) (node (lf 434227) (lf 1116999922857476160) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 783713203023888414) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 11006271524) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 1143997877564981272) (lf 122055723565076) (lf 5838675991)) (node (lf 16711688377) (lf 1035953271707844708) (lf 16711688377) (lf 16711688377)) (node (lf 1567320846086340636) (lf 9372080988917983051816) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 9445881521099734106334) (lf 6936606350433440595976) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551816850382935736334) (lf 810740301231980584) (lf 1153011673150832676) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 837753100017549336) (lf 17114341567) (lf 17114341567)) (node (lf 135255904018658) (lf 9150485882748046737466) (lf 135255904018658) (lf 135255904018658)) (node (lf 3195157) (lf 8707745983091911983112) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 1071933684510670860) (lf 4630683653)) (node (lf 31338833158153) (lf 98965375418420) (lf 1071986461069115462) (lf 31338833158153)) (node (lf 8634058124478226382986) (lf 900825483422728220) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1007699) (lf 76970511982604) (lf 1007699) (lf 1007699))) (node (node (lf 9597722761) (lf 3187075) (lf 9445669792535699652622) (lf 9597722761)) (node (lf 101716973625493) (lf 1135017066589290568) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 1026907583170740254) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599019) (lf 103358791122995) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 107215269134364) (lf 999883785980166170) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 1144040762276560998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579599) (lf 1117002670294368328) (lf 140202699579599) (lf 140202699579599)) (node (lf 14167680482238421467200) (lf 8190993954647226564616) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 1302681) (lf 1035920282600914984) (lf 107756837699626) (lf 1302681)) (node (lf 17248559295) (lf 9150611964845915668504) (lf 17248559295) (lf 17248559295)) (node (lf 16040960235) (lf 9150485886046581620800) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 9445732839631948070920) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3195229) (lf 6936642382528994508814) (lf 2617368583)) (node (lf 130304812884133) (lf 900822189384204346) (lf 140753461313646) (lf 130304812884133)) (node (lf 7449862223) (lf 131955757334556) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 1153057303823384590) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 107212584484888) (lf 9445426601454356086804) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 1135023663659057236) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711753881) (lf 1135001675372658728) (lf 16711753881) (lf 16711753881)) (node (lf 8389500989) (lf 122057803939910) (lf 8389500989) (lf 8389500989))) (node (node (lf 12416393353) (lf 136348770959388) (lf 936833390257684506) (lf 12416393353)) (node (lf 11658900734477227950108) (lf 810731499300290584) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6913024035) (lf 8486313017503677579310) (lf 6913024035) (lf 6913024035)) (node (lf 1157564758855909568) (lf 6051225685288554807304) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 10773132748219717271556) (lf 107215270019136) (lf 1071971067906097194) (lf 10773132748219717271556)) (node (lf 11953940565910645915652) (lf 1144001175226662940) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507057823917) (lf 9372081006510169096264) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326251) (lf 6936642381429482881036) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 738667309400621068) (lf 548883)) (node (lf 6641602578041397330052) (lf 864786795295408174) (lf 936856480001867844) (lf 6641602578041397330052)) (node (lf 1477220814650114056) (lf 16107536412) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13503584176538449985582) (lf 1144050660901109880) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 13490135177) (lf 3506535) (lf 8191093037137563779086) (lf 13490135177)) (node (lf 104465350049934) (lf 963875882702389312) (lf 104465350049934) (lf 104465350049934)) (node (lf 16174948557) (lf 1144052852273938460) (lf 16174948557) (lf 16174948557)) (node (lf 16443416757) (lf 936833390257528858) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136283283) (lf 107212585041944) (lf 8707745989688981749780) (lf 117110136283283)) (node (lf 8120639541) (lf 126456924258400) (lf 8120639541) (lf 8120639541)) (node (lf 8389402715) (lf 9298113868637915480104) (lf 8389402715) (lf 8389402715)) (node (lf 115457138711701987074490430) (lf 15838576691) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4093878299) (lf 131954482855966) (lf 103365099356196) (lf 4093878299)) (node (lf 4362592303) (lf 1080956279746527256) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260036) (lf 9298059832039456702516) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244301) (lf 9127149576) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342661) (lf 846753700457709580) (lf 1597587)) (node (lf 11745419427) (lf 1135002772938129454) (lf 999913472794427462) (lf 11745419427)) (node (lf 1794253) (lf 131953475354652) (lf 1794253) (lf 1794253)) (node (lf 9372022478413690945710) (lf 936823497270362120) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 918828891447050372) (lf 3391859) (lf 8781532962685419290638) (lf 918828891447050372)) (node (lf 1482931) (lf 1144021520621748288) (lf 1482931) (lf 1482931)) (node (lf 12544308434414017740820) (lf 8486313008707584557086) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114361) (lf 107756703342634) (lf 16712114361) (lf 16712114361))) (node (node (lf 10671546515) (lf 92368305192988) (lf 140747421515796) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 1117018065000661092) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690001951) (lf 1135006073687605300) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 8190984947447971807240) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579287) (lf 864783496760524840) (lf 8781587017975575740452) (lf 10671579287)) (node (lf 12819226783) (lf 9297996766251510611992) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 8486457139288823463994) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408153) (lf 9127378952) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3260753) (lf 8707800028486463782924) (lf 11074084997)) (node (lf 101716168319113) (lf 1035926879670681652) (lf 8707863116264642429008) (lf 101716168319113)) (node (lf 15906480325) (lf 954873077803057180) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395718072385586) (lf 1112503466565697548) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026924169) (lf 3359103) (lf 130851414065166) (lf 14026924169)) (node (lf 134702859460757) (lf 963886877818667092) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038103) (lf 1134993975838244894) (lf 14967038103) (lf 14967038103)) (node (lf 17114816731) (lf 107756837699635) (lf 17114816731) (lf 17114816731))) (node (node (lf 84122774184073) (lf 116561319460892) (lf 7231970438291049119770) (lf 84122774184073)) (node (lf 35738222026805) (lf 138554572824700) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144036915530088606) (lf 131955623821396) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304359002305) (lf 9445372551661757775880) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12886196376) (lf 1116985075893731368) (lf 1062957271447273514) (lf 12886196376)) (node (lf 1153027620231151800) (lf 1135039057694261272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846282987) (lf 1135012667535917120) (lf 16846282987) (lf 16846282987)) (node (lf 3522847) (lf 9445795890026731372552) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3162463) (lf 81373390077966) (lf 11208302727)) (node (lf 129754989961380) (lf 102263910301754) (lf 129754989961380) (lf 129754989961380)) (node (lf 16040730831) (lf 126450683084828) (lf 16040730831) (lf 16040730831)) (node (lf 8121131061) (lf 98416223371284) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 94568201674776) (lf 738671707447132180) (lf 14161240211)) (node (lf 1515671) (lf 117657073090646) (lf 1515671) (lf 1515671)) (node (lf 1117010369560772760) (lf 783718700582027304) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139105067180221) (lf 974918) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85231410240267290920763402) (lf 139651063988252) (lf 1153006175592693786) (lf 85231410240267290920763402)) (node (lf 139101174472891) (lf 1026904284635299864) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 1080969475362652206) (lf 15504007331) (lf 15504007331)) (node (lf 3227907) (lf 7674539163777948139528) (lf 3227907) (lf 3227907))) (node (node (lf 10773348927599102173188) (lf 11543863392) (lf 1153043558988234794) (lf 10773348927599102173188)) (node (lf 7822338331541218279556) (lf 864783491727163420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127590605) (lf 9298185950421209350228) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260721) (lf 81373255860236) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 8707601870102859120652) (lf 1138821)) (node (lf 8412526040113556504708) (lf 954858787842981934) (lf 1153029265336877124) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 963865983540641820) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 666607519627640840) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122891) (lf 3195245) (lf 78070023536654) (lf 122891)) (node (lf 1071961176664227982) (lf 1026926277485690944) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107603027) (lf 7084306415907579953182) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 1071941381091909658) (lf 974951) (lf 974951))) (node (node (lf 954846693886673028) (lf 1035935126880305176) (lf 1062930883168223252) (lf 954846693886673028)) (node (lf 3825541145) (lf 136348770959456) (lf 3825541145) (lf 3825541145)) (node (lf 8389353501) (lf 1116985074618466344) (lf 8389353501) (lf 8389353501)) (node (lf 141304358985919) (lf 15973376110) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 4093878285) (lf 1135014319085289502) (lf 8191237164420267802660) (lf 4093878285)) (node (lf 4228341791) (lf 6862972505321892069400) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 131953475715124) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 7231970428395444469768) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3342663) (lf 8191237151226128269324) (lf 872488965)) (node (lf 15503515783) (lf 864790093830291508) (lf 1153035862406725702) (lf 15503515783)) (node (lf 1794255) (lf 900822184887795740) (lf 1794255) (lf 1794255)) (node (lf 141303419347153) (lf 1112518859460280328) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9961593097067773902854) (lf 3252619) (lf 9530032142) (lf 9961593097067773902854)) (node (lf 1482805) (lf 109960491696200) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 8412553054010376405022) (lf 16443416773) (lf 16443416773)) (node (lf 8523849851) (lf 114357195898922) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429642887) (lf 95660598853643) (lf 7674584209669826576410) (lf 14429642887)) (node (lf 34638576050203) (lf 1144039662764933220) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938719) (lf 900825490133680192) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841345) (lf 9445363544462503018504) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10671546511) (lf 954855489308098600) (lf 129753378816036) (lf 10671546511)) (node (lf 1581121) (lf 963853889584152600) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 1135009369001033786) (lf 8255283307) (lf 8255283307)) (node (lf 3522841) (lf 8191291192222633558024) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 8781650055176219508748) (lf 13221601413)) (node (lf 101166412513416) (lf 1116991672963498036) (lf 140751448047696) (lf 101166412513416)) (node (lf 1695823) (lf 1135017065582231580) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 16577036300) (lf 2007219) (lf 2007219))) (node (node (lf 1712265) (lf 3539327) (lf 6051225691885624573972) (lf 1712265)) (node (lf 9002839869819446395028) (lf 1026937272601968724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868629) (lf 9298194927933650157598) (lf 16711868629) (lf 16711868629)) (node (lf 9372081034554964132026) (lf 1112503470323793988) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416393365) (lf 13087014940) (lf 8707709964190497603610) (lf 12416393365)) (node (lf 68723570860085) (lf 1135043458626453624) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 138550008840288) (lf 6510338129) (lf 6510338129)) (node (lf 141304224751857) (lf 6936642379230459625480) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 87650737709102135901454371) (lf 1144006673658003496) (lf 122052099489834) (lf 87650737709102135901454371)) (node (lf 1614019) (lf 837756396002066460) (lf 1614019) (lf 1614019)) (node (lf 200118431989860) (lf 1144046259633373248) (lf 200118431989860) (lf 200118431989860)) (node (lf 3178789) (lf 7674485122781442850828) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3408225) (lf 693632410759413774) (lf 1122313)) (node (lf 1433647) (lf 131953878720570) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 139646433230876) (lf 16040714383) (lf 16040714383)) (node (lf 7852564565) (lf 936847138716516372) (lf 7852564565) (lf 7852564565))) (node (node (lf 46730922074131) (lf 810731505138958360) (lf 882786895388819476) (lf 46730922074131)) (node (lf 1466519) (lf 1035945575126450262) (lf 1466519) (lf 1466519)) (node (lf 778331) (lf 7379508369780556333096) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 999913478498795600) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85232590957989897410068490) (lf 878300893987373086) (lf 8781587012478017601562) (lf 85232590957989897410068490)) (node (lf 106115557138605) (lf 1134990677302804504) (lf 106115557138605) (lf 106115557138605)) (node (lf 64328745918533) (lf 8486529190285791756334) (lf 64328745918533) (lf 64328745918533)) (node (lf 3318163) (lf 738665108498317320) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499043) (lf 126456924831846) (lf 882808885755805756) (lf 99517413499043)) (node (lf 56630687899719) (lf 1026913080728420380) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368016167116) (lf 1135032458745249888) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391797) (lf 693631311247785996) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 8191048000041778364428) (lf 286725)) (node (lf 125905692598437) (lf 136352529481848) (lf 1062952873400778812) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 95669054717980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298240007367613317292) (lf 1135043453861691488) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9740205152083657170950) (lf 3391845) (lf 84671925010446) (lf 9740205152083657170950)) (node (lf 4228243471) (lf 1135014320964337722) (lf 4228243471) (lf 4228243471)) (node (lf 1513262256791076936) (lf 1117019159478976540) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16712114389) (lf 1071938082557026324) (lf 16712114389) (lf 16712114389))) (node (node (lf 46730922074117) (lf 878307490654584856) (lf 1071938082556952596) (lf 46730922074117)) (node (lf 2023591) (lf 1135024763170685014) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 9150422822457658785832) (lf 14967070931) (lf 14967070931)) (node (lf 1139548161054703804) (lf 1062963873282097232) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 981886983751221386) (lf 954870333990141982) (lf 882795691481841700) (lf 981886983751221386)) (node (lf 9298023808194401697964) (lf 9297870665461944008728) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497681093) (lf 7379535397975390371892) (lf 130307497681093) (lf 130307497681093)) (node (lf 3383707) (lf 8707601867903835865096) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3522881) (lf 936825693676060684) (lf 1204359)) (node (lf 6912532515) (lf 1026927929101942830) (lf 9445669822222513602628) (lf 6912532515)) (node (lf 647179) (lf 837768490630152220) (lf 647179) (lf 647179)) (node (lf 140203773452463) (lf 882780298319126536) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269899) (lf 3162479) (lf 7231970431693979353102) (lf 1269899)) (node (lf 20401618990) (lf 131954280783936) (lf 20401618990) (lf 20401618990)) (node (lf 14430134419) (lf 9150341752166807830558) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 98417297113124) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 8707800032884510294036) (lf 1237015)) (node (lf 12416622745) (lf 138551552344160) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846489043028) (lf 1135039058768003112) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 140204578824383) (lf 17180917879) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 52228882915343) (lf 783718703467708456) (lf 11006427172) (lf 52228882915343)) (node (lf 12953575611) (lf 8412526029114077249560) (lf 12953575611) (lf 12953575611)) (node (lf 13208400238163494748198) (lf 9298276004821570879540) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3326223) (lf 7674728314962298044424) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 999876089399001100) (lf 2483134469)) (node (lf 2751782921) (lf 954870335466537012) (lf 15838576710) (lf 2751782921)) (node (lf 1925339) (lf 131953878056988) (lf 1925339) (lf 1925339)) (node (lf 140753663525072) (lf 806234502648332300) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 11745353871) (lf 3473785) (lf 114358739402766) (lf 11745353871)) (node (lf 93091568007182266614972436) (lf 131954818703432) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 954849988864278558) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 130849870561322) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330428896601853558792) (lf 107214463729692) (lf 882790193923702810) (lf 10330428896601853558792)) (node (lf 138001394393243) (lf 1135033559263707238) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 1144019870012129344) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889590849) (lf 6936615357632695353352) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 122606218076303) (lf 107213658783784) (lf 103358791122986) (lf 122606218076303)) (node (lf 8657575993) (lf 1116976278525444120) (lf 8657575993) (lf 8657575993)) (node (lf 7181459499) (lf 9298276008120105762874) (lf 7181459499) (lf 7181459499)) (node (lf 3326235) (lf 122054918258696) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 5682263785514463297550) (lf 1006706695)) (node (lf 10994736881380318601226) (lf 1144021519816441908) (lf 130856782774366) (lf 10994736881380318601226)) (node (lf 6375989319) (lf 117654187327516) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 12013649934) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 125357412614155) (lf 8191048004439824875540) (lf 5570256915)) (node (lf 516135) (lf 131955624009812) (lf 516135) (lf 516135)) (node (lf 16711852233) (lf 954857690277511208) (lf 16711852233) (lf 16711852233)) (node (lf 70926889492541) (lf 114361222430790) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12416393353) (lf 16107266076) (lf 107762474844186) (lf 12416393353)) (node (lf 68723570810909) (lf 711652306021744664) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859683) (lf 1135043457082949752) (lf 1859683) (lf 1859683)) (node (lf 9482770506747171700928) (lf 8707529810309797806088) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 29139809902627) (lf 107214464712756) (lf 999913472794427434) (lf 29139809902627)) (node (lf 11953940565910847266882) (lf 131951998779420) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104127639781) (lf 1144024264971386952) (lf 139104127639781) (lf 139104127639781)) (node (lf 3162411) (lf 5682263784414951669772) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286727) (lf 3506487) (lf 738667307521572876) (lf 286727)) (node (lf 125906229502117) (lf 139651064365182) (lf 129754989428796) (lf 125906229502117)) (node (lf 40136939708425) (lf 109962706092060) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291503) (lf 1135039062794535012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13490004103) (lf 3408231) (lf 7231862345302922264590) (lf 13490004103)) (node (lf 61027123585039) (lf 900827140743299136) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027448521) (lf 139654083887132) (lf 14027448521) (lf 14027448521)) (node (lf 16980549813) (lf 846761400327438362) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980732527781374738436) (lf 963853892469833752) (lf 882786895523250196) (lf 83418980732527781374738436)) (node (lf 4362543157) (lf 125353654517856) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 9150485872852442087464) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634747998) (lf 1153057308252569680) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1946378261) (lf 1026907585788018718) (lf 1062939679261016100) (lf 1946378261)) (node (lf 1135012671898681516) (lf 7379454317788934766616) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 134706081079461) (lf 9150422829054728552500) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326217) (lf 74771488653320) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1071933684510441484) (lf 1335435)) (node (lf 11745435815) (lf 131954482987054) (lf 130855037943876) (lf 11745435815)) (node (lf 12175328519692063621130) (lf 98962489376796) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8855513644349823500462) (lf 135798813409288) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 147336437276682) (lf 3342703) (lf 7674728318260832927758) (lf 147336437276682)) (node (lf 483379) (lf 1135012668542779456) (lf 483379) (lf 483379)) (node (lf 5704933445) (lf 6862999530218191224862) (lf 5704933445) (lf 5704933445)) (node (lf 1693419988264583224) (lf 12013830180) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 5838659603) (lf 1144021517937393688) (lf 9445732846229017837588) (lf 5838659603)) (node (lf 12416524441) (lf 131956697292900) (lf 12416524441) (lf 12416524441)) (node (lf 1567320846488993820) (lf 131953073684526) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 9445881521099734106302) (lf 7231754255613330292744) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960965571011592206) (lf 878300894658461736) (lf 8191291207615796346916) (lf 10551960965571011592206)) (node (lf 12819325103) (lf 8412553050711841521688) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720846502) (lf 9298059835337991585850) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227925) (lf 8781532959386884407304) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 1152998479011299340) (lf 4630814725)) (node (lf 3825541129) (lf 107214464090164) (lf 1153051255569743942) (lf 3825541129)) (node (lf 14027432133) (lf 105559559241756) (lf 14027432133) (lf 14027432133)) (node (lf 1007667) (lf 98415686500364) (lf 1007667) (lf 1007667))) (node (node (lf 1171597) (lf 3219847) (lf 122055320911886) (lf 1171597)) (node (lf 134702591025317) (lf 1135017070347386952) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248573974) (lf 1035914782559698974) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 999902477677985843) (lf 16980599003) (lf 16980599003))) (node (node (lf 1261038683667218440) (lf 109960491499548) (lf 10335109146) (lf 1261038683667218440)) (node (lf 1126003273486450842) (lf 136355549110392) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579551) (lf 1144024268058640456) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421270592) (lf 78074452492296) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 12953313433) (lf 1035935127954047016) (lf 936856480001851434) (lf 12953313433)) (node (lf 12953559225) (lf 9298185917435860516888) (lf 12953559225) (lf 12953559225)) (node (lf 15906726115) (lf 9371846814931498893376) (lf 15906726115) (lf 15906726115)) (node (lf 3408159) (lf 129751499767816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3277149) (lf 7231790287708884205582) (lf 4764852231)) (node (lf 130303739076749) (lf 900827140340645946) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 1135024762163740700) (lf 6375989263) (lf 6375989263)) (node (lf 8389599349) (lf 693635709898276884) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 878288798956634136) (lf 738671705568083988) (lf 14161191059)) (node (lf 1515699) (lf 1135023667417153620) (lf 1515699) (lf 1515699)) (node (lf 136353804878024) (lf 1144008874627416104) (lf 136353804878024) (lf 136353804878024)) (node (lf 114852675792889672658419772) (lf 135804584968262) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 136352529055772) (lf 10335338522) (lf 1269787)) (node (lf 11658900736126696718364) (lf 837753097467166744) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15504023779) (lf 7822257252446690033710) (lf 15504023779) (lf 15504023779)) (node (lf 1157563659344281792) (lf 693629112224530440) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10773348927599102173218) (lf 109964250415176) (lf 1153035862406725674) (lf 10773348927599102173218)) (node (lf 125908377215173) (lf 783718697226534940) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104396091597) (lf 1026937269984690260) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178801) (lf 7231790286609372577804) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 7674584201973245181964) (lf 548899)) (node (lf 8412526040113757855906) (lf 878307492130979886) (lf 13153910852) (lf 8412526040113757855906)) (node (lf 1477224663142137864) (lf 138550008840220) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13503584176538181550126) (lf 1144052859924365436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 13490266249) (lf 3539303) (lf 90169483231246) (lf 13490266249)) (node (lf 130854635823270) (lf 963877535526600768) (lf 130854635823270) (lf 130854635823270)) (node (lf 16174948553) (lf 774711505487986718) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040562678857908) (lf 936847139119169562) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99516071190661) (lf 1026904287253135384) (lf 8781532965983954173972) (lf 99516071190661)) (node (lf 4362543145) (lf 16107266144) (lf 4362543145) (lf 4362543145)) (node (lf 6510305309) (lf 1026913080728879144) (lf 6510305309) (lf 6510305309)) (node (lf 115457101795695841518534718) (lf 15839158380) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 33537050976269) (lf 1116979578335592478) (lf 8781496945983028166692) (lf 33537050976269)) (node (lf 4362592287) (lf 9150341748868272947224) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260004) (lf 9371846808334429126708) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260685) (lf 1062924286098227208) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3162439) (lf 103363488743436) (lf 1597603)) (node (lf 15503515811) (lf 1135014320159031342) (lf 13959299142) (lf 15503515811)) (node (lf 1925325) (lf 1116991671687872540) (lf 1925325) (lf 1925325)) (node (lf 141303419363565) (lf 9127223304) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171471) (lf 3424627) (lf 9445615749340171108366) (lf 1171471)) (node (lf 1532083) (lf 954873081494143048) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 9150395795362336374814) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 107760126033962) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642899) (lf 107213658325020) (lf 8781713109969049321492) (lf 14429642899)) (node (lf 1531963) (lf 1135032459752079460) (lf 1531963) (lf 1531963)) (node (lf 53332689936415) (lf 864793394579767354) (lf 53332689936415) (lf 53332689936415)) (node (lf 2105473) (lf 76974940848136) (lf 2105473) (lf 2105473))) (node (node (lf 10671579279) (lf 878307491728326696) (lf 9445669804630327558180) (lf 10671579279)) (node (lf 17114325167) (lf 7896107267041817853976) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 1035930175722487866) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 1062924286098456584) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 8781587004781436207116) (lf 13221568645)) (node (lf 828755251310133384) (lf 1035935128759353396) (lf 8781650092559614853200) (lf 828755251310133384)) (node (lf 13758931085) (lf 109957605818396) (lf 13758931085) (lf 13758931085)) (node (lf 2056437) (lf 9395658764) (lf 2056437) (lf 2056437))) (node (node (lf 1712271) (lf 3383707) (lf 140747018862606) (lf 1712271)) (node (lf 134702322458773) (lf 963886881576763476) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631447) (lf 8486529181489698734110) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114816699) (lf 107760126050372) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893321) (lf 117660831105052) (lf 846761397039104026) (lf 10268893321)) (node (lf 35738222026781) (lf 139654083993726) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144036915530023070) (lf 1135023665873649748) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304358969585) (lf 5682263782215928414216) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1335331) (lf 1116999921246863400) (lf 1071964470836232234) (lf 1335331)) (node (lf 1597507) (lf 756691601501437980) (lf 1597507) (lf 1597507)) (node (lf 1126030764565946594) (lf 1144019866924875840) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3391779) (lf 6051171644292049518604) (lf 3391779) (lf 3391779)))) (node (node (node (lf 10134610055) (lf 3277151) (lf 8707529813608332689422) (lf 10134610055)) (node (lf 129753983254668) (lf 107214866743354) (lf 129753983254668) (lf 129753983254668)) (node (lf 14027448463) (lf 16106913820) (lf 14027448463) (lf 14027448463)) (node (lf 8389566565) (lf 81371846983700) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 107213927677976) (lf 7674584206371291693076) (lf 7748434236364146507923)) (node (lf 2023609) (lf 117660831187030) (lf 2023609) (lf 2023609)) (node (lf 136353804779672) (lf 9150368779262130241576) (lf 136353804779672) (lf 136353804779672)) (node (lf 141304224719085) (lf 2023494) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85232590831888008332066826) (lf 756691608145297438) (lf 8191291202118238208026) (lf 85232590831888008332066826)) (node (lf 103916399665325) (lf 1035911484024258584) (lf 103916399665325) (lf 103916399665325)) (node (lf 8634112179769926238370) (lf 9371846805035894243374) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3252619) (lf 84671522357256) (lf 3252619) (lf 3252619))) (node (node (lf 95119098552483) (lf 13087637600) (lf 15838576682) (lf 95119098552483)) (node (lf 8412634141899923931268) (lf 954855485616750620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127590573) (lf 9298276022413756923988) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309873) (lf 8707529812508821061644) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 8781388846397831544844) (lf 1204357)) (node (lf 8412526040113757855876) (lf 963865987097739310) (lf 8191291225207982391364) (lf 8412526040113757855876)) (node (lf 14027399305) (lf 95663954444316) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735759) (lf 693629112828510216) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 221195) (lf 3244397) (lf 936826793187688462) (lf 221195)) (node (lf 1071961176664227982) (lf 1026927930309902400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 7379454321087469649950) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 1071941381696372762) (lf 974935) (lf 974935))) (node (node (lf 954862087250813074) (lf 131951597019160) (lf 1071938082557181972) (lf 954862087250813074)) (node (lf 8120639529) (lf 136352529055840) (lf 8120639529) (lf 8120639529)) (node (lf 8389402709) (lf 1134999473396383784) (lf 8389402709) (lf 8389402709)) (node (lf 141304358887647) (lf 15972884590) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10478020865789331144716) (lf 1144021518340046878) (lf 107763145932836) (lf 10478020865789331144716)) (node (lf 8523341883) (lf 1080959578281459736) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820014244) (lf 1135006070466150452) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211535) (lf 846751501434454024) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 107761535320076) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 878307492533633076) (lf 14898937926) (lf 8486285992611741450374)) (node (lf 1925327) (lf 954865381221548060) (lf 1925327) (lf 1925327)) (node (lf 140753663541484) (lf 1153019920025387016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9961593105863866925062) (lf 3375481) (lf 1062927584633339918) (lf 9961593105863866925062)) (node (lf 33538661720085) (lf 109964249792584) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295802005) (lf 8486340030305348829214) (lf 14295802005) (lf 14295802005)) (node (lf 8389615723) (lf 135803645329450) (lf 8389615723) (lf 8389615723))) (node (node (lf 7895918115861830975622) (lf 95666840125468) (lf 8191093043734633545754) (lf 7895918115861830975622)) (node (lf 67623924883483) (lf 131956831510630) (lf 67623924883483) (lf 67623924883483)) (node (lf 69825364451359) (lf 105564659777600) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023808609) (lf 5460875831733246869512) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 14966579351) (lf 954870334661230632) (lf 130852890460196) (lf 14966579351)) (node (lf 4362592317) (lf 9298122867041077215256) (lf 4362592317) (lf 4362592317)) (node (lf 7315742763) (lf 8486529196882861523002) (lf 7315742763) (lf 7315742763)) (node (lf 3162395) (lf 114358336749576) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 129751768203276) (lf 11074183301)) (node (lf 101166412497032) (lf 1116999922052169780) (lf 8781713142954398154832) (lf 101166412497032)) (node (lf 5436465223) (lf 1144024264971190300) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 98415820718094) (lf 2056439) (lf 2056439))) (node (node (lf 114358739894408) (lf 3277185) (lf 693635709294297108) (lf 114358739894408)) (node (lf 9002857884217955877012) (lf 1026937276360065108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150809) (lf 9298275992726942973982) (lf 14430150809) (lf 14430150809)) (node (lf 2072701) (lf 13154803780) (lf 2072701) (lf 2072701))) (node (node (lf 1253525) (lf 125357412614172) (lf 8781496940485470027802) (lf 1253525)) (node (lf 68723570860061) (lf 1144050654123114616) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 139649520484448) (lf 8657838175) (lf 8657838175)) (node (lf 141304224751809) (lf 7231790284410349322248) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11208532131) (lf 1144021519011135528) (lf 573482) (lf 11208532131)) (node (lf 1728707) (lf 963857187447488540) (lf 1728707) (lf 1728707)) (node (lf 200119438647402) (lf 954873078608461896) (lf 200119438647402) (lf 200119438647402)) (node (lf 3195173) (lf 8190993956846249820172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 6936669404126758780942) (lf 40134926082057)) (node (lf 3154468879) (lf 131954483085370) (lf 3154468879) (lf 3154468879)) (node (lf 1071978771065200782) (lf 1035953265466703900) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 7852564533) (lf 9932529684) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190509587) (lf 878300893584719896) (lf 81368558419988) (lf 46731190509587)) (node (lf 1564839) (lf 131955757768790) (lf 1564839) (lf 1564839)) (node (lf 745555) (lf 8486313014205142695976) (lf 745555) (lf 745555)) (node (lf 1153060609606975724) (lf 13959299123) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120409073901723) (lf 864777999202385950) (lf 9445669799132769419290) (lf 120409073901723)) (node (lf 139101174472885) (lf 6198817661073102192664) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 9150620984139798331438) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326211) (lf 7231862342004387381256) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565667) (lf 16107536523) (lf 107764756545596) (lf 125905692565667)) (node (lf 56630687948871) (lf 1035920280117379100) (lf 56630687948871) (lf 56630687948871)) (node (lf 9298240007368016167084) (lf 1117019159478976608) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424565) (lf 6936669403027247153164) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p40495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2943a189cd025626044c2930515e127363a1833305e21a8447cc91f125a1b2c3978621054223e2446c8d7111926060958109130223c456849818d961cc42a788f1130126c605380a525f604ac4bb851f155e266c3a181cb0a9e2d8a4bbcaed0e922a42485ca610e9228f214dc6830d0e1a2414d8a4514c2147c526429b805e1a2400e868504361a1c34184cf005a00944bb84e109ca0264090829b1362242c56e8ab703d601fc7c249b1936207ac28f8b36936326c44e4c51f125126c60848f590a3e01fc56649ad805e009439787310c42186c26a930a92ef1a1c3418ad5160e147c57a459f8d42133c178832d0b3e246e26e890f952a2bd43a4874315fe2c1c58586cb0e5e18841508a1e8b3f133c487832d05e21a842cf8a9115b21d243a18ae515da2bc4365872f0c420a8450e490f86520ccc196830d05e20bbc35080a711fa28f452484e11482293403f87490e8629645308a65029e1b2c3d983510e5e1e1c51c86210c36201c15783931422295411189018d3a0bb22cfc02d003a0ca419981210b3e1a7448d81091d05167e19682f305e2133c052897712022a544d6859f0446287c14f861d15fd2406267890112360424016801d06520ccc090832d004a138404c890f099e25dc17986a11362270633185b093271d243a189bd0da22d8a4bbc901005a0074194833302420bd417880a7014a25dc0e5899293630bc417780a706a2133c480891b02121a0418682f3014a26c44de8a750b3e2c5c1118a230c3a0a7a4dec2ad0e862a240a583550f760b143c1880293630bc417780a706a21a84267872f0c36189c53e8a2b0446167a48dc333065a0bc435089051236245e48992fb0e86247c49686cb0c361cba480c02d003a0ca41998121065a0bc417780a7044a245c2cf8901135b0bc417780a714e60d4436b86d116161cf45834993804a007448d8afb132604242708099158601fc7ab4977805a00741948333024200944bb891b15f60424270809911e22b0a4bbc02d003a0ca41998121065a0bc417780a7044a245c2cf89ad120325dc48092fb0da20d424bbc10912ed26b617882ef089211040538a7306a21b5c2a8497786660bc417780a7004a0074270809911e22af4536874306a21b5c568491786660cb4012801d152a241427081090132243e54688f180fe3d922cfc681055a0ccc35a832d061a10e4018801d07260d5417688070f0e1fec16282c3021207940f5890f11ea245c27083f525f617dc2cf44cf814e275435089d1138a27244da92fd0e861a0c4ee86b90d960bbc178830d06660ca4398872f06a223c44d685310c42186c4d882ad134e27341c9869d0452133c4e084dd0a9e26f44bb810902564a5e0a589b985da4a5c3d944cf8d3a04b4176880f0f06219c93d84cf137a0ff427389b8939327144e886a1014e00bc012832d0d72195c32e866d0d0a1a0c3438689139227644de89ad0e760ab44ee83ad0e621cbc1a885310c42186c4d889cd047e1b0c34e85690616049c26a89c110c3126c430927aa63f08ec30e85b2a63b1edc4628822a6371a0c35c5319a6261cc298bd26f0f0a225a98ac02d004a13540df813ea627112422081cf0aa53d5e05380a51e7e3d8c0d38f56a62305a404c429b8872007401883f712262b645878a4d157a0f940f5829aa61f1034716530d827e0c2a985c23f06154c263c187baa60f2d6c9738a80a60b153c0e55303963a11242208aab25921d243518b5b0d961cb439783b90aa54c0615b86a30dae19aa4fcc9f903d6279297fc2b505b10b7615a82dca5fb27644da874913894bee48989290e92241297cc16301314bde3618341855e0d0297ac74916b54bce0b480dea5e3223446b87b2a5df16fc2ef52ed91ae217a975c6cb0e5d0a6e03f8f7e85330a6417f829aa5d3077c11f47b191561ec2384c7090cae1c12973c2b70da20d3a67dc31b062a33ea972c68b0e0e4b8e3318596a5c30adc1a452df8d1a1c1a96ec6a5046e15d42d745998b3219642cf52db9bb2384c39e8e14a5b306640c99071210606ec96bc0ed03054b563488594a5a70cbc12e489f913e20be45e882ea5a30cac12e92cf85fe0f52966c69f099d49ce02e9272a597231440552c996be2c743a18aaa84b7096c179825ea58f011c962c0ad25870a94960c793119e1fc2132c0a104c94afe46687e68eef02b43ca8777105e0faa95ec797257722ac43747eb87b215fc02783ea8efb1df43f552b98b9a113295bc15b02351f8e43c87e2a56b12cc29652b38a0e19aa958c6390b9a18023f4c8cf0fd14abe14480be8fbb4a343ee52ad817e4a1e94387e8a557142c2265281808e4a04056c09b01594aa623a862ea54f013c125840f254b01a404252a38b8a0a0413240bf813a02fa950c4cb10c31954430929f91a622d241bc8cd106d4a763ef88cf0f154a6e2df85dca5330bb43fd929791ae201a942c03700424a1294ac7e7119a1e42949c06f017d4a4605080bf084a0992947c791251b23343ce415782ae0c2a945c8cd0f7d4a263e09287919e1e7a942c44f07ed4a0e45188790f314a060f8927f8f2a1f8645e87e0a4fb0b9417483c8a4f7126c26552798d4a08cc185527787661b5c1a6527588fa032a105c1fb041600e2939c45707ed16d611d85b48267136409984f8a4e315a42c1526f8ad21692102c1f7040a00e2355c6990d55) (ReplayFast.packedGroup 6 0xcfc14d84cf087200c400e87fd1216137c2718ae915920fd448289bd169e1a2c2f485950cc61bfa482ca5d005e0074599821b03d62412485c7fd0536133c0e98aab25924c0c4858b4e8ffb0a6c267833f12da249452e8311020227344ee87fd0f021ed40a5812d02562c0c4cb81d12592264e1dc899293bb0d4c18882ad01460b0416281e503d619ec5028b3316b617dc13b49cd92da297405389cd06ce0d6c98349cd92da297405380a3005a0074492811b02023fb44e4c19321c10cfe14d833f12d9209e34787028f0b1e1441349c182be047219fc29b067e2ba42908b1c937b25b4574852516b524b62b78594922f4c740a747b7918a1eda480c3a706910cfe14d84cf163a2d3c48b8b0312022aac964874916b61b2c49683b7067d24b6353890b0e5d2406267829b122e2c0c26f8925063a136c564807f0d4e2d3c58e8695056a0c8c4bb8b5b0e762d7c1d689ad0dae2a044c989970256053c3d98787100e2404399861b0c422d0c518869d1259240636b8a811326265c1ce82af0cc61a9c26a87250b5a0c2c5a182211201264e05380a502764c124bbc3230d2a0ad4017801d1325245e14d8b4f05362c7434a82b5099e00bc00e8917064625dc5af873b16b6264e1bf82d90e1217a42f88218925b0abc18e8323056a088c1cd82ed100e1e1c3d9892d05b6263e07c814a92ef0eb4496832307a924b61be8a04922f131c55592c92606242e310833f854228c214dc4cf004a0074350829b067e201448584e709d61a1c52088fd01321ae4526807f05e60cb44c08a3d14aa1d0c2d98a590c362992485c805067e0a6c35084cf149a245c34286b9065a28f4485874314b229942f4891f8d961bfa48bc805149a29142638031005a112425586a1089600bc528891709da23f4096891f0d720bbc178832d147a242c3a18a5914ca1b2c335872f0c3615da48fc69f0d42195c341890b14c21cec52c8a65075a1cbc39886090c3614c452a927b044a49bc432c865112722c44494917900a293452286a109e20ccc35c86830a3e298247cc6a10d0a275417986b8900b1a8434483290d710cfe01782bd003a1a8419f86b90d0a086c34386830cda197432b84cf06220ab414d869f014e23e448b891f15da2b7439d81eb15ca2bc41d683510e5e29c4304861b06ba2b841618225262e201248fc4cf05361a8419f86b90cda1a143418687005e0af400e821b122e23e421c803107f6197432b84c7004a247c59b873b165e2cec1d6872f0e62186c3109313047e4c54185491f898e1a840f58905123e13b4566873b15a20eb498c491f83d60c444e482ad0d3e04b408482c70ff6157c3c3892c922f10e4018801d07f60af40168ad9161e07ac4828abd09da048448b891291f300c421c801d07f60af401688f915b22c3c0f58905157a13b409092fb122f042487c48f9922e00c421c801d07f60c443a48977166e07ac47c92fb09da2b34482c3e5233d23e6156812d02120b1c2b3c98502950cfe2678311057a0a6c34f86a1005a0074178832d0d6a0ccc47c84e702420cfc5488a99120a042409685671566245c36587310a6249ec42fc85f0f0e246e3d9814a922f2a4454c851f155d159e263844908821c2c299855122590cfe2638031005a1124255801d057a048417a82f105de1a7c48b812d12362b6424d868102120cfc331856714ea1b449808b230e7a2ca22b3c68106220ab434f80a7014a0d54162907521d21fec3c3885f24f614c40d381cb13150cfe18882ad014e0d443358a750ace0d54162910521d21fec19f88b38f0e22cc32a491b825a0bcc17882ef06221a7c26380a70e86247c4e08351131e2b94578861b1235263e096869f0d0204240a589bd0f661cc43c38531125b217c93d491f8e8600c4016844909560c4448f8663131e1a04084892d2602264a4c7c9770d962bc2496c74906220ab43408109029626f43d986cb0f0e2d1c5428807044a263a48fc031005a1124255844b014e00bc1a8866b0aee1d2415e891f150a25dc1aa81090712443248fc7030dfe17dc1c24917806200b422484ab089600bc97d8913122e1d0c48f892d0d9619ac2bb89b18bd21bfa4c7c39305d9261648787b492370bcc178872f0cc616ba47cc333065a0bcc17882bd05361a7c26386a1099e00bc012801d013223e4096891b00fe26044c28aa113aa086c4d88a9c930b01fc22082f505e60bc422480a7014a27344c285510396263c4ea8b130e862d2a4eac56f0b61263e15e802f003a086c05380a51e9e3ddc7e38f85034e07ac4c749cd857a00bc00e8b3f0b6215bc10d8b2f136307ac7c2498585e60bc41778311055a029c4c28b130e92053c5a387b30d961e1c1a8872f100e29ec31083931452088c17649858c3616ca4c0c3fd1f69246e5468abd0e921d0c5668ac515a21b2c39786210542286247cc90525f6244c3a188f8921f234c3fe48f18dae1cc22cfc787100e0bb214dc6a105361ae419682f1099e167c270890e8b3f1a8414d86b90b3e0ccc19682f1099e009400e809912361a8435c8329066600b400e81211302293456c891311e22af24c0c6a10d720ccc2788329065a0bd417880a7014a26c44c08a3d11fa1d0c0958a65260a25ea4c0c01d005a1a8435c83290666048419689811522241454688f1821223c24c0c01d005a1a8435c83290666048417a82f1014e)) (q (ReplayFast.packedGroup 6 0xb1212fc29b04be0a7c51e89bc853f097c14d832b053e1a2c4f88b4f139a112c22080a50d460eb49758a450c5e08cc4ea429f8556097c14d8381003a0dfc017821d06560a7c12c432f8d424c6a14fc44b08820bfc183822f046618bc97589cd26362d3a12fc2ab053600bc00e832f06560e041bf829f0c7e19142f4821d01ba097a14fc2ab065e0dfc1c0829b0656112c2248441006200bc00e829f0dea1bf42f4821d04b20bec17f8307045e08cc31a85770e6219ac26881d10aa50a7e155832f06fe0dd414d832b053e0d4c22584410c8e0f2c06e825b04ba07941108307045e08cc31a86cb0e6214c447e487d921e21f247ec1d303a2249415788fd0ffa2512492ca3912030ab43fe48fd855e23f440387fd12f5201e157839d02e2201a47ec8fd0ffb19d43fe48078d320c8409589fe865f0a6c51e89f9065e0bfc1dc81d525a61e1e0b481d4865f0a6c51e89f90d961a8c14f82ab0896112422080a5014600c4017802d0e5e1cc430d87870aa606fc40382b5064a1a3c197830b09561bfc25c86391296094c06f4807947a27e44d689f5055e0d4c05183850be209dc0f2820712fe19c433a8a508f0f0a6c51e89f90d961a8c397861b0e6226b44fa82af053e0aac1a9844b014600c401784d1065e0e142f882770dfe0794336897e865f1b2c35182b50d1e0cbc33585e90aed0cbe365868f0dfd0a7e14d8a3d05560a7c1c18a04853f0a6c51e8a49155602944fc829f14620e5436582ab06a6028c52e82ad061e0cbc4c983b926062c0c480861b0d3e0e145a185f104ee08a40f28207166619fc16187fb0f0e201c176812d039a24924d8c68b13610cbe4fc86a3163a0a6c224844112da0754197816904ba0bfc398855309be14845744a49853628f4155838114092916117829492ff25fc3fec699062a1ff2506c02d003a276216cc4f709de058c262429f876e1884117829e85570aac40282ab0d1e0b64365870293eb2a04534874b14e90b66155829b056a0c9434782d904062834502873f13e90aae14d82ab147b1a84198931a942b0edc31742ab85360aac4de832b169e26d44e649bd962e2d3c3a58aa4932f1a2c4de46b985fe0bc412e42ab85360aac36586b9005e007438187090d1617c410e825b02d2025c27c42ab853627e405392e7132e0aac38449f993f24b224e6cb170e7e2d5a35cc68d014e4b9c14d89cd142a1b2c38086b9169e17c450246b98d461ae250ac29b142a4b2450fc6a10d730cc435c4a1585360cac4cb89f18d421ae24cbc32b089211040538b1d150229744b68b5f06b60f541d589970aae14e40b8915893b3057c08d49cd8d1a1c0c38486cb05570aac39f89cc938b0cac4dac3ad07a925fe526874b14790aae58b85f113e90a6e14d89f113f20aac4e28a99162e0a845308a2292971a3c16e42ab85361d2c4f882ab13b227e44bf84df152214844a5497f936a0c7c36586a30d3211242208a95039a252c4bf85530a6a04c4398839107660edc5348a15055e05c411189ff83620bb496587d093f3287c53d49f183a60aaa4f2c19d22192766155829b03a60cfa4e8c95b0e8a25c24d6c3b312010b1615682c490bb1a8c365872c8f77234c42e47838f061eec0a74977945205324b3c2b506fe0c8c34782da92731a944ea490b80fe2602482c8d7117d1c1634c87048f031e0440a83408fcb22c43f24901814e23d615b86d706a11c1645f86ae8693028c13c80a3005e00742f6821b04e50aae14d80a3005e007415589c5122627d418f834914e21c1419f8a55075a2984511822311ea09e413983d50bda0c8c10d48f5964619bc19f869906a60df41b9890512b629d4156810107364a64162470593ea0d2448989c5005e00b400e86cb162e17c438286ff12161a2c526895b0236086c587810103d629221a4ca6d1652287c1a48b1685570a6c3a2873f151223d41558a65141a0e044e648f593b226844e88349870217c438442ab95120eb414d87450d32029c18f88f5141229544948a61146a088c48089390556053c3d98787100e0bb41cd8a85056e0dcc1a442ab814e0aac15682af120a2a141be834892730294051807d00fe2b3424b80de920304b40958b071326266a47aca89005e007436588f513fe0e0448087090e0629f42fb868f12ce086c5978a5906b607ac52248f595121b2c14d86a9005e00b400e89ad09e61a344bb87030dfe0e042f4811b127223d410a89e513f2040487c49ad95120eb435186cb0e5e02940518025003a26b44f8868d09b61bfc04c863901bd26b61d686a3056a0c8c4d649f1805e00b400e8121151a1c242f885e913e224e410a89e513f2043487c4a8d870227c4290893895130a6c3a5873f0d520cfc4f58aa5156617c436586ff0d1a13cc4c981d494f72acc3a58b2894e7208c461c8c5118529c6096812b15ea264c4c54a6d94ca2ca439c8b2294cb1d1439f8b6294c3029450c4a55962e1d145a94a49814e028c86e81931fd1291605380a32272064c8084a418d161c0a515c14f14534c2446442df856a0b7a50fc73f0e822a6250ec4970c8d286631082989203029c15b890094231f9445888c6939b028c5ab89cd1419277615a832305b527362f88278937b17a4380490b86fe0e0c4f5874b13e92416526874514c11ff635782c3099f243c460433f867e2c8c3a38a98867f1d143a58aae8537) (q (ReplayFast.packedGroup 6 0x12223c7c8210f1d4ce6263814109e143c6022804721e102ae428879301554cde2088488a66b48342b0920aa667108c998c6ed0a554a7e0348ac2843f0bb432a929f1011085e10f8021042d34e669c846708d2495a997c77d0f89204617688291021481e3b592070ed91f0646787c0a65b00cc090531d91b2230c35547ad87ba113c1fa4427a63a109c3d6846b21554cae3c58793919e1e4a994c20704b54c9e1ee806307ed480e3729202884f3ccc06d84269667029c59944278f5a11ac98e8427033a3f8293bc2b724ed228e54d8ab50e7e2ab2213cf3301b6109a437c86f115620c2213c7ad08d64c7486987ad263a11ac21384250dda177c45188790f3202bc7f048d591aa235c43d8564a64b06740ca9006a6471b5439853218dda177a960d2c105514c7606b8f329a5734ac68f873f1a594c6e384931984f2358a98bc721052618c21a6c2b707620d3298ac6630baa16c431a5313856e0d32799c7ad08be482c3d68f3308be11ac8634f33819e3cca448c8c511211fe641087f89e67034c3d6845f084e10949898f3315ca3f02989c7ad08be4c4c92c87ad08be2cdc829531388be1bb492c530b893e19aa45ac8b50ca94c1e0148218a60b00a410a47d391021f4a981c02b08994bf62948b2f90da214244ec89d119e21423d6cb2f2409022646787ac810f02240008086965f491c3768b2ea5f704443d7c8bd0f5d4b4e022804d20711efe3df88cd1055218e4628862a59308bc14b434b856e0d2a8f0c5d50ba619aa8acc279043143761ee8057083a0fda808c21b059a0c2a69ccb4f247611b491a4b4f88c611849214b2fa40a2cbc06d8b4f246d2d5e01a844c9697050408e4b438e56155a59fc6590cc61c1a597cb4f1696456406e8b2f119e1fc459f82a723c209fc8089025166e3e3a59fcb4f1696456406e91e121ba11bc5ab8471167e11741de83c506ae2d0c31d92c9038a06ec13c92e11a7143765a78b4b22b2037459788cf0fe24b4c86e52f58c764b6638f8630a5af24cc0e8894ca5a72d3c5a5915923c211c459f83c5168618ec965c27918294b2631d871f0ed6155c3b686cf240f1a0c38351e1a17e3f6c59b8f4aa2b3109c212923915ca411289cc6d1069543861f0866aa1bb0a9c21384252022177c45188790f3202bc7ed827f2049404685f827f23c13ece2af852a9f3f0af40fa4f5786560f525b1c2cd02412d7e95f889a82c305841854b4396863eea5abd241208e2cdc7d94b3f967e3ee240ec8ab10391e6e410879a96a71fc415347e78fce23343f7486d919e21b25a7c465217a2d2e5a5920701a63e7c59b80cf20692d2e213842501a62d2c7db8ae5019e3cc25a5c0cf248e2cdc8244b43a49e2cdc8274b3fa49a2cdc8264b3b83a613e259bc03d162d2cce076850b03052cbe3c9889d084a177c7db904b165300f40564b1d8fee215a58bc42515fd2bee21a843115a31a9c35185508907120c22f856324952b0e01e808489072b0c22f8465084e109457d8b1708ae120c5688b1d217e2b947ed4b1d89062b4422b845f08c6109c21284350862070c2ab871f209a2b949264ad188be118c23284350862482458990a88907115c22f848308c611942138425090210d42188ad11fb62c4c8264ad1886a10e42188ad1163a02bc0cc81930386155c38f911f25ae45ca58ec43508724b640574ad1886a10e4218879910f2228c5688523163a1c7c2ab81c325b12c762ef924c95a31e6443c88a3086a10c458e924d21820f440e185530bbe1b7c28f8ad118aa137c0ea4ad189c22b4258ec43508621c7c2ab8b1d038642fa58ec43508621c7c2a885570f3221e445184570866177c2ee86df0af2070c1e8876909ba2a5406f4b1795f6117c2318465086a10c48568b1324351f0e45587c29627070c587c71f0aad2c2e02b80988de71bcc37c866a960f0a5431a4b0383ca09da57fcad501592bee22f8461247d2bd60af8af1897e0472572c6ed15c92ba60af84bf01da018408e4ae5833a177c94180ae90e32a944384ae1879a0f4c1854add85760ae401c4ad5a506177a568c6410edd2b3612581ec837b06f493a4ac984820aa2561c46108aa48a4564845508be119421b843508622b0c31b871f0aae18c406390ac9593115422f856324392b1635b84f28fef21e43fb4ac388be118c90d4abd8386154a4fcc04913f12ade016801f08b202d20dec1bd03820c2a559c22524dd2abe02280b115574a0c2ee4aa590f2228a550c4570169156603183f88aab156421e8554953b10fc22385529533187c30c844c91e31a8c1d988f08e631a8c3984a9580ae10741fc4a55866209723cec79d119a1e2219fca55067e4bd458e4a9185ea0bc40e5484d909a10ba546c82d10a12a260248a85815a29f62438a7b8f36208442c478d917a1e324e8c9d112d9241648288d494eb177c538c79f14db233c44e425f8e6e097a534c4f709e21d5c532c687143d0d0e157817106852976157834294b3235c46a4a55867e2aaa528c505034e05da524c9f5015928e63cf882d919e20b2518c177140b4a2c3c849f981560fa44fac79b104220d24eac83b117a1e823ffc8c50ffd273608482c49027235c40946b18d321ac24e0c22f052a0bc412c49ad876a0a524c9c19321c525fe11985b092f700b400e89c092970ea45224925899e0b1247ec1a724510aae080829f8ace) (ReplayFast.packedGroup 6 0x7b407d8774a81b1164137805b0169502e4fa9342a8035004949540988de069c060540782361a5408e5405815a500e4fa83eaa8031e7c3c980aca7ff17449fec5cf0cd54fee08d811d27f31a5497f53f78c06113436f84fb0a594fd60dd8182a7e7038c0c588b4a7e3085410c858f05b54fbe202827d0b4218ba9afc5c503b24d7a9f6c0ef0cd53e7e25683e51f3e047a9f5c09b0b8a2ca43cd884ca7d3171440653e787ba11542264af180c22bc29f0c45527c14f969b2879d01014f1e23793c6a7c700cc10c53e18b224c9a9e7c24b13ab4f3c94f4125880a2754949411f824a007c08f53df84964f76594932b15854f6e0db80caa7b3143433553d7a53e0fac1f48569044a169433e888f10f2160a9eac1b725e94f4e1d78844a70b062c9c253d1a54e4f3e9958b28a79b066425988d6a7971e7c9e4c79316512bd60308af4a78f069c05e53c5a51a4ea29e1c4b3021d237e3cc87910efa4a3446f53c1808e076405893bfa52a229a9dec4b307d14eee9d493b98f3e1e4c05753b78dbe17f29dac79101614ece031859107f54ec620583f6a75f1dbc3b686cb0e694eb61d986d70e694eae2b785ae9087160c4448842a75309fc94953a7886210fc30053a591261f6a9d1c4bf07f54d962389364a7430f64034840f0efe20d41f4539fa68e0fa29cec47b0aad4e6e2e885cf273312dc25e866aa72f140c0bd415782ce055a9cac79b01614e4e41b8404a6f3015c25f9378a72320e43c980b0a71f1a34381537da6fa4e229c6c71f0aa14e2e552877aa713038c0c78176869b1b6c1a64139826a04e401c5387a51a02f29c2c0e302ed4e0e34884c4a7031b942f1537f8bb614b29bec7bf26854dee0ec8264a55711e49555379883a0fd29bbc579095a0fea9bac6e50bbd4dce13f93710f3e02fa9b8c7e9013a16fc13f880d002e09929b7c5bf03b21dfc426536da68e0faa956c27f255a2d0a9b5c40f07d14da613293678fda21329b2c067255d4d8e0c980aea6c32264447535f851a09929aec6350aaa16849adc4c708114d6627e884ca6af12ec335535583320114058535380c20fea9a8c58b0b2619aa9a7c50b11754d260d48810a68712cc1f653378d0a15bc2cb531780be4d2298ac50301c605ea97ac0ed03054a8e01e80b0a4f71414468526f80ce02f20aec15302ba0c2a89cc067017d34e6076811c969f02b400080be968716fc589c27f04cd2c3e0ee87da95671b5c1d9834a955f0a249494a51834e22d400680bc946300cc08d49f98b720a2430a40c3801e030a470c0670f224a3405f48df817e003c13241bd814a06f232fc65f2629235e04d89f891a7026c557477780921dda099c6a7026523460228a30919f117c99b48cd87b24d0a462c47d262d22f623c92f4917711e458748b988fa2c4a45bc479168522d604f8a5091631a7455942638142098a134c0a104d122ae34e926e8b4f1a742d345a98d3a16a22d2c69d0b490fa61ec83e884cf028413348a781424a8a1f6c3d907d90f9e1ec83e687d70f641f544cb8d3e132a440c69f24f51ab634c86ac8d5f1a6435744cd8d3e1332389c69b0e251c5634d87148e1f1a6c38747178d361c5a388c69b0e2110261ed840882fb027c0be4175813e05d20bdc09f02f505e604f817888030f6c200440787b6101a202c3db080905de04f81768183027406042c1855a0b02161c2ad05850b1e15682c68177027405d40c3813a030a05ec09d0179100e1ed8402815f026c05740b1813602c2422c2b7227120a669c845f169d1eae41487aa8fab20a43ea47bd90521ef2410c8c510891f6646287d88eff20843bf47ed90421fb23e3c8210f8d1e9e41087a6901b233c4064773919e1dca3efc8cf0fbd03a644080e890cf2204433483f910220fa3e5c8810f95077645881dc911322c4444489991a622d23d4c8d30f511de64698778910f234c468487991a6221a40ac8d310291f3646b87cc90eb21e4470481f90f2207a425c8ab11bd1dd645e8774907722f441d4809919a20223b8c8cd0ee1212646688a6908f233443a465591761952422c8b70ca9210e45c86548b9722642e5442f909210ba407c847085d2036422842e9017212c2174809908610ba176c80f05d91f6e40682ec8fb3202c17647d790120bb20eec7d903b91eae3ed81dc8f531f5c0ee40e98f5603a23bcc7a901d100663bc80188ee71dcc00c477f8efe00623bdc77b00311dd63ba80188ee31dc400c529388d60274949534d80ae0fda54ac3dd15292a860518aa092ff1a944bf52eb8d464baa2acc3dd0ab14c7e352931e938b1d6c4e24cfb863e33ea0c2c0a7030906060538180830f029c0c34189814e062293ac0a524e9032e05280ca8e5b1a8c3964351856e0d421a7c2b7069d1cd635187348e5f1a8c3974183814e060a255c3df095502d605180b487eb0f741fa47338d461cca07bc2bb01ed0b6e15a82da8b631a942d845b58d4a16d22d6c6a50b5916be35285ae8b671a942d9457787c215da1f9c3dd07e50fee1ee83fa87f30f741fc43f787ba0fda0f1c2b903c5136635384d8a6971d7451e429b8e6e0a6a939c3dd24e521de45588769463026c0c580e3146202c29a4c30b02ba0b3408d5347905a1e2a456c87911594d163868614a68701242bf8776a68301cc03a830aa67f16e430a533d8af2178a99dc89f0bb902ae20680490156)))) (q (q (ReplayFast.packedGroup 6 0x552e06b9096aa9320dc229901b086a10c4aa38553098e54bc8d3553d800646c4229953d2035551e945928d034206ec05e9141001a55160c9850302ed550e00191b129a303747c2840f234d176e3c99502800753442ed800321f212cca6884fd0aba542c80d848b10a220b49de84132a6b03647c2550b83324d54a83d2bd0a51534600190f907b2119484b80d31f0a033c20993cd20352cce41693bc800755040018b3310a25342599c00308c246e42329097166645043c99503019e406aa68c435091a118c8df84612372119484b856311724702001c0030bb7176c8dc4003aa6a541c27e8851109e1e4c001946ba036256602480ac80072564416886d07b2116402c91bd0006149c256815f023a03b48a0809f2a162032001c52507d2000ca68495990da1e4c1f183d92a0214ac80d8459237a1664639895928d5176e2ed9541881a469aa9fc4fd08c22032a31c0a128c5176ea9a884f251a541c2ed81a10386425c05e806f234d54f621a9503294a4502a9dd48b091554e622f91a6aa6f01bc2025535aa0e121aa89c793251a544c058553384fe4632a98c70d0a892b5656a80b0aa5f01bc201552d8a1606ec2a9552ba62a04441ae852caa531bb429653898a064e22a93c41327795496437852caa470fa4a90c86f0a51547e21a819327aa4502a8eca7b0915546e165811aaa3310d497a80ed030e0ec40298eb31d5e056c08d951926820b2c0ce9194aa3310d497a81b7212e06ec8dc846f00a603b40c38337034210cc053803903ae463413f80c10f3e545e3f48262aa2b1e643d280ad2a27000405e55118b7e09a2a87c0492915176e21a85db233e113c22b91b12036121c428879326aa43e497a93632281176e21a83d90bb6450497a90f9279a4ef480d882f08a6214c24391b08bb70f6404f85032a1e214424391b108a6114480d91bd03260124a8187910f2a1e5c404882f25760fac2ed852aaa1f140c04f83d90f262034a81901b08b254368de950b8b7e4632a83c3d9086a15742b191b923821224428884f0f261f04416928d277a43e4a8592f5117645048df809f0a06540c404901b0b72541aa85c1a1038606ec84b9141017a140c000800d07d214840bb550980d2100aa83c4592379541654683e8aa07064ca80c049016153fe1ec80490966066405887910f2a1e5c404882f25764dfc1f654fd858e26140a654fb844a0942303c805042917fe2ff84370c0d53e61178258a9ef053c2b287bd110553d6096831302961ecc3da92ed121e132c32582c4a9e7142c0c2423580722b7411a830aa9e304ac0a754ef8d9a1b3c22643a387461c42a76c01b00520872a75c28104cd53a62068486a9cf19d435754e58d7a1c42a71c67906320d8c4e654e18e7a537e1cc83c8a9bb186c3994397872e0f22a6dca990e5d536609594d78212052aa6ac7cd0f65534e1cb8a738e8e0c6c3568a73079153461f383d90bb62022a67c42510a61222a66c4650912527c05f54cb8b9a180aa64c6cb0e61531e22884989f6713f47d954c588f21132a61c047015953062ae8484a97f525c467473587721cd2a5ec8092977226c2ef54b99122218c2d28651099552de0ed822904c9140603484fd0a0120063f28800a8ab515497a54b58a260fa2978c14b25e222c2a59c4470c0152c602c80b4a6af130c9ab54afa936121aa56c16b02b20c2a9c6c479271951763f48793013616fc40680ad09f6001ca2e8186a957064c2818528a95310bca53d2bb0a4d52960dd92f4a7fb181c30086cd27f94fd628593f4a94707643b954a1a70e213aa4fc7a710b15276404884ea6df038c281936ea9371e3c42c47798ee61de43eb54998e3e15520f8c1d903e1525e41d8852a92b11ec2a95493954a524642b8488a91f00f42ee948da50602b2a45ca7b01595226281880ca73b070c9ce47efa51a1fbaa43c27f251a4afc9579485801e517aa41d28d28cd52060138098a8ff083c08f547d88d64ab2a3dca3907d52cce0e38b32819310f406492f4a8cb1a4ca32420584aa094c102947981d60c2a9b6c40f00864db2a1dc27d287551de2bc9272a7d311a49f454758f1e0212a39c02702414db6953857f26d951c62b7866aa8df1424283944ea8db013c2bf83eca8d7176c40654698b7e2022a33c06f08d602f25a5c04307d22d2c04145018a0213fc021840f0806020c0969466969712b45a5546787d20fac2018405096215a49505465841e4bfaa31c5bf1019518614480c0a8bf16fc132545d866e09a2a0bc187282e060a957c471255d516e18a86aca8b30c1414b54578dae0ecc39754558762061a9dec04d2779514e44386eea8a3143c286944f8b0e1634335544d8b721772a21c05707ba11549a683f50b0e4e6ca219398a89711b44045449895619aa193c32705b5511e1f28a9ea88b0a44149830aa887143c226544181da061aa1fc47b089950f63c58793254550ee0d080caa873080401c54378ff60b0aa1ac1df06152d8e0b28b62a8671714132543180ee01e4185542fa7fe1132a16c45526f150ae0308455097e0fd2a14d3512699509e070810ea84b00a410d5423a3c24aaaa10d28701814be602992f8a83f0ec41a5541d89a212aaa0dc0bd251e02c2a0cc5cd2557029c955541787622112a0ac0670105504ea0180b0a82308bc1d7829ca81f157c293529184fe076494840fb83b2) (q (ReplayFast.packedGroup 6 0x118c230922aa96710d4a5955e580ae0fe2af1c315058d578637685b915a9577e157839d1021577611295d6abb7017c168821b00660ae4aecc1df262d1c561d28714abaf15a42d355d587021c22ae9c46309152d5e053850f068e2d5aae2c46b2b894c9e22793268b8716e42e18842aba3236438953ef80de4a3441b93ef017d573e10c821703c20b4c335442f813e16fc19c842f10161f0c3be817b00265442ae6c2bd066e1b7c1c655cb913a1772ae4c04308260fa2ae3c04907d14d862b485bd26c222aaae2c837251a01bca9780bd098e039aa5bd4b71155570e0348404ab830fa44378526ab7f4a64a7153958a5621ce9ca8872aa0f541c05754d78626535a0a8c131110105260a882e5029156f635e870eab77115c1fa55b9808a02c4adbca7b2a8d56d6182825cab6711cc26c55b1838e0622ad7c8cb0d5d56b692c95ab881a491aad4c31d252d569e02e83faa95f52bc04155a582c613e2099c13309dd568e034840f01055686019802102414cb602f932d0439567e2059568ab3b2004163485590aa121a53eca7d01612d5e5ab8186ab37104c243559980365092acbc4630911525ea4b8488a83f061ca0f8182ab2b017c09095938066086aac8c05707f5563e235952eab1b1194243558b834e49baac4c1970161561e33986acab0b425c858857f21a5560e0ef84430892015403a8038ab034d44ab2c06307f534c6698956518120d5460655659a620d5c1ad8d329a77038c022956502f534de15a8d3b2b0234d41af8c089a63302c69883611a6d560669d835d06b6305a69dc2b7056a34ec6988367181555feabf8d451a6a0d5469d557faafe34dc1ae8d32aaff0d641b18d308ffb0ab41ad87fcaafb3c142068ef6aaf7104c0218082aaf3119405f55779c72104c76f5575909e1222528d28b251a11bc52855738f2655c64288488aadf18dca65556d84963d92ab5c06700de3cc2ab4c0492825559e09b8038aacb1f0c3cb80b0aac7111c21e95618d4a1a8c31a555fa24a103488d555da03615fc82f555b80ce02eaaacc4650181555e029805901bd36be1b3835b1b5d310e6428c3106ba310aaaac4650911554e5468488aaa312240269504aa9f30bc620835d18f5553622384350c6e17f2a2dc67528b555260248a4907d1551e22f8488aa87111c21e951f8d4a1a8c3155519808254360338084a923017c08d547981d6046a3bbc3d90eed509e1538f330fee52429c3cbeb17b60d745ee4b37a8121b8694488b48a6f017c08f811d056a51e2249d3410131120e23a863b0931114e25684528007000c8cf844f236214dc24184572036124c87c93550f26214424486e1212e034c7c288218822469a370c003233e115c80d849321f24d5422791b10a6e120c37091bf0aba46e43cc88ad0f2211548de84350862551c2ab870b13f11b86001919f089e46c429b855d2372158c8e0848308ae406c24990f926aa1e4421a88bb1172551c84b45378006467c22b901b092643e49aa879310a2113c8d895390915124e2498003233e11548de86e12282140c29b8b37232a20843cb92bb284e14ac3729386a8d716e42318808a84f2cdc8ca85370006467c22791b10ac64e1e8e0933382be4e1259bc5370006467c37091410a06124c22b901b013611548de844f236210d437680af0f2e4aec29585630aba47048dc88bb237e16e457245378006467c22791b1166e1b848a0853710412cde2328461212e070c8dc48218926000c8cf8457015e406a29bc1a10006467c2818493089e46c43c88793251a4a2c4288177001a02f484b81c30a6e46e2370c4930006467c22b901b089e46c421a92f5015e06ecaa187932372214429bc55d0915124e001919f08ae406c21a8199032643e48a0951925ea3e140d09543036e00f484b80ad00ce4e1c3c84453891a1774205857907f1039e0d08552800751ac3cb92bb0f2a20bc3c8928b000646c4229901b009211448de8eb11d5a543421194272282064c29b817701ce124c1f685290a5a15ec2be86e50dc2208443f91b10aca11bcaa5487d81ba3e12249c0032362114c80d8451237a51ac3c8928b0f2a1ebc417879725765434a13914110fa43e40af84ad023e000c8d88453203611448de946b0f224a2c3ca87af105e1e5c95d950d284e450443e90f902be12b40c984230a6e05dc006928d086e124c06b84f9212e4abc402846f017646fc8dc827d117914de00191b108a6406c22891bd28d61e4494587950f5e20bc3cb92bb2a1a509c8a0887d21f2064c21181a10a6e057c59b852b26661b948ca91c1270b0f440ea4b3788a246f4229901b0a3e469c235909701a62cdc7c245378342000c8d88453203611448de946b0f2e4aeca8694272282064c21184350a5214b429b86e52372470445d91bf08e2552a43ec19308460124259934301c64e14a85852d0afa044408785370dca1bb418982c310fa1592a13d50d084651ac3cb92bb0f2a1ebc00191b108a6406c0248451237a10d4a8f954325ea43e4259852d0dca1bb48e0919507a207540c18141284d550e0db9542aa3f114c80d8435033243e497a951f2a8706ec84b846f237151ae00191b108a651aaa86c0032362114c80d80492a1a54f63c880acaa1b000c8d884532036026ca9e91b909fa0f6440484512a1954f600191b108a6406c1ec9543279a43e4a9e87912a92) (ReplayFast.packedGroup 6 0xb44091481d903a3bfa71bc50f27b1207640e841301a638da40ec81d1d1315e43bb4e6f940a3a2a712d4c11d81292652483ec903b39bc712920b103a281497d86df1d2a39ecb6293d49c4b39bc5028e9b25f639fc02493d5294a03b421a844701a6181436f881d1d9e38942ae95eb082621447448793095a057ca61811d00be3a92744c3e9151b2a342464e6f85660abc158804907b2026c7378a051d2a06dc75c80ad252a1e643c885c50efa1dc4b638f089cdf3a24b648a0525f639bab64c1b71d0e4bec7394e8785660abc158804907b2026c05692950f321e442e2877d0ee23a1cb63c26300ca09f493a4e89ad8e387c02f82d1043a00cc0af94909c3f281474494c30f321f8c56680d31c3d5b1e15982af056201241ec809b036e4f54a52843d12b21e643c887930efa1dc442880652bd6032c760827d04c54a5615782b100924a5405656c5886a111c30256c390a257aa40ec2af055a01240ce881cad831fb442c56bfaa3a02c2b5ec2c9042d10fe218843f0c095aee34992fead73195c331859a9d0f4bec74356b78d4e04ec185534588da4d12b52c049081a5a94aa356b5acf2213ab59c3eb2d632a34a604ec39d863992a7ec31329f94e8602193a0a6fb01349be462990ba18a25a7c465169d50861469420abeb064cafa4d3b831634eaa6cc31329b1534e33794d2a8fb01bca3e53e981424fa2572c09b15c92b360208accaa5f11aca9744cf862a133ab00c5032c01005600b8014ad5f19c435753cd87b24f32074c2b301d11eae15887aa83bb0ac40ee47a985621ea29a1c04d268557de02995f6ac9b0c54b2655f980aa57e2b21c3992c8554de2359536ac730e7cb1c55e38cea578aa73c31529cd5076283941ca69f06ec9a75315831e4c5299dd33b07d55ab623d81c9076e032ab25c37f2c9556ee02e95baab4f115cad356ab8d0a287ab4bc43f0c053b0eb4b8ec2ad535a9424456a78ee21e2404256a38b8a5a8a94ad29504d15a9654683eaac071e642e29602ad470abc1588268ad2f0124b4b929501595a861d4829c8eeb1dd43d055318abe54c20b2c1652a355a7e0dc9669074e07529cbc6930b2928160c99503140a4e5ab4ec05302b634e29cbc2b3055e4e5a50aca150c555a6e15982ad008a066408852fb80920acc156935509664beaafec05f2bf9502e024940b26a95a662b1848a82bb0574a485697855e0ac413f8262a5f7066497d879491af0f6446b569588ca0f6404e82b30562019c209804309121dfc42c56938c7a180a550c05d15412b3615882ad159955ee034957aad23117c20895c2ad1f0d140dc8180ad1b142c0c1568b89fa542a9adc5a126b6154ab44c289258d5a1e427928d10a21fa413f9485a90a57c2043d32b010d044e0898038a9831184a605685895a5522870c3df21c15a0e1378604ad03108c24355cbab96233ab3fc04104964b0ab3ec7dd03e159ee9f78788acf30f6c27e8467101159de2bc83f2a74701849d154a58a1652929d9c4fd0a5921562948461257621521a6c455276505fe0bf834ca53b4a740f656758496019c0209673a5220212b38d3bd029554be207952eacdf11bc05e52918f124a343c587e9252151d6a3a8834acdb13f4a2553d386f64f4a319c4790b5918b6319843f0c59133eb2684cf28b559ae22c80b4acd303b40c0566789aa154a1f8c3f1098918a639988f1075a0e2a311c6230c521132b32c67f0589598e29a8150864f1a5408c8326acc319c4b2fc31f0d59597619095869047208c46186b0acb70c6c35856598276072ab2bc19921d9245e0958319122e0e5ab2ac4eb0235594e096814aaca3204c3fd477b8fc61deab27c67b0589593633a82c2ac970c8cb24c68f25fd4e2e2df81d927161772b23c6c314b959161db8732ac871cf4b20c6bd0e2558fe1d78350ac7b0ebc318536f80964dbab1dd2bf2516099c131842d002605eaa10c47128424d7a4fac049015a27d4a36527fa4fe07ca539c66f14e557d628195f5140a02bab1cc6c70e2550f601e8067287a021253dd54714f602bab1bc06b00da1f62b1ac9b9029d58ce19482daac630ca434492fea7df11ac9f7562f84da1812591c19106722076058836d103a1e5a56cc9531646149456c4aed8f1a02024a9c9530a42148c576495392a6147c4b849b5865a1d644da562d8e4607142ab532f8a060ce4b00932f29d558aeae2884eac532c741535627878a1ba43a75625a7524752b11c2a5062e0a9ab10c19d015d587e0ec88a6ac3b092c15440e581ca04ac0bb561ba6ca0a24b0a5619abe255d69469574ab1711bcac5561784fe57c4b0ac7ef0549583e02d960eac2709fc1525611888a18d2b07c26b01690dae1e2836aa9d71714a7552c380d2104496188ce81f7028407d4b2f965e14aaad4d1390446019c05e803d010604ac1d095a8ac1b111401c549da93a1212b05c3ad08f61cca6e6c7431b994c1e00d9306ac131d0c30a560788d2570a457c7ed115d15be2b785acac0b119403384892587526c04247c5a58602ba1b5c6e906d510ae3cf879326a9005621480150856580419c87c52c071df41345601867206540bd55ff81e206d40c155fd85a20852afdc3d1071d57e612981df042957de0758155024157d60c98176abe74af405755f184fe02faaf7c58f0b1219aaaf6d51d26a957ae2ae8461091557a61e88644abcf))) (q (ReplayFast.packedGroup 6 0x149abb6c0ed262d5bae2bf96eb0fd55dae594932b28295da62568d38a80b15e4a0257678d421a8c3b6576588ca3a52a46c04929195d8e19b8180aec3139c3b7575d833a3d1abacc4712ea70a3446fc8df01595d2e71b8188a90b02b43cc87910efa4a34a42571faa0a1222b88c84515661daaaf0c19d2bc15b6628c8808ac7706840ea53e386720644b1d93b4a6db09f40d080ba8c231a6c34e8610a5e312cc7b4524d85a24f8a710c4631d29062e0c58e212769021e1258087298519561178a54884f12cc27e952886eb0e9c1ba88448253493491b97592e220124ba580ad0f2a1e343c8924d084e026c1ec840f26da01a4baf87772a92020c12782470af6050432a80f925e211a409491b4a5e320dcae19509025a052c3d9888d25da1694b8f88808cab5d2cb889759081e0124aa4842707b24bc405687910f322a9404d85b92e3614642ef40e981d21952978d711081e49349e69128884f109cb88974b01a64934ba94427aeb25d740af8609249a48dc094d711009202b43ca878d0f2220dc02f80f90152026c1ec840f00d25d7c3bb9549010609041278579095a5654b6c82d103ae109c3b8840502524bc256ac1990dca2b52bafc40f253d5d76069924d25f6493489293cd2e215d6e1c081d481fb03f4041527ba24a494c93d9178aeb3034c9268fbeaea74becba9877696c7017c5b1575787c2078401c5755856a0482ba9c57f23615d462df91e8ae9f08ec2d9574ba49a4962ba0c49f09b149369268413081a034c7da570d88c65d02b82c40d08263ed2a45d48b2a8d4936b88924d009202b43c98851091a5524244851f162d4936b8880d32e0a493402486091f9e02b43c88795106e1e3441795c707d619f4ba5970cae0b5c44b82924da49a3a6ab82d71101a63f3c30481e5009202b4aa487910f2a20dc3c6882f07d619f4b829246ae9b134c335574ba7a2491aba4c32306155c460679710a6fb140c9be4e2188da3882ba3c33929d55d1623d81c301955c46b889052ae87130416b8120ae8316e4309487190e2178ab9fd3bd10de5cf628184b3031e14a2b9dc2cd023d5c460679710ae731a9c3518554ae6f1bb42f15727850217140ec9368ae235c442099726ae6b20344545469814251a2b99c96704355c46b88845f20915cc60af96d0ae235c9cb88905eae5f1bb40ca852aae235c44244885107b213f4a31902aae5722c444a93092ce15c46244972b2e224184428882d109e0f6482393bd2dda3fc4a529002ae231224428882d2b92214c3c6884f106e010c96195092af65c44127812d2e5b21a43de9670ae57010c2448851105a0facae488530f1a213c41b83d90c12170c536902528c6146497745c380d2010c2e18084ae235424abd812d1101170ea8484052af604b4b8845c18b82170ab94c75525d55c9e0698f36ae4b0ea41ea57238d4213dab90c3eb113e1782b8fc5b92cd95be645387e72df11f563ea8882aa430b44a90971d80665242b8dc5b908d22022b8cc5b908d22032950c4b1095e4a82a5ec6ed29795c5e1d68732ae2b020c042814104825652b89c4b901de5072b88c88110ca22c2b87c383023d5c36b8291a8ae1707842bb4e1f8142387ab84c24104355c1e268938cae0b117c03495c3010a5c0e1238884addb027cb7657018dda5bfe2dc85deadfb086c0198122adf715e41f356f985020a9ab7bc1230066087207ec0fd0ee15bd6b3096f39126231ab78c88d0e095b3e1208218a4e319f4442d271115622344424833ad9e20cab77c57f2d9d5bb6281946aa8b30c04a2c56eb90662a942f156e99136001cb73d2bf28bd5b961b184ce81e303c401c4a1194220942b71c2b50572086ab70c7b1021d4936231845f24995b7e38f876cadbb0ad415c865d0cd2165410d56db84aa094c18556d98432086c1688278a727213c000939282ab0554075813ea99f16fc9bd533b8fd6013c2bf882f299e4ceab6bc503032a10bab6ac54f0ed150e602a825528715b4e0198214ada30b4408f56cf954a4a6ab66c3e50a595b2e021824b0afe07c2b64c40d20915b1e1408614a97b16e4a5e5697802604420e4c293039249d2b01d46b109d548613595fca897050427a5439859a0852a19ca6d0fe14f8e07694909c43027c71053d98afe177297dd237081e3efa94ac2132871457e00f93e29f9b0ad415c821c9e1301240c988730a06064c2954ecf8d461a9c0e1855a9d8710d422386029d8306dc0c24eb9833a064c8af4ea5896654849de4ea38092064419c960301613a862ae85631f993a7625990f89d37012474ad48b09113a362a784f29d0f0764a194e6f88625a5a712c4692a11388628288089c3f13f42e2944a959b140c27e9176940b0aec15b818681930324761481d881a12221b4c40d2a8d032606b82af055a01240568799103e2074064920b140a4bec0ce8e951cf60da40af81b7077a0752064c049056202b43cc881f0efa0abc50280c91d363a947468e6f06d6229c7508e9d0c6e23149708c4681934bec02483d901360ac415980ad0f221dc4032879310a21e643be82af036e034c0648e731c4252942098e24903b20741368e1f00920f6404d82b1056602b43c8877100ca1e643be87e3055e06dc0698acd0193098c743827d0192032a566cea3159a388240ecec301ae2072752ca05033a3a3274dc5b7252a39ba745c0ed00be) (q (ReplayFast.packedGroup 6 0x545c1388aa1016a467c02c8e9d082643e4ae4973f2c76158c1e891c0aa2f60448a080d91f0a033c84b80672a7246548c6827f2be20ce4c09879f0026545ac09d5f125125802c08c0d91f0a033c84b80672a72000c28581bb030653cc01a8337283246348df95f1250e53aac07c0ad301b036c80d580ba51a4abaa21c0a728856026c0080aeb00f1fdc153580580920f6404d850310121e44b3758038f224a349b2554581c655120e3c1c70aad60060c981992282529487c57ffabe24632a38c5070a12111c23c871f0c6e55bc300862b0dee51c2bfec4892ff75a1c8c657f984e21becab75539aa72425c23591a6afef035c8d8553981ae54e48d84575846e15d42d857f38ec627c2af1c1012bc55b963a396e490030b0c4008250afe30c4c08482c6afd739bc31857df88a2125c30157d5991e322c39f8c76afa7017c168821caf8f173c2bb57878ac61232b52d2af293e1232a12c055284a0262b37c193016104de253813701ed1f1e033966e82f71f1c3f6817aace7011cbb254bfa97e5a42a2ec79308ca02b4004945ca6cf1f040bb530f80a64c3a134d36704d14c3e15a82bb256d38b61258e2c99c30bec177825d261d0a8e1518ce11dbd4c0e052847d260649d2abbc2b505762762a51d59710a23a543f493dd800e229a776c50b056e0aecbf94ea788f24b62723c2fb05de09749878e589c5b019cb394ce199c23c5c15186690cba391c716859b1c5a15e417d82ef04ba4c3c72c96a51de538b617d82ef1c5a0974a514e4984fa5d12716ceaf009e5e1cabb8e591d2a522c056842508c21e643be97c704fa39247768ea71c5a5d1403293dcaf8f4dec7218e22af0f0ad415d805913b1528e15c82b500be086a987c2b9056a016c13782149ceb104cacb949f26c9391e6708e472f66104c72c80cf1d8a399c23280672c3139267168ea72c0a397a723d30f0092522c9e68e749c87092c9634ce199c2390a722c3132c69390e0698e6699c3036472c97872f310a8e78b97c71c86391c05b848101be3b1417d80b705de39140f2825705f20a54bd9806708ca0adc15a827f049657c46708cf319e21e9413887f71da20d541514e459d5e0bec177825d1c89391ebe38e471d5e4f8404b8e449c8f036472c8e4329861e449468ef327523b12721ce672f8e0f7415c82bb014a314c01c80651e2e390cbd997df27ba09047228ea7082200f405687950f1a5faa722c2b9056a164410d4e439c865f4c72182b918a60bec17782b51c8e1644bea4e4388aa0f7415c82bb014a00e40328c5305f60be417782fd019e38647278e490822010412583db014202143c587df03e239142bc93a31c85391617d82f905de0bf4bf88e451c92038ca5157d985f60bbc15c97d8afeb09fc76257f383760622be3d7c700ae5ecabf8c2b7057606dc0c057ef8df609cabe3d7c700ba39623f3c7e705495fb6125828119c15f1e031803b015a1e543c697c72fd73bcc757824b253d5a2e2ae968a98a7029462957e990a2213c3c9928d169d5f9ea6680012ec95f9646086acafc709b41c357e18b6218d2befc0a509020bec17c82ef05fa5e247798edf0822314cbb947ef8fde0a8abeec0672be15f26031826d2f915f6e209933aafb30ad412e8214afaf4a1ca674ea79c5a092c75357d3afa63ababeac25d04355f4e02e826f2f915f46216852caf9f12fcadd57cda51e5402a89c8512a26213a0f9c1d9009607cabe5c05707e9520ea418790af930ae415a859104395f1e2088ef2a61f104c98757c58e3e1daabd9c2fb05f20bbc17e977294fb011453e4c5380e25eca61dcc5306ba30eabe1c2712cd53a8e02480b11d461e44009928b2c015f06941944c8017002c008946aaf7f03b41a38186af7b1a4c33557bbadda213aae5c5b92b95512e263944aaf73164422a93a2946328c4afe57b789a21312a4ac50b038e5252a0ec0f528394a862089220825f04bc95040e9825e03a29b7c0a126dd5ed61a8838aaf670f7402b8adcaf63011c05845d78ae2175c32b8596af5f279c0f589fa83e70afc0f9527f832e0afc93f80b0af5b55048d857ab881a4922bd4c5c5205539267258e4906155b26b649052af4f1a9c27949c9833a2722627cc4f18f61cf463e57a586c6305ab7bc2d1070905e6168805f2ded05d60ba8179002610b4134515d833a064c8ae56f787d60fa42bc84ad2ded5e8e281852caf43117ca744239846a08e4185579f8cfa12bc2e0563b80ce20ac41a928d0f1e58ea94bc3392f3d44e618e8067227202f41119296af3f108c212817b82f6004c1344a898ac22a22439c049033a21ccbcd579d8f7a052abcdc6e91f655e660249764aeb31714bac529782560e8494b57978dd214babcac0ed02355e4e16895fd00664ada546ca8d07d558eea0a8465017a0504b1d5791832645ea432d5372b1e519c949822911562194b31578f875a18c2baac2bb2ea95d660249758af1b0ad415c8214ae930684a33501180be5b8c014807720210cee15a9748843f0cec10f578baf1648f42078fc4af1710342098fbaaf133c04bc3c40d1de55e1670f819d276935064028d411aca1d046b0578390ae565a435c86b1f655e067e9977f881e492abbecfa1081e4812a46d48d0bc55dee2378808aef31b94b7f5777a57614b2bbac6650dfd5dce71d8e3906155dc627e8526ac07580cacb576f885a) (ReplayFast.packedGroup 6 0x1ab2b32c35b02025992c0ac6d30e59569625f95a4b0270f6470f58118abe542ac07c639298d504e024819d28255a4e2289692a573029423e92b8b01b1c8c1da8556b01319d4a2d9453a8a623020fac041010107be0fa800703dd60068e9833922cd4b8e32b92e28ae715cc0f14dd59b3e0d546ea57ff8cce198c28857fd83d6000abfdc2ff05e2095a716c0411c5950be1ee946f285d5fe6a33949f2f415fde0df81c52db54e4601e93912a6d5fce2e6847927cd5fc6318862b047616c29f9c4f304e258c408f5289a7e64a24ac54a7d833229f2bf3c473093153fe04d84fd08de53fa9b7c06f26dd5f2e1499274a963116413894b0af7f06849c44d33af7e35141b38d32af7f0d941b08d34af5b1a44262866725a95b960f596e4af330c94b244da1845e3682bb5c2b5064a0c2a97bc39d25ed5d0e3a8885cae7f1d5c7c252db88ee126274ec675124a516a70bce9d25b6385c6ee56a787b601a420896a6a54b010412592a4ae37092c00157058afe000a74ec70b1d3936763a08d9cac77017cba152fbae0a4bea9f4c3db27d127e623889f8ac2b0cb4bf9545581da5152ae7c6812fe1566e22c97f882ab01cc0aa4ecf88f63b3a783c2a31e0d509e2ec9426a71702849c5535d88f24d729b0c57d26c13e7e0278f9ea6d302849b4554badc6573aaa0c6d308994a063c994c29c5b4ea43ee8e2c966f038c0c78b3695db092c01e94c325021e540078aecaa734a3441b8864aa6b057ca99c0591a71528623280672942566aa8cc5352419545e037871f08f20496318862b04fa1684092550587b65c6aa74c40d2f315346024840d291552be390876aa8ef0104125808493ff0fac437852a82870e8418e8223028627fa716ce2d0496102ca3b81f0a8c3092ca8c539f8912526ca0a51c188be1044a5751bf8cce165a8dec26f0c0146e6a268a71155d46c650a8294a34f0f6c021840f07d20fac9538501095e12c42e0884ca33f107c8ca45e1a69a015c2bc83f50bc212b4be851958c7a531a410c40f27dd01860308820a31b102c9e6514188e2518287cc03d2ed5425e9cf9414a03712cca854f858c420edc3974eb18b6a08ec334830a9d3b4b6c70b8e9c9d5b0ed414e4e178e82385a74ec7391bb5385e3a38e169b430ed4b5b4d9d8e721cfc6ea4a4b86565c9241fc83f11912596b0a80be8fdf09fc2d1c7ef2be1000e2d191b100066032410c4191041216e0d393892512519a001c003233e01240568003233e168c8d894d10b4646c47568003233e1e54a9c87911d6201249e6878d251a216c84b80dd1f0a019c04291392829000e2d191b10832000c87c85a323620184410c4bf0f59000e42d909712ca3e142d191b1104246e4001935503321e443cb928d25764d948df848314963ecc8e04a4b8b4646c40018475090612648e086390dca46f24b2c5a301ba46c242dc5a32fed1b8e28797be8b47216c8a085a31f0a120441091b92a72000c2ae896526f2467c371901b00925a7425691a72f5a5414a7449658b463e144b280d92035259687c882123721574a9c80032d16066453e84ad1d3a102cbe5919e90b7168c7c288212372000c371901b10b6015c20e937907ea43e4256968a90b720848dc86e32036064c2d18f85233e540c3c88a5123191b8ea9a85a38b4646f4a8b88510f261b8c42d9096916715e4ad344278336109a42dd5392ff51b8e06786e28b47545c42887930b461b8e594901a8b47545c427928d10a220b42d1919f0826010c1f484ad1d3a016441091b9019e057c69c90972b1645022d1d51710a221b441091b90aba168caa0860b2329168e41091b90aba13f402e83e32a2e214443695bb2b4e102c2c691a70c164654a9985a30a51182e1388aa08b4720848dc84fd2a2e2144436855d0a5619e4a9c884f106e542426484c72b8601a41ed8ead1d620d4cbcd86e32382182c25a885b1166168c2b591bf2a7e18dc4b2460b904246e42ae951710a61e3442880f9007e0b7c0418141021236742798a4b0c6e1d5ca9f91bf0c16368207ec03f01f954ce0cd81952a6643e2aa0c821237213f425684bf0a52066c87c5533a282057c69c5517904257ac8dc4eaf80ae4d341fa869110fb15c42cb482190fa406c75791bd2a72036c06791b1212e2084bfe4eb388f218d4317871f0c8d208606c8f8501b620848d8487d9d663e1443e918d81a6425a43ed8091d5e46f443e91b12a2e467c7598f85000654ccbf3840b269a15e43cc8aa525364632a8bd5390092550474a487d9d6621f2a42c27f290953ae09480de9d673acc594879310a246c446791a69d672ca43c8928d2a72035c84b80672ffd3abe757963b2a953abe75785b729d6450404f95170f3654e4281884d07b6469a757d1b12e7e467c8d394eb2282545c3cb92bb0f224a2c0018eb31d5e600420584111f0a015c9a6937907ea51bc2c6858721f212b425b866b031e4c54281852d0a520cdc36f85630dba1c6c8e05801aa2e1e4c428953909115cfe8d895170f262144a9c881d234d53aea7590972c774634a8b8791251a4ea48d354eba31a142ca8b87990efa000c9fa8ec1006a0cdca0c94eb237d545ea8b98092035545eb1d95170076000c05a563bb012406c1389195231a545c00280012a72033cc08909730264502a8bd80f2a2e406cc0080b0aa2f46c400180cf01b2425c7c298112282))))) (q (q (q (ReplayFast.packedGroup 6 0x113250cc0c71431621e370958ab10b562c0d3850501c64d9e9b3879e8f7f4c543df9342b10711cc283844cb1031294af7587f88324f82a53c049294d4bf623782890e1a185a958c4512561121697e8484b0fb565c4429690aa7b1454b7f54a7a7de54f23f3c7e72c3d1e76033950d0f3a4aba450c4fd27021b942af94a711412126144889b114a2a9400588490ff2215c4fc82a70e86574ac3dc5bf26414f769ee80acaa4701240c985032a4561e63769394a5b311e431b92d8aef70274bbd58778202052c514945ab0eb53644c289ccb0e70cb44f85871875a4c8ab7ec2d100be5bf2c37c67b06c60b0aae7d5cf130a535a118c05704622c2ac36c5090aa161ae1cc874302961c4c52c87b2b0d304b40a7586780fe051ab19c6892c65559e344832905b904f609e9566ab3b19fc0f5959d04a16196c0a885d0c0561862319698916712b44595851881e570a426c0a10b8a11a4426584f8b7211c4426584b851a011c46f57c1a7de1e42bc6c4ad15295e0e27e855d2729481e38f9206ab6356c427e8efcac1b0bec177825d2db90ae6723866905f60ae417e82bb0b6201ecb06862eaee700f457f532ba6565bfab1bd84f000523864708b28a6572a94bc152ad8a2a5412723d85101ae391a792c03d265602b2762d7c11651391eb1b98511e4a0bec17c82ef05fa6184723863d1e3a399cbb98f17051211c49b2806712ca1e7c3d2984d0f2629b43fb82a716523964c25805b0af23b14bc685e3255a09ac1ac8ed09c8f614424b8e6730c238e4c3080671e4a3c7431f95d1309a3b149f08e472eb23b7ac31c4df07e9618606e9850ac6f3c941208f1d1cce5ecc77955d1851211c44b2532ba6565d7a29fc4132c09002e23185b91136212430888a50ff24a3414489f9255e030415396230732002c29f96370d8a5742c2fc4630b721844946828913f24abc06082a72c461af41cc800b0a7e58dcae8585d8ad2616e44788790b0961661e282a6b01701bcc055855856e0ad41e88388b0a33c9478082a30bb21902411c82307915fd60f28274af6701bc235828912c93c96c2a8f172f663c9417d82ef04ba614471c8f01019e399c033846530b26134bfa8964b0b3612c762857930af4a6c53895f0b0a3036c792584f8afe3b7abd9c0d91e4b61447338f251cb23b14780827f054611942df9485000e00041329579a50e55e2792c0dd0c7618e47928f169c4709fc711543384fe4a6ca1982a49e4b5ecc72c8b290f322a94c2793751e4961562ec863930a70a8c780537b8fd24deac28c0d701a638e472c8f0116521e4c42888cf1de5613e2df8ec4a6df0f6c235936eb09b5c6cbd9584b80b65b8aad8c2b7057613ec28195b11d2d61262329484b08f00f474a489d913a122abebc27f2fae4ea2c1ac54f077204ec398866509b150be1d0812b0b3d37c62c6942e9a27104c6894d15b06a34542928df0b08b151c99158359c061ce4702582d9b7605c466957eb8e8a1ac29cfc3dd07c2166a524c049149140061ef83dd0989322e63b9835191521f62f2887c98cb1b7487046798cf219bc6324fef8ce61aaa6fbc3ad0e6137be2e697ea9bc31b549594ddfa002063c7f747cf826214d40d887d10f9e218c40a84cb0c9a0d0a6a9c055305931566a98c54990314946404d539aa614942908de49aa737842918dde9a2b381c2908df69a2711949cf4c619bde3182608cc111a2661146ae4d138a4a148c6a94bf79a2a344c291851f17ed345668a8d1f0a423012689cd1317f561162908d56ac1b112cb0644498892110c01c5843ad9240fac16c25330593fe60c9818f1ff1610621c844b0c0960fe21984450c094b0625184c4990b104c74d4c73a58202b2630cc8518c2147c63956418a724c921a1c39d068558e629c83a52c8124164a4895512ea25744b786731209253e4a789510071584621d961099274cd4bf349058e7e241233cc6730cf2324241fc7450e76324a20ac83f0829241635589052c7137f622c85fc9beb0a046974def9bde14842918df49bdf37bc2928dfcb07b0784335583ba6e6003c9b45839a416066c0ca90e49a27344c2928d1eb06f0d7cc185335886210d42ab5325a64a483264ad335242531f639f8c9498f331e463d873918f960d63a28c8cb0670f7421058318e8a484ac17d009032a40dac16c1df04315d4e23885b92ea527264e4982ba21a066481b58299e6e104c8295819a2ce47fc0c8903ea4071a84351876498af1ba4901920e98ab315462e851f18ad4a8697d98192542485ac13c3dd1fcf17a42ca49c99392066c0ca8fe69393065c4e458258a4a148c56d5819a5f63eaa638c6030b29305e3768c1698cf0e9c1a54bed97da31c4633854118f931c629c853518e12fb65f08bdf0a662fb2608cc13182e147c6084117a52a5aea089c117022508c61189818b04708bc0638eac8f031e043eb55a9808611bca1e93cd01621dee3ca878d0f224a34ad441f183b21dec0f858218c420a5ac0fc5d50899039e04e928d101202f427d80e6ae5b11acac79517098e111c9c651c188be010c20780692f424704428884f10a620b441b878d07d2542404284af025a0c74b9684caa807010ca018b28824b01bc2358124b03b1194b43848aa8bf1fa4a318281002e517ac0dc465105620bc946883710a6519cac78535090d5e661019798b03308b401c58178ce2) (q (ReplayFast.packedGroup 6 0x1d6c4e298d106920f5417980910cc61b5436985af0d96074c0e88ab3061a26d45d8874d0c3e212c3f8844c8e9b0eb43ad98d1136a27140e981d107aa0c341a48ab305e6024433186d50da616bc5d886cb2e2e14c431f85f30fe211342a6847b053a24943a68801190e2f446fd810129e9249665a8ba919fd20063a6921310022f0c3a28bd290031d344008745124a3222400cccf1a3235e46228c748fe3258c5a28b49123a295c382c35f124916be30d85ae8acf17cc3214091875a1d6cc6889c503a6074455983d5061a26d41de87311f0a1cbc298861b01222ec42b385790bda265c38287f11bfe321c2918e108fe31fc4400835f06ba30ca400d2130dca483a3f8cc8919ba36046228bd28e9b0d6c1ae8c888e0b346467f8d25170a1fc2048c3ad0eb663444e2834903a607445598f850e5e212c39883d5061a26d434e80910e9a17b44cb8a1d0e0a1a7411287d3100236b46c78bb31ae601fc156812b074258d2400c2250d3a20046c38ba11b2201fc095866f145328ac357480190022eb45b7886997262ed2400c2ad0256539c3fa88bf020250bc60d47fd82021fd6a738a2902951f4e6578cc117ba2e04661836712491d36304874d0fa632bc6608cbd17ba2e0445881eb111e243caf147d3844a1a7430487d31b82363c5d98d7311620ab409587fc8fa718243e98d8b116219c4b7847d38c120ab43e987f48ffb0e849d247f5844a1a743048baf173a240c45883a11532225c2a3881102622eaa3e9c2ad044a1a74a7388bf111a50bc4588d708e9b1a74382cc9b171a341c67c8cf30cea0ab4114942f0e091946027971e81230eb43ad98d1138a0d240e981d115663e14397884b0c121cc4a79853107aa0c3417982f5136a1a8c3858e47077a1ff43a68ba70be217b404890e11532151c32840918e622acc7c2872f109617c42f686390c121ff430c84790a62391c34b80910fa6036413947d38c7218643048651308a2a649f384db2542290cbfe8ac08ca308943fa839d055e1a745c58b7502562044176889710d21f4c2d281b10ca205c42658c6881231a5c33682250c1253cc35181e5281a2f042a387f509ee566493a80df00fa024410d8033262e27246188c4310012f0623c85532606136ca1280de974f1d6c5d1c27901b6191a5bacbcf16ea2f045e68b938e8a0d9c9094b8b974e0e74157869d02562044176889710d21f4c2d281b10ca205c42658c2c8feb089434e88b1112e577c09581310fea2e8a425c0b30be609e23fac8b1111a22fc447890f03d619fc161835b29ce2dea3a6c39d055e1a743fa874d1096300c67b8b97045204ac94c966490970e74157869d10962da45f7812b0452628a425c35b02e2456a3facbf1171634045c98cf08e9b2e1490982a90fea2f2c4258c031a3a148c3a64bcb8fe22fec5c88cf5172708a44034b8586b60d74602899717f91fc6909874505521fc453685e3241e17c42f68d228ffb1ff45eb8ca719322dfc1ad89248ffb1ff45c98b8519a633645f489970a46337a5c2cb8517c233341ad85ed132e484c90786e519a92e165c28be3132e2fac9c39830970b0d6c9098745124a2e144cb8b86924b19d4080892529cd2e4e65b8cb119662f6c4cb983719711ff6458888f111a243c45f87fd2d5e32da3fec67f03d60b0c1ad94e717d1159e397861b0e6253cc2988f851762159c66d8ca3196a2f9466b81eb0ff9159e5e58bff19fe2e4c69081012cca04ac2b34bcb9752340c7068bcb1afa311463f4d03873a0abc6818d7f190e2f44111835b02e259940958e8f2531340e0f58d030ffa2dda681c699073a0abc09587fd314a30825d4cd6d1b4630cc5d48c458446201a5d8d8d31b1a2ec46e18c451a0636dc0958675020261dc0a587450f6a371448786cb132e0b1c0f58dbeb1a72acc65f58d186460df41ea58cf8c5608ec3184dcb88aa16443004dab9b9637a41ac8daab19b11541fa58cb8aea16c41f08038b193402481b924d1fe962e637285633171631ebac91e4b18b18f430056f9878a5be22cbc6390b2d521613f9485318716fc003800104ca4a1caf858c184fe474ac5fc27f0512475a6b4c0570f59350e6a18d68ab671364ad9855694cb13c453284f6ae471a9cb91489d8ac622749c055fb8df60b4413695faae13075cb8458bd83860752c1ec6f50dfa0d342c884bb307a62bac5dc4652a7562e658b953ab16f16fc57f58b59c02380c3a38dd0aa3b5474a61528f87a25f12705c8a92689382606e8f769baf02b494792ae9ad7382470587471bad359e08682c49a8b179c2fa844c9a87359c6a287391a85359e3a0873d1acd35a66b58d470e8e35a2bf9d46f2fe562ce28695eeb16362ac136983eb15f09b4be94e9d862a3a72c56c6f10dee4382c55c6f50dfa4382a07c4fd0dca503ac54c4652d0e1222c53c24b00821e72a95c0e30a0612cc9de882b10624a2c3d892bb2a5527fe30186010dbe15e44ff5405a80a17f2c52c2233147204446594e6b1430e7452e81b10fa62062c4fc84515661da2c4ec59f117e1ac2c4dc39514e5626622783f2ad0320c441792bb10a65a04293589789fa5deac4ac55d09fa527242ac55d09fa2152b3bc4ad2ced624ea26889b114a4a343cd92af000202b2c48c4fd2729623e125961aa79f10449e7555388ca104caa9588d8d860d0ac45c32b045e095ac44c473092a) (ReplayFast.packedGroup 6 0x4ac1898c1f068601f406e814f0f661d3463a861b0c890d0e048810312b60d2460f838118f60eb43ad98d1185e19ec0e98b7306a60dcc15581d10e0a0abc1a197170e5e1b4cc4486430be609c4226847b01bd0d0e1898be112b6186c54c8c75016617cc0d6c74d0ff62c0c16141038122074415583ad0eb6074c1c0837306a6634408180f9023e06b44c58b83196233541a483130cf615343618cad0ff6200c487839b10264c2446087f8835b0eb43ad81d331a20244081811f095a03e4155838106a60e740b885af1792367c5928b2102561f2c3e88817035a06c41a1846f09fa1b24a5447cb86261edc0a545af855605c41d6875b03a663440488103023e03e41a9988d102e20643ff87cb033e02a42d78ba52c9e0c543e98bc68b5f1ffc15586c3075a1d6c0e998d10122047c07c835306e60e040e887050256628429897170a9a293454c84950be612fc22d454d8626593a081c2ab01220e041a983ad0eb6634408188010a9a16bc6cc8df30626040433d988d2ca20b122a6c2ab100205c41d6875b31a202441a9837307020744382818503a62f24361854d0be6212c0cc90ed0dca43aa425c0b31096238a2a6c9130eb60eb454c94db2e2e1b4c298844d314215340988bbc91c702cc2f9900a8b5f0aac4008171075a1d6cc68809106a60dcc1c081d10e0a061409588e30b5e24ccb8b872f0a621aecc5049338c42186430f844d2606288c86f827f20cd238e3ad83ad31a202441a98381055607441b98185100204ac0b88705033204046cf8a4d0d8662842988df72e2e199432b86d30c3e2a6426293e70166402c425c6e52019200608183ad0eb66344048835306e60e0415581d103a6262c5c18cb119aa331c18981010d8619ecb2787fb1006243c409930911820d24656839b0ff329740a5812d19921374357982c86930eb43ad98d101220d4c1b9838105560744382834882070eb43ad98d101220d4c1b98381055607440c281d30e160ef4081852519a90d267c286d30ff9040e1578171020614945e44103820643b473885251b3e1d3c189868111c60b143fc87fb05520d241534705875a1d6c0e983bd006a008c08d87052e2e1cbc32b86bb200220044ae9825164d2006298884b0a42261c48681711001212e47692d7128e25cc4aa831329b204244c2964e8e0b00ac0c282af0c12186c310927510961c14290896311da4b5c4a389430d3a08a41ce812b062626e4a6c4869821a040c47f470590961c144ce852312651c160118035023621a44b188ed128e250c4aa869d04520c4c80087050d22225c455895e90d3008c01a811b02e221a44be8523125525f6080852314c521a686f90670a4609fc51b484b855e245458a898d149e25745938a2502561a74114839d062604043f8d2992c9d1e0e49b894703d6257a2d7c4950b5d19e646094e68b5f17cc32342ab83a202441c0837306a60eb43ad98d105561fc433c8d8f150633046248dc715020ab4189812b0202593c3fd88032612051c03e87830cc61b5436987fd1ae61d346e1861b29ba16bcc44823d0c865d1413880de8ffb1d6c31097173112190c2f9943f05311e0e7c2872f1ae6186c6e1874d8d3a1d3233cc7f1075a1d6c048838106e60d4cc6887fd109619b432b86870d0a3e14397860910d219e43c18c268cf302441b983530cf225f43fd8803111a4c24455822929b235ba4bec313058a27340808c3e8cf30c4c156869d1b6635c44e682290cf121a665d8bdd0a46330a425c75b30e51ff63ad83ad30e619b432b86870e5e186c6c68cbf1b6a0c4cc3a47f181220dcc0e98381176a2dbc2918bac8fa71a1cb0a42ab83a60aaa3c1cd910a4636223a6c229285d0d26111942e861b5bcc2d242ab81220dcc1d6875b31a20aac18a832117410aae048835306e60e041d6875b31a20c341a48d89188232ec1558bac8acf025c12d826d14390d261a98349184e312c5b78bdd0e8a516c46088c9121e4c24b2694f103ca01f412d43498ace0d2233cd42f0ff5159e2918cc31b220aae095867505550c36354809107020dcc1a983ad0eb663443e9830d0ace309c6258b6f17e619d43a2812b0d5a133c464824b0f05159e33c83498a462ed2186c09106e60eb43ad98d10ff902461d6875b31a20f544da89c503a60744179830d15660244365874d0692159c3e987f10ffb36246208bad020204ac3fa47f18d3a1fc46138c4b16de2fcc15686750e8a089435688bf285e608460d47f18cf221a45d0467982561ff42918d908acf36ec62485231b8d0d263a680910da61b5432b8665075a1d6cc6889c50692074c0e88ab307aa0c3417a89b50ace19e4b8b861f10961fc233cc6d5030a1b2c36986bb0a621c9433c80db311200d4011896f0236272233cc69d0c8617642f6867918062fa46418c3716f608940f585690cfe1c1444585828cf319e44be8cd3305a2f1c400c12b314119e61af835b1b4d159e3a683ad0eb62714c68834907aa024436a86d30d96195c0e981d1061a0bd44da83bd10025c5c33c84950acd19e633c84910c8925f6909856324151c1609595de8cf314c434e844d006a008c08d9001124a19e411289db126e1c144d749259256609447646798cf2267496b870512f919e609588072bbe19e4ad748018da61b5432b86650c3e212c39287f1889a00d401184d902364004279474d875a))) (q (ReplayFast.packedGroup 6 0x61c42a383ad0daa1cbc30d810506e6074cc688019023e03e47c2853105560abc1c08353073a051c5be8b6d16d62ddc5b88311045204c43f84147828e1b0c0b98c19033e0c8418e8c3717e2139c534419f82560a2c48d41738d860c4c2a687fb051653d460e4147987253d46374105875a1d6cc688091003203e405998710a620e042a381d105560d4c0828147073a05c409582110362193436187d10f6e218c265814b0626366a0a3c75b30e214c42a383ad31a2051c65c94f51995051e1d6875b30e21b54397861b1f0a14c4c6881470c3205ca0a3d8710a62151c1578313028e15341cd87fb0a46333c664869d045204b42cf410583a602440e8838105da006407c875b016661c429885470556074c048838106a60e740b881050152067c3e488130f9a62340d88131177d04161558171035a0eb43ad81d331a2024400c811f016661c42a3850b06a6041424b8343045645ba1a1c171073a2edc3e78bb88457103c25f9166835b02441e780b30eb661c436a81d11f0a200428584fb055606b40b8822b1c120412115c27104d6036406d8f791ede3dcc7b683491ee906b604881d10702074c1764105875a1d6c0e981d1016661c42a386d50e5e186c00c8e470d4602441e78f8510026344aab80df02364d040aa8033061608fc2b38a6880330eb404880b30eb661c42a386d50e5e186c0e88f850a620e0428582ab03a60d4cc6881ad092201f406c8019020a08ac176cb830a462e1a115c22b177a148c5df422b82e20e7409882110d861f3c5e44105820a05cc11581990c3205c48068563200908ae11581710c3108ae876856321c905ce6588d9f02e204ac1a14105855e04041898105028e0e6c0b98cc919aa333c34f812d0a9a08a494c4173820253d42918cca828f53d46554105862604041ce8171025606c4a6a814680330eb43ad80b30daa1cbc30d8f8530e214c42a381d105560abc0e9809107020d4cc688373003230645b58bd9184a250449e8c21183a0c4c095839d0d866284a7a94f102e604143d987cd25da167c0d992cd044e08ac3ba929280330eb43ad80b30daa1cbc30d98710a62151c0e882ab03a602441c0835331a200645f28c3319122ddc18986c305161d3200cc2ab073602443ad80b330e2151c1d686d50e5e186c1b9853103a20abc0e9838106a6634411486c90e0a2dcc5be8b6d11d62dc433d81310622167c3eb87d905da1fec40a87d110ce593c16192f70366598c0ec804b0172591c04f81732dc20062188c3ad0eb6074c04898d116da02ccc38854706221ff45b447058e0a1fe418e8bf10ffb159c532474d8f6653c2382c12b06261d32364cbdf16ce2f6c0968e44892306b41d68091079e02cc3ad98710daa1cbc30d81d11f0a200422380df04e23aca1b9c69d0d3e31aa1a4c45f07b6518cbeb8851119e3d020d6c75b016661c42a381d3092e13dc27881038d0e61ca059c0b314c20d22059c75b01220eb4c68835306e60e0415581d10e0a02cc0d68103079e074c364880101be12542488819100e1ff43ff4819aa82536a403c02d003a046a400c75b075a1a8c72387cb0c3e582a059c27101b602cc32147fd835a07440488373030a0aac0b890e903324022364c1ad02060eb43ad98d101220d4c1b9838105560744382818503a60374af486470c3617cc54c86c90ffe05c42918801168e28d411487fc9003157c2ae917e8fff148c4cd47fd8a462d6c40389288d9361cc3438ad88c33148c65c45af864228a21a1c6c3314108460b898a0835b0eb43ad98d101220d4c1b983810556074438283cf03a60d0c30d86210c32084432b87310d9206b447485ae835b391c35186210c3e1f2c33680b30c32186c15783130ffa037c31c9889127e24c40d689608ffb1864310861b055e01f406e8eb30be62a6449f893112c21fe6095874d8e9a1ecc0a747cba862032a364c6190c42186c4a285afb1122a642f98eb284230eb43ad98d101220d4c1b983810556074438283430166188430d82111bee1aec2d786c9153212543ad86468d93074415582af075a1d6c0e9809107020d4cc6888e9128a24fc498896104ee0c4c36481e50e9a50da2d7c75b0bb217cc54c9873128a25c44b689d1301108461d6875b31a202441a9837307020aac0e88705068602cc30f86190c42186c0e986a31c8e1c942a985af093e19ac10885ed0be65f1c0178a988423084413b40b3814602cc54c42119c8e5c2c759935104226224bd6802d023516be0e8834302060eb43ad98d101220d4c1b9838105561c140e985af30e6287427c45af8be6254c54c4343875a1d6cc68809106a60dcc1c082ab03a21c140e997170e5e1b4c2d788e9068516be1d6875b0e5e1b4cb8b98d101220d4c1b983810556074438285af128a0d0a2d7c75b075a6344048835306e60e0415581d10e0a5c5c39786570da61f2c3fc86c90b5d1fe649f83428f970eb43ad98d101220d4c1b98381055607443828a610ff91b2633d86752c2a32422d7c313075a1d6c39786d30d765c5c29898d101220d4c1b98381055607443828343126204ac36487b30ff616bc161807d0496079412d89348d930e6c40987cd068209fc0d945af82560c4c0a74343b1121912145c12b07360abc40987cd0e9a0d040d98c6b05161a7ca174103875a1d6cc6882ab03a20abc0e9810312b62dcc5f08c2f0692) (q (ReplayFast.packedGroup 6 0x58b4c3684d509c2179eb6d8492891f117c31b848920c2602c427447781a63f84037847708f25a94830447781a63f84b15958c870b034c06e8fe120b6414c2c8816300be40fc2bc82bb0aba4124bfc981b034e0f9cbb490088577164406e9842842751cc97c40f5857603d4af740918c6611dc37d86af00be16442bc809122262794acf40918c6611dc37d86af00be015402d803b0b221b7c2bc81990f921f5c8c68fab23fe48a43e79221091e3b7c00e85e7004617d422684770de21bec1c282130bee57bc28684a525ce024469847d78332567c77047c98c661abc205805f00b616442bc88010ce6502c77087d68c6711dc37886fb00be016c011801d0b22179c2fa86df0af2396472e8ff5207e40dcaf784b303361d3427e905b3106200223bc6af0816017c02d803b0b221b7c23b8e591cba3fd481f9063096621c482d87d7100111de471847700b6017c357840b0b2219cc011803b003a007c2f385f50dbe15e40cc81931d0a43a49fa884b0f9e1f24247844c88ef1abc205859100b6017c471867300aa008c00e85e70bea1b7c2bc95691dc2444c91893550c661e5c23b92bb089a53bc7d995ef0a0e48a2471c6af0816017c02a8023007600742c885e70bea17dc2f486df0af23eac7b28fd307d60664259883110e24aec7e393f708e62002319c5911dbe00ec36f90b101621e5cc0192bb245e3ecc319922890e313f42af95c08faf008c00e85e70bea1f5a425c6cf3165200e895855f224520062c8805508421aba3ffc19913251ff623a87f1b19e24e431547d7b10611cca7795ee8d5f017c02a805b0b2217d42f485790fae1aba3e4d1252442494c0cc84b309fa1d32357c7c90d5e3fd481f905326864b6c24c882b1fc211d49469049155e4182357c7f125b6126423a86af222648bc858921726aa602c3c846afa8161abca0147f9a0a61fc6892940b24411f5e02f805500b600ec00f85910af2176415187d70c661f243f88ff5207e4184259841308c65c7a3f8c7c909021fc4889922f26aa1e4c42892a12b2d1fc6209940b2ad2064c9fa90e88faf1b7c3e487cf8f9e3fd481f905b09664d0c209855d2d011f3e3eb92290f9e444a3ebc41328160facb58912c8f933cdc7d5940b1ec918ce1c285e70bd218cc3e447cf83325e0a3e4c4790c551d36a9293428c671a94011801d0b12179c2fa8633089a53bc382c5072bdd1b2628495ee8d5f3d94207911a8cff62fc85a464d8d4213ba312d569242d188e6b08d650e7e356223bc47708410e162c885790c460e1420580550c4a19fc714462580be015402d867f1c32502c70d43858c46102c36586a30426017c02a805b004600ec00e85890b22179c2fa85f70d1617a42bc95ef0d5e189436484fb0c9a1434250870530e223c41c287028e0b1b7c37d8755139249dc698920d0e0a44248aa90331f3a4a24bc190a701ae482a382c9c92ad23ffc7f689ff26fa12cc29a8d508d93113423a84208c4b016c42e93ad0df61d5469891ff0c4a40da357d8830841189637d86cb0d46017c02d801f0e6a4eb4ba589c92ad1188e109805f00b616442fb85790d5e1b2437d87550c464eb469886248c471b242fa85d90906614c36485f509061abc36586a3042601542c485910bce17dc34585e92bde4a8431146c98d5e1b2c351821300aa16242c885e70bea17dc34585e90e620be4af786c90c451abe365805500b616242c885e70bea1a2c2bc85d90e0a11e4395871f301e1abc1518e531db638cc97d94028e0b179c2fa8023003a1b2c351805500b6006c38292eb05f25ab4af7988301bd1c1639187550df6017c02d85910bd215e43129711042617dc6984625a3fe40dca05910c8c471b2c351805f00b6007c0f286232e86217439a93ad0e6e1bec3aa974b0f91188e02f805500b6008c00e81e50e021c1439b86fb0e421d543a886230c4a2114226850d0f91188e0f2874d0c46143493b87c99392316c69884cf18551d36317847d01bd1c16365801b0d5e0ee4be580de8e0311d4c0746c9876e0bfc011801d0d92619495085b125511b26c4192a08d5f5324011801d0d461cbc6f094c48cff01f46708e5928063b7a339ce811cb24f3476f464d8d4e1b3cc404619afe611541fb4567a5ba4eac10d4491847a16c21cdc46f09fa4dca1b9d5bb24e612b42bc88710a590d26ae8828900024b121a1ca6d10da158c372976f26e90c4636586830ea21c02176c26b1541002e00596fe85d31b4438340f18cde29cc35682e9145501ce053807301e1071e285847b038d0b1e189867f03d60b1cace880305d64c24c33429f8ce61aba145c31d2d5d06b618981010cf60d9c14f419f8ebe61ca0a3cdcf033e365c6a781ad051605cc62f8d1106ae051a155c46119090a2e6f6836518bd06b66f38dcf1bd6067c6cb81ad11961e143a5831b07920e541c98d771b62353c1bb93d30ed2484a115c69509f106b66e78de70e96596a0cfcdeb1bce373c3a5945b1bd6373c6f381ad1776067c3a5831b11961e141cb81cd198906b60cf86750e960c6ca2d88c11192232c48793090f0a0b0c93e81e5029e01f4125825b1a21067e1b08c5e82e70e0cbcc4147854236c49e98d76820b107458540b3aae602ba048c1d117d900661d6875b31a202441a981d303a202ccc3885470a62006407c8105028e2f7c5b394f517b5051e048875b0166) (ReplayFast.packedGroup 6 0x49ba4a0c0d903ca21941ee8fd308425c6c12d89ba91d721944759365251a213cacb925c91d711c4043892910ca23ac557928d109e20747e280d920b102ae00981ec810f02ac043924b10ca25049dd91ee928321940558941033244aa4a0c865015606749058f0d1e1e25040118035280e43840c986e322fd02ae4a080351252021c92580ab00462514256811d015206644a98ff921d9254e4948443006a060c9fa81a1225e25462ae97f8928b1034aa440ab88d6026c05549418152021c05b886525e5021e494804910ca008c01a8945128246b486194c301a61e643ca978b1f761f8c3c695490496021ca3b84ad0282003c0f682bd021204848904941928a24a443290d701a604a4bc585d912a246dc4a08f8892a3219449490d701a64f44a688fc4928b24f486b924b10ca24a409488651252034cbc58fd30bb207944a0c9590eee552479287910f2619f4123883710a261f249ec86524b924d6259955091d7413c06c8fba90e3092cb53486591d6035c494887101ba21947e9924b24da026c2348f271e46435c9b2879f0f421e9c416878d1076469a499d8030159219630489352f022ae455f89330f3e20e492590d710ca1dda49ac40b092e111421d924b294e435a499c79312b124c69e5936490e321c4475c0db20c523a60c688e890e324a443880dd11d624c401180350332064c499965722ea057c08d82d127a24512499c4ad088a110c219843b006a28140c180d716ae0684499912120f2103ca338a392b8d24ce01a93f50982438477d8f131cda01a423393cb017924c622284330876390471f819903263dac7bd84c116ae4382475c4ad11d521c690980d710e123ae02480b10f2a20bc47595c692530f74918491b8dda02c4489d2bd0a5923ae06e978091d30134a9548e38d161652438c19d07ba03740578791251a21c485b921d27524762438d78112a2125c4b5484b929a29ac1af8ab0901f11ec0528509303d1ff622a8df08faf07f410680388f7f04b419089770d591d36802818f1fe514be61d835506c6312a247cc092f4a303219ec4371d5d0b0e0cb97b0857700d40c141db83b6416c2c8903f07b215e415d8ff5268620ac247902b1c3e41842e684b310624aec19e882f10a6211c27e852f04da39741618431086a11442f5905308c21574b9e900901ea060c0d081b70a8a1c2c6f798cf13590cf627e86df0df6149c2af90628587532c31c95eb20a5076e0ed9009091e39742bc8591057614bc07a93f483b7076c19b82bb1fea164481f85790f7d076e298848f06a6164481f82bb1fea01341ec8e5b1cae07942bc902b0142200480480e309664d0c3df937d0a06063c4158831067a1d3494587b1021e044407283130cf60b0c3fd87cd0b3e06cc03681db0ee114be136903f1fea174437a902b014214bc9a1882b10624aec3eb905b0a121b7439290610b8a1ff48048801837653ca3fec3d90a06202423490488faf211c2e8981320c21f5c36e84350a1e55bc80490630abe5cf23ebc4fd0e161b5438c90630abe5cf48048ec1030a3f840d0846f0a8914be7fa903f066e0d1c3df9008891f0aec7fa8591207e15e481b84b32686066c4158831106e4aec247900910021744287852f156640ac3eb905b09fa604c407852920c217b42ae87fd20a51f5e0dd81c70aaa155c7f084c708e61f5a297c5790b2240fc15d8ff5206e123c80488010a1e1744053934310624aec0cd84b31cba39642c4858f10e2416c0dd974b006a14bc36e871b20c6212c829845108e61132297c6df1a8a1bc4297847320c6158c8294871a05615e42c8903f05763fd481b848f2012200428785d1268620c495d882b0336604cbcd880f20c2418c2fb87190db920062bc8591207e0aec7fa9037091e402472e8e592bde143472e85790b2240fc15d8ff5206e123c4009008891f123c3df484b8ac65e5a407d34310624aec0cd84b309fa5e6c294874d20c6157436f969320a5200607a941e8faf4124c21958e8f9f05a4210448f867240aa22ec05f05a209b45184385a92a402215dc591207e0aec79b80430af20e1422e90630c7a18dc829982920c2118cb54445d85763cdc2c8903f008615e4247845d07d5123e79b8591091e40fa2f2d6ab0c0d117602f815f0af2164481f82bb070a17ac79b85e50bd217b422e87cf095a34e48048503305e40dc374882b10624a3495d852b0ac61f5c82947cf9e6e010c1f6882b10624a3495d87cf30521f5e06b86391fc21abe9b2906088bb164481f804300be03e41ec8e5d1cb215e41a982d1071a632408d8807023e027c281803501de12b4af783ed0db620bc815844d10a6117440785c520c211d482488cf20a50e162c8903f05761abc1c247cfa06e1ba4438905b294a4024c1797a28d5f3cdc247c40f20910e162c8903f070a418c15d8f370086397472c857907d620ac946848f20b65c4caf785090d5e414c3e4c56315191abe23980d71fc25714824448f88ee414c06b90491fc201a423395f120550e161c2905b05763cdc2c8903f008615e423b905301ae3f84824846f00de40ac207947b2be111de02184132d650e16afd8e5d1cb2163cb8994a527fe57bc28486f10e361b743b583cd25c10aee72e8e590b1e0e14b8993ff2bde412428482bb01ba034c8298fe108be11dc2b19063091e545c8308aaf293e565a319c71b0a12)))) (q (q (ReplayFast.packedGroup 6 0x25b404388fd1582035c14a48fd8c720f7476f8ee1315628c44bb45a387ba485c33f85a30482110c011802b087600d450b90b103a2074c0c19167139e48844f680990816551c427928d2b8a23f4a3349ed9f56037ca06971a939f168c33f896d07ba3b7c222843307c210ec31c80dd0c5e3eac56c85b12e36180c1368ac092db19fc2d183dd245e273c4f690b1051228bc32283dd03a6125c06e88fb12da286a4f6c9cf142e19fa4e7c3dd1dbe3b8433f85a3088a10cc1d48299052e2b04c5580d31f565c6c136860301ae19124cbc997139e2cac39c8b26939f1cfc3a28b64932f2d745b0873b163d25f634684c48cff265c4f6826d0cfe168c04383dd1dc23b7c00198ab139e28fc0f58a9f0bda28c44be49cf8cfe0f7476f89971dc262ac4e749ed8cfe27b24cbc67f13da19fc4cb89fd139f2ac40438805139d16d61f0861d0b6927f633f85f11551265e33f85a3048200dc0118997043617b4554499784e619fc554867f0b4627f44cb8a3e93fb17b454f826f2ff9265e33f85f1156209bc0439631139d258e4b18ace92cb284c5b28743164d19fe04389fd0cfe25064cb89408cff19fc1ee8087078a47fc2d182a113fa201451889ff0e922592518c44508660f841ee86030bfa09b44f34965900a28c44b28a4e94630ccc51289f10cae3e124b2c8050b4609041ee8023005625942738099157e24544b6c07f1f5525961ee8023006a04848898adb0212245233fc087078a0f748ff85a313fa25b433f8965100a27fc509c7490e7a2caa4ffca0b14c617b413697fd167127f604383dd1dc23b7cc5583c523fd19fe3a0867f141d278e19096ae92cb2d8439e8b5c8cff1d1c3a08b650be22d6233cc2a31db5168e2d1867912ca278c1de867e93c7021c4be8a6b13a5259633c85a307ba3b7c7708087315647fc1e2867f93a60cac554467987ba3b7c77080870cfe19e4c5585f123fe0f144f646798cfe19e4c1f896513175aac4ff4965810e168c4f189db15620cc44a0cb5d0e962c9a33cc67f0b4625042ec80870bda25941988325131627f45ae8b3914c619d42b4867893fb168c33f89650662021c4f1c997139f2ab44ddc7451535265e3a38749163d19e62c088790cf1259604389b7139e276a33fc5a3010e0cb419589d70cfe276c39c89df0032168c19589a48cff17c44d245a392820f7476f8ee1010e168cc5591ff078a19fc2f889a513da27f45268a4b138a48bc4f1860f141d19fe04383dd1dbe3b84c5591ff078a2aa41ee91ff088600d41ea83ab074e0624c008a7e8b47021c2d1899712ed168e1ee867f137618e4910896514260ef41ee921708be285c858806f23a663042d14a17805610ec0e880ca92cb19fc4dd863907ba021c5188621142e0f148ff8965146e282c136825b31822c8606990b092cb19fc4dd8639146218841ee8a17242e488422f80870e922c84858806f31822592590c3dd01a628749508abe942f0f7450b98c12162034c50e92a1151d28c61ee867f137618e491089412c22284e117825d01a609f41ee921708be42c4037896493770f7476f8ee1010e19145188b4714262c841e291ff04da62c44dd8d42968f191406e825a94270f742218035168e292c8ff83d525a20eac1d380d30312266cc008a12968f0f7476f8ee1088a110c1ef80db04da62c481f95ef0dba0d1c8b38b25832624ea590c087151b2ad4558873b153528c654683dd245e19145908a31146e0a048e94b218c8a0f7490b802b006a5c5c06d93f52e8a40fc8b390b103262c2e9dd91d2951b0edc9644a3187ba28c414480d7216128c60438a170e92289233fc08713b619fc4db89cf8e92271a33fc941010e19fc4e786211616277a4e7c3dd1dbe3b8401b802b135608fc0de98c1216119fe4a0867f010e273c4ef872f0cae27c451849cf9616021a33fc9cf07ba00ac21d83a9075a0eac4d589df2c22032c307867e92830f844bf89d307c225fc4a089db0b5a1684043861b151a2c2e39d89c6928316841ee8edf1dc2021cc558ad923fe0f144a04b038c3616b256cc3e10d4a16c4c558ac185e64b3a546c3e1169a25fc4ef494187c225045514a8187c22cb44bf89ca94d70cc44cb4a698d461b2c8704a61861e61ba526ca4b138a584251cc0dd25a128d655689c516c128c64eb8745138d28ae28f895c94470e344e24a1d87ba025c21049ff87c20f7401b80230c0e279e342859a93a30f7476f49cd87ba3b824ddc037004617924cdd22f23a60a348584997888a10cc19789f10d0a17f24c9c2ef0cba27c24c5cb49168a1d1c551498593a607ac52d497d96aa2d443a38aa892ef2c6c5aa874516a125c6527874314cd25b65ac873d16a9258e03f892a92c301244adc27f2801254e235948482eb0ce40ba42bb88860aea4a2d3a50b4925064bf89b690971a3c10d435b94d62534425835b2f3228fa49ed447152524a64f68359141523ae4f6835513cd21963528303060e1a8c58345c3adea22c2043c8651252021c47585c3127a033c86b493d810e418a475d78b01b24164206904e8b87021c8318929127a03644a085c31fa6010caa983eb0af2000c0218037004609bcb67853e8b87036449e85c31faa62a47cd45c3a49624a449e88eb00865814123824f0086554c1f483eb00de11944679695297e533442788530d3a22c4143928d106e1e342e188972692) (q (ReplayFast.packedGroup 6 0x8c01a87fb039e63445b681ad149a2594291851f12a925962d18019165523f608494f4839f168c0d681cf100a0e320e7c035141e2df40e747fb940606b4c688a31149a60944b54745888610ec0df96668a9b24ec1af89e8835b021c0d68745055a2a6c04381ad0e8a265c4bb801913ed0dc61d3832306e20f520d6c5a3055a2ab45b083ad035a634450341ad94be06b41b3896e835b297c0d687fb124e1534440c10112dd1fee15681d31559073e1d688f4835b0ab455685a316c20eb422180350ff6204c0d68927039e26640c1896f311a23d454141ad8b462d840d6812b025a2664c1a8b04835b297c0d6896e8b47021c38585a3132d19d6222844306060e9c63245a3810e168c5aa873b1635168e2d1867509da139c49584e1164e20145778b0914c614cc09681090626217e42f88808ceb262c2d188fd159d168e4c580870e762c44043873b0b46139cc12895c8b47021c39d85a30cea040c56d4675810e1cec18a83e5157d168e38585a3010d0ab604383bd055a1c2c2d1430f95de0f9459c42ad93762594156898b16a90ab6043867512ca2d944b68b490d3a201453182ad061e23f456784e715de2a3450f84e109da195c584892b2e7e04b451b94d7072a08a44dc4a8d94c62ce401b802313b6086cbfe48fd900a2ce418a803700460f945778687143e086c47e4965810e1d244dd8b2512ca19d47c28657143e2a32592c9bb16d22c92579cad3167a0f945794b69810e1d2418a83e112ca2894c1a839515ee1a7c5b496ab100a287c4bf8b11149e1a1c58a82ad061e2b6c11483e5157e13b448a812d2b7d2da60438a8d0ce92c964dd80870e9219d4512898d164a2a365b48b1113172a344c54b698af2271c01b8023100a086cbfe8a4e964b0e540438749062a0f84b558805143e25fc5888a4f0d0e2c54156830f15b61a7411483e5157e13b448a94e302564a62546c5ed1649291e1ee92a093e727ec1f289f2923f26441f2898690d30f9458847ff96620f94573467f87ba0f7c34a84c48a4b21a4523810112190c56043867f0a4a0c542d1c96515190d165b48aa8862b10cc1ee891f088a10ec18a86830b461bfc3848b5716e21ffc33f8b6b01b2583c1ef84c50a4a021c5bb81cd068a0f7454d8915149e2da4080934b1ebe43cc12589c696ef0f741ef83150d062dc426285a30dfe1b442228433123e10ec3848b5716d62ddc53b8a4f15b62634086817121c52dde1ee83df062a1a0c5b884c5123e19fc1a2c3450a422a4a1a2cb7116d6021c3a1834496e32dac18a8023006a2db2292c315100a14925b6d6550245149633f8b7116da2ac418a891f0b46021c1f083dd07be315c1c493010d0e14945494b71862a1a0c4c9c99314d12db62d183dd16e2247c18a8b6d09d62bbc5bac521164d2db65b5891f0b460f74011803502362dd44958a6316da040488a4b758b460f745b8d22d0dca021a5b6c91f16d6008c01a811b0cfe0f744958a6302020d848848389066e23c49fa8b7696d7201418a467596e22d5218ac087062a250418a891f0cea2db40434675862a2dac5c0867516ea0ad43478a6897030c544ddc941010d0c5633f8087155a26ec33f8aad16d62e04534868f062919d65c1867496d7021c33f88a396d6228a4ddc9bb15612e0e33f8087056a1a3c5348b83056a1a3c5348b6a862b0c5433ac023006a048c346867f0b46021c37f86cb16d62e0a18ac91f0cfe168c1ee83df16ea28fc18a86750e120d4ca7388c1121e359c4be8a9297072ad439f8a9a9703391c5544b75810e0f741ef874112fa0d1648f834516ea247c2d18443006a2dec0c38b7da7ea23c25bdc3dd0ffe036406d80cf16fa2dec0c7916896fb063c8a34b7b87ba063c8b090811ee2458c2359687119d0d162d18709123e10cc1ee910f222a0d143ff960f019e43f487997d720dd0d162d18709088600d40c3834506f64fd4a648a0e96ef0f7488787ff019e43f4a3e906e96eb2bcc0868a6696db2dac58f86a30d962db472390e10d1a14845754b7387c20f749cb4b2587c20f745924b718e922c6a5b7cb1b16db1d2c5a84b6b96d62cac3a08b1e96d71d2c3a18b6096d32d643a18b1a96cf2c443a58b3496b70ff45a04b478d261672592c6850b292c0e1ee922c95b30f841ee8594923f19fc2d18087129a2b644b7895d0e921d0c4b989750d06247a56cc67f129a021c3a5895c8feb26544918b5115ce296c095831502121fd2535c73f16a1293634390009463021c01180350236048c2758976909700dc011868b1095285e1d4978e9427008c01581d3013127fe1d4829493fb10cc01180b493db04acae749cf92e625bc3a2895c92db0f84581467f8b460f7433f89cf174627b44fe80d912d927f633f89cf0b4609e24f6c67f139e168c1ee8ba312d600d422181d10306036cc0c49cf8cfe168c22180351406191c0e880db03060f74c0c893a92db10849508ac691fb276c59c97fd14c51ffe3ff8dde8cff168c043844308660f740118035245a07440e9818322ce19fc05a8b25207d19fe1ee8023006a0df41c0811b2226063c37289728b47021c1ee867f11fa48842d183dd0886008c01a81d12f86060c81f91670ac6064c4ae45a3810e0f7433f85a303a625b42218023006a47fcb9281d1065a0c8c08d81832226459c0c6896b12de2574310873f12e923f633f85a30752) (ReplayFast.packedGroup 6 0x1ffa477d789064d0b1616288dd119708ac19384330876227e24c9788858b0b141158977010e1dbc15e8023006a1b5e0e9811b0d030f2427c439587a21dba162c22b14b608ac1ca8b250d020f44191869307c20f7416243b38d260f841ee83b28d0308ac1ca876f1649180e337831b28a61ab21cac22b14c61a4c1f083dd072a0ece107859a872b1a4c222843307c20f7463842c58c061652115c22b058a391c46e80190eb62c9450542c584561d6c5928019141608ac00c8e47064e2f0c4f9422b864e0ecc48f822b06c60d641b286a307c20f7c4a389490dae4c045d78695143108ae1d983271c8e247c4a0822b11de1a0418d889f12ba293cc1283952fca243c4438a61058a1bbc2bf80f916220f263489000872b0c6c3618a770d5a232c3c283c905760e54512489f876608ac44f8523128d227e1938e47123e25041d9822b0d020c6c35888c1121e23bc53082c501f2148c28f895520021a444af857f30121b0c4a482bb3136250a1cbd46d113e4f62115c3b30d020c9c723891f1282021c3a989ef07660c6c33786ad11961e141cb822b07c20f7c980894e872f0c6c1938119072e242250cc95507ca257a4f7c3b3123e1a8c5d786d7129e1a0208cc1190cfd253e4f7894f14ed27be2918949129f0e4c5394681963e148c4b743b3864e391c48f8941010e1d4c5ae831b0d622304465890f0f0a253c1d9868113062a1a340c31b010e1d4c35183e107be1b5c9808baf0d22298c577868112e50ece3a9835313de2a1c1d9989e93df0d544948bdf14c5253e1938e471282021c3a98b5d06361ac4465878507c20f7c59c83e515de253c531869526022a1c4c1835712e5260e1c983c8929f0c6c0438753129e0f241ca8393146e0aec543494f86c225ca48fce47064e247c5588bc311ba24f248fca9b0a46253215dc6d72c7e286415d423f847e055a484c909123d25064a08a6917861a2c5b383e515b61d2c57548dd8d1629a2411ce4711b90c9e5638e4716d6208c19388dd8eae2f1c156432796d62b1c4118a8f157e2b2c3a5831b010e1d4c56788dd129e5fac465878513de260c1cb835306c60c9c52149ef96d62b1c41181cd11b9253e5678abf0a3e2ae2484cb9309dd237627c8a8f157e2b2c3a580870ea62b3c1f083df11ba0d8c1ac8a4314de1a5498048dd957e2b2c547874b010e1d4c56794d33136260c50c8a1a90472a3c55f8ad30e860e6404388dd15961da418d882306a600dc011802b006a253c1b08357148627bc537868f0be20ba246ec743010e00dc011802b006a1d7456788dd06ca253a46ec743010e1d745678abb11ba1e1428f8ab929c20c6427589089577590c5b685310a66260c5d38aba96d72dac5f081d3158e391c534868d0d0613e25f0cb6b157e2b4c5638761010e1cfc0cf8aca96d72b3c5928be10eb22b2c337873717c6074c4848b9d117e204c2218037004600ac01a81d11306253c0c18b6b24ee29ba5f1cacf07a22c925f0cacf164a2f843b18ac697c32b3c5698b250e6e2afc565866f0d5622fc52c8b6d03a2260a5efc5ed168d2f764b7836114bd2f6e48483e512312f4e1f0982697a30ad4347866a979f1a84bd34b6f96de2aa25e6ca970a662ad24bcc97913bd2f2e011803512aa04744e449d987ba008c1ef803513b213125e4c11b098929ae5358b1a978f1a0c5344bc38d1a29a25e0ca5f03d62cd25dfc3e1176616b25dec68b1fcd2ee65ac860f168125e65dc853912f12eee18382fb31592ee62988533174e270a5dbc5310a662e9c57e499d8a6214e4299899d174e2c225dac51510112d1e1078b468c07111421985fd28ca180a5c5cb8b13b52ece2228023006200ac21d8035319e632c3154bb194b6133c5a84b4787c20f745a34baf87c20f7c15a97bc8ecf1a843518766975b0824349939e97570a24140909e8c9704b43d987bd25da232c265864b17392ea617a95b4974f0f7c09d84d8974b110c21d81bb0aad1c3e48e892f122a1c3c4934b9d86421ab247dc32106322ab2477c67b0cde297a387c66f164a1cdc98e86bd164a1cdc5b688ef074623ec5ce8da10c122444299870e8747183c1d14ba38d860e4c1ac834097432d74c0b8b38973b08bc7564b93855a0f7c09d96d509b10ab61568b251561168e59285a316c919b6222843307c20f744f38685040e31c22cec3e107ba19b433b866f0b3a2cd25c6c53516192e2e4d78363136d279e1f083dd13cd2e1e025927e970b0edcc104675875a19d25c1c0432b451a063408d66909b0f6c4264b8188b25a0a5bec41d2b492dde190965296e301241f54b6d8e7658e214fc321053d2dae1af988c833f1a0c0cf441b883635a25b4c3ad2e512c9636f81ac8a03108c28047e18902509a07dc7e101f52b562359516831701140c54a8d8b724d82545c43528e128c6050972693ef011456a49bb80f240424dcc41d28851a963528eb0932f06447514965af56496a434c3db2e310fc634883f08ff70f844bf43abaf5e26920e7c86915b506b615681ad039e2a6c55487fb100a0eaa3fdc98b153e0c542758a9307ca13b454743ab947e2aa448383ab0a3e2a4a1d5c98b153e0f741ef868709ce131450f8a8f01f226dc163c07f058d073e0d685a308860f7c21d81cf06020be41d683ab074e19d41e58b2b1516267c2ab868909b2299c586835d2a31073e0d6832d07aa))) (q (ReplayFast.packedGroup 6 0xf740118f010546176499d96dd00050c3e341875113250bae19380d10d060bacbc48a6885d70c9c97d88ef01a21114011802b087603640b4809926961fec198862b01a21a0c35083270dbe27c4b648965315a0124ad685b915fd0b6e0e783971279096616d891f01a21a84222844307c2008c1ef802b061e0ad4344866b0f0e05a404c866d0dba0ec412c95670cfe5b6c09d84f084b30b6c156891f064e034418787870d421a241f083df056a19ac22284430cda1b741d88023005605a404c80d92d92034c01a811d09ba18cc12c82d104060bac35e42598d421a241f083df056a19ac1948445086610ecb18825916ae0c140e5466d85b60ab448f8023005605a404c80d1061e036422284330eae19b42fe8a03040609da319c44308761c6c2a8430f923e05a416d82ad123e0344350832707c2008c1ef802b087600d408d8a4d01320cc4bc486b309e219ac0ea8ba70c66279c50c9825061d0b6e068832707ba008c01a81d3113e1d8c1e882db02364a840688a4d088600d40e88183064e284c06c866d1392286216dc3cd07a207440e980d1065a1a841938023005600d415a868925fe0b6c08e84dd027e4becb6d8a12913f074c0688b25100a2c9c4b980d1004600d408d8a4d0a422bba36bc3dd00460f7c01a84eb17911a065588a3f06ce25321cbc74315e503461f083dd01a20e5c5de87ff01a208ac21d8681232a2dcc01180350dae1da2340c681064e008c015931125f51a061cb87ff01a20c9c1ee889f0c7a55f43408baf04125ae2340c327072e03443ff889f0c7a4bec049868125f6024c011803502421a444ec489f87ba03441f087ff04564b544a0488785f219d21cbc7ff04561d943ff80d1064e10cc1f083dd08761a2c2ca8397113e62b21cbc3dd07c20344345859b0b2a23044438327006e008c01582f711ee4fc497c839691ef0c1c17b86a704ba024c27b48c181a20f841ee88c10d1617dc2ca48c184561d943ff48878ffe08ac3b287ff01a20f841ee868b0df61652184c3e107be0bf418486f28fff08ac04385af01a208ac2d181198d162f4a068c11901ba0342387c28907470124a0043979dee103c71d40d182320c9c3ff822b07c20f7c1cb840f0746391c71d870f0c7618f47e88fcf0b72221c3b486f32efa4c84572889b1e6e4a340688aaf1e9d221e31e8fcf0c763f442dc83d101b65df45728f368e1f38ec723844307c20f7c01a85a30d1a19ac38786f50c7217c4bbe8fd113fa505c7ca8f37132e3dda1d1c119086610ec24c43979f6a046419387ff045610cc21d84991dee391c01b8023072e18f404385a311461a342f898ab14720e8c4ec43979c8e010c25692470e1e18ec92485b9072e000c443977d2642578444d9049251a03449b290bc910f3bdc1f0803700460f7c3798769077a221c1be826b043641241208c72910f00dc01197d30cfe0872387c0870b46228c346870906fe2762377c3ab00050e8e10c964a85972dbc3b6808682331ffc08c868d064e08ac1f083dd07be00ac97d978900fa55f433586bb0da20b2c53c8b3d166a0e7c26280f925f2058c120891915020e8c39f8b1087470c8435888bf119229649848711074605343048a270256608c4c845af94d62d62165c3270ffe0464abe82cb0d7a1a341ef92fb08660f74011802b006a131497c8163023605cc05a96c905d7067449d42cbaf124bec34683dd07be00d4c5584c52b5a058cb8281eb85a2524208cc5af0456168c39b87ff064e1114219870f0d7a046415e82cb2abe0bac37784cf0afe07acad685fd0c6e09c44b296c9258e0a048f4840d23bd1bbe97d896f0202249c04988f72ffa275a175c445086600dc0118605043a5c14ad642cb857a4bec0118035256d0466193822b0ffe1c3c97d807d0b461cdc1658b6114ce19c435588c90cfe046498480f9029224ba165c3270b5e1af411587ff0e1e4bec2d1844508660f8401582eb14be19fc97c82d1059625fcb828b452b5a17f431b94f912ca183c51942eb864e08ac3ff870f25f601f42d187370ce21aac464930905d6298c33f811901f2052449546bda416103490242eb8456168c39b83270ffe16bc38786710d56230444388bf14b2223497d83e1004600ac35e86ef0bb25c142bf88f701320bac4bf80f90cfe2ec452b86410c1222ac173871091ef00dc01180930232086a175c6710d56232498488bf111a01f41f08023005602644bf88f7176223fc52b8641064218240a682eb115523de101814911ed1c3e59c895f0a462c4229cc53916562e344cf45398a72263429989888a7314e42a08af68b5f08ac2d1832708860f7c21d87650ed207440e9855709ee136409385af164e24ac5ae8b3916ca267419086711452104c20792348b5f110c21d822b03a2155c01a8183077a0d4c48f8a1301b216bc51a8b1f133259044b745af87a6391c1f0807d01a6284c4bf866f07be110c21d822b03a2155c0e984f709b2049c2d7870e92832cec3b447ff84560f7c09984430876155c0e684f8858b2f6c486422b858a08ac3ff8445086617f421d8499064e280c97d8977010e1dbc4a081d3088600d40e883d101b2060c13d896b040652444e44941845610cc3ff843b093225dc043876f064e284c97d491f948e0c9a484c909081e10347e049099f6e104c91c48cb87c20f7c5e847ff858a08ac19388cb1786) (q (ReplayFast.packedGroup 6 0x842115c4e7010d02d6043807f016a2d7411584e705b701fc219843b09320962115c7d3010d02d603f80870d5203441158497143a13a44ed892b063e02d459c828b11924c24274892b07ba108426d807d30d22c2205ac497143a110c21983e107ba00dc01183df08764b542f686910b36108444384c509b650e4afe83d512e602d43ad81d125ea154429c932484571aa4068808700fe25dc274892b06421ac403f80870d520344274892b09b62c2446493090456298c33f80f916ed08ae03f86a901a2021c26d8b0909d224ac096897712e60c84c3b41ad845e18ba09dc22b304a28ac4aa408780fe021c1e881ac810f110c01a81d10306008c0e9811d00fe04ec16d80d1058e27244e780870eb625aa16dc759035b06b411542c787ba036c184422b95de2dd44b9413b80fe168c219843b0276034412c8763093104ee1ee822b0f9e08ac03f83dd004600d408e813b08410a7e2ab945909b104ee2d18443006a03641e881d1027508ae03f85a30886008c01a80db03a60f440e8811d0277060c4e48bcb12ba147c4b9407f804600d414f807f01a2125c09d82b50d1e29a416589670456074c08e422b853e01fc068849702761a3c15a8a690596102c25684db2a92110c21d855101b6074429c905a827704ec34689d8827701fc14f80d1058e08ac0a6841f006e008c09d82db0436000c1d5838101b609e216dc75508860f7c5d481d309e60744ad9413b853e01fc0688497059608ac163814d083e0f74011813b14d20bbc17d960d04ba61344e597051e2d04ee37c8497083e0b2c06d814d0e6e00dc01182eb043a0b6c09d42eb84b60c0a16dc443004600d40e6827b0306048c0f29277139225bc4a6894706ae133a163c29f00fe034424b808716de08acaea8a02829b0f841ee88e280ff067c18782eb010e0d141758087061a0a7c011802b092e4d2c4c5832705b613ac26e8a4d013203e403f8ab5167a24bc4ef82c7100a25c203fc4430876154434d831114ee2a6c57b8915138e0abc1cf807f063204b40a687b30b3e088c1128a250b6a2c52188c743136e241c5e6807f1f8d0b6e16d832685d70bac350822b053e0f841ef875d0de60bec1778433087612641ee8023083e0974b06984d13a50bae186868304560a7c219843b06220bac3ae849915b2139c27084ed16b22efc34d8b1b14fe2cc4573892316022d0415786c70cfa15a4096853310c10bae115870885732edc58a422b85d60c3c1bc808705d61b2c35188cb053e08ac24b8b6f075a2da415c8bc303a607443fa42b9804610ec17d80d701ba0a5415c437985d61b2c35188cb053e10cc1f083df08761d4c3aa86f70df62eecc5684992602107c01182ef04ba3b443c185f72dc661344d989b706aa26ba175c29f0866008c21d82eb0c7a1bc424c8bbb06f21a843af830d0fd6232c177841f09ce13842768a552eaa1654b71984d138e26cc4e189b7135e26fc479897906aa23f21bcc29f05d618f4219843b0932102c1ee802306f262b406d95770ce50de6165843b08861a9c5688f1103a214e2175c29f010e0bac3ff84970b5d0bae043829f006e008c21d82eb298e17c42f4934b100a181c37742eb892e0baa186c2b70da21faa175c19f06890a7e1ee82eb053e0c2606c8420860709e4377429f853e0bac18180870612074c27688a286130bac1ee842105d60a7c181830906f2075404380370046025c0cf85af17a60c3410c964b0ddd0de6043844307ba10ec01a81d1068a228c72389f10fd6138421082f505e21b442a880d3030e072a184c29f0606021c221843b0d06228c0e88557053e021c34185af11461a341ef84f309b20bd418083d50dfa191a181c29f05d6008c01a868b0ec21d743df9833012a0754181868d0df2501c13c84f3174e2e944e4893a86071a2c3b082eb0f7e60cc04a81d50252391c22183e107be10ec01a87fb06121bcc1818ad10396061c1bc89d9179d1fee221803505d61a2c3df82e9030e1d743b0829f004607543fd8ba709b614c408e89c912091fee345875d09e6110c14f843b0aa21a2c3b081d505d61efc1748bd313b2110c01a8187143a00dc0118129152245649fc47bf943a1d7472383dd006e008c37d85f10dee17a4c56821908421a9c17b9649012a2764279468b853e110c21d87fb0f7e176437886fb0dee212c16581d10aae1a2cc5686a70a724c944b5468b804655dc4e4868a9097008c35087eb11960a8cabb89d91cfa272425989548ff7110c01a8a05030e060c36881d10fd60b2a3dfc96b05d653ac04a807d0e6e102c1f083dd07be1fec34684e7098a136c96a8b5101f22c0459886710f7e248a3fdc3e107ba008c1ef8035179e04744e486730de51a2e723896a8b2b1a2c1f083dd006e008c2ca859b0df617dc9f847eb8d421a0c870478391d627a21abc783128e0d5c51d478386c20d544a4466d97ba2ab209dc3df09e6075409d8e8d09b118ce4c28b30861b17c4323429f806a1a8c36588cb05d60f7421080950046102c50e830f072e2f0c09090e11096237436f80030c6604a418697050fd60a7c56f891914a620ac2d08109106e446ca9b90748c67237435186cb119643844258003006a008c5e1812131561e0c29289e501b23fd2186c0350046048489885250f050a7e001804f2e0a5c8456f8b351396246459685b90ad60a7c112830c872f) (ReplayFast.packedGroup 6 0xf741eb8edd222240ec8b190e103161b7438d921e847f01fc18a8857115a4cfc385876882b301fc581414f80fe0c54222843307ba1764c6286050cf2034677098ac810f01fc18a86fb07ba3b2476598ac80630a84556402b810e391c03f831508860f74011802b087600c4b168ad1029e03643a28169013240fc0ac827d029e034c0688031010e01fc18a844507c20f74011802b216205a41448099245e25fc31b8eb282b30904b6d92c70005053e48f80d181a2021a018c031010e049e03f83dd2442034603f831507ba18ec06e80d701b648bc7d590b1126240fa018c03104b2131c240808700fe0c541f083dd004600ac90b80d125420ff40b484f701321d8c411897f0a720ae45a640d18aba2afa018c07f07ba48a424083df0aba2afc57b84d906020c14018860900fe0f7495080d321620a741448a248063021c03f831507ba00c49168637245d00c62ae83df15ee13640ac8915174e2634182812711ca2afc230807f062a1cdc1eb848b10a2213c27e880d108e16ec2de8543074a1c4446c88910f6e01fc1ee8023006200ac01a92173196104458a814f05c6169205ac07f062a1cdc7f786b106422432043c0b500fe0c540e7828b010e0a7c35990e101a21c7433a876a81a30f8405a81cf086610ec24c828b00fe0c5414f86b321c203442d68ac7055a0f74950802b05b60b1438d823f09e22e9c065899b145d08fe01b802b012608fa16dc0b5039e10cc21d8499051601fc18a829f0d66438406883dd158e4a84011802b05b6055c964809885b710cc21d849907ba2b1c9508023005608bc988429f80fe0c5405a828b010e13e40e9876e851701fc4e841cf8d4e1932043c4330876126456380b507ba021c3f581cf09f1021e1ef84330876126456380b508860f74011802b0d960a2c9508bb3177e021c2788099055a0b14c11829e858b2ee451742ad80fe0f74917408787ba01fc2728087242d0a2e05a84f903a60b2a05ac0b5158d096603f83dd245108ae03f83dd242d02d603f83dd242e10cc1ee843b016a12640e7c169254102d621983dd0876126495080b5004600ac04c81cf0d1a2c6c5aa852312d5073e1ee807f1dbe4384120807f07ba034491797b3164103c603f83dd2441034603f83150e322eca05ac07f1399021e5ad8b0080ff021c03f80b5055a034419397610275034605a840b05b502d603f8087055a10cc1f08023005603440788141016a073c27384dd064e096424180990b5a0a2c1158af7138e242c58a428b804600ac04c89db12c62c244c08b488457148c72380d10d42073c34390e10d7603c40438823149a25344ba84dd01f20c644ab812d0a6661aa0e7c07f027502d603f80b50275035624b8a1c816b01fc04382ad01a2208c21d84dd09ce09648ca83270d0e0f844bf80b501aa2cf45a68b0d07fa491cb828a0f04061b5a06ac07f01a2139c12c84811c8e1a8434390e10d7613741f0897f010e0ab439b80d515462c5457e83990a66235438940d580fe021c15680d10886208c21d84dd0aa2111472386a10d0e438436e843309ce0964241832701aa14e4c1181cf2492183c51085331449073e04380d11046103c1fe8a2101ba0a2a06ad267247e183c20783fd1f8e288406a941081e301fc04382ad01a2208c22183e1087603c424b863b064e16b40e784eb122a24bc48e84dd0aa208ac488428b888610ec2a883e10b5a3f447e3860f057214e20e7c3e100fe021c15680f10c7616b424b832701a2208c05a844308762bcc16281cf09ca154414583e515ae08ac571428b95f22cb4115c3fd0a6648fa078c07f01a2096427684e71249034672380b500fe021c156873707c20f741ef80d1092e2874210807d012a1da4351896d05160c24078890d124e241c48c88f3123a0c6c11596e5118e23fc3f2869529f64c04870857f12061aec17540f181a2125c50e83dd084201f404a808705160c2447d80f1155a2a4c11584db11920d1454b40f181a2125c50e808700fe0ab43b4896d010e23ec14583dd01a2108403e80b500fe03c45c984db130e2b7c575812b0ce228a2078c08711f603441ee842100fa0254145830901e20c3a1a2d30930d10c3e04388fb07ba0344210807d081602d44eb8b35160a2d14c3487b30f7222343f295dd29f655241ff8651058e414a078c07f010e0ab439b822b01e223241b2930930d2255a184c0d1016a021c03f8ab115de276c5ae892b1672136c18b8671161204b4514428b80fe03441ee8421012a01f405a830913b62d744958b3905160c3c464430981a20f74210808700fe0ab403e873706120c3c464965d0623147c58f430fa61212cc0a4430981a20f7421080950a3e2452181c0431a250bae1ac8602816b01fc09d83dd07c24b5403f8087055a10ec05a91950c7a5d8205ac3dd07c24b5434884ad0af201fc04382ad07be096450e840b09ce1da43b783970d464c0431b85ed21c21c6c41480b4845701fc04382ad0e6e19bc5ce86ad0636241a05ac07f04b2102c043838b07ce20bc4298489241615344948a86810f02d4592822b0ec61d6c04380d1092e13a41ee842109b6110c21d855100fa1cdc01a81d107a2036429c8183264a255c4b788ed0642192cc34422b810e0b6c27484db00fe02d4592822b0eca110c01a892312d607441e8818324ee2c6c5808a7f132a04b4361835f0a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cacb5442ad848e61f214fc04308be10441b492c32d525c7ca5f884f10a619f42598569106e1e342c195091706222c096831d2f390a760ce933085170a34abc935e84b3078410e42518502092c3f3423f8432085c0f086950cd508f62e282812e6a4d1211bc2b105661dc2119c233127108ae3d796968443069c23781932835062e34a89dc82e71a44985415988321eb20a7c04307d90536af684232a1504ee25695e4824f59a497a850f18cd048e19282092d75046656096a08203008c11b823d007103c601183b70471035601193232a821cc2043c411254901fe34284bd2bc900deb828776806b026ca9e946a80633cdc0cc8f648057113c20c8482804700c403f8315004600d43af875d1551008e03f83dd1dbe00d41de802300fe0c5401886a107c20f7cc5686f3047d008e043803100fe0c543ae86a1088a10cc1f083df0c020354379803100fe0c543a8875d17662efc043802b07ba00dc01180f10432025c32a82c5245d03c6018807f061a0f74b18878323fd035603f83dd00463b8c7e6963713f5021e0188683061a1a8403f831515b21bc404385f711961e0a068c4970c8100d6015803109ce04ea018c02b006a107c01840cd92a6474a018c031006a01fc1ee80b581b640fa018c22b00620f7403f8faa806300ac018840b00fe0c5422183dd00d22ca43c888372b86581c2038467098e09649c6922e806b03c401a80310056102c03f83dd0456117c81f95472726522a01ac07f07ba485c01583dd0842117c018802b081601fc1ee80cd2162525ca9b403180fe0f74018922d016a00d4015807f062a1cdc22283e107ba03445038a0b029e5f7c5d6866f0d262694210859b044a0c7cb2f807d03ca2842068c0b5005601fc18a83dd01a2125c31b85ed245e4884015840b00fe11141ee959701aa214400187930fd22e0481f93dd23a50356015840b00fe0f74acb88510fd2587c8e940d1806a10cc22280b5076617f205ac035056a01fc18a83dd01a200c40ac4035816a00ac0118035024613a408d40b5806200ac03f831507ba48b476f8ee1222662b405a84e9027502d601883dd00fe48b476f83151dc262b401584450866046405a8497024e17f205ac3dd00fe0c540158737143a108403e8101044a0c7c06a86b1118e1f9412880b507a247fa08cca5f1102249a080c9af11e6040449b40d580560f7403f83150e6e287467d86b1118e1f94210807d2442485c2058023044a094402580b523fe5f0ca45903e816b0afc0cd89468063168401583e107ba1764018814d092e035408c859908422dcc96a81e500fa0254145817317160894340866d062e284405a4173829a00c4015811900fe0c542ec83dd07c24b5401a8b730046125c2108095024216640f2873702e6444c2678525128d05ce5ae831115d505362ec803116a2280c5a38a5b00fe0c5439b83dd029a16645aa81e5099e0d9c4b54127804600d408d83c9027500c6093803116aa062c03f83dd0dda47fa018c02b01aa125c0c585d90b42102c03f83dd242e0a2c91084210c823ccc30484890062213c94692931641049e0c5807f07ba47fc09385a1005601fc18a844507ba10ec0b9849704421d54315922e84430a7455482cb0d96232c52d836112d505ce09386df03161764015840b00fe0c5439b80f102e603543a9876100623ccc3f0848907860efc428885714da1fdc2ef85e3054a16f4458888d112622fc46d98170e222d820b9c02b00fe0c5439b8b511662280c2b486710d5622fc463888d111222c4455858513a608a40f2809702e628bcc4593d30441049e36f829f024e00ac205932a853f062c2ec807f062a1cdc1ee8b511662280c2b48671053e274c76f9661118e22242c281e50c66592c3478a6905950a7e338807f062a1cdc0b98a5b28b6231c44497f50b0908fe01582c704f108861ab835a831717640c58221047d0a7603f844507ba10eca8f8ee4847f01fc18a83530e6e110c01a8b5114060e0c1bd8a5b12d6061c74e80f916f5088603f831507c20f741ef8e471dc21bca0c5c02b00fe0c5439b818b047e035414e829f00620ae416d802b01aa07942ec807f062a1cdc18d82ad117e22344098a590576272c4ed89ab115608841738b8529ca277a15dc07f062a1cdc11288b10b4a16a44738b39144e16ec2ee889b257e59e4a6795bd17462cf415d8a788573062c11f829f053a00ac06a835300fe0c5439b8b3513ae2ab450388b104922f0444b83770f0a260c5414031857200c44eb42b980fe0c5439b82b905b72a7c2e189b6857308a403f83150e6e0a8418d89cb302e5bcc45542ad80fe0c5439b8ba10b3a1ab214fc23f0056125c2ec86090c810a762d0823f051701fc18a875b077a00ac24b85d9081611141ee843b242e1904910863508be09f4b148488847f01fc1ca83148317000c0c58a0304d600ac205807f07ba485c81f823f0482025c4ea8faa847f01fc18a80370046086c1be876e8317000c01b802b01aa16840c584970bb2008c10d82d30c82391c03f8315088a0f7421d86350e323b84870418b80560354723807f088a110c1ee8037004600d413e80030432086c168826b06fa0b4c1bb8187031608fc3108ee118c908fe0158497081601fc1ee921b222e410c91281992b71062e015840b0b72062c231823f2b2d062e01584971c8e01fc18a84450886) (q (ReplayFast.packedGroup 6 0x117c49a828f21d204bc19383db072a0ae2193c12f0bb20a3c2408129064e036479f4327825e0c9c03783db072a140c2ec828f08be12049b98369299a2144427827d0a0220dc2db84050b42440c75991068363519c94995372b1e0e841148131036252e43e8412f825e0a3c22f940d0ce624d487546738a0619cc02693bd0966038c0c788e9105620c4907928b0f624aec1359315022257342964673851e44c2097c29f025d0c260678308872f01bc1cb412f819e04bc06c8f4e86130a3c83a412f81b20a3c09783088ca3518c7a242ad8086554c9d495c907d61e84946867d0f1a20ec42782ad2a190ace8e980032cea42c214fc0432586092c14f412fa75204bc3cf8b331eb104be0ec804f00de02741ed93a90b361e7c3d0928d0b8e172441687731076213c9de83e90566563ca608e1d025d152e41593bc8613117c1848f5b1efa12cc328430986121466aa993bc861343bc739831b0612152a147c28f01b2102c24097cf25410a3e28c828f0cfe000ca0685370ce6115c06780d927463d3c85185792b9618ca33fc0cf01b259fc7a74673819e42c22d4d46323a514de06790d28a33117c28c8489109e4a34557851ba75247e228cc51b051e117c29b848908be12041ed8851109e4a3441b9293275254dc13e85a123e252947598519229d14de03794c1109e4a349d493c7229e2ba48e9451b81b25034145c00300de14dc28d85a92cea0a2c7e845a9a3f2629c7ca453780de117c2b184870a6a213c9e28f948a37146cb3a93a91fa64a341a2884f29823f1a28dc609013a3e548fd830f068a53048f84379a1560de4851428f81b20a3a186d73b0a6d0a3e2d483e3090204a418690d31e9e0a3c15c430d8b5212041f1842108be0f6c04e867f00861a043208c5906d25814a5f96952d525c7c28d82250d3a12bc290949d151a0c3433946818c120ae22a5d7a10086554c2a5467f9f9e183ec548f9485b711e416d45a98b520164b35940d019e3d3c00192a702be183a2d4d40d0cfe000c18d85a91fa119fe2ec860906d2213c946867327523e5233ac827023d19ce04e830f053d19c69d48f968b070274427830f251a160a337d5ff2ed90ae622f8489109e20dca8494bf10a61e34428882d008655ec961812d049e0ae2336d6b529811956536938126ee0d0a326c6ed2ede4c822dac4790b69192e28483ec851f033c208815f051e0f6c20883952b2e214c3c68851105a29b42dc806900b259fc990864b00862d2c96180ed048241eca90907e8c97423c31ed081249a429a319c2c5119d05ee0ca817a8c1f104422f878b0f1220b441b95c92a1212b426393f28577010ca5f92c304960aea306c40b0919180e427928d0b874ea481545198b6e1402162c3db08be2144a3185bf14da4a6c97786eb0a32213c41b8851105a1fa4b4895c9058916d628485d507d916be25897028577010c208845f2586089415d453b8502518c29d933e862b0c54815459b8b364ea22d6c12921a516a6b3a91f8862b117c18a45a3a146587c86a459f884213c229ac53528ed16762bc978c82ab13540aa459b84fe4dec3cf4595852a18b22c2d3a923ed160e9d4918e88031a7434f84008a9b11e4aa18ad08a9757241f580872a721e2229cc01f290114d6a4d848c8a6711e4a8f8525a5660fb2282c7e92c3e40aa188c5b70621140604f948889ff107438f88bb266a142428394288807582415342c78e321daa147c5b900de027422f83db2b2e0e54a66989510a2213c1478869251a20dc27f9467058e100a276c26d307a1812275c1a104fa4d72011c0230fad01ce0118072899f008c40744cb8046351224bc023103104e601181388463008c1184239804608e209ec0230279044e0118112822f008c08b444d80464ae2222c0232831110e01192948877008c56e4433804653ba11ac023046908160118204883f008ca1143ff80464aaa1fec0231531082e011820a87db008c2264039804600e21f3c5b90136117ca9d80ad07c32bfc956879087bf213caf543dd88be0f6cb0f8a310efa4afc42b889b2a7a122a1ebc41d27c108fe011860529de08fa1e4c54b01a90f0e53692ef0a3a518a1d9c0532f250eae1398600873315d431a43978dc24f1a009c27f00250e56bdd95968637119418d437dacf2226a1bcd49330f50dde14494cc82fb1584c2c8b1d0915004e19c8505034e50243cf87c10fd2004c0be43738f3e4ea21b3c4b30a510d96376837286c32944427435baaea4ea21a2c5cd06890d5e22f848910a2213c4368a6d0a5a14aca9c85e2868b18dc56a4327834e2542009c01304c50c7ec3086e90ac62cba18dcaaf293e207218bc6db069d005600a96d6862b587cb60881c86231b7c6fe417b8b8a140c19c817b10990c3e020806907b6213c11b8309909e0c2441b869d2d2103f60208851109e214c416878d07d60fa404281e901f906360c69884861b027422f83db10a2213c429882d251a20dc3c692932d221404306880886130274020806908be10441ed8851109e214c94688370f1a4a4ca3396912a12021411483a1026209343ec88110fa2225c2d2856b101a54fc28181b085d750bc3d942e7875a1d54a6442e38aba29f216dc71f0fe10b2e2df80a108be10441ed88cf312a21448e0882d296a518a163c13103621f4443184ca858b15a4c2d94b685775aa4938971e8573) (ReplayFast.packedGroup 6 0x11c1ed953b090e47e2264c7930fd24f748c344b588be2abc144879f2fd21e4c536848b015e148cb7f43798dda5f44572435b810e4182085c003010e0d6c0018021010e3f848308aaf0a0a1e7a018c0451d2900861bc80210006042c85893cf01a63eaa010c3790216000ca618791251612d4010841d00ae0a8c06990d31cd61154c66942b269a12b425b90752d16513c867872508f21114a3790872f7e155a010c4b50546000c9e7808708be3d3c7e7803108160082018c0a50b9a11f49f38e3b0006530c3c98851008e2a14a6085631f8e3f4cbf98a8b2fde5532010c0a50b9a11f49f384fb08aa4f3c71d94c30f2e4aec043942b006213247e397f30c32133c1f9801b00424e6425697450aee14b430e93b68993530c3c996c2896b117c0018047096a54eca618799154a1e441ed80d3090e428a25ac003008e117ca9d94c30f322a943c893cf07b63e54243c09b0b7e2ed4977440588be1044c2343798216021c7f0800306b7034cb3f8f3686831584c5d42c58f224d520f8c55d08be57b2085c10b058a07c400194c30f224a349d491d308be000ca618791251a4ea41438341251a01bc05f827d23e20d6c8fd83658b9a4b621adc41d24d60cf41ab434188be000ca618791251a4ea414380471d2a102c1a043578e3e0c3a1a0c5d9067a117c8f8830f0e3e47ea143c0470ac662ea0f8c10b0aba000c02398ba821b12fcb4e410b858a01bc04e808707b60d0c151800320be40fc085905b08aa111480480571cba1074a158169269a18647fa8579004a038c025902b03e20412085c0870c0657aa07fc55d09fa01bc04e845f07b6121c3368851109e21b43ef928d106e02fca3393a92a6e563c141828703520d0434e856b0992192432786bf0b4a149c295888f112e1eec43c8811096a1604085810d01fe1dc43d4824903dd0d0e0438327825e40aa187c06f251a20dc05f84eb28cd04ee2b1848b10a222741a1857902750c269e488508597021c79b42c58902021c147c0b701bd06c63d2827f300d05462b68b0e825f01bc2df845f26e660749d4851514e9021e06c812f036205440438481019e50342d690b2825f06c40a88087025e1044206940d1f5904be043812f281a06c40a8828f058a05bc0378377064e117caba9624858b44547b3831b0b960d5a0d8c1b102a20d6a0d8c151010e079409780cf03620b2c184829903ca117c1ed82c509122144536882d2e024ef4853899b213609ac34092ef0a3a301a184c609058b117c2448851105a4ef47a482c521350b2e1478f3f20de010c165906a8363033c22f806f061253340d88935133506c603794cd02de1824037809d08be0f6cc54828705061224428884f10a620b494688370f1a4ef405e95372b1e3e3475b8eb5026200fc0d8950d061e6252184c06f06ee0a3c88998a905723d6a0a8c0d90612021c0a8840b08224f847e7430981b2021c1768457051e028c0a8840b082249ccadd8f651c763e8471c85790b160c249cc84fd1f8e033c2da8f4f23723f420f9c40d1641021e0f9808701b20d6e24092a08517034c83a41f1848207c20f9c0d9010e10443398087081649cc208828f05163d94550857900063e547e793a904e21e7c0f98fa08613066c1b2428b810e102c939806f0af2104422f98571f290546043940d019e0bb40a890d308be0de20a8c151010e503422f835b23ed054604382ed02a262a418491c882a30a3c202408781b2000c067815105160a3c83a90b11e9e4ef49a3808687bb587c84c4151851603640678f4f051e0a2c1ee8003019e017486997c320ea42ac0a890a287bb03640678519000659fc7a983dd1e89146609780d9019e017422b845f07b6146424488510caa3d549a78f4d09fa194228cc0cf01b259fc3048f430c66422a1abc519226d0c9e9de882b303606c2145c32705150c3e12785bc85170a2c06c860e8613117c244885114da01bc1bb8356851714dc184812f02de0a2c037809d06ee470c043830f0f1253040d8d28d106e06c2145c07d051514de18485370c12117c2c184888b97182415d4309825e036404e80b7051e14dc7b38f9706124ea4070928d27ea213ca608fc88a6f036414541f38fbe07ca184c3db1f0e3e5c7a8804b03b24ea40378774856716d49034151807e0764348412f85660c240978151019e421c22f806f2c32453a0a8d40d01b2117c071850307b61a2c0a8868105da483cb0087c30f464ea429b415182a2172a345c50303ca117c1ed868b01c6027c22f83db1f1a4754034803f119e0e5442892c3297e14043b982470ad61eac44b85a48cff034c84342b38cfe0acc06790868d23092c04382bf25391a2e9168681a8c655c233fc309056603642e5800301c6027c02581d910e219ce0678f4e8b97033c851435783361bb4990842d06ad16f62dd8944856703642de812f0566453c7bb8e2d000516f618480d905160544c5493a90f421e342de415182a247da2decfcf28c2000a0a8c18f10b6140c037837708be0f6c0a84341a51a20dc9499537050615ac2d288910b95054624494cd10a2213c141828710da1f04280883727124c542de85bb2a6e563c2d2888f112a2054433834102a254a2159c0b705663eaa184c67306120a3ca068405226119ce06c828f08be3d9424488530f1a021c001436186c25302202d8a922090c9eb3f8002825f))) (q (ReplayFast.packedGroup 6 0x4be4288793062a09a4018808726aa04bc7ad4315aa8e213c9468269062a0ffc145803100424e8c2c88fce87ff0a2c01884550ce10f9e97a86e31d1610d4250956307cd0c564288793010e4d54134884f251a21443c9828b0062021c0108f67015e0d3422a85cd2752064c7bb84ad07fe0c521f3d351274509a6adb8031010e117c1ed841107ce02cc0569355000e149c2e5975d01364f5407681b709f6060419b85bd0b7e09a22dec19d1f15149e0188527010d0f9e2088031010e00842de93550b86064c1f345cb83263dda2e1c03108be0f6caa3885107863d6a2deca7b010d10460438411015e16f40ce920e8b7b008404380310516104405793552f72149e0ce8f5c88230a8c1458031010e008420885bd1ea238f49aa8f6703263ddc9ea8527086a162c9d145bd8516021c010859108aa4d549d185a180623d92208c0af010d0a2e14585a1082256da2d0c28b1652021a276c4a709b112d60188fce855b4eec7c6428b855a0a2a11cc2390f950f9e7bb835782be4932145c0311f5507c60798442806300c40ad802103e20a2c15cc41d097e2bc42ad8a95041214e2145c45f010e04340ce819329a20084145948505710a2e0ad808729a20084069863c83e3117c043810d02b6534401083db015e1e643c8879301a62a94428848b2d3257ac243803523a614ec9bc851924264834908843706ae42aa018c08700620664043803103e2043422f9485220907c60438199051500c6043810d015e1e4494683e728ce068425a845f0f262144018802109da043422f8087015e1e4c4288791277612d40f8969923f24a34a3381a108be47ec8f888bb0e3e1506223830e8a3302bc3cb92bb0f322a9428c837889db3a0474291332d3257ac89a84ff22590f9e018845f010e02bc3c988510f224a2c059840b051613b433f8087008a043422f802102d2034cb918e6703e20f9cb4c9389219e43542a090d689db04340698087008a117c0f883e72d32433c86a934f21ad00c6086808708be00c4a4282ad23a5130e3c987e927b900c60f9808708be3a6c01891128573064c0ce9147064e4712086c4ed0572130c04385a10b7a04348ae45bd810e00840c9815b249a46022d0c4ed0572130c0438199226116760b1853a89db13b415c84c3010e4eec8fb455b897e058c08f44ed8572130c27645278dc64d5c74544ed81a6434a261c3d7004112ee0cc89e4868b0d3426184bb27fe11542c884ec868762bc168815b2e390aee4b091f685730aec91682bb0572021c010834324620d1488995fb23a647fc0ce93ba868b021c0cc8b0a8687117cb4c884f251a4ea48e942bb85760ae2193c15b24990aeea74808685732c84156d4d1010d0a7e392865e824b1c9409240ff8aba5dc2043c0ff06860aec208829f0c12021c156812f0572408a156c41100420794043903f055a40aa07fc2bb0686021c193829f010e417c1f184110c12021c22f902b27524a3407f884f20b65a641a290628687149c1a182ba8a83068427f45278ab60aec04385bd08be1224427928d275240b422f8489109e20dca9b85a12b1e131c946946703424a4c13e93a910ae21d4428882d053e0084043859d1e56408c7f5816906b640842e190310ac6589c38585410a4e40a22e1c5cd251a519c0d0806f0c6e0d149f79029087a4f1c97a8ffc8b7b1204c21459d810e117c2448851109e20b494693bd2752408a2adc08700423cdc82f81db0a550b2e392939c85770b2c15d829f0c1200840f280870c6640aa29dc4bf2da114662ce9736872b08cc24881048577021c82f82a305960e5414f8609010e0aec81f43958596021c7f0802108aa16449d180871fea0a7c010834d097a12dc22a85912746018c043803f1cba10440108087297e4b0c2d08241070a113423e80a5095a173411f866b04da133c28789c910aa416a165c51905950d6e1689491023e00cc25696fb315d0d1e281972e853f021c14f906086370d1c0c2429f853e021c18d832720bd0c6e18d80871fc10c6e043845f07b6034c165841120be233c1ca885110ae213c80488ad106e06dca8484c7205614ec82d847b0ab50a7e1ad829f063601a4208808706ee3f8218dc5bd010e3f8418d903e8b7b008404385910a563cda2d6c01f2b2516062e8864a8ab7171414093e90c2a13ec385855a870b173cb85429f8b02021c83080872056028420885c50cda416c2ec802108be0f6c14f9597207e21449f0834d0a02136c1c245a5843a2ea4bb545838b8a5b1a2c0c0d30595040608098ca8adb513c1f94537ac3e40a2295c45521b9149e23c855b088e18d2291d36728cd146e0ab930c881b068420644eba2b62ba44f2440d8332506a1b4d35b0c5d0c567c9968b1eb5052e3da814a8043000c18a8021081a4cec275808705763cdc0108369109e4a3427580870b8613ac28cc08701a63f8218ac08700420c54275c45f0042103474d43dfaa7e5b0a085c09b2cda0f7a010c10b0006530c3cc877d0042587c27591d28a0b5edc27c4021804248bc275c10b000613aca618791251a2abc3cc877d2c3e4f3c7ca80d3214513ae085800300424f3c7e894c30f2621443c8928b251a117cb4c926d09d649a422a80571e3a3c8420e9379319a4d3489984ad273612dca27968b0de2499ca37871b0dba0cdc98a9183038e146c86a44eb88be530c3c88799154a) (q (ReplayFast.packedGroup 6 0x158c1d546738ce609ca1d5c0a50b9a485c77b923f24961154bf986370ce60eaa306c47d014a176415180510b9a485c77b923f08aa4f9ca6197f309f61e4c9d188512236542c256860d07e5042635680250dde014408441ef8aba11840238a84821315742308047242e115412594c30f322a143f1840b2856446c36184ad07e615e4576810903dd1c160ce910a8ddf01447da424d804a037a122d66f22dd07a60d3855d294103f620983d90082019c04e855d29825284428885301fa06a40d5882d0f1a57241f5950d095e093412281e90ef11bae0c9914a8dc3014491b402581a60092006c00d2835009606c802486cf4d0c43783668dbb497443992528daf431c9299179034e49ea348c4fd203514a60cc869083c70674b5f40e983c610e401c402580a248dc02880252092485c0018051217a119414394c324961e4431b8169108e03a433983d10df648fc3b5855d09fa1c2c2a281a1270903a602882872496530c3c988510a521e4494686bd23be01240b4827f27c655648b781a1269e03a491f86aba23612cc361452982d218dc02485cd279a5524a60911b095a48fc0298d390ce63a9c8b7920504fa4f8c8ef4395927218b2163c1cb03a9009602892370bb20a8c02b85cd058e11e40b4841d0a5663342c383952e464e6430c8725004a18d44e08104858f1764151805100ae11543548ef70d5a1074295869526f26334a2784ad0d56530c3c988512d3214a437a86c3248a18dc1e882c68d875a2c88d4529a9861e5c95d923f0aba13f429486bf833a4812356c05120911aae87a968b23491aa6230846521751a5602b841d096e63320a9c05f05a2054ca3c469384da1bec1c746918abe13f4752468b90a221b407f448589fa066c2424681ad9240ea33fc04927c516360ce819320fd05560df815485bf5ae409787310fe10b0e9a080f300710afe22a82df0d2a1634ac8422b857e0b0c5c3822b0f2919ce31b86fb251d19c60ca88b48cdb09b4b5e46558bf610cc41340ab89660afc05581108ca3127c262464f896641ca325c46730a11926023804521ed0e5e1cb8a51000a4ed231ec15f0a6518ce0ca90048c3b4e3c33a460f81b2414a2e7c0410101172600180470042256c8f445c7808a56222d7c8d7287a55a42d793908b371dec792453384da07ac01997d2882303b49fd430d838a22da040c24b2be24a4404087a0851716d4299408181f6020211fc55f20b1046e2108c0e80a3014411f802102360a2c00191e9004238b406c8fbe8517503408dc051047e0084208811b0006530c3c8928d275247a208dd7b9224a06649dd91e880a308fc0108051082248844b091e881d3014c07693fb02360c8c0ea4051847e1734010940d0516000c028920b01d2036495040e9804248847818eff23d2013c037846b013a0f6caf8827f0b3607643cf87a10b8e17243b987e9105a20ec13183e9277a563c19c84b1095e03a2028c0212442116403782712f86180402885791f7e4a8427583148517503411f802100060a2c7df92a12cea47a2145c0210c6e497411f806f08d60144be1920b078a47a40d8c1b12be108fe11f830d00420f6c307840b0c3a50ac9f090c7224a000c145804526aa3efc275879500d21e342e781f48c3b183c01086032541183e11f830d0042431c307828b1f7e01a430e93df0005187618680211f7e00f4863847d0b9a02949f384fb08aa08fcbdc8591069a021c2fe84ad097602b436f89128517015c20e852b319a12dc145460f8bb20c340108609244201243078fbf084201a49e880ad2a923c94a0187910f2a12b42588247106e1e344428b832672101a307c0210c07034c863428b88aa173423e844d18a6547c3f886d528de5144288423f861a00841ed823f0816431c1458003008e530c3ca878d01a63efc95084eb00d20204a1591250b9f03ec8f4428b8042431c11f840b27c2034c950423f8c6e391c1868021218e49742e7823f0006530c3ca878d01a64a947df423f88fa173405293e709f63c14bdc83d7069a08fc89284ad04da06649aa828b2415173e01086370bb218249108049279a44940698fbf084201a49e88003015a552479294030f221e5425684b1048e15e441b878d2e2a22145c188052896101a2e1c7490a590a2e3cb86e92eed08fe22a847d014a16442e6860508660d3425b806327320a2c11f45bd86720daa2d0c097012629920e7d3832bde2f3c04a81ce8a970684b34453b810e4e3c1a6452781de03b42884487a7de152a1ffd1b10c5d0c36186848701b60ffa186c4871fc1044e0f0805f014a26ecbab821b0226045418644ebae363efa25ad71b1e6d121e06780d7082300848294405889a133c38243ff8042431a1bbc40f062b010ca3a83ea85172ea435c81e10aee16acbb5821c825f0bfc49c8a14810f17341368dca8043021c202802100620a2c097831506ee102c0438f95097e16fc2ac8579155603e40578193033a09a427543e7a57a0de218ac03107ce3e541ed845f010e00c41bb831510a21e645528791090e122a1f3c08726aa168218ac793062a1e4c1e180ae86ef0084145812f08164f8425a4315a6aa3d6a134c15f0a7504be097826900de0ddc0188fd0825f551c18a826900420a2c018808708be2144427928d2526519c0d0812f07ce02cc2e580ed28ba16f21f3c27d0166388c0c983e71eed) (ReplayFast.packedGroup 6 0x1442bc80250b22163c4f882f305e205b42058855100a139c126809700aa181c0b0889130e60e3c3ff8d33078a30320b6c02500a205b42c887ce82db0094126816d0b22015444580510af200942c8888110aa09340b6858f0b120154318889303a2074c19183710a72124cba583cb181e492c30c93250ac22182449c051004a09340b688789123413c90e940b22412206012859100a2492c440888d84da1c42440c051004a1644126816d0b1e162402a8881111707ec104809314ca13e4ba08a6509f204f426988072705222644385a08d7b1af48fe4887894e2052440c7d124960154318887903a2074c19183710ec214e4249974b07961b8243ccd43249521c682492172816446a3e8d57d1db118c602a821500524c422cac5cd086217ac3f8416d8b1e015447c88052d5627c417982f102da02640148071042a17b42ca42aba46e41247da923f0556485a126c631004a10841a6884b0b9a115430285fd096e12f4bdc824d1702037c22687d10d46186c36a970b0cd51f4601285cd1702037c028826d24961f440c592d103a205fc2d6876110c706044e447d1a4961cf639e86ab8ac648da065c3ad0d4611f42ff862101961f2c19593068c6300942e6884b17024f8402887cf0c6200942e6884b1702074406f86ab25a2085c98383232f960f52355c1d3004a4f840288533246e412491f86ab242d18c601293e10b9a212c5c080510c621f3e1368779a4961c46824923f242e21cc90246318c6223c435180250b9a212c5c080df08fa093443785ff0c420e2c3e787110d720c943e59835039a2992388d30727b61b8460746b5a06a55248fe4657864a1f42318c025049a21bc028886324950936012824d08420a4e273834c849b0094437824d30e61a1c62a424d804a17344258b8101be2014126863126461ae414983b92b3249d2318c0250c6217345c080df089a17cc40288f12fc621bc0288dab240918c640287d9042e195c35c8730849b1734012884b1702037c23e87110d6a2014136817f018e17cc226824d0cb6195c31885108e230cc43e8463181be06dc2d68180849b00942e6884b1702037c23e86b5100a09b40bf80c70be6113450f9599049a5c2cbff931f27b509364f8833305e600942e6884b1702037c23e85b10ef218d2063c0250b9a2e0406f847d27c21a8443785fd0c56633c31884350b6229540638293022616b40c489c906be09320bfc26d0e2217cc22686db02fe0d2c35c95992f951ad640287d9042e1ad43e8471188fa17342ff862b319e09b42d886630e2121be20593e12541218e0a388611b3a37321c3c2c9070d21866f38de50e72378a42ace511db23bac3fd8eee909701442bc8025107f1644411d2371f6a48fc23b9216903b0e1cabf87fe9033482c81a920d23fa012435e96b2902b04f426c480f900a61ccabf47ffa41640d490691fd0ff70124b5947f981460294818827f1fc91fd64f589a1054227823f5ca170e251cee35a82cf0d2d0b4e16986fd0d2d0cd63b887490e76351a0b3c25505920f3c0b383348d93141c36447e79f524a8c81e45e5804a503406f433f803a00bc2f2833e8fcb40147f98b371fb91f862af921e8fb3201450f82168faf1f5c3a6819910051f5e2b187d39ff2595c80647d18d722ea412e9279045e18d23e7d57f242632543a347c3a29a440c47491d08f7f1cfc6e647bb95661c4a3dcc01f2da51eae35c832b035918ce319920a8f07060c0c283710b591deec6789ad0c6112eec1584bb03363fd23bcc0c703a91dd625284a109e51dc669a8b9b1aae27b4654435f8ee236bc6c3835f1b291dce6288c010542308a3afc75f189d1dc662e8c3d06ba30aa297c52f184e30e41ac8c28849b482c1268c588e8f35746ad87471a7d1d8663c875f907e31f464847538982047a3a2c0332bb11cf66b58d9d1c0e1cf46e9436386c637546de43638e8a0d8c1ae8da88e8b36241ac8d92804717f42ff843900451c76b5b96590a9e633a389d8cf052a18c236ed0530dba4882370d82f033a064c8ad46198c32482a0d6cba9035a09721dac3b9076a18c20aec03303be05720d6d27903591ab62bc87f88ce74164895940b244d18ce0ce819b1fe518660ce8632847f08fc828460b9c6e060a126c24d1f410d9e7028e010e823742171c46105c50586ad095f702c1093620991fe804b009437041098ce6452a02ec6db06950096001802500a23ed4084805d2b36009430592a12962033c1b390b12462019c126436786ce4ef441788532aa65e1c86b4367808241d4ab6853e80bb017402880251f6907a60cd836680bb04242ec82a30e26028c356802500a207a402e87451dee1864205871c8e8b014435690bc8e3b59d48ef47138d5a042401280510e264812345c68b29811c4e0f486a9008211648ef87130af242f4033824b2cfa57c2389c0412746569c93984ad08161c4ca60885510a65c6c0cd878d2a1a41c2389d675217507a695091df2cea42f207ec1e901f91c46559963d06951bbe0e2872b0aa906c61e281b08d5b033c084c1090dc119ce84f8a5123cd042608480028c1b019c9ef43ab88aa17f2126c5630a6907be0ca8a5082131ab401286ef02120f8c20981ef049a158c0128051247e096c210924b049619cc672424d804a1bbc084841307c6096c210824b1a19042612686ad0bb20a8c02881090c1a)))) (q (q (ReplayFast.packedGroup 6 0x18bc0e180a5018a082c100c4a70aa507c607a85cd004a162405280230b1e0a2c22c85f908f2547c3f887252bde1b240978051038608042e6812f2a3e15e401293e110de01440f882cd0592022c8249413242d07c605281f10f9508063dc818306a20eba07ac0250b9a03d45c080de81eb03d42f58025004611e42e680df01460fb443286c881eb009407a826f01bd03d6a6580c788b2037a045d03523fa4f348854023818e034c04580f5040a00940638201040e025c0114361ab320d82011c5cd0c6e17f42188a170e261d64a8f843900aa09b41e9816926820d840fe8023110e13cc08a818a86c316b410d810103be0ffa103c2050116173431b8025040203d42fe8431142e1c4c3ac951f0872031c02a836104a607dcb6d8157027a13da102c0c701a60094100826d011618dc2e680f50bfa10c4a8f84392a9a031c02a94af0e26081438c976102d21dbc27086b30d6e4d041038395012e16b21cad63301d634e41634207aeae5122102c051004a0804137826d011618dc2e680f50bfa4814218951f0872031c02a87bb040e09540fb82032db64d04039820506c72724297420780aa12443b7835f2c660ca40ad849283ff0bfc1d683a9072903d60458025040209bc0638591040e03d40ff80510af2182a1b0c0511dee0f4c1e6802500aa074c24941ff804a0154028840b0fa206b61e683d302d2124a07ac2010bf200940ff858f0b12031c02a808b0c6e17343b380f5014a11f4038844d0fe200e436a8e370952144207ac1ad011618dc3b38201004a07fc2c88579018e0154136826f00a20d8cbb0876f0ed6138435b87210e324d04af7844901ea03bc4e48360889311242554363835a01440128201011618dc1369205041e1dac559835e835b009404586370ece080410380c700aa52bc24840c78402022c31b85cd018e4ca435c85fd08621eac0d683310edd031e012886f040209b4137808b0c6e01442e680c7109617f422a8421240a037c2e686370bfa10c450b951f2a9a0f4c0e887cb018a5114aff92e106be008c075818b18a905fe2bc883e818f022c31b8025040209bc42580df04da031c3b786370b9a23143b386892c660ca43b589bb02fe1c649f68022818f18dc3b7802500a209bc1368637240a037c0638ab306c648dc0dec55d247d05feb8585ab0c4e06f2063c5cd0bfa1154210802504da05fc0634201811618dc01285cd0bfe55bc737951f025e149c10084a50872165438c95ef0b1e034c1e98387268227740778442894b0804012808b0c6e17fcab784390b9a39bca8f812f0b2a1c64af7852701a60e1c252876e870f57e41c3420181160f4410044d389a604fa305d237209248fc3fd92168587015412a81fb05865b6a100c0250a4e015404586370b9a39bca8f85ff2ade165438c812f08721a4c10082c9268200e407a97b486c3189482390451fb60d848014491881605a4248876e8a4f022c31b85ff0af217340128dcb00a2208a0f8c0df018a07c4a2244a5ac660ca407793410885124635b8492849b05a427b4161852a0a846bd408b849a03640b0808b049a14ac24844a187fa16b4431449180a21f3c012443f833a40e21fec5ad29210fc62e685fd1c2e10c43158713319e16c4178865913e1058612680d302c105b67f8818f2005058604585cd0c0a1154c2085ff004a093402a805102c21a8c478816d03a2074c1d683f114465b6c0fc813d0b410fc66a98055042e457c98380990646146c26d8c10875f55fcbf1920482db492c1c5871082c30144012824d0116492c21f8d53308201540b0816d011a0e640fc888900710e662e6821d12960e620b6c5cd22be4c1c08089ff0c690586126802500aa022c6a98161012605b46a143358072221c96084f482db01442e6860508aa10fc01281e5100a1f6410e86870aea4cb431a89ad052a0cd41d7957f2fc647f481a920d0d22442a0b0c02500a2085c4028878811700942c880510f9e09340698051004a15e42c8858f02c223c40b686a3049a022cc3883ad1bee074c3328491012a023c1f894cb24960a6c1fe43f180aa10e41c3830503be57e426c83f100710e1e49c8386892308241c68f56812b0154249809906464c12045c051004a15e42c8858f02c223c40b686a30b12093402a84a5103a0824045808f012a1244a65924b0c3e0a6c06a83fd08860c043938e370952149c07b4491804a01442c8857911e22074100858f02da173421884390bd604bc2218731110e19941f8c4f3022a0fc2045c02500a216442bc816111e209342c7816d094a207410082090d46162402a84912996188430f87f501aa0ff4393866b095200e404584a0892300942c48055262201d42488386894b00942c785910b120154028840b249605a425084a504125f8cabf86bc894b026414d807509220e1c1fe94ca89431a8c36a866b094a128427a43878b9a10c42f583fe82db20144f89873101e0e1c35e881c82c3009402885cd02c205b413685ed24961fc470b847d158224e4303c9ff0c5905b60b080510af200942c8816d081621541268095012e023c2c7858900aa492c303829b03a2182c1008443110e13cc08a84a32705182e3b081e52bf21ee4a48860b0fae27241e581670a36136c6ad87710e72357a303c0512496350c0b0c0250b1e173447c89f105e60bc40b085ed0fe218b423e829482c3) (q (ReplayFast.packedGroup 6 0x64102814708f2097402a820724960a6c155c26d0b9a19541b0425d80a200940fcc86f03f1082e17b830704b907e691b8fb52496412435583090919051e012940d004a051c02882aa828f014401287cf028e034c2ec805100460064012924b041628f4171414780a21de42ec8051004600640a38025041607e416886fd01be015451e924b02d2097c0468097066905b60b681992235051e012832301be0154102821d03c200bc2ec80510046006437a86fd0bde082c51e924b064a187c04b8093028e1efc19d40938126025c3e8866b0b42127c27c433b9bc637243a08146864b176402880230b9a21941f6866b02d21dd2191c20b040a17640288023003200942e693a70c0210e406f805504a60c5c191868f0e06198c36585b10c550c8e012820b03f201442ec80230032037c1298055147a173437e82d107fe25fc3338815098a05a404b84f4862f4e9c2e6821d0aea0ffa105c025281a0094028820b05574f8420597b90585082e012940d004a0aac10285d900a2008c00c820b0be2085c402924b01a60b8e43784211a9235343a58d3c858748dc91f904905c6446a155c051004a08142ec80230032082c2f880df249608ce119840b0649082e10280250b9a095410585d900a2008c00c8025053f1b7c9f0840b069a12b491b868b247d095622c91bc8417014410580d30555082e102802500a2037c103826d0416492a119d237247e485c82486a91511082e9029237247e15841e28dd0840f01542e693a70c02457c98384391aa604041ff42058bb201440118019004a17342c4858f0bd217d406284790516029410282330c5e08bc1ff4205804a17640288023003202442fb85cd0bd217d42c4858f018a0a2c0178215100a26f492540f59db21ddc72840cb9db255f442a40c7858657ba062c5d900a2008c00c85f70bd248dc91f924b0ac23562011c2a31dcd00662e6802308f2031400c86370e3e285c3f8954d11721c4a00cc0c5004a03d42e680c70c0a09b401180511702492c23c80cb0bfa111400c81f083ef40d40c9915683e31b843b040c7818e034c07a80c7018a008c23c80510b9a081c9258865004a163c2c485cd0536062e23c82530466252c14f86350e5604fa07ac0c701a6009407a8439018e0154062802308f207c42f9843508f2009457d830d03ee5fdc0c541f79aa6085c19d81d12ccd07c62e68a170bfe63441368f5706c1062eb3396da81eb10e401280c7018a008c2c785950bf261cc351872b0e4a57bc07a80d3070d03d619181d32682110c25184a709e5031e012886f018a008c23c80510b9a031c07a84cf03e22e042fe860504da4b4406581c32e7207dc210834d00c65ee49cc818b03c2086a0fbc26d10de4f840e9801909f212b435a924b0ec2218421f9549059d07c601280510af216440f840cb958261cc4da832d0cb25c94bf040c7818e10d40628023004a07dc2f585f30386032c9ce41f7818e1154210802510de008c02882050b9a11e4a8f8435004a1fc439295ef09a22af2062c023018a18dcbe240c584161734011847910ca07dc062802504075fdc3c342019db239449e68e78827f04fc33541f7840203142958203004a080406280510b9a2e0401181f7088a1814925826d08f20a6c1f6831702d209540478169067e07140ea433f82d211e414d83ed067e0f240ea433f82d20a6c23c833f0b5a1d7c3c389c90a920454279433f80aa0404ac18b0684ab102c40284e72b2a0d8c04541f7804a08040fb85f3042e2014028924b0d561d1a101c025018a08042e68203004611e443280512496008c01293e10402031402882550e561cf2192c055260e4c42101c80502d250920fbc20b004a08042ff85cd0bfa115421a8439004611e4a8f80c504061cac0fb809700a200942e682010bfa492c0118479018a10e402a8361100a014435598b4859f158c82241f780aa09540fb96db027204f42a9425580aa05a42499425059a0b3c40285050499080e02883f12495080610080c500a2080c2f582072496025c14d4203804a008c02884790b9a547c3f887252bde5c4c2c4858f040616442bc887084030804105c0d30189080610085ed0bd60094028924b067e081e012802308f201442e683ed1dee1b22101c5cd014611641454201804a008c23c85cd2a3e1fc439295ef025e031409f80d9040104fe12a82532db65fdc9a0815709ae03cc09f420180a20314012802308f21734a8f86c9040217e41f6829b2495080623c85cd2a3e1fc439295ef0d9204bc2c8857929960e1c21c8201059a21c2100c0552682124c22181cd04010316011802501ea0314210834d09d262f2062c051004a21bc01180f5018a081c105832504da17cc22284cf0d724c4c101835f24090c9601181c30d7211e42e696c51d9e0d6432b83250c421f2a1acd6c5004a53b4ba286212739082e011820701ea031410585f3088a009413684cf069e11342e68b8127c221bc02881c3072a5d14ab183a913760d621d4c72b07750d6604589c9187a31741ac8c4c872b09f4164d2052092477c90b867f22dd082e0128051042e4c1c40297450c4221e2103c025018a21bc02882058bfe09b492592050dd237a2062c02527c2008c07a886f00a215e406285eb03e310147178ed91dd63bec02187c8818b009401180f508f21734a8f87f10d921c94af781f10466) (ReplayFast.packedGroup 6 0x1a1c0938301074e136408f84f10816025c09e85ad043612840c081d717da553c3e185632df2495a0b1c0212495051ea06814682af492c010925c828f00c400c8157302a051c2c883aa828f037c2ec814682af037c2ec81571c2e492c086925c82af037c01885d900e6051e093813f827a1c4408686dc827b482c0109204824f00642ec924b021a498c86691ef20b25d6491340f3824e12ea065c05d25c2029c1f6407385264f82018c031281a09b42ff85910af2176406f80cb021a3afc76e8e5512c2398a018d40d04da17fc2c8857901be04f41e581d301e65b6c0758073249600c433940eb81d607aa039c13d079609b4a0680df01e65b6c02a85ff03f601cc104858f30e616441e580192e2e17fc1c683510cca4e0c09f40f3827a0f3c136940d01be0f2c9a080192e2e17fc2c798730ade16442bc8ec30bb20ecc0e8829925d20c2c07995ff2706051c09fcc8b0fae345209ec26d0bfe04f4136940d01be00642ff858f0b2215e42ec813f05e227c41d981470c52385a09fc26d281a037c2ff85910af200642ec8733027e385c0b4845d028f22440868672827f09b42ff858f13e20ca41c7413d84120e3a09cc4d1022503ce07994ad09a5044e23d8abc8203007c44340fb8b1e0b4a07ac1630571031e28482ca818b5f241a240958d4e05ca049c45f0d5101fe20e807e812316241c2408f809603ea046c0191d65021e34e8a8c80eb01d41184071813a613a028c19d182d00be354923508de42e2012c1390395008e0fb819d031500662ec8051004600942e68019005e18dc0388755010e018c2c8808d08fa18ac1eb97b90aea1eacb99408d8b9a01c42ec8051004600640178025010e1d5431b87eb08f20a7a043c08701a600bc2ec80510046006403887550b9a18dc23e98cf0c5616c401287f104aa547c462886f0f56044c90b9049279a446a043c02f0bb20144011801900e21d5437d86370dbe00942e6808d04aa481404384790fd5023601785d900a2008c00c80710eaa1bc437d8637004a17342bc85f701220b6c0ff87f1088205fc04692371dee485c902923f0aba57bc0e984fd03d2025488d808f027d02362bc85d90046031c76c957d01b203d2038c08d018a14ac02885d90046006401786fb0b9a009431b808d04aa08040128147018a094c02a85d900a2008c00c802f0dee18dc2e686a10ea20f5c04980a508fa2314038862b2db6055c080857501e604f407584c5012e13c2049c0250bb201440118019005e1bec04680c507ae1d442e6863704aa024c23c83650e2609f4c06850b0591024e02885d90046006401785cd004a18dc04682550df603141eb809283f313c4afb84ed024103160a385cd004a00bc31b808d04aa17640288023003221bc0fc8205028e17640288023005e18dc00c81f92dbe03120fcc6b917521d441988a5524f208bc316414783f2034c028802f0b9a009431b808d04aa051c4378203040b5ee43b6871f0585080e02885d90046006401786fb0b9a009431b808d04aa051c100c6df240a5b7c04341f9811a17940fc852b018907e601786372dbe051e04685d900a2008c00c802f0df618dc01285cd0d421d440a3805503f211f446298cf0c5615d42d8821b022658ca0fcc025011a051c2ec80510046006401785cd0c6e095437d82070bf60f5c0628445072a0d92062c0510b9a00940178637011a09542ec80c48317065480141478bb201440118019005e1d4435085cd004a18dc04682550df621bc06f847d118a633c31588450aea16c490281132c66086c03184210586071c4e48c3d18560d54626413f81de12e42218120811b00940468051005e18dc2e682db01b205fa046c5cd005e18dc16d85d900a2008c00c80250b2215e404640c58046006437d80938dbe021c902408d8df61b7c40c8087a46e48fc90b904909fa01242ae819d272900be012940d028e17640288023003200940178455010e029423e84330a7617c4069808c810f0144012802f0b22051c2ec80230032021c2f8852b011b164403197b912ce085c10e832b04162ea435c9434810f14ec04386630d962b042d88606805f00bc069825c805f051c2ec805100460064012808d08f2037c02a8093005e094c10285f1027e0dfc1cc86a3018904fe2f88a4b138a197c4138398818b015437e86f506fe0f2c12c813e805f024c02a8479005e17c42f782f6805f01542e68a17040e6344155802f0435024e02a84790b9a16242c785f70bd21fc4049951f0e4a00bc520837f03160852049c5cd0b12163c2f485f505150236028924b0e22014401285d9004600640a381f9018a080c02a8253040a17c40cf86fd0dea0dfc1e58343043a00cc0f080930402074404682530656146cba696da840b0cac102826d14963d5c1d683090c5908162e68317274e0dfc50b83d48407031401280510bb2008c00c81f92496080c2f88232840722341034147804a503412e80d30bb201440118019040a051c12e82e3040611e42e68864840717bc01285d900a2008c02a85f105ee00942ec80510046080a17bc4790b9a085c10c868f10ca00bc0f085810a490b8e12e814708f217640288023003200942e682e304a60bdc13683ff061325fc183c6590cc61c0a17bc20504ba0b8c0a380250b9a52cc23c951f00a2176401184792fee599c45b96da85c700942ec80510046))) (q (ReplayFast.packedGroup 6 0x1cdc0549325015e1e4c42881270092499c71095d30826034c7504127abce5a62040c04f0062033c82d8031019e013c00c808100920464093846302f2158ca8e96bf032644fa0bcc019023209b42b184630092574cb5f885103321e4c416817d02f2104c0698f9282fb540c8734127803247ca08cc049015a1e643c987f7115a214493384630b8a0a0420195d281ff1d0c1534081a4564594c30819310a21e4c06987e680db0a040bf404f810201b40278031019e40ec27e83d9204e028407f4081809e01b401880810e1a1cdc00c8119036e157c70293ad0e5a1b540c2411987b2026c56680ff019211b42af914b1d7a476c0c980d31f22103c9e895232ad25e7cc0240ff88da08f2040c06d009e02048e7406d809e1c340188737003215840368733275a1cb4b2283010722070433286bb09b203fa085d0252c3e405207fc73703c636e46bd8cd11bf20f141e382af05020a1434f81310f0103f6c0990248103171414084c31c1501b602785610e1a3812027c1cf006200642308561009e1584230806d019e4182036d50f0915013e0679043091621443c98b2901a63eba018c06d009e1cdc77e8031235e006492b808120a203647de825123cd0206036804f0032495c862921f2eb2479a027c06d01fa013c3868bab0e6e0064040920b078a03fcb2281191bb903fe6c297171ae9020639b80190abe03fa027c0fd00da1cdc00c8f0b244a00c48da8019219611bc027920b078a03647e191ed00ce092c3f7404f809e0064865846f07b252c406c91291f86019c04091ec81fb01b407e870d08da042c093817d175605fc84f417d80da03f4085812708da1c34144817d204e05fe2e2817f2c3d05f6144846d0e1a0324a61968907461e643c8824904861fdc456928d054e4bf430a914107821a742b585a703524e92093c737024e39840189092824f049c80b97592311049e0188e532eb23aea085c0fd08da1c3403687370bb219e485780310316466a07ec06d0e6e006478590cb20ae00c48da8019244a530c3c8928d0f321df409384fd203644a48f6846f03b209fc131940901820cdc2a5917c80db01b408587370bb20a8c018801901fa05f484a84632d3221443f481e882fb006439b85d9054600c4085806d01fa0364231969910a2213c3f4928d26ca3e0cb0f8f9281fb48ac8dd90d10ac61194245885301b21e347e5841328c101b607e870d0ac2042c39b85d9054600c400c806d01fe1c3423085610916214442b87e910ea589c1ee908c81ff116413898651c0903f608587370bb20a8c018801921aa158478d846103de07dc24588570fee03fc07e83c502fa09fc154824b01b23e6207eced301fa03647d140ff88c215842458851105a21b41ec809d296203640f88f6925e24d0c1ef80ff0af20c420fbc4612bd6213c94680d91f5e019caf891d683df02748d083d92bd60f7c428884f0b6e21b441681f7232e1ba40f7979b01fe450c0cd84ad2a6a43ea0fbc45904e252c430090fb0af24d0a0f4d61f2141078e70297171ba106ae427928d10a21e4c1448b4e82171cdc2ec82a3006200640f1810b0356118c0f481f71fbe158ca8e41f7850e618442887e90a6d07a680c90952eb2462a0d5d1bb20ba0a1c868410b8ac2118439b85d9054600c40f181e9021606aca8e83d909fa28c47ec41ab83c61cdc2ec82a3006207a4036c70d08c2158414480210916215c42787f7115a4a3442392fd268a4504957869d0ad610b40d581a900da150c2d38895112e219c01084cd0ca6588c408410b8e6e1764151803103c607a41ec81f71fae042c2e2908a83ef1cdc2ec82a30062078c0f484610ac20a242458857109e22b49469345255e17140008341201d07a62308561003207a40fb951d1fc507de00c9061009e0d020f8c5610826019c29a41e9804246aa0f1c7370bb20a8c01880190ac6579c24588510f26078c81e94c32339078e2b180190e6e1764151803103c6579c24588510f26215c45681e90032266c9a285c52986408a0f4c4c92025078e82190b5050e46820e7c01924b5062e0c591ce833f482c39b86dc83171714146935f02ff22bc30a41738ac6078a0a3d66f22cd04fe03f987281df17248634073896644a2018d40d01be00c41eb8072812f2de45f38c6313da30d202ac36700aa1d2c3a18e1480ab0d9c6ee873f1bb100c606f8031003201541ba81d103a604fcb34819f012e18741ba885d0d9e051c2b186e118ed025e0e986fd0dea0b44299845d03d6047c2c88589012e03bc04a82d8827f037c09f80550062074c06f86fd079e0cbc0b9809727c213e4328824c82e709b402a803112ce085c1e7832f02e5015606f8055027f0f5c2ec813e80ab0064018885d00aa09b4311417381be006423f80310dea05a412f84cb07ae1dd40e7405580621a0c00c825f08fe015438186cf0866132c2fd87d880ab201400c80df00aa00c451e832f05e6159c048868308fe097c17882f502d21a8437a866d0cd6132c28682c682af1f94828414783a2061430c97d4824f157c92b40f3a47603cc9124073a496008482c91ef219a25849134031a81a051c018807281e7415c865896123d901ce00c971701be07440e9807301e6164422a93e10bfa025c22381570f0607c2079c0192e2e049c3b080f303e101ce06f805500325c5c196880530e601cc1ea865b0b1e) (q (ReplayFast.packedGroup 6 0x12fc5be83f9086e057403f82db13e1057602983290662084a0abc2d50ea5049e2ae848481d3036407440c5891621443c980211df2049cb1080c52411043614484710b8a130c46f879f02b903a601d80e9083a11549bc80d302d200642ec972308fe04340ab82a3004226e47ed8ff1208e41348018289166d055e22a937900323f747299057051226e40ab410d80ae1074c6684ad08aa4de408680210d8648fa086cf01003211fc22a937913721b5a074c10d02c603a2086c03b01d2043437d83d10ede1adc35980190ed64eb416e83d102d257ec06981d5004206848ef9249217a5084001410d821a04d60109216821b04d482485d9021904d600c88290bb20124086822d026a06f4b5f95ed0e0908b6024923f0aba008cb5f4135803220a4b4e822d095a1f44b8f40e9807649740748169003204d41e886fb05921dac35986b7275a0b761c4838b04da0b7209ad25301d2482c00c8135244a40ec90a911107b60114bc291ce83972abc8574135803204d2039c63300e504d631980d300e7414c91b95010f224a3409a88d70c9e2abc039413592ca2abc86340e982d20c7c09a80e924a504d672a8e991dba2f3cb918193095a102c46b40e9863e05a498780d300a6006419183d10df657ec0ea876b15221cd41dc93410cc61744b5c81cb0bfa0c1409a80e886471864191903b242a458c1cb90ae8647186490583231fba42148658997213d0c8e82995010f224a34528916d155e45f218fcf05045b4c3c0b4969f2d3a03b40299795014e006418f81d1036a4ebc19484e726820c2c04c822d00710c7eb4f80ed03024bd49c2805c862f520c057431182b6107425f8af112f60404278424989fa157412443098fee22b4946806a860342b4a4291cc85fb010c29f42c7804242f2161c1d12e210896a34909e841715fc419946c80f70bf417d807b0875081ec2b889b001e5b9a100c2072089078e14481e282bb0004957403b82ba00ec169415d8076496202dc15f249a483a01dc225007607fc10095eb10a213f42ae8b1908c216a201dc225058600ec180805b040258340ff95eb109e211c27e83d908c22144a31882d061205747ca952722090576135835309fa157402d846101f2057ca9082d104161ae40ae821d0af211dc1638f9a86130f64af584fd08c22144a318a6d10da15748e48309084e4412184c34702be19342569533229d0c0611281ff04021664b8280032bd62144536882d0bc63204a36422584020894910424389f2090c27b42f7a6d2003c1cd41b787b206dc9b2422583fe0b0c09482248587036401d42938ede0eb43b24243893e205201dc20103fe090c01d82c305ea118401082931f4900ee121820103fe0b0c01d82f5804240e201dc4610042157427e95eb2bda5474a9d824910a2443c8cc803b23fa1e4c0ad82d12f2a02bc0c991608587090c0ff812905160f640108fdb013a0b0c81242e3836e2aba145c46100920a2a121c20103fe4884094824320a50b6627e89590f2e4aec3c883d9218e5dec10482638332502c259937e8403098c10082d38042491a165caa128fe569a164c76d275e0ee40ea42c787a237445e2891702920c642a29309104a537a161c5bf07bd0ae601091de855f5cdc459864c85570084824400988c2122c4288793015e54ec004804507860a7c0ad80212c42064c8a4924d238d0a7e01090fe852700f4145c55d2a750a16a2a866e84c708040ff802108c2157427e95eb16322144a3191de84bb27249654255a192094e4ad91ea8403080492c424d81a6432411593bb23d508ae0ce81990326483c893832722f508961128fbe8403094c10082ed049a07fc1158f911f62095405085bf06f908ae129822b03fd096627e85bf07360044bbd4255a41661ec7c84225a18e08948f4425383fe09347df9053246e2ca43c8809b2ea259e2100c24d03fe08047df822ba46e01a4067822a84030934275825b0401093612681fe84930674124424d81b2414c0698243a18e11bc1214249abe60a72121d48523d108f632d91be842f01bc10b8fdc846708247f94231a4ba414c91b90c7224a4e14324846700de1032115d0c7073647a2112c0670735085e1cd9026842b00449b44209a0e608148804197832e08aa103cfdd202e5f5c813420588de5212101c2771a9504060198100840309dc67541ffa4a607ee010923e83ef067428c41ef812607bc85d41f1a176024c82381efa90a47720f4c4532a0d01ae2dc828908e2624c1a492af13f22abc8a096230c260894aee806b074a4e920f1c2991af507063cc8797154a4aec2f041b78f4e01c20d4c70725be164c1fd418b8b7e4bbc13f96e915fd05fe376931882fb056c0f54179825a53f2093d1ab2a3a413208cca3d065e0ccc08240ff8d2a513c29540818502130c5a9404f8086104cb544031809e494c018804f0102033c82d4081803200c402780ff0102483402485630dd206740b984232729020604080310032013c07f8563023247cc231951d2bda462c1ab910281ff48ac067903d23a2049c26188508103013c0188081243e45dc07f80cf20a103fe07f920d0032495c4cb91e681ff033c828804923ce006492b80cf20a2064c39b828101621e643fb877d2c3e46bc1368d2f2c8a359407f8d588103013c0188019010205e40be80cf241a4c948038503063d05f6067905c82f3) (ReplayFast.packedGroup 6 0x67eb829179032640ea0b2cc8d0dca49620aec16902ae014c39b86e301da5e5437f968f02ca1cc40ae89f11c2d05760e883712cd103a60cf800b81b2002a035c1f321790146010924880170144005801900d603a402b802101a605a41eb841d209e430c9288099235903a6069802100324944827921d318e430a035c0e900a2002c2ec82a300d6107422a805707ee161cc6681692e464e6438d86f10eca1dac26e81d10aa901ae028806b0555026614494c3258e1e44120928d01320194957406b80a20084005801901a605740d5806b042a4f34856421588ca00840d592d31d2906f6296811106ba043a0d5c021223e034c838910f2eb243fa0aec0e9294a0144005801901a601ac0ae8163804242b486090832b2e176c428415daaaa21443c981ab0042486ca81917280d70144010800b0032034c0de800f217900d608691cc801f043415c400b80a20b4c02880e9006a00840698e4d1fb6413c232800f209a16e4144902505326074516800b0a2a60ea007c0d31fb64d3c8018503204a16fc13f9373001e085201ac051006a0574074802101a601f40b4806b1cbe430c83881f726aa42a40b1879106520f44860928b21065bb49c48921122e2a9a035c02108ca521403591e482ff0704087406b88ca5214010807d03ee0974022819926aa57b43cc87910f2a1e5c55287f7115a4a2c3d792bb03825a6c087806b269e3a440b1406ba51a00840bf83291d2601ac8b9410f8a06038c9c493150a5a043c08892f70626205c3db94f0838312b428f933d152905fe01092091d9a617cb7f4163a6aa06640b4841d2e46034c23c871f269e05fc1e897c50dbe1be40e0822d086a4cd4c67962d02c64e3212ec465290a0a7a045d48523bd00d60ae8051006a008488e9219209656ac9e6403580a2034c01a8021056500d6074816900a20574069802101160f4418b816d2092008412e80af0f321e443c98aa50fee22b442890bd251a00842329555091600d476a8ed700d6486a01ac3d9006a5eaa18bc1bb27090976010934f2f8a05b436f80af0f321e5c55292bb0bc6177c212842d016614b41f2921681170084824808b02ff4d3c12e408b9e6600840bf86bd011505fe04d8ae5085a0c8a0aec15d062e05fa196c3cf07960c2a006c1932bea0014006431784d212fc13b8d55182a14846ac417f82fe0144010924f00a205fc01080d30567413c8618465290a47920bfc0e902ba0144010817f2096056c1e881d503420084a5280d3243245c485f95ab03261194a89848882ff057415980e902b60f440ea81c500a2008498794a502ae400c81c817f013e140c1ec96c92c064132159c15d01d2056c1e881d5038a06840288021261e5294069815702fe42f42329515154a0084159819322dd0ace010896918ee02bc0598791006a06f64b2921a82ff0f44bb380d308f21c7c116871282bb01440ae8021249e1c240bf921282bb01441698051004206f407482b3206a008437680d302ba39347ed800b20990ace0288021037a07dc90241bd88b6014401080e9294a034c0de82b3241e47f481a90a922ae48241ec95030a061e6c03842b3862e027c281832c837b034c23c871f037a112c22382b303a222ea196cf330647008492380210dda0c8c76a90ad0016486a191c02107b252f49244317804245ba187d083200645c48a482db88ca5212028c0d900a101ce8bd818f224d0146829807300a2006407480d305b643340cc8193063e45fa16dc3230df60f4490198550ed61c6c07f832307a2034c16d81bb0f0d0b6e00c8193061d01ce028801901a601cc86682db24c501ce039805101d2034c37d83d124061dac38d831701fe3b9c73093bb1d750c5e196807300a2034c863801924b61bec18b826d0d5a17fa18bc3170f224a345579236862f5404a61919a85b704348f7407380a20cb4905801901a601cc02b83d70a5610742bc98cd095a065e16d864901621e449468317155e424c0cb9072862f192488c819723450b6e32491b5032e44a2039d20b0032034c16d85c70f224a340398316866742bc912810d239d0cb6028942d00a20064069832d27720c5a196c0d301e6034c863870f246d03ce00c80f2865306ec0b49384864b11ac037815b03aa0684291800528350c8e30c94a50c650c7ea529129021a440218bd2250396485216ed34f12a61bac0dfc71f08d60c5c05781a10f22150445d405181d2034c0df8051053205a4298807d05ba0d4c1e8831f1fba415c1448322863f0a6418f8bab064735ec6ba8b9f0aca0c6444194f70f0a49f216ec05101a60a6413c82dd204e37d482b42dda416067416e431fa4be48ec865895323d90b8e8729129223241cc893850307b60b8a16ec0d305ba496a187d17d22da4214387916285bb02bc3c8928d0f322a94b8090c9155e48e216dd129223241cc387911080a303a42a6847901a606fc38f805107a25b7c3598213045a06f216ac46b061d0b2691191cf242a254c857422d888e5c1c8f042139dce3c1c7308e5312a63aea0dfd261247a41648f789532199014613c920b01d206fc93090590e1201420dfc2792416153423c80d30e3e06f42ea85d3037e10dc02b841d07ea4e6496f8d36837f034c23c871f037a111c45d844b08b6074415941bd8e261fac1da878682c706fc2a684790e3a2b8435b96de82bb014c0b4841d26f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac08c414d84fe0a24817406b80320aac007c04912b21e4c42895eb03f65294007976502c5003e035800f2f5502ce0ce86ed2c4202cc1f3407f823200840a6969d240a12b403f82aa81670124a468b1707ca02ca0aacae10ed10536010920500423ccc01182ab009201fc07480b32d7e147c1f2948c8233036408c41498c8e0064322413b8f320c243c84119823204ec069903b00320cca09dc0d320a604648638019027648ecbac91da8277006409d4119823204a49104135a18e06fc91b4119a0a60b2408c91eb2192258491c4119823248da079d705149212b4a4686df18c101fe0ce89590f2e4aec46b83792b59002e36484ca8003034c03f800107ae002a018c5a30005002e079807f00620064005802101b204d2079c07f00020f5c07940c580424134062814d223d03ce005803101b200848248287000500c6301807f00020f5c03f800101b2414c0e7942d246e2abc3cf87930c92530c058819921ed000600580f300fe034c00c802101b2052400090ad1fb64304024856308c605ccb5f95ed2152064c83883272105000603f8019001600c406980f3004203640a48001209a0b3c0f1400188ca0554086800108ca00842b195ed21fd00062328155294a0084c308851109e1e4c94692af000209120aac021243601242b181732d7e57b49048193223e0c9c8b9414981e60084005807f01a600640a481359fb642448608563026905260798021001601fc018801908ca05240aa904d2d3221443f4810a82ab119401085632bda0a1c87a414988ca0084029815b294a052480a904d2072400c1ec8503146240920a4c021029205848cc804902a90586b39840b0131055623280210ac60a1cb5f81932275052614391aa81e7034c863807f01b2002c018814920a6036406980f302aa48540e5842b22210556086801923b60124557879f0f264d54b37831f21c9052603f80d9001600c400c94a50292411482b9005155e140c3d3884d204d052603f800b0062529406c80d301e604348e791db00922abc3cf87932cde45e209dc70f24b5022e211842d11bd01fe06c8149001604ec03f808b01a6008482590bf08ca158cb4c95ed10a244743c9859d2c42483a0a4c0d9001604ec03f80d30042412c85f8287235104ee03f923901b201fc09d813f849a415209dc07f2366415402380d304a901fe06c807e8233431c4a991e880ff002c37281190042022c20e80d302d204ec005873702aa16740a4816100fe1bfc36786d1027e27c451e82f305e214e414a818702da1dca0b0c41d02d207ca0a4c0d30e6e067c20e8de902d22f541a9802107c601f470981491c1e358c0f2820f120236920aac00b0e6e4c6a0a4c41513c504660058737011604ec06981490356062c2ce841d02d204640aa8d5903e65754bad8dd1038a28f41978d1b05e605820aac1551fba411410b905082ab05f41049122823306ac0c5800b0e6e022c0b4841d0276034c0a481f300fe1bfc366859d02aa04fc51e8805065e046429c959905e60bc49fa857912720a542f1808d114a1dcc3cd874d26aa0b8a0f9c73709f212f437f86cb03e6188a0d5c6e50015062e0a48e030276022c069859d083a002c02b8737042605540c5819f827e376c03f8a1f13e2349c17982f105420a546c1418b82d25c8c0b384f71c2613543a58ddb0796179a0aac737047e05f44014149801604ec045873724161b9c07a815482770364005818b011610740698149004204ec2328fda8317022c20e80d30292002c0c580212122119409d418b808e62e20bec10726aa12b43cc95e5154a15e49c0414981161074101808b01a605a41f1807d082e05240be8c77033208020bec00b0dca034c13b8a01182a066428b9045204e05942358fdc829321043de807d029209dc5cc408b81b2022a074d5ab1d35022e074808b05a504d6231951c811703a4045813482f3119405b80210601022e045812901d25b2401081791fb5022e0748129004242f4232808a82f362a4812410783321b949aa89f70f2e10b4bbb40e981b2180c083905301d2002c372818b02f24d54022879715fe4aec8e7842d04c505e60c5910082ab1c243198c8c81d303a4a52800b02aa401481d90450a060f64372846b204e0596a34815d91364bba0aac0e902ba002ca5286e502aa458c90a850303263054646838106490556a52804912b2523458b87990f221fdc946815503420034a33916c82ab15e40aa81692e7207541de83cb05520904aed970482bb5294005920b0dce002c39b87090c323232083d055244648e4024825281d3002c07480b702d205743728165020e066482941078e6e2de4646817918c612cc08387e1243e624481d417992fa1a34bba4165a2463fcc16c911082bb415491192552b5a14a489340e981d2002c0ae816902ae014c07c835308b602dc39b807d02ca1b7c12f86ff0cc61aec21986cb0da2238c23f860902f206ac0cf817d05a200cc1fe821d143e07ceaea8054833f1b7c0cf811f095a07cc0c9903b0d025bac80b41f3a2ee458c89e857f1141067e39b838306fe35020bccb79191e311c0a4839f0f66204c52c8a5d0e2e2944435416581f20d4c0b4807d02ca07940be82d1005a04040bc81ab0dca2f546d2814906261ed448782c082f32de46468c3518da19ec0bc41658b3205940d586e5033e383a0d5d79120a9) (q (ReplayFast.packedGroup 6 0x3f408293e108160d34256859108aa008415197b9021639448238ff127361a2c09386df2c5e40d2085d3e10816008424494a310a21e4c9aa90fe8213120400c8021249203f408293e108160d3401097b909b6412423180210912528c428884f0f264a34951936502da525484e410589020064010924901ff000c010825123bd03f60278021090240e407e91990032486c231886f308d03f624080190042486c12891cc81eb142c1f640f39f5e03c60868f8c81d70f14b0e404f89024bec02780eb315203c47ca404f809e3f3c078c0eb2aa65724021841307d6019c232809d009e1204094802105a65f6cc5494cd0af65a5417e830309120a0c127884f10b24a34937812b01e204ac25996711cee0baa078c141095a010c1ec80f92aae0474070877f0f52052a075c04f090204a416340d98dda2124b7f404f809e02860108fb4813f5d647ca404f813e033c027809f0042104c2408019218250348d5967523c5013e04f80cf0042010c20985d907b2118cacb8e75009e5c7c4288857115a028484e409f804203ac20984810032413423180432e3e12cc7f8959710a21fa40278579109e027c81a863d0215027e04f8ff10fd252948019747204902863f4961f0cfa02842e280d9093a203206cc7e901420a04b5180d881d70084240801901d64922077c22f0f9503ae20980431c41036606c85c1101a185430986c50ad2210a06cc69b0d3a185a065c8392a1102f635180f0813f03f4823409980c656049a884db07ed024e22a85d1273615b201dc641007501ce2e2984a80d70d2c36c80ca80af45bc8ef80152409003e97295a6801b41d4a5290868013181437d81488003000404f800c8003000403586410292003c004809300ae0f5c37d83d11c8e05a420e852b2e4603fc2f6871b00e5015e049800d000201ac320800f10520f5c069802100ae05a420e80ef0aba490c8d280992175024e0078001017a01ae06980f5001a01ac00c80010292003c004802101b2391c079810501260c3c08480eb2481042601093630f262144af581ee81eb003c004859d00d7034c000800f0292003400c810908f21c7c9a7802101b203d40b69247001a008403582db217901ae00680af0f2621443cc8aa5001e015c035848b084610940f4406b801a008400c80af0f2e4aec3ca87af0f224a2c3cc8aa5001e0004004814908f21c7c07a934f06a601f40e0806b227643d4022810e80d70084023806b22350426049802101b20c4408481f1248104262ae80ef80425474af690f4801b48dc06c905301a60032074d469276901ce3b49567071d0036000800f01de0f5c32080d30002052400680e900e503ce02b8169083a5c8c27f81c52fee03ca039d253218e4d3c00c81bf05ba01ca074c00d001200040a480e9022214c4566846700320f6c08490c920e64d5411287908213006423380a9027e04248a5885b04650446004800f0002391c0824109a90a08ac9dd410587a2015c0b4841d2e461e1c0da81b92db603ce24986b702cd03a6054873702d208c2006c009000205241e8815b01d203cc0ea81a1218e11ac00640f582b6107425f8b7d15e20cf429c8a950d6e4cdca7c863481e70ca492940e9801e14c4188400da18e00348bc400981a6002205fc6ed02c902f6a168640817329c4b8040758f4e5d22004c0750012027a03ac60f0013003c20e81690002052402b8e4700ea0084004801907ae14aca1582bf0bda17a405c90a9241205848c940b9ac4206743cc87f7091e05a4b9183bd159206b2004c0750002391c00781491e66190405c80bf017a03a4079920f0aba002205ec0a9004210740b49723269e13fc4e481a12fee02bc082879100ca4a3494580bd2106551483840f381d2008412480eb8aba57b488e40bf8002003c0a480750c8202e4054802100fa09ec05f80e9269e27240578c130f321e443ca8797154a4a2c3d792bb01d642a4878910b241e455cc24817e81d700840fb924681d3008490681f7248102fe03a802105a6092490240b996fa156c07a963080eb003c054841d00ae482c03a801907ae14acc66942b0af212b4319819680eb003c00081490c8201d405c80a90c6604d492940b9801e02a400081490c8201d4319920b001e13f492c80af0f2e4aec3cc8aa506f2070414e4075815210740b4972300ae391c9bc84bf16fa10c421a8a952d3a1d5c35b8619015e1e643c88aa500ea58b424981230ab501d694684bf152a15e420e84f126f210dc21c84311e66015c0fc810100ea045c49c80650c6a09f408480bf25364322059d02b206e416c0099008813f0364155403581c6027c088817703ce02e43bf400f81b2034c08c800f05ea04640078021215a02cc0078119004200d490d40b38232003c01090ad0232003c00c81792459014e518902a801f003c029407f827602b2007c119001e0064163802124925d648ef400f8232008485e80010c82052408c800f00fe0d4c2328049004201f407480ad0516612488d87910f2a1e5c91f819909664a2c3d792bb269e01aa03fc46500920084074976501661af2035c10f22dd003e007805385560462007c0530232006400740538232008403590bd0092056c02980011c8e119403f80eb03d60b440a4802d0066047c1e884ad03aa5c7c20585392e465fdcb6d83b107121d74121407f8b3203cc169406b80fe) (ReplayFast.packedGroup 6 0x492a0eec1a307620e7c06d8479006a41220d2c40f01b641220d1c39f0762052c23c8034828b1b9409a41438b7e0dcc5894035881e4ef441588372a5e131c2358401106a1e3c41887b10086019c04e83d9046e4a2c94684b30a625714a339293170654340a180e709f606940d18223028a038c0c785bf0b7600d43ed81dd2741050ea339293282a050ca8643b1876244b41d8839f00ce0e6c88243b1873e0ee41d893cd081e48fa1d8c3b90762036c82d43b9a9fe0ec406d839f00ce015a1d8c3b103fd0ece2df827f25de226c94692bf2ab62c4c0d0976287630e7c0338374875f036c7fa43ada6e605ca1cfc3a51f560e941cf8fb512c23e521d5c4752b8a102c1b443a988164fba1d3d40f07ca4e021d2c0dd00010da623a97e7086a10dc037846b251a20dca339293034209f41b4439f8732037406d8f36809f11bc02743998002062a1cbc0db01ba3cea1cac1092cea05a21c7d37302d10e36716816887174a34bee8168870f198c36597f0870b006423a8451062617340974381860e5fc2097c7f1025e0352173c2e70fd50dfebec95ee86fb09b4b7b41819c6e0adc0c043798dda0ce4625436782c200041b34375873605ca0c6c18d040d0dce5af92ee86e349340e692f486cf0444beb817e86c711bc00a43618f320d7e3be8aa51f364a6c13f94cf0af24c9c7c44171a57e4a3413f8b4302e2556a1aec46b07b6027440485b727dd0d66000822c86770cecbf3435592a64762102d1d3040a48a21a6c04305a25bf41fe84ad0282425a03ac63b08ea1c7c03a42df803211d418985cd069a0b7c13682fc869b1fc409794c883eb019c125929103e90d26105817e868b065c0e597d703710d0e21b877a868348fc82d895323e10cfe7278e5126a10cf6241833b886e18ec38f88bd26da324a0c8c433032101d656a972d088e20f403a8556824b175409243358bae0fda199c79f255d03d623980f480bb03b40c1805d2cd10a36238828d31865d4a039c00300e63e52197c50d0a1e57bca594329a6a24c9a193c00104550bae1758002864b0464b0f8176817302e49b24301860201147af41a9968605fa0cdc067073605e2025c39b021d00d6025803481331a9c04c40ab833602aa0c8c063035101ce238807282eb06440ba41398a0e04e217ec2fd29950406016810086474ac400c431f8e02006218dc2fd08890c4e31c80188157013405543119e564fa41b9430f88661bfa164c50f0635049e59493551eb101fe09382c900fe09320f1c19303c50c269b2811086071c3c7c743019c4e38ac03f8fac85fb114400c42f58082019c12593e485d7587c0b940138382004c11f415da90e0572010c0210c310b8e010863285bb008427542db80422b3216cc0210e990b4e01095b0859f0084c1c42c9804238c2163c0211c650b06010925e857f008492d42b980423c02159c0211ca50abe01090568557008482a42a980423ba2151c0211dcd0a7e0108e7c853b008475d429580423c2a145c0211d510a1e010900484f7008481342638042416212ec02122490956010856484a7008492c424d80423f02124c021236509160109238847f00848f5423380424952118c021224d08b60108fbc845700847d342258042488a10bc02124290856010921e84270084913421180424882107c021222108260108eda840f008488042038042448a100c021225107ee0108f6083f300847f941f7804244aa0f9c0211cf507c6010922483df00847e141e98042498a0f3c02122f1078e0109162839f008487241cb8042452a0e0c02122f506fe010917c8373008489e41ad80423a5a0d5c02122ed067e0108f74832f00848b6418b80423efa0c3c0211dfd05fe0108f9082fb00848ed41798042473a0bbc02123cd05ce01091e882db00848f74169804247b20b3c0212475058e010911882c300847d8415b8042468a0a5c021246d04fe0109044826b008491e4127804238d2091c0212335046601091ae822f00848db411180423e02087c0212311042e01090f6821300848da410580423aaa07fc021207503f6010905281b3008486340c584da552a050c6c70421014699a80508043008424080008043008405040518aae155428380fc809f3cac13f8207253500860278021242e0314028803d01b2008485e984923bd03f6284809880a3014415540d9818a0144010904916521e4c42887950f1a1e643fb803d1de63bdcc5c95eb249648fc23d80d90e3e031c0e1939d29324cd4223850701325c6c152827d0c6a5d1400d806500f2021449c93b081b3013c01080c500a24124594879310a257ac91f847b007a62e49258799154a3bcc77b85d90902190492480fd2bc25bfc13e92050dbe0f443b581c30ede1c8c35b87ca80af0e6c8154051809e008490b80d908ca014401080c5020a0bb490280ff0ac61574925923f269e015a082c0d900421194033971b2c2e477a06cc021019e42f2028c04f0042485c067810500a20bb401080c51de242f406c9204820b0084082971b2c3642f2082c021218246ac03384650496585c8f140ff818a122c428886d14da0aba07ece431d8a2ca43cc8aa52dfe19dc45687f700425c34152824730ba575a062c0211f6a008492380210902006492480c5281a03fa062c4810032008407e8105069a12b408488290216490c2ae80c48217120400c81091052))) (q (ReplayFast.packedGroup 6 0x3f4c7e38aa525760e9a03dc40f1f9d01d601183130026182400092a1005a094a01bd3d1032616ba016c06f08d601241ec809d015a55243bb83a30f2219f42bd8283106e08dc200958f2a6e126c4558087111e2bfc40486c11131008e0119217004601ec01b85cd003211d4009831f08164fbc3c8802d063601d401e814680eb0c6c2e582ac805b00dc00c84750b9a004c03d8023063e102c9f78791006a01d4a618f7f028658847ce4023806e006423a85cd016e008c17d86690b620ffa011c08300f600dc2e6801908ea547c2288013006a02dc0af831f0816008cb8980b500be002c4ac95490f2a12b44178b710af217f41c3802d0dee19ac1b2871f012216ac3f589ad0eda1384a4c402d870e0c1c41387032fe20484341802d09e6151c1f640b59f6a18340014023806e0c7c205803502be020c009807b004602d435f923f01923ed477a95a8816b006422885cd0df63a242fe4023863e102c0548035016a035401180c281ab006423a84510b9a029cb4f812f01aa0e042fe40c3803211d422885cd11ae55a425685790bfa0e1c33a40b5ad0a023600c84510b9a0b7c191970f0bf9020e01b8013063e102c00c84750b9a529a03dc03701ba006201bc037242e004c01b83a500f63eb401e895b23a901ee00980cd006f004c01a83a500f600dc15d9246806f020c07c8ef51de23ed40338b290f321e443ca8797154a4a343c692bb011a52948b78503032602d4aa4803721f22b0c2569731227248142128ae4816b019c205833b2efe1b94059d6cd270102367da8b290f2248fc12c91de810711d405489590f224a3441b82c528ce020c1ae958f0a7a0d02041c1a10816103c24c8fc7086a069c97a8f7680f7004c054828e80eb5f04594405793ea23341258f9e805f02dc235802e802701d4009805701ba036c03d8313063e102c25a80831e6e010ca868789058a4122041c0b5002501ee009807501ba036c79b903f01ba12d4ab5955d023901d600980750c760c4c01a8057294a037406d8083209211acab5807b20ca40b40d8920e8107004c01a805701ba036c23a8f37207e057c0f580e12e6212b4ab581e5013a0f64021904908d6103c9d083e9105620d441b878f2a5e6144263822708d620dc200928d05624a4ca3380832a1a039c13083a102560c740a8407580ae004c2a68035294a037406d8475011a0c7c205800b016601d4021903e80eb036c06e94a5063e102c0599049063e102c22885cd01b611d40af82c5024a01d43c4950d0482076c2fe938f104e5652059cf2d1e623ca47958195058a01d419c881b06d63cf2005c05f04da0b4431e957705fa2834005408d806a004c02b80db207e529406d808d209211ac82f807b80f640da046c0dd01b65cc42568f372092010c207820507d101ee061900880af004c06e80db08ea015c03d84b5011a410479790130b9a0c4c18f804108165434b3d9038811b01ec00980dd01b612d423a808d0b9a0c4c18f840b1e6e010ca86878910424122046c01301b6015c82f407b806a015c00980dd01b611d411184510286057c05b80b300be029c03d83130b9a547c02f80ed2d3e0234bca940700d60cbc16694651c6e59a40fe97c70b5606d4bb641438c7a57ec16f40578026037406d8f3700ce015c82d411d86ee4122061c01520550236a8f828528822accc674013802603f400c8253011a04f401a94a502e6079c00a846b02950236108801904a6023401a8001294a006416e859904b65c1468b8bfd0a420d240a7882b03ce05c40b940bf821e056c2359372811b00d40af8157003202dcb07826b2a4207ac21a843700660c34be9892d148a0232009c01906c6004c112821503360c9a009c1ed018604f400c80bf002608ca05fc13d07b2000437680bf023a06ac0bb833902850476237806705b60eb2061c01904a600d40f680590002057c10e820b095a0474070817305b60f6406180670086012c2bf938a818708b40cf846f034e030a10ec03503da0f6402c800102be09ac16895212e6207ac12084ad006608742bc8369029e20ac946837302ee562c0e543738b7e625c0ff4369a86605fa0f6c01904a607b41ec813d000200d407680bf02e61bb41d940bf845a05fc23784fd017d07b601a805902be5e5415e9533095a000400c8357041608cc1268249047e11bc125804303b25f743ee81ec84170d24033804b041605ca025c04b02310d261a4811086c700041474355845a067c126836302fd0c562bc824106290cf694b8014840b0b1441541dd87b24d62061c5bf04fe4dc49b4879f0185068e217817e806b068c01a801901b60c7c20582052226068c01a801908ea0c4c2e681dc840b40fc0d1c205034600d418f840b003211d418985cd294e446a102c1a3006a0ebc00c41a3840a068c01a4205806a006406d831f0816412400c84750626173424341a3a31a0c7a01fc8d708160c7a01ac035245a00d4889839f0346081401a8211242e00fc0568791058a18ec8e985bf13ee0d52162c47907560da422383a8840b00d410281a283bb485c9f782c48347068c01a80b48347084401ac0352262068c01a839f03ba4f34111c0db20bd077620792468347094c01ac1a3006a0e7c1d7911b008611ac20780ad1cfe3a0c2cd41a384ba00d60ee83b103460e7c23c806709664d549e680350f22102c946833d020e) (q (ReplayFast.packedGroup 6 0x1f1c0d081d5077a5872079c00f2492021c033807f08de03a406f800f1e3603cc07a840f01f23a7cad4815f1d7214cc18a845c81f3103c78d89611d8e56a41ab819d239503d605b899b11c103ce91793d112c24642074c087001e00f4033822124cd039e01e966f0f2a1e343c8928d002611ac5c191392ebd037e00780d500c20afa06ac013226503364ad9106808b01140cc93c28187106403d40bf889e1064bf340b58d3a1a7c20482a8816712dca0e40a3801e0afa03fc00f24cd004e009807e811701f49f0825b001e02dc2a984d10532024c9f382892e36269a00fc44f2fce391c01a8473014e54b428580f509a21354ad986d300f6022c00f81828117113c19a407f801e4924022895b001e47e203dc063065212dc3d64073a90a4542009c01330064d52009c39901ba01fc039801301e501ce03d8399001e61fc0398fd080f7022c022800f00f5022e05180dd0115028e05180dd01664d52051c07f01f203741808419014502ce3c8928d155e3eda051c0f900fe0c042dc84710332011405888d30f321e542bc88ad0f5e626430884ad2d3604ea045c045015a1e44946800f1f724ea47cc4087801e3f4203fc07f2eb20e941814083af9a2aba03fc07f07c6004c06e82be80ff0f8c0098fd080f7000403f81ee80eb0674c3c405b858208fc0e0817b0489013e05892bd068d011e0cc8193039d00be057802f0f3100de0be93c102b500be1408aa50fee1df4a2682a5114e15e4b84402d814a08e200bc1b902b6140c426400585024cbc00293e2802b00f423684fd27d602b400b93be801f004c0078419063e005401680db01ba018401780371f9d00be13b825b1fee12d479c901d205a268c033961303ea023c3f9402d8026003c030802b08320c7c00a80630f5a12b401680dd005e00de5948791251a1614923402f9ece3f547cb93550332011413f87990f2e022c3fb92bb2a16170c153402d8026003c20c801501b60c7c82f40158026003c00a80dd083200bc12d8475006a113c24c8e47063e00ac030802d00ea1e643c88aa50fee011c0278579250a62641fb84b7097a00748f0830f0b6a4e642bb861b05aa5c6cb09803723c9013e2f185dd0dca16fc8fd4047954a0d7c37292ef1f2900b6007801308ea036c20c802f063e09dc06e825b089e126401584b5005900d6b9181cd2e7100be009800f083200ac06e8475089e12649938579002a391c2c980630f5a12dc02d802f008e019c5948035291e1e643c8827d084a16dc2df8aa5251a20dcab0926f0bc60ca40d086e50e4a4d748f240478b9602bc3cc8aa527020d7a017c00f01ba004c20c847501b6113c24c8e47002a00ac993857920c61b9403187ad096e178c44d928d005e16d4194833f2752392a017c29b04be4ca45044015805e00540078013089e11d420c849901b60c7c06e802b00c209dc02384ad00ea1e643cb804f0fee4aec01e807b2e36584c8fd407b8dca041ca0798b7220501d6a618126809f1e643cb835f2576041ca078f62808f1064c4c92e31362304201ad48f084a2382017c013001e1064030802b01ba11d42278499002a00bc03187ad096e4c9c2c585930af2391c05b8b29291e1e643c884250b6e16fc552928d10ca178c937866b0dca1bb40d091f524260b24ac59152805f018c3d684ad264e15e40179355020e0d82017c0351ec50056007801308ea036c20c831f01ba00ac00a825b096a00ba01bc6e51a5634b468f81030e863422017c44f0832126413b802d934233a401684bd20c61b941878cec805b626467392e30a3e26c467640158026003c01580dd0832036c03187ad264e15e400a84ad005a40a44509030805b019c1cd905a802b013c79a400f8032094c0078015027a01d405480210002079c0168b290f321e443be928b067a05ca016c1610a060f6c23581a2802b00040078075002a079c0c98503005e04440b0817f008e00da00ac02d002a003c0c98503005f00f40a5803702e500b60098269002a000400781fb0326140c0228161006e05fa00ac07503cd003e00c8013000203f422b8015097e057c9a982cb1542047c99482dd17ee0e0c007401580020054017802d0a060d9c03380bf02964dbc0b94015802a03f400980a308ae16d423c807500320bb409e82cf03220d3c0f3837902e5005600980fd002a12fc0af82cb15e2047c080807b2c6213ca03dc01308ae005400084bf02be0b2c16e8aa126a64ca408f838317ed00560008015005e00b40ff818f01c6216cc438160805f01d41a240158026000403a801905da04f40f38355005e00540c6817680eb02dc03a80a90002037a03ac013003201d423c8eed0376142ca96855709a21c9400080fd08ae2a8402d809910020b7412d8275097a0dec5fb40758296006412981ff00de0dd202dc4790a162b4420f403787b611ac074403591423daa016c163040e5f5c08540238f4e0772009c02d242e004c016802306260334916402d80460c4c009802d006a18ec923804924961b94c5b91de806b052c016c02300ea00d4009805b294a0c4c06e863b0c1200b403d8fcf006e4602016c035294a004c3048049005a02b420787990f2e3f4c7bb85cb154a4aec37285030165016e18980dd0c761824041807b00de012478c8f1524ca3f3cad4822127a206748c0805b0005020e06e8049005a02b420787990f2e) (ReplayFast.packedGroup 6 0xd41888f30806b0f642388013013a4d943cf97a91019008e009905a80230d8c026802300e204f401a8011000201ec1ab804b00ce0442011c0350022000402680a300de008ca0694b105120164238815f15d21044178805d034203043cf87e9011d008e0518471013a08fc1268ae90b8a4d940118224806b00ec01a80a3009a01be1198359281a4d949438324806b00ec0518471006a05dc16d835900ce4dca01dc0a308e213f403f879f00de00ec0e0945f039500ee007806f0a62028c03f87a310ee11c40d38087007501be051806f00ff0a249b294090002067a037c0a3002252c409e85310512003c05b879f0f821fa403781a7032a19c407094b100b2057ca0693fb05322a445ec406fa81a06e49af81ca802301fc12980010022019c03781608023028c957879f0fd20004008813d281a00d419280890222043c066808281131fa43ef808901464d7c0bf820704960334055817880ff004409e80718002028cb80889b251a4d945578160802301fc03880a30512004411881c1006a2cdc119401180fe09c4a068aa1006a0b6c008407f80e2028c238809d0002027c138940d00fe024c5508203040e083c04185c50fda077204fc0a308e2027411f824d006a17149b282330f4e09440ee824905da0892049c0a308e209c4a06807f1542004421484fd06b204640bb80670b9d004600080a308e2024c3cf830926ca4abc0bf80111461024e05187e9064a023e041810f311e05fa041c0a308e202742e2961f0612008c091407180e201ee051988f03ca00041b34071800201c4088803500ce012a038c00104d60bb401a80a300e201ec041819b045501c60518289001e02dc27e807102ee14740ae408387b2028c2dc828908e206dc03d82f702fd01ee11681b7042901c614c8c0680b7103c1f5404d806a01c41b14035874a01c401a800f00b607bc0b0806f00f607ec19981ef05121fa4026819f10020cdc04181a90499020ea0681111d0e05fa026c7c1011221b402684b30a06038c0c7931527d206f203dc071074a003c01a805b02c201bc0f794a5033e140c19993e902fd016e1ec807b010611c49b2879f00b6103c0b194a5032e14042e2817c80b7019c041847126ca1e8441d80b50f3e20b43f4828900860f64c5383eb07d212c4257808f00b652940f982071002170419b826680b74d943cf805b02c6081c0e7850327d1016e021879d04824d943cf882d07d615e4536834d281a04f4b80805a811f042c14594a50b8214040dc40838402059ca52846b081e0e540df850300ce50341c782c080f701ec0b3846b081e4ef41c5882a80f7019c1ec847105124d943cf87a50f4220b445693bd081e01ec0ad82f50496023c0be407b94da0f64a0689090b724cfc99085010e1604f40cb809f2c1d01c606d8083006a01c4021800f0a62004c03d879f0f4220b43c6883b20920694ac78b830f3a0fa49de812d049e217a045c01320c1020e009800f20c101c606e80131e6d00d60078013010602e406e80db2ad6007c01a8f31072e3ca41ed846b0a064abc3d380711e7261fc25a96171e5500d605c80db006a004c007906104a240aa03dc0130d5d00d600780830172007c20c80db0026037405f956b006a113c030847300f6022c0d081c5039a074404980a70a9e02cc3d6989909f20074031868510fa0fb2059c00f002602dc26e8299029a391c2278061001e004c05d879f0f8202ccc3f80c30cc618fc3b486f30866272449f40b39ff64e247f440a7801e004c05b84f70aa21d5c14c8a65092e0a6c3e987f9127d024e25b84d109e101ee05f8e470832142403d408b883200d4239800f0aae022c05f8e47083218fc38d807b80f6000a045c0bf1c8e106401a80db08e6003c009987f0116407a00fc0bf1c8e106401a844f08e6029c28581bb01660fb4049801e8173020c009839901fa035405180df05da02e409e40df8146623c00140d5801e004c06a82af0582059c06f940d0211037e009838d055d03561b18253019b4d943cf87e9154209bc175409f83764cd2041c083002640fa041c0db042101fe55b93f480e70b4440385330b0257ba009c09f074a004c7b280cd074a01cca5283a51f6a0e9403f85cb010503360668061074a3eaa066c01304ba0e94066817f021a01fa066c03d00fe0e940399365021a1e7c3c9966f294a072a057c0af25065bfa04fc03d126601fe007807f074a3f4203fc09f0146004c03f922e813f00f4009809f019a447a04fd249007a0e94039895b013e52948a8409f9e363c7c073407f80c244ca039c07f007a019c6eb8072810f13f4a98407f80fe05fc009807f03f608b4039809f034e067c5748086813f0a34126801303f6508408897b9010f5d64115407f80fe027c039407f80fe01cc03080f080ff004c7b24073801e035400782bf001e03a403f846f01e6021c0399184810f021c00780df01d201fc07980f5007a03b4056815f09fa11bc3cc87910fee1f8c94687c7034207541de80f92c3a470a07cc15f07b251a402b919081db021c00780df01d201fc07980f5165203b40af9491059a58ec1ab969f00be029c03387910f2a4a343c6882f0f8e2d2c0d0840b25ea0754b91843d086a06041ea849903c21d8c12140f5807a13f4919916b02be03d48d0805f06ae34e490084ad033a246a07ac15f16521e643c887f7251a)))) (q (q (ReplayFast.packedGroup 6 0x34c23d8039086a4cd4b16871b00ba003c14b405d83865ce41088129027200e499a871b2bde5d1421a81c3266a1c6c23d962d00024b24b46915f04da0d2ca7940398012000406782110252135409c974503865ce4069847b014a03a401c850b07da58b49ff86b301f601aca794039801e0a5c1db85b3012219ac35986f702a9003eaf780a5045e08ec0ef80910cd61acc37b805d01f61a5c01c8021041a003a004c1c32e72034c23d952d0aa6155421a84fb0a12141c391800900ce560403b80cf2e8a035c05e805f00664a8421084ef2e7e316205ec1c308f6034cb9c8553086a155439180092a5a13ec03385070a12560403b80d72e8a029405e830505e608d407b815f0b3d02f600081c308f65ce42a985550e46002427d806700ee0a5cba24077804e006c03c8077005a01b6a568ac480cf000406980d703160a5406782a305660f6c01dc46927d60a72017c0a5019e10ec159806300be0a8c10480f9053d00260e1847b0aa6141c052802f0012197421d806300be1312004c001038600bc06b80d32e8a033c23d85530a0e142421a8a9d2a5a5ce401d800929d608449a893992e9e5c2a004c26d2bde002201dc13d00760abc033827a8077062c010847b007a04f4058879125161e643be817300da079a017c1c308f6154c21a85550e46033c03b80790036141c2848a9d2a5a5ce400080d301ae02f401d8033005e09b41bf8008805f031c15a829505660a740178f06818f0f4418594ad0d6e13dc0689761084216cc37983ef2e1502f60e185550e4611eca9680012e72033c06b807700f204f405e8295035a0acc002829c817b2b84a5698bc8003033c0e180d70002009cb468173017a035c0638033000204640a781e6826f09dc16e825b0289031e05e8001004e2bd205ec0d70032011e09482108067011c16c400181ae0064094821103865ce4063813901ae0064ba282910392033c3048531028e52b401980bd26a20002019c14703865ce406381392e8a0a4401993510ae502f629881c30c12033c06b80192e72051c0e49745052252b400080c702a2034c052803902ae09e413480bd086a111c28583fb026e4e642aa86272e1502f60e1973908f6599c0a640338a62070c30480cf01ae0064b9c814703925d1414894ad000204e4063815104fa11ec052803303ae07849cc866b2aca10d499a9667017a1cec36f825302e616fc13292bf2975055e2d2821882a30064304853100c6000613b8000829f00640638147029e04f413c834f0672302a0a7c07700f2070cb9c814d865a62f20a3c0a30571046603b801b004e070cb9c847b02d6046415c802c82331cac377933509c6618a000c00105ba096c64b8ce9171204ac0a3825510f629643e6871502220464677839d02de338c1c888f4828f1cdc0a2c14919d504b60a282448177035c04940a381ae01ba041c083017604b437280610f321e5c0518aa5257606644fb8103885a040a0a1c419011d04ee06e813b011e024c015809d01e602aa09dc0dd00e101ee06080f1067a02e2038d3cd0126030c038807b01562ca4a01815f1e4a1e643c887952a9215e42be857b2e0a09041278247103e4a2c3c684ad0a3e144c29084af00be56545c18d392e620af407880c106de0db407283bf043d04be00a80b8825b037405d8061024f4d54051412581ba024a079c5b9013600f407941038a5a59dc2f140f9881e4f32079c3e1165103a623d85808013002430040e1819e036206fc0c3277a023a06cc0db009903569c1897d0bf902ce26084b92bde4ff433585fd04da0c1a03fc1930332067408d8049086a0374056807f0f3203d407080a306e2027cb7780d880ff046c59487990fc6064c0cc819d00fe02cc07480f902be0d5c02b80de80ff2ca43cc8aa50332067424a84350b7e01fc081812302be4dd497a94412d3e0b0c909407f82362ca43cc87910326066421a807f01e20dc4061407f8efa1f8c0c981990136035403f96cb01e50356b7780d480ff16fc21a9441294a0cdca8881d900fe59e4045411b889e023a007d2a102350036007800c8063003c0184123801e1632090c00f2b09047e0078f50823b003c7a94119801e06ba088c00f0365043600790be8217003c83b4103801e41b2080c00f218103e6007907c81eb003c7a040f3801e41ea078c00f210d03b60078e6a81d3003c84c40e7801e3d2a070c00f1e8d037e007908a81b3003c7a140d5801e41a2066c00f2111030e00790748183003c85540bb801e3d2205cc00f214502de007909c8167003c83540ab801e42f2053c00f21b1028e0078f3e813f003c7a2409d801e4352049c00f1e9d023e00790b08117003c8484089801e436a043c00f2149020e0078f5480ff003c84a407b801e39a2038c00f1cc901be0078e6680db4f8ca1d817480cf04fc0bd828680bb196c2d682d701ed016638582bf0296000c0b9846900d9014e36d963e809b003c06c404b8f262ca407e403b83864cca01ac00f21ad008e0078fe08027003c8694011a19e003e00780db0021003e00880dd001e00d4009905e801f004c0079061009a008c27e8471002655ac01d9373204900ee009956b004613f404e8869066500d60078013006a013482d4035802200ecc3f8013006a40fa01dc3a509fa022c2388013016e0a2412d84b5053226a40298002806b0e9427e808b0026) (q (ReplayFast.packedGroup 6 0x20bc3c8803d013611a4b6c936a8037006c140817d27a2043a00dc615054a11a4125815a802f03242e28016801f00a400785c502f2003c2e2802901a6062c5948001001200cc064801782fa10943ca882f0f2220dc01e806900b64f449b580b52f3d003e069818b16521e64456800900421c2c00780410269003e010870b0052034c0c5809b165200bc1ec8795105e1e6443a88ad0f2200f400784691e4a4dac40486150542144c3a7400f8386008438580090002515c01480d3031600cc594802f0f2e4aec3cc88ad0fee04e4351800f08f600dcb3380170e52006cba2827d0c2a616415282a7084604f412583bd030a056c0cb837d03264ad40b1401b8f2e4aec3cc87f7004e006c03c802d031252b40cb81930a0614b425684b302c62d8ca8d815b01d604f200bcb290f36515c351872f2d5a009c00d8189032e05f40c9828104a2265c00b87c5027a57bc12080c4806f034c0c58001001200a401980210d46003c27d850b032e064c29684b302fa00dc0b189970d9218f409e402f842e1e644568469005d00ce0948225042607c407f86e50b725dca014c009000211ec01080290da6029428493e70c861b2c06780d303161c2c0e180330072098c15580470dca0b2498c4039807a02b43cc8aa5115a00e4160803b047d00e601c81e9008305b401dc4690b0500e63729779316e05a2019c13f025a09140be803d316d00a60008021019e04e4069818b00121a8c00781c308f6029439782ff2d5a006c0148033007610d422a8113008200e2023c3db055e0a1c13182ab04f611a428186e502c900e626382ff0b6615dc9cc803907f101069a88136807716cc01d93510ffa04da01dc04b07f500ce21b8a9d01320b7401983f709b60fea019c4370ae2025402083f4805f160c0bc40218012052400082bf01a6008416e802e8043033c010939d0a12070c2aa8139266a003c04c8009006600ec010939d0a12070c2aa8139266a003c04c81e5088e5ce4069818b00121b2406a85fd0c0208441368703104e1a0c04b81d300aa04d413180f903ed00ee010939d0a12070c2aa8139266a003c04c84472e72002423d815f00661b2405980730cea17f2019c12901fe084c11286e5015d00869ce85090386155409c9335001e02640e3973908f6033c010803302be01cc09481e301fd00be0e3803b005e0bfc023815f019e00ca023c1c30aaa13540e39739001e62f4067832d004100be01d80470386155426a802f038e4e74b9c800f08f614c43e58053019e0084019835302be2e546528d291a0a04ac0504047838e05acc5e80cf079e0082017c1c32e72003c069847b2ff600bc0b5832b317900ee0e1855509aa5ce4069800f001211ec60097fb005e0cc419580cf00aa098c08b93c102d9003e05182d300cd002601d800f056e0ad400480cf04e609dc1e886fb071100ee00782ef05f60024069825705f2000414b80d7052a0b1c08297ed053900be077830a801f003c01784dd09aa137c06b800903865ce439b800101a614c416e825b007609f4ba280790b662b8402382551942347468c8b9107421a6419082290256061cc4e404790fe21ec46187cd00a2011c172812b0d622e5a028cb7f193a329c18c86b0808f0e84088402f81ae002439b80d3038614c4017804705ba096c21092a11a1e327c6868d0b04aa21fc43d88c30f9a561c17082e50221011e06b80090386000402380592669010620580410295011e06b800901a600bc16e80470816033c0a5818b008301a4001804101fa0214940878a808f13e4add83f3028215e40c580fd15da000a017c00f01ae00240e197390e6e034c23d853109c21adc27282dd04b6033c02392a100a258b421a83f500363924017405185ba11ec3e5827d005d011e64f8b8f1a1a342c095825510fe21ec3db87cd29b2044467e82e1131e559a007c00f03861554391847b0aa6142400080d7153a5ce406980472e8a1f2c014807900da1adc27b85b308420fbc025c5772731011e13e803b819e035c069800905ba00be00192c701f9003e00080d703861554391847b0aa61424a9680092e721cdc069853102be05ac3e583512592033c0e9803305ba2fd45fd8bf317f22f5c12a8393026221ec3e681108013035c023804b001e002426f803b093e070cb9c800101a611ec06784d5031600bc02886f10cd60244c5e83cd07a61a943e54051800200ec0678009001e127c02584dd01a6062c01784d503865ce423d80510eca1dbc149871b07a619ac3e586a501210146004800f0076012c24f84c503865ce400080cf01a6062c017847b09be017c26a98bd079a0f4c3ad87450f9600b49ce92c9022a1b2410d404b801e002426f80cf0982012c069803b254212b407e88d70421012e019831705c5011e023803b801e002400084bd093e070cb9c847b0572014438d872301324d4433584372e165d3c2d982f30f95003e00484c703865ce400080d308f6003c09c818b0572014438d958126a2115c2ac80398816052c15f8e25009620e2007c0cf008e034c0078065004e002426381e500024fd4108818b00720abc143813f04f611a4281840f27d2032a01cc0430bb202b43c88795106e1e34417814b0086103c71293d7080d00be7768295035a082415982a30a060f6401d400f81a6062c01780090002033c108812909aa04e4ba281c32e72) (ReplayFast.packedGroup 5 0x76008802f003a13f40268419005612b4227800d01ba0c7c002802d01126044085402f809a00a606e8008803b0134037841b0012013406d804d005200743308667009a113c33195810cb2161c01586ff04ee304200ec04d003a00a620c9898803b013423a83e3003a00ac20c83850f5a002c0318597047a1a14099401d809a00740ac4021809a003e06e8004801b0364011400b82361262004c005013a0364011812f00020042003c4fd00e9001605d818a80030004003808f00420004061800f0012001418f840b062615342e680290042000406c8023009211442398093001a02ac2818193007e540c9e895690f221e54001857925161e3400585fd1706030405c86df01ca573c59140058002027400480a30042000406c8023001a030ca81815f2e261e643be800101da003c06c80230012114423980b90062001403980c08043000406c80230012037404980f90155003e000800f0042008ca5280070012037400fc08f003e20d43cd8b29024d007e06f80930037103c055400f801e0004078400f803e0004003808f0002002400d80db0046003c5948795105e00f403e81930156103c9e8936b00e2000c256804f2e62030200dc0010026140c00380010a62007c01780e30042008c5948d3b11a21e541ce87af011e12cc80d8045020e006c3ea8254805f0004061401f80120004092400780120004013803307b60024003802f00020274234801f30fe03c40018503146202e2019c00901ba001c05d802f000261fc045810104a202da017c009000e0c4c05f40078012113c06e83e30002001c007841900c200ac041844f005b2ca43cc8797018600d455292bb033227dc3728102800f00240008007007a00b4053802f01621e6c00f80cd021a140c4268086805f00040c98199019a5294085402d805a000404e402d800e002400f8009000210645948799154a51342bc9899095a2ca43cb92bb015603cca5580f0800f002406e8001023e047400f80f50a06172c2dc809b01ce0f6c234950510161e443be80b1000e229c04f402981ba0022013c0db0045008606d8008803704ac0884017809200f47d5400f8002004a004c04d0003035c06780290002034c0c580210e16070c00480ff055e04fc207827b08d20f642e28583115220b49f48501277a13ec14392f503f10026000800901a6062c0148033007a003c0f4816703e2103c9e880f902120804a52815f02d202b40df87990f2a064c40f882f06b616f409e400f8052034c0c58b290f3222b43fb8001001200cc01094570e16003c01780170036009c09a817d0dd202042c1813d077a1d24211837d2036058a013c3d90f2a))) (q (ReplayFast.packedGroup 4 0x1840478001002221cc060815f063e02342059684801301343048028800f000c01a86e5001e0134030808f009262dc05c4003801e0134030808f000e000c02680130182036401180ab033a54043c88795106e1e34017860908ea0c7c8cf840b000a4f44ab488d7253e000433e824700222214325400780420034001807d0012010c009831f0816013431d84510b9a1beca024003809a009c02680dd001e000402680090c7611d40308017000a007490180070906002c21c843700fe54043cc87e3002213f400180c100ea006c09d4003801e057c000804d001218ec23a800501464e1402b83b50006017c92681530e8a0092003c01d00020134004863b0bb2003c0308017081604ec00383d12ec25cc42cc812118c1001e0088007018100760158751001e057c00e9385009a002431d8475003e0d0c241402b801e057c36f8001009a00240028b290f2e4aec00f848309f201fc25693b30021007e00e86df001e057c2ec804d00c2102c0a1813b0eee3c24090924d01e100760028b290f321df43c8928b003a003c02680610bb22cfc471815f000200240548279003e4b7c38384f90d1e102c0a1932d02421dda00fc04d0c7611d42ea871905ce1db200ec5d9001e1acc38382e90d9e5104091807a801f0004026800f01b2008c00e807d003d) (q (ReplayFast.packedGroup 1 0x13f40a583db000d00161d2800480170afc0ff801502e5002607080fc800f119ca3481728007035c0268027000e004c004809d062601340018035001e) (ReplayFast.packedGroup 0 0x18001000a038407e80070032002a003c00500122ca40ff82530f22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40495 : (runProg 6 (evenMask 217) (s40495,get4 s40495 0) p40495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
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
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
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
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h46 h52 h56 h72 h78 h80 h85 h99 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40495 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z6922,(R u1 Z3 1)⟩,⟨Z918,(R (R Z4355 u22 22) u56 56),Z7695,Z918⟩,⟨Z1786,(R (R Z5084 u56 56) u78 78),Z1786,Z1786⟩,⟨Z2802,(R (R Z5847 u56 56) u112 112),Z2802,Z2802⟩⟩,⟨⟨(R Z162 u8 8),Z3763,Z7058,(R Z162 u8 8)⟩,⟨(R u24 Z1152 24),Z4502,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2011,(R (R Z5179 u56 56) u78 78),Z2011,Z2011⟩,⟨(R u57 Z2956 57),(R (R Z6218 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z471,Z4074,(R Z7219 u85 85),Z471⟩,⟨(R u91 Z1388 91),(R Z4636 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z5349,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3206,(R (R Z6614 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R Z665 u78 78),Z4214,(R (R Z7392 u52 52) u116 116),(R Z665 u78 78)⟩,⟨Z1541,Z4925,Z1541,Z1541⟩,⟨(R Z2562 u52 52),Z5579,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3331,Z6798,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3613,(R Z6960 u85 85),(R u65 Z22 65)⟩,⟨Z936,Z4392,(R (R Z7744 u52 52) u116 116),Z936⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5110 u78 78),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2841,(R Z5977 u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3814,(R Z7102 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u24 Z1206 24),Z4534,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u121 Z2096 121),(R Z5201 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6289,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z509,(R Z4107 u56 56),(R Z7264 u99 99),Z509⟩,⟨(R u27 Z1404 27),(R Z4665 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2342 46),Z5403,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3246,(R (R Z6696 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z724,(R Z4254 u22 22),Z7529,Z724⟩,⟨(R u27 Z1570 27),Z4979,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,(R Z5637 u112 112),Z2594,Z2594⟩,⟨Z3385,(R (R Z6835 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3660,Z6998,(R u1 Z38 1)⟩,⟨Z989,Z4430,(R Z7788 u99 99),Z989⟩,⟨(R u101 Z1897 101),(R (R Z5131 u78 78) u112 112),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6028,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3859,(R Z7143 u99 99),(R Z324 u8 8)⟩,⟨Z1328,Z4568,Z1328,Z1328⟩,⟨(R u108 Z2159 108),Z5255,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3111 57),(R Z6429 u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z565,(R Z4135 u78 78),(R (R Z7316 u52 52) u116 116),Z565⟩,⟨Z1469,(R Z4696 u56 56),Z1469,Z1469⟩,⟨Z2401,(R (R Z5460 u22 22) u56 56),Z2401,Z2401⟩,⟨Z3271,Z6732,Z3271,Z3271⟩⟩,⟨⟨(R u80 Z758 80),Z4282,(R (R Z7563 u52 52) u116 116),(R u80 Z758 80)⟩,⟨(R u24 Z1615 24),(R Z5036 u112 112),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u37 Z2712 37),Z5695,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3443,Z6860,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R (R Z7032 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1055,Z4462,Z7816,Z1055⟩,⟨(R u37 Z1960 37),(R Z5159 u78 78),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2936 121),Z6138,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,Z3891,Z7177,Z406⟩,⟨(R u27 Z1363 27),Z4602,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2257 108),(R Z5313 u22 22),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u46 Z3166 46),(R (R Z6556 u52 52) u116 116),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z605,(R Z4170 u78 78),(R Z7353 u99 99),Z605⟩,⟨Z1512,Z4728,Z1512,Z1512⟩,⟨Z2443,(R (R Z5503 u22 22) u56 56),Z2443,Z2443⟩,⟨Z3305,Z6756,Z3305,Z3305⟩⟩,⟨⟨(R u65 Z866 65),(R Z4314 u22 22),(R (R Z7602 u85 85) u99 99),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5066 u78 78) u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z5759,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3491,(R (R Z6897 u52 52) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R (R Z6928 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z924,(R Z4362 u22 22),(R Z7703 u99 99),Z924⟩,⟨Z1791,(R (R Z5089 u22 22) u78 78),Z1791,Z1791⟩,⟨Z2806,(R Z5851 u112 112),Z2806,Z2806⟩⟩,⟨⟨(R Z167 u8 8),Z3780,Z7065,(R Z167 u8 8)⟩,⟨(R u24 Z1158 24),Z4510,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5185 u78 78),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2976 121),Z6237,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z475,Z4084,Z7238,Z475⟩,⟨(R u91 Z1392 91),Z4644,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z5371,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3210 u110 110),Z6621,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z670,Z4224,(R Z7493 u85 85),Z670⟩,⟨(R Z1549 u78 78),(R Z4937 u22 22),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2574,(R Z5591 u112 112),Z2574,Z2574⟩,⟨Z3351,Z6805,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R Z6966 u85 85),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z4402,(R (R Z7759 u52 52) u116 116),(R u27 Z954 27)⟩,⟨(R u37 Z1882 37),(R Z5116 u78 78),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2852,Z5990,Z2852,Z2852⟩⟩,⟨⟨Z247,Z3820,(R Z7119 u99 99),Z247⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z4540 u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u121 Z2109 121),(R Z5220 u22 22),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3052,Z6369,Z3052,Z3052⟩⟩,⟨⟨(R u27 Z515 27),Z4114,Z7270,(R u27 Z515 27)⟩,⟨(R u91 Z1424 91),(R Z4670 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z5414 u56 56),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3253,Z6715,Z3253,Z3253⟩⟩,⟨⟨Z742,Z4259,(R Z7536 u99 99),Z742⟩,⟨(R u91 Z1584 91),Z4986,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2619 u52 52),(R Z5656 u112 112),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3403,Z6843,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R (R (R Z7005 u52 52) u99 99) u116 116),(R u1 Z42 1)⟩,⟨(R u24 Z1000 24),Z4438,(R (R (R Z7792 u52 52) u99 99) u116 116),(R u24 Z1000 24)⟩,⟨(R u101 Z1902 101),(R Z5135 u78 78),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2915 57),(R Z6050 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u72 Z335 72),Z3863,Z7149,(R u72 Z335 72)⟩,⟨Z1344,Z4578,Z1344,Z1344⟩,⟨Z2181,(R Z5285 u112 112),Z2181,Z2181⟩,⟨(R u57 Z3123 57),Z6494,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4144 u78 78),(R (R Z7323 u85 85) u99 99),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1494 u85 85),Z4704,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2421,(R (R Z5466 u22 22) u112 112),Z2421,Z2421⟩,⟨Z3280,Z6738,Z3280,Z3280⟩⟩,⟨⟨Z770,Z4290,(R (R (R Z7584 u52 52) u85 85) u116 116),Z770⟩,⟨(R Z1629 u16 16),(R Z5040 u112 112),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u37 Z2720 37),(R Z5710 u112 112),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3451,Z6875,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,Z7039,(R u1 Z92 1)⟩,⟨(R Z1067 u22 22),Z4470,(R (R Z7849 u52 52) u116 116),(R Z1067 u22 22)⟩,⟨(R u37 Z1970 37),(R Z5166 u78 78),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2943 121),(R (R Z6155 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z429,(R Z4050 u78 78),(R (R Z7184 u52 52) u116 116),Z429⟩,⟨(R u27 Z1372 27),Z4610,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2264 108),(R (R Z5320 u22 22) u112 112),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u46 Z3174 46),(R Z6571 u99 99),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z4175 u56 56) u78 78),Z7359,(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1521 u22 22),(R Z4905 u78 78),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u57 Z2490 57),(R Z5507 u22 22),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3313 u112 112),Z6762,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z887,(R Z4324 u22 22),(R (R (R Z7608 u52 52) u85 85) u116 116),Z887⟩,⟨(R Z1734 u38 38),(R Z5070 u78 78),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2790,(R Z5784 u56 56),Z2790,Z2790⟩,⟨Z3519,Z6903,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,Z6948,(R u1 Z11 1)⟩,⟨Z928,Z4370,(R (R Z7728 u52 52) u116 116),Z928⟩,⟨Z1825,(R (R Z5093 u22 22) u78 78),Z1825,Z1825⟩,⟨(R Z2827 u56 56),Z5866,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u72 Z180 72),Z3787,(R Z7086 u99 99),(R u72 Z180 72)⟩,⟨Z1193,Z4518,Z1193,Z1193⟩,⟨(R u72 Z2047 72),(R Z5190 u78 78),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z2980 121),(R Z6258 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z484,Z4092,Z7249,Z484⟩,⟨(R u27 Z1396 27),(R Z4652 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2325 u110 110),Z5381,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3233,(R (R Z6676 u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨Z679,Z4232,(R Z7499 u85 85),Z679⟩,⟨Z1553,(R Z4945 u112 112),Z1553,Z1553⟩,⟨Z2586,Z5596,Z2586,Z2586⟩,⟨Z3372,(R Z6810 u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z6970 u85 85),(R u65 Z30 65)⟩,⟨(R u91 Z970 91),Z4410,(R (R Z7765 u52 52) u116 116),(R u91 Z970 91)⟩,⟨(R u101 Z1889 101),(R Z5121 u78 78),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2856,Z5997,Z2856,Z2856⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3830,(R (R Z7133 u52 52) u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4548,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 Z2134 46),(R Z5240 u112 112),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6387 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4122 u78 78),(R (R Z7287 u52 52) u116 116),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),(R Z4680 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,(R Z5431 u22 22),Z2382,Z2382⟩,⟨Z3260,(R Z6722 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R Z747 u16 16),Z4266,(R (R Z7542 u52 52) u116 116),(R Z747 u16 16)⟩,⟨(R u91 Z1591 91),Z4997,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2644 u99 99) u116 116),Z5671,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3417,(R Z6848 u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,Z7011,(R u65 Z62 65)⟩,⟨(R Z1013 u52 52),Z4446,(R Z7796 u99 99),(R Z1013 u52 52)⟩,⟨(R u101 Z1934 101),(R (R Z5144 u56 56) u78 78),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2926 57),(R Z6068 u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u72 Z383 72),Z3874,Z7165,(R u72 Z383 72)⟩,⟨Z1350,Z4586,Z1350,Z1350⟩,⟨(R u108 Z2197 108),(R (R Z5294 u56 56) u112 112),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3138 121),(R (R Z6518 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4152 u78 78),(R Z7330 u85 85),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1499 u85 85),(R Z4712 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2429 u112 112),(R Z5473 u22 22),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3291,Z6745,Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4298 u56 56),(R Z7592 u85 85),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1648 80),Z5048,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u101 Z2734 101),(R (R Z5734 u56 56) u112 112),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3463,(R (R Z6879 u52 52) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R Z7044 u99 99),(R u65 Z115 65)⟩,⟨Z1141,Z4478,Z1141,Z1141⟩,⟨(R u37 Z1974 37),(R Z5171 u78 78),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2948 57),Z6171,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4058,Z7204,(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),Z4618,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z5327,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3186,(R (R (R Z6585 u52 52) u99 99) u116 116),Z3186,Z3186⟩⟩,⟨⟨Z621,(R Z4182 u78 78),(R Z7367 u99 99),Z621⟩,⟨Z1527,(R Z4913 u78 78),Z1527,Z1527⟩,⟨(R u121 Z2519 121),Z5526,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3317,Z6769,Z3317,Z3317⟩⟩,⟨⟨(R Z906 u22 22),(R Z4334 u22 22),(R (R (R Z7623 u52 52) u85 85) u116 116),(R Z906 u22 22)⟩,⟨Z1755,(R Z5075 u78 78),Z1755,Z1755⟩,⟨Z2794,(R Z5799 u112 112),Z2794,Z2794⟩,⟨Z3546,(R Z6908 u99 99),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z6954,(R u1 Z18 1)⟩,⟨Z932,Z4382,(R Z7738 u99 99),Z932⟩,⟨(R u108 Z1855 108),(R Z5102 u78 78),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2834,Z5954,Z2834,Z2834⟩⟩,⟨⟨Z191,Z3805,(R Z7096 u85 85),Z191⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4526 u112 112),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2058 u112 112),Z5195,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6264,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z501,Z4100,(R Z7257 u99 99),Z501⟩,⟨(R u27 Z1400 27),(R (R Z4659 u56 56) u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2335 46),(R Z5398 u112 112),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3239,(R (R Z6691 u52 52) u116 116),Z3239,Z3239⟩⟩,⟨⟨(R u46 Z689 46),Z4244,(R Z7522 u99 99),(R u46 Z689 46)⟩,⟨(R u27 Z1560 27),(R (R Z4962 u22 22) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2590 u116 116),(R Z5618 u112 112),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3378,(R Z6816 u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z6992 u99 99),(R u65 Z34 65)⟩,⟨(R u91 Z979 91),Z4422,(R Z7773 u99 99),(R u91 Z979 91)⟩,⟨(R u101 Z1893 101),(R Z5125 u78 78),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2888,(R (R Z6014 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z317,Z3839,(R Z7137 u99 99),Z317⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4556,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2147 108),Z5245,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3100 u116 116),(R Z6417 u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4130 u22 22) u78 78),Z7309,(R u91 Z555 91)⟩,⟨Z1455,Z4688,Z1455,Z1455⟩,⟨Z2392,(R (R Z5450 u22 22) u56 56),Z2392,Z2392⟩,⟨Z3265,Z6728,Z3265,Z3265⟩⟩,⟨⟨(R u80 Z753 80),Z4274,(R (R Z7557 u52 52) u116 116),(R u80 Z753 80)⟩,⟨(R u91 Z1598 91),(R Z5014 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),(R (R Z5689 u56 56) u112 112),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3436,(R Z6854 u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,Z7015,(R u65 Z66 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4454 u56 56),(R (R Z7812 u52 52) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1941 101),(R (R Z5153 u56 56) u78 78),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2932 121),(R (R Z6086 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3883,Z7170,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1355,(R Z4594 u112 112),Z1355,Z1355⟩,⟨(R Z2222 u99 99),Z5300,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z3149 121),(R Z6536 u99 99),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z4161 u78 78) u112 112),Z7348,(R u108 (R u80 Z598 80) 108)⟩,⟨Z1504,(R Z4720 u56 56),Z1504,Z1504⟩,⟨(R Z2433 u112 112),(R (R (R Z5490 u22 22) u56 56) u112 112),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3297,Z6750,Z3297,Z3297⟩⟩,⟨⟨(R u1 Z836 1),Z4306,(R Z7596 u85 85),(R u1 Z836 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5059 u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2753,(R Z5747 u56 56),Z2753,Z2753⟩,⟨Z3483,(R Z6888 u85 85),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7052,(R u65 Z126 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4492,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),(R (R Z5175 u78 78) u112 112),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2952 57),(R Z6200 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z459,Z4066,(R (R Z7211 u52 52) u116 116),Z459⟩,⟨(R u91 Z1383 91),Z4628,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z5340,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3197,(R Z6596 u99 99),Z3197,Z3197⟩⟩,⟨⟨Z642,Z4192,(R (R Z7373 u52 52) u116 116),Z642⟩,⟨Z1533,(R (R Z4917 u56 56) u78 78),Z1533,Z1533⟩,⟨Z2541,(R Z5567 u112 112),Z2541,Z2541⟩,⟨Z3323,Z6776,Z3323,Z3323⟩⟩,⟨⟨Z911,(R Z4346 u22 22),(R (R (R Z7628 u52 52) u85 85) u116 116),Z911⟩,⟨Z1762,(R Z5080 u78 78),Z1762,Z1762⟩,⟨Z2798,(R (R Z5819 u56 56) u112 112),Z2798,Z2798⟩,⟨Z3551,Z6916,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R Z6923 u99 99),(R u1 Z4 1)⟩,⟨Z920,(R (R Z4356 u22 22) u56 56),Z7696,Z920⟩,⟨Z1787,(R Z5085 u78 78),Z1787,Z1787⟩,⟨Z2803,(R (R Z5848 u56 56) u112 112),Z2803,Z2803⟩⟩,⟨⟨(R Z163 u8 8),Z3764,(R Z7059 u99 99),(R Z163 u8 8)⟩,⟨(R u24 Z1154 24),Z4504,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2016,(R Z5180 u78 78),Z2016,Z2016⟩,⟨(R u121 Z2973 121),(R (R Z6219 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z472,Z4076,(R Z7222 u85 85),Z472⟩,⟨(R u91 Z1389 91),Z4638,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5358,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R Z3207 u110 110),(R (R Z6615 u52 52) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z666 u78 78),Z4216,(R (R Z7393 u52 52) u116 116),(R Z666 u78 78)⟩,⟨Z1544,(R Z4930 u112 112),Z1544,Z1544⟩,⟨(R Z2563 u52 52),(R Z5582 u56 56),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3337,Z6801,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3616,(R Z6961 u85 85),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),(R Z4394 u112 112),Z7745,(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),(R (R Z5111 u56 56) u78 78),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2847,(R Z5978 u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3816,(R (R (R Z7103 u52 52) u85 85) u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4536,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u121 Z2100 121),Z5203,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6349 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4108 u56 56),Z7267,(R Z510 u78 78)⟩,⟨(R u91 Z1421 91),(R Z4666 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2345 46),Z5406,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3247,(R (R Z6697 u52 52) u116 116),Z3247,Z3247⟩⟩,⟨⟨Z735,(R Z4255 u22 22),(R Z7531 u99 99),Z735⟩,⟨(R u27 Z1571 27),Z4983,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2606,Z5644,Z2606,Z2606⟩,⟨Z3386,Z6837,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z6999,(R u1 Z39 1)⟩,⟨(R u24 Z990 24),Z4432,(R Z7789 u99 99),(R u24 Z990 24)⟩,⟨(R u101 Z1898 101),(R Z5132 u78 78),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2909 u88 88),Z6034,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z326,Z3860,(R Z7144 u99 99),Z326⟩,⟨Z1329,Z4570,Z1329,Z1329⟩,⟨Z2163,Z5256,Z2163,Z2163⟩,⟨(R u57 Z3112 57),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z567,(R Z4136 u78 78),Z7318,Z567⟩,⟨Z1470,Z4698,Z1470,Z1470⟩,⟨Z2403,(R Z5461 u22 22),Z2403,Z2403⟩,⟨Z3274,Z6734,Z3274,Z3274⟩⟩,⟨⟨(R u80 Z759 80),Z4284,Z7564,(R u80 Z759 80)⟩,⟨(R u24 Z1617 24),(R Z5037 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u37 Z2714 37),Z5699,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3446,Z6861,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R (R Z7033 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R Z1063 u22 22),Z4464,Z7817,(R Z1063 u22 22)⟩,⟨(R u37 Z1961 37),(R (R Z5161 u56 56) u78 78),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2939 121),Z6140,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3892,Z7178,(R u1 Z411 1)⟩,⟨(R u27 Z1364 27),Z4604,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2258 108),(R Z5315 u22 22),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u46 Z3168 46),Z6558,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4172 u78 78),Z7354,(R u108 Z606 108)⟩,⟨Z1513,Z4730,Z1513,Z1513⟩,⟨(R u46 Z2449 46),(R (R Z5504 u22 22) u56 56),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3308,Z6759,Z3308,Z3308⟩⟩,⟨⟨(R Z878 u85 85),(R Z4316 u22 22),(R (R Z7603 u85 85) u99 99),(R Z878 u85 85)⟩,⟨Z1712,(R Z5067 u78 78),Z1712,Z1712⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z5771 u112 112),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3495,Z6899,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z6929,(R u1 Z8 1)⟩,⟨Z925,(R Z4364 u22 22),(R (R Z7708 u52 52) u116 116),Z925⟩,⟨Z1818,(R (R Z5090 u22 22) u78 78),Z1818,Z1818⟩,⟨Z2817,(R Z5852 u112 112),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z172 72),Z3783,(R Z7082 u85 85),(R u72 Z172 72)⟩,⟨Z1160,Z4512,Z1160,Z1160⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5187 u56 56) u78 78),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2977 121),(R Z6241 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z477,Z4086,(R Z7239 u99 99),Z477⟩,⟨(R u91 Z1393 91),Z4646,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z5373,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3211,Z6622,Z3211,Z3211⟩⟩,⟨⟨Z676,(R Z4226 u112 112),(R Z7496 u85 85),Z676⟩,⟨(R Z1550 u78 78),Z4939,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2577,Z5592,Z2577,Z2577⟩,⟨Z3352,(R Z6807 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R (R (R Z6967 u52 52) u85 85) u116 116),(R u65 Z27 65)⟩,⟨(R u27 Z956 27),(R Z4406 u56 56),Z7761,(R u27 Z956 27)⟩,⟨(R u37 Z1883 37),(R Z5117 u78 78),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2853,Z5991,Z2853,Z2853⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3823,(R (R Z7124 u52 52) u116 116),(R (R Z269 u8 8) u38 38)⟩,⟨Z1254,Z4542,Z1254,Z1254⟩,⟨Z2112,Z5227,Z2112,Z2112⟩,⟨(R (R Z3073 u44 44) u52 52),Z6370,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z4116,Z7271,(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),(R Z4672 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z5415,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3257,(R Z6718 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z744,Z4260,(R Z7537 u99 99),Z744⟩,⟨(R u91 Z1585 91),Z4994,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2633,(R Z5668 u56 56),Z2633,Z2633⟩,⟨Z3408,(R (R Z6844 u52 52) u116 116),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z7006 u99 99),(R u1 Z43 1)⟩,⟨(R u24 Z1001 24),(R Z4441 u112 112),(R (R (R Z7793 u52 52) u99 99) u116 116),(R u24 Z1001 24)⟩,⟨(R u101 Z1903 101),(R Z5136 u78 78),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2917 57),(R Z6052 u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z352,Z3864,Z7150,Z352⟩,⟨Z1345,Z4580,Z1345,Z1345⟩,⟨(R Z2193 u44 44),Z5290,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3132 121),Z6496,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4146 u78 78),(R Z7324 u85 85),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1495 u85 85),Z4706,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2424,(R (R Z5469 u22 22) u56 56),Z2424,Z2424⟩,⟨Z3283,(R Z6739 u99 99),Z3283,Z3283⟩⟩,⟨⟨Z776,Z4292,(R Z7586 u85 85),Z776⟩,⟨(R u80 Z1635 80),Z5042,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2722,(R Z5713 u56 56),Z2722,Z2722⟩,⟨Z3456,Z6876,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3742,(R Z7040 u85 85),(R u1 Z99 1)⟩,⟨Z1138,Z4472,(R (R Z7850 u52 52) u116 116),Z1138⟩,⟨(R u37 Z1971 37),(R Z5167 u78 78),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2945 121),(R (R Z6156 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4051 u78 78),Z7185,(R u65 Z434 65)⟩,⟨(R u27 Z1374 27),Z4612,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2265 108),(R (R Z5323 u22 22) u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u46 Z3175 46),(R Z6572 u99 99),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z4176 u56 56) u78 78),Z7360,(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1524 u22 22),(R Z4907 u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u57 Z2499 57),(R Z5508 u22 22),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3314 u112 112),Z6763,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨Z898,(R Z4326 u22 22),(R Z7609 u85 85),Z898⟩,⟨(R Z1735 u38 38),(R Z5071 u78 78),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2791,Z5787,Z2791,Z2791⟩,⟨Z3524,(R Z6904 u85 85),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z6949,(R u1 Z15 1)⟩,⟨Z929,Z4376,(R (R Z7729 u52 52) u116 116),Z929⟩,⟨Z1831,(R (R (R Z5095 u22 22) u78 78) u112 112),Z1831,Z1831⟩,⟨(R Z2829 u56 56),(R Z5869 u56 56),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z184 72),Z3789,Z7087,(R u72 Z184 72)⟩,⟨Z1194,Z4520,Z1194,Z1194⟩,⟨(R u72 Z2050 72),(R Z5191 u78 78),(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u121 Z2981 121),(R Z6259 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z488,(R Z4094 u112 112),(R (R Z7253 u52 52) u116 116),Z488⟩,⟨(R u27 Z1397 27),(R Z4654 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2330 46),(R Z5383 u112 112),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3234,Z6688,Z3234,Z3234⟩⟩,⟨⟨(R u46 Z680 46),Z4234,(R Z7513 u99 99),(R u46 Z680 46)⟩,⟨(R u27 Z1554 27),Z4947,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2587,(R Z5601 u112 112),Z2587,Z2587⟩,⟨Z3373,(R Z6813 u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z6982,(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z4412,Z7766,(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),(R Z5122 u78 78),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2857,Z5998,Z2857,Z2857⟩⟩,⟨⟨(R u72 Z289 72),Z3833,Z7134,(R u72 Z289 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4550,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 Z2135 46),Z5241,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u108 Z3090 108),(R (R Z6388 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4124 u78 78),(R (R Z7288 u52 52) u116 116),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z4682,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,(R Z5432 u22 22),Z2388,Z2388⟩,⟨Z3262,Z6723,Z3262,Z3262⟩⟩,⟨⟨(R Z749 u16 16),Z4268,Z7543,(R Z749 u16 16)⟩,⟨(R u91 Z1592 91),Z4999,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2645 u99 99) u116 116),Z5674,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3432,(R Z6851 u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R (R Z7012 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z1018,Z4448,(R (R Z7808 u52 52) u116 116),Z1018⟩,⟨(R u101 Z1935 101),(R Z5146 u78 78),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2928 57),Z6070,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3875,(R (R Z7167 u52 52) u116 116),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1351,Z4588,Z1351,Z1351⟩,⟨(R u108 Z2200 108),(R Z5295 u112 112),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z3142 121),Z6527,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4154 u78 78),(R Z7331 u85 85),(R u80 Z592 80)⟩,⟨Z1500,(R Z4714 u56 56),Z1500,Z1500⟩,⟨(R Z2430 u112 112),(R (R Z5474 u22 22) u112 112),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3292,Z6746,Z3292,Z3292⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4300 u56 56),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u80 Z1651 80),Z5049,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u101 Z2738 101),(R Z5735 u112 112),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3465,(R (R Z6880 u52 52) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,Z7045,(R u65 Z116 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4482,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1986 101),(R (R Z5172 u78 78) u112 112),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2949 57),(R Z6181 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4060,Z7205,(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),Z4620,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z5328,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3188,(R (R (R Z6586 u52 52) u99 99) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z630,(R Z4184 u78 78),(R Z7368 u99 99),Z630⟩,⟨Z1528,(R (R Z4914 u78 78) u112 112),Z1528,Z1528⟩,⟨(R u121 Z2523 121),Z5529,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3319,(R Z6770 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z908 u22 22),(R Z4336 u22 22),(R Z7625 u85 85),(R Z908 u22 22)⟩,⟨Z1759,(R Z5076 u78 78),Z1759,Z1759⟩,⟨Z2795,(R Z5800 u112 112),Z2795,Z2795⟩,⟨Z3547,Z6909,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R (R Z6955 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z933,Z4384,(R Z7739 u99 99),Z933⟩,⟨Z1857,(R Z5103 u78 78),Z1857,Z1857⟩,⟨Z2837,Z5962,Z2837,Z2837⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3810,(R Z7097 u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4528 u112 112),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z5196,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6277 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z506 u78 78),Z4102,(R (R (R Z7261 u52 52) u99 99) u116 116),(R Z506 u78 78)⟩,⟨(R u27 Z1401 27),(R (R Z4660 u56 56) u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2336 46),(R (R Z5399 u56 56) u112 112),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3240,(R (R Z6693 u52 52) u116 116),Z3240,Z3240⟩⟩,⟨⟨(R u46 Z690 46),Z4246,Z7523,(R u46 Z690 46)⟩,⟨(R u27 Z1564 27),(R Z4964 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2591 u116 116),Z5630,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3380,(R Z6817 u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z6993,Z35⟩,⟨(R u91 Z980 91),Z4424,(R Z7774 u99 99),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),(R Z5127 u78 78),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2893,(R (R Z6016 u52 52) u116 116),Z2893,Z2893⟩⟩,⟨⟨(R Z321 u8 8),Z3840,(R Z7140 u99 99),(R Z321 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4560,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2152,(R Z5251 u112 112),Z2152,Z2152⟩,⟨Z3105,(R Z6418 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4132 u22 22) u78 78),(R Z7311 u99 99),(R u91 Z557 91)⟩,⟨Z1457,Z4690,Z1457,Z1457⟩,⟨Z2394,(R Z5452 u22 22),Z2394,Z2394⟩,⟨Z3267,Z6729,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z754 80),Z4276,Z7559,(R u80 Z754 80)⟩,⟨Z1603,Z5020,Z1603,Z1603⟩,⟨(R u37 Z2706 37),(R Z5690 u112 112),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3437,(R Z6855 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R (R Z7027 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4456 u56 56),(R (R Z7813 u52 52) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z1957 u110 110),(R Z5154 u78 78),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u121 Z2933 121),(R (R Z6087 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3884,Z7171,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1356,(R Z4596 u112 112),Z1356,Z1356⟩,⟨(R u108 Z2251 108),Z5304,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3150 121),Z6538,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4162 u78 78) u112 112),(R (R Z7349 u52 52) u116 116),(R u80 Z602 80)⟩,⟨Z1506,Z4722,Z1506,Z1506⟩,⟨Z2434,(R (R Z5491 u22 22) u112 112),Z2434,Z2434⟩,⟨Z3299,(R Z6751 u85 85),Z3299,Z3299⟩⟩,⟨⟨(R u1 Z842 1),Z4308,(R (R Z7597 u85 85) u99 99),(R u1 Z842 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5060 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2758,(R Z5748 u56 56),Z2758,Z2758⟩,⟨Z3486,(R Z6892 u99 99),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3758,Z7054,(R Z139 u99 99)⟩,⟨(R Z1147 u88 88),Z4494,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1999 101),(R (R Z5176 u78 78) u112 112),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2953 57),Z6201,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z462,Z4068,Z7213,Z462⟩,⟨(R u91 Z1384 91),Z4630,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,Z5341,Z2276,Z2276⟩,⟨Z3199,(R Z6600 u99 99),Z3199,Z3199⟩⟩,⟨⟨Z643,Z4202,Z7374,Z643⟩,⟨Z1535,(R Z4918 u78 78),Z1535,Z1535⟩,⟨Z2547,(R (R Z5568 u56 56) u112 112),Z2547,Z2547⟩,⟨Z3325,Z6778,Z3325,Z3325⟩⟩,⟨⟨Z913,(R Z4348 u22 22),(R (R (R Z7629 u52 52) u85 85) u116 116),Z913⟩,⟨Z1763,(R (R Z5081 u78 78) u112 112),Z1763,Z1763⟩,⟨Z2799,Z5829,Z2799,Z2799⟩,⟨Z3563,Z6918,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z6924,(R u1 Z5 1)⟩,⟨Z921,(R Z4358 u22 22),(R (R (R Z7701 u52 52) u99 99) u116 116),Z921⟩,⟨Z1788,(R Z5086 u78 78),Z1788,Z1788⟩,⟨Z2804,(R (R Z5849 u56 56) u112 112),Z2804,Z2804⟩⟩,⟨⟨(R Z164 u8 8),Z3775,Z7060,(R Z164 u8 8)⟩,⟨(R u24 Z1155 24),Z4506,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5181 u78 78),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2974 121),(R (R Z6220 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z473,Z4078,(R (R (R Z7223 u52 52) u85 85) u116 116),Z473⟩,⟨(R u91 Z1390 91),Z4640,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),(R Z5359 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3208 u110 110),(R (R Z6616 u52 52) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z668 u78 78),Z4218,Z7395,(R Z668 u78 78)⟩,⟨(R Z1547 u78 78),Z4931,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2565 u52 52),(R Z5583 u56 56),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3339,(R (R Z6802 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3618,(R (R Z6962 u85 85) u99 99),(R u65 Z24 65)⟩,⟨(R u27 Z945 27),(R Z4396 u112 112),Z7746,(R u27 Z945 27)⟩,⟨(R u37 Z1880 37),(R Z5113 u78 78),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2849,Z5985,Z2849,Z2849⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3817,(R Z7104 u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z4538 u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u121 Z2102 121),(R Z5204 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6357,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z511 u78 78),Z4110,(R (R Z7268 u52 52) u116 116),(R Z511 u78 78)⟩,⟨(R u91 Z1422 91),(R Z4667 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2348 46),Z5409,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3251,(R (R Z6698 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z738,(R Z4256 u22 22),(R Z7534 u99 99),Z738⟩,⟨(R u27 Z1572 27),(R Z4984 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2616 u52 52),(R Z5648 u56 56),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3388,(R Z6839 u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7001 u99 99),(R u1 Z40 1)⟩,⟨Z992,Z4434,(R Z7790 u99 99),Z992⟩,⟨(R u101 Z1899 101),(R Z5133 u78 78),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6038,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u72 Z332 72),Z3861,Z7147,(R u72 Z332 72)⟩,⟨Z1330,(R Z4574 u56 56),Z1330,Z1330⟩,⟨(R Z2168 u110 110),Z5276,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z3117 57),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z579,(R Z4138 u78 78),Z7319,Z579⟩,⟨Z1476,Z4700,Z1476,Z1476⟩,⟨Z2406,(R Z5462 u22 22),Z2406,Z2406⟩,⟨Z3276,(R Z6735 u85 85),Z3276,Z3276⟩⟩,⟨⟨(R u80 Z760 80),(R Z4286 u112 112),(R Z7578 u85 85),(R u80 Z760 80)⟩,⟨(R u24 Z1621 24),(R (R Z5038 u56 56) u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u37 Z2716 37),Z5700,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3447,Z6862,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z7035,Z88⟩,⟨(R Z1065 u22 22),Z4466,(R (R Z7843 u52 52) u116 116),(R Z1065 u22 22)⟩,⟨(R u37 Z1962 37),(R Z5163 u78 78),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2940 121),(R (R Z6153 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z3946 u112 112),Z7180,(R u1 Z417 1)⟩,⟨(R u27 Z1365 27),(R Z4606 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2259 108),(R Z5317 u22 22),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u46 Z3172 46),Z6564,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4173 u56 56) u78 78),Z7357,(R u108 Z607 108)⟩,⟨Z1516,Z4732,Z1516,Z1516⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z5505 u22 22) u56 56),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨(R Z3311 u112 112),(R (R Z6760 u52 52) u116 116),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z883,(R Z4318 u22 22),(R (R Z7604 u85 85) u99 99),Z883⟩,⟨Z1726,(R Z5068 u78 78),Z1726,Z1726⟩,⟨Z2780,(R Z5772 u112 112),Z2780,Z2780⟩,⟨Z3512,Z6900,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,Z6931,(R u1 Z9 1)⟩,⟨Z926,(R Z4366 u22 22),(R (R Z7723 u52 52) u116 116),Z926⟩,⟨Z1819,(R (R Z5091 u22 22) u78 78),Z1819,Z1819⟩,⟨Z2819,Z5854,Z2819,Z2819⟩⟩,⟨⟨(R u72 Z173 72),Z3784,Z7084,(R u72 Z173 72)⟩,⟨Z1164,Z4514,Z1164,Z1164⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z5188 u56 56) u78 78),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2978 121),Z6249,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z478,Z4088,(R (R Z7244 u52 52) u116 116),Z478⟩,⟨Z1394,Z4648,Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R Z5375 u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3219,Z6626,Z3219,Z3219⟩⟩,⟨⟨Z677,(R Z4228 u112 112),(R (R (R Z7497 u52 52) u85 85) u116 116),Z677⟩,⟨(R Z1551 u78 78),Z4940,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2584,Z5593,Z2584,Z2584⟩,⟨Z3353,(R Z6808 u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z6968 u85 85),(R u65 Z28 65)⟩,⟨(R u91 Z964 91),(R Z4407 u56 56),(R (R Z7763 u52 52) u116 116),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),(R Z5119 u78 78),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2854,(R Z5994 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3824,(R Z7128 u99 99),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4544,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,(R Z5228 u112 112),Z2117,Z2117⟩,⟨(R Z3074 u52 52),(R (R Z6385 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u27 Z522 27),Z4118,(R (R Z7283 u52 52) u116 116),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),Z4676,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z5417,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3258,Z6720,Z3258,Z3258⟩⟩,⟨⟨(R Z745 u16 16),Z4262,(R Z7538 u99 99),(R Z745 u16 16)⟩,⟨(R u91 Z1586 91),(R Z4995 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2641 u99 99) u116 116),Z5669,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3413,Z6845,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R Z7007 u99 99),(R u1 Z44 1)⟩,⟨Z1003,(R Z4442 u112 112),(R Z7794 u99 99),Z1003⟩,⟨(R u101 Z1904 101),(R Z5138 u78 78),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2924 57),(R Z6065 u99 99),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u72 Z380 72),Z3866,Z7151,(R u72 Z380 72)⟩,⟨Z1347,Z4582,Z1347,Z1347⟩,⟨(R Z2194 u44 44),(R Z5292 u112 112),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3136 121),(R Z6497 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4148 u78 78),(R Z7327 u85 85),(R Z589 u44 44)⟩,⟨Z1496,Z4708,Z1496,Z1496⟩,⟨Z2425,(R Z5470 u22 22),Z2425,Z2425⟩,⟨(R Z3286 u56 56),Z6743,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4294,(R (R Z7588 u85 85) u99 99),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u80 Z1642 80),Z5044,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u101 Z2729 101),Z5714,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3460,Z6877,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3743,Z7042,(R u1 Z100 1)⟩,⟨Z1139,Z4474,(R (R Z7851 u52 52) u116 116),Z1139⟩,⟨(R u37 Z1972 37),(R (R Z5168 u56 56) u78 78),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2946,Z6168,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z437 65),(R Z4052 u78 78),Z7187,(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),Z4614,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2269 108),(R Z5325 u22 22),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u46 Z3178 46),(R Z6582 u99 99),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4178 u78 78),(R Z7362 u99 99),(R u108 Z611 108)⟩,⟨(R Z1525 u22 22),(R Z4908 u78 78),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u57 Z2503 57),Z5516,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R Z3315 u112 112),Z6765,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R Z904 u22 22),(R Z4328 u22 22),(R Z7610 u85 85),(R Z904 u22 22)⟩,⟨(R Z1737 u38 38),(R Z5072 u78 78),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2792,Z5788,Z2792,Z2792⟩,⟨Z3525,Z6906,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z6950 u99 99),(R u1 Z16 1)⟩,⟨Z930,Z4378,(R Z7733 u99 99),Z930⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R (R Z5098 u22 22) u56 56) u78 78),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2830 u56 56),(R Z5870 u56 56),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u72 Z185 72),Z3791,Z7090,(R u72 Z185 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4522,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u72 Z2053 72),(R Z5192 u78 78),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 Z2982 121),Z6261,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z495,(R Z4096 u112 112),Z7254,Z495⟩,⟨(R u27 Z1398 27),(R Z4656 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2332 46),Z5388,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3236,(R (R Z6689 u52 52) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R u46 Z681 46),(R Z4240 u56 56),(R (R Z7518 u52 52) u116 116),(R u46 Z681 46)⟩,⟨(R u27 Z1558 27),(R Z4948 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2588 u116 116),Z5615,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3375,(R (R (R Z6814 u52 52) u85 85) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z6983 u99 99),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z4414,(R Z7771 u99 99),(R u91 Z973 91)⟩,⟨(R u101 Z1891 101),(R (R Z5123 u56 56) u78 78),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2858,Z5999,Z2858,Z2858⟩⟩,⟨⟨(R Z298 u78 78),Z3835,Z7135,(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4552,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2141 u44 44),Z5242,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u108 Z3094 108),(R Z6409 u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4126 u78 78),(R (R Z7289 u52 52) u116 116),(R u91 Z550 91)⟩,⟨Z1446,Z4684,Z1446,Z1446⟩,⟨Z2389,(R Z5441 u22 22),Z2389,Z2389⟩,⟨Z3263,Z6726,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z751 80),Z4270,Z7544,(R u80 Z751 80)⟩,⟨(R u91 Z1596 91),Z5000,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2646 u99 99),Z5675,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3433,(R (R (R Z6852 u52 52) u99 99) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,Z7013,(R u65 Z64 65)⟩,⟨Z1029,Z4450,Z7809,Z1029⟩,⟨(R u101 Z1937 101),(R Z5148 u78 78),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2929 57),Z6072,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u72 Z386 72),Z3880,(R (R Z7168 u52 52) u116 116),(R u72 Z386 72)⟩,⟨Z1352,Z4590,Z1352,Z1352⟩,⟨(R u108 Z2203 108),(R Z5296 u112 112),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3143 121),(R Z6533 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z593,(R Z4156 u78 78),Z7343,Z593⟩,⟨Z1501,(R Z4716 u56 56),Z1501,Z1501⟩,⟨(R Z2431 u112 112),(R (R Z5477 u22 22) u56 56),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3294,Z6747,Z3294,Z3294⟩⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u112 112),Z4302,(R Z7594 u85 85),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨(R Z1654 u88 88),(R Z5052 u56 56),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u101 Z2740 101),(R Z5736 u112 112),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3467,Z6882,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3750,(R (R Z7049 u52 52) u116 116),(R u65 Z117 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4486 u112 112),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1987 101),(R (R Z5173 u78 78) u112 112),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2950 57),(R Z6198 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4062 u22 22),(R Z7206 u99 99),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),(R Z4622 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2273 108),(R Z5333 u112 112),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3193,(R (R (R Z6587 u52 52) u99 99) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z639,(R Z4188 u78 78),(R Z7369 u99 99),Z639⟩,⟨Z1530,(R Z4915 u78 78),Z1530,Z1530⟩,⟨(R u121 Z2529 121),(R Z5538 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3321,Z6771,Z3321,Z3321⟩⟩,⟨⟨(R Z909 u22 22),(R (R Z4342 u22 22) u112 112),(R Z7626 u85 85),(R Z909 u22 22)⟩,⟨Z1760,(R Z5077 u78 78),Z1760,Z1760⟩,⟨Z2796,Z5805,Z2796,Z2796⟩,⟨Z3548,(R (R Z6913 u52 52) u116 116),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,Z6956,(R u65 Z20 65)⟩,⟨Z934,Z4386,(R Z7740 u99 99),Z934⟩,⟨(R u108 Z1859 108),(R Z5107 u78 78),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2839,Z5963,Z2839,Z2839⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3811,(R (R Z7098 u85 85) u99 99),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1199 u88 88),Z4530,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u57 Z2070 57),Z5197,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6285,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z507 u78 78),Z4104,(R Z7262 u99 99),(R Z507 u78 78)⟩,⟨(R u27 Z1402 27),(R Z4662 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2339 46),(R Z5400 u112 112),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3241,(R (R Z6694 u52 52) u116 116),Z3241,Z3241⟩⟩,⟨⟨(R u46 Z691 46),Z4248,Z7526,(R u46 Z691 46)⟩,⟨(R u27 Z1565 27),Z4967,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2592,(R (R Z5634 u56 56) u112 112),Z2592,Z2592⟩,⟨Z3382,Z6829,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z6996,(R u1 Z36 1)⟩,⟨(R u91 Z982 91),Z4426,(R Z7775 u99 99),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),(R Z5128 u78 78),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2899,Z6020,Z2899,Z2899⟩⟩,⟨⟨(R Z322 u8 8),Z3854,(R (R (R Z7141 u52 52) u99 99) u116 116),(R Z322 u8 8)⟩,⟨Z1307,(R Z4562 u112 112),Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z5252,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z3106 57),(R Z6419 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4133 u78 78),Z7312,(R u91 Z558 91)⟩,⟨Z1461,Z4692,Z1461,Z1461⟩,⟨Z2395,(R Z5454 u22 22),Z2395,Z2395⟩,⟨Z3268,Z6730,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z755 80),Z4278,(R (R Z7561 u52 52) u116 116),(R u80 Z755 80)⟩,⟨Z1606,(R Z5029 u112 112),Z1606,Z1606⟩,⟨(R u37 Z2708 37),(R Z5691 u112 112),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3439,Z6858,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z7029,(R u65 Z68 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4458,(R (R Z7814 u52 52) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1958,(R Z5155 u78 78),Z1958,Z1958⟩,⟨(R u121 Z2934 121),(R (R Z6088 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3886,Z7174,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1357,Z4598,Z1357,Z1357⟩,⟨(R u108 Z2252 108),Z5305,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3155,Z6540,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4164 u78 78) u112 112),Z7350,(R u80 Z603 80)⟩,⟨Z1507,Z4724,Z1507,Z1507⟩,⟨(R u46 Z2437 46),(R (R Z5492 u22 22) u112 112),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3301,Z6753,Z3301,Z3301⟩⟩,⟨⟨Z852,Z4310,(R (R Z7600 u85 85) u99 99),Z852⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5061 u78 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z5749 u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3488,Z6893,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z7055 u85 85),Z141⟩,⟨Z1148,(R Z4498 u56 56),Z1148,Z1148⟩,⟨(R u101 Z2000 101),(R (R Z5177 u78 78) u112 112),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2954 57),Z6202,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z463,Z4070,(R Z7217 u85 85),Z463⟩,⟨(R u91 Z1385 91),Z4632,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5342,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3202,Z6610,Z3202,Z3202⟩⟩,⟨⟨Z644,Z4204,Z7375,Z644⟩,⟨Z1537,(R Z4919 u78 78),Z1537,Z1537⟩,⟨Z2558,Z5572,Z2558,Z2558⟩,⟨Z3326,(R Z6793 u85 85),Z3326,Z3326⟩⟩,⟨⟨Z914,(R Z4352 u22 22),(R Z7688 u99 99),Z914⟩,⟨Z1773,(R Z5082 u78 78),Z1773,Z1773⟩,⟨Z2800,(R Z5841 u112 112),Z2800,Z2800⟩,⟨Z3564,(R Z6919 u85 85),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z6927,(R u1 Z6 1)⟩,⟨Z922,(R Z4360 u22 22),(R Z7702 u99 99),Z922⟩,⟨Z1789,(R (R Z5088 u22 22) u78 78),Z1789,Z1789⟩,⟨Z2805,(R Z5850 u112 112),Z2805,Z2805⟩⟩,⟨⟨(R Z166 u8 8),Z3776,(R (R Z7064 u52 52) u116 116),(R Z166 u8 8)⟩,⟨(R u24 Z1156 24),Z4508,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5184 u78 78),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2975 121),Z6225,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z474,Z4080,(R Z7225 u85 85),Z474⟩,⟨(R u91 Z1391 91),Z4642,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z5360,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3209 u110 110),Z6618,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z669 u78 78),Z4220,(R Z7491 u85 85),(R Z669 u78 78)⟩,⟨Z1548,Z4935,Z1548,Z1548⟩,⟨Z2573,Z5588,Z2573,Z2573⟩,⟨Z3341,Z6803,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,(R Z6963 u85 85),(R u65 Z25 65)⟩,⟨(R u27 Z951 27),Z4400,Z7747,(R u27 Z951 27)⟩,⟨(R u37 Z1881 37),(R Z5115 u78 78),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2850,Z5989,Z2850,Z2850⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3818,Z7118,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z4539 u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u121 Z2106 121),Z5205,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6366 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z512,Z4112,Z7269,Z512⟩,⟨(R u91 Z1423 91),(R Z4668 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z5413 u56 56),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3252,(R (R Z6699 u52 52) u116 116),Z3252,Z3252⟩⟩,⟨⟨Z739,Z4258,(R (R (R Z7535 u52 52) u99 99) u116 116),Z739⟩,⟨(R u91 Z1580 91),Z4985,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2618 u52 52),Z5650,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3390,Z6840,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7004 u99 99),(R u1 Z41 1)⟩,⟨(R u24 Z995 24),Z4436,(R (R (R Z7791 u52 52) u99 99) u116 116),(R u24 Z995 24)⟩,⟨(R u101 Z1901 101),(R (R Z5134 u56 56) u78 78),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6046,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u72 Z334 72),Z3862,(R (R Z7148 u52 52) u116 116),(R u72 Z334 72)⟩,⟨Z1331,(R Z4576 u56 56),Z1331,Z1331⟩,⟨Z2170,(R Z5278 u112 112),Z2170,Z2170⟩,⟨(R u57 Z3118 57),(R Z6443 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4140 u78 78),(R Z7322 u85 85),(R Z586 u16 16)⟩,⟨Z1483,Z4702,Z1483,Z1483⟩,⟨Z2420,(R Z5463 u22 22),Z2420,Z2420⟩,⟨Z3277,Z6737,Z3277,Z3277⟩⟩,⟨⟨Z765,(R Z4288 u112 112),(R (R Z7579 u85 85) u99 99),Z765⟩,⟨(R u24 Z1624 24),(R Z5039 u112 112),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u37 Z2719 37),Z5705,(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3449,(R (R Z6874 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,Z7037,(R u1 Z89 1)⟩,⟨(R Z1066 u22 22),Z4468,(R (R Z7844 u52 52) u116 116),(R Z1066 u22 22)⟩,⟨(R u37 Z1969 37),(R (R Z5165 u78 78) u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2942 121),(R (R Z6154 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z424 1),Z3950,Z7183,(R u1 Z424 1)⟩,⟨(R u27 Z1371 27),(R Z4608 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2263 108),(R Z5318 u22 22),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3173,(R Z6570 u99 99),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4174 u56 56) u78 78),(R (R Z7358 u52 52) u116 116),(R u80 Z608 80)⟩,⟨Z1519,(R Z4904 u78 78),Z1519,Z1519⟩,⟨Z2488,(R Z5506 u22 22),Z2488,Z2488⟩,⟨Z3312,Z6761,Z3312,Z3312⟩⟩,⟨⟨Z885,(R Z4320 u22 22),(R Z7607 u85 85),Z885⟩,⟨(R Z1733 u38 38),(R (R Z5069 u56 56) u78 78),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2784,(R Z5773 u112 112),Z2784,Z2784⟩,⟨Z3517,Z6901,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3578,(R Z6946 u85 85),(R u1 Z10 1)⟩,⟨Z927,(R Z4368 u22 22),(R (R Z7727 u52 52) u116 116),Z927⟩,⟨Z1822,(R (R Z5092 u22 22) u78 78),Z1822,Z1822⟩,⟨Z2824,(R Z5858 u56 56),Z2824,Z2824⟩⟩,⟨⟨(R u72 Z174 72),Z3786,Z7085,(R u72 Z174 72)⟩,⟨Z1168,Z4516,Z1168,Z1168⟩,⟨(R u72 Z2044 72),(R (R Z5189 u56 56) u78 78),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 Z2979 121),Z6251,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z481,Z4090,(R Z7248 u99 99),Z481⟩,⟨(R u27 Z1395 27),(R Z4650 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z5379,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3232,Z6628,Z3232,Z3232⟩⟩,⟨⟨(R u46 Z678 46),Z4230,(R Z7498 u85 85),(R u46 Z678 46)⟩,⟨(R Z1552 u78 78),Z4942,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2585,Z5595,Z2585,Z2585⟩,⟨Z3359,(R (R Z6809 u85 85) u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z6969 u85 85),(R u65 Z29 65)⟩,⟨(R u91 Z967 91),(R Z4408 u56 56),(R (R Z7764 u52 52) u116 116),(R u91 Z967 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5120 u78 78) u112 112),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2855,(R Z5996 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3825,Z7129,(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4546,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2122 46),Z5235,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z6386 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z528 27),Z4120,Z7286,(R u27 Z528 27)⟩,⟨(R u91 Z1428 91),(R Z4678 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z5427 u22 22) u56 56),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3259,Z6721,Z3259,Z3259⟩⟩,⟨⟨(R Z746 u16 16),Z4264,Z7541,(R Z746 u16 16)⟩,⟨(R u91 Z1590 91),Z4996,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2642 u116 116),Z5670,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3415,Z6846,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R Z7008 u99 99),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),(R Z4444 u112 112),(R Z7795 u99 99),(R u24 Z1006 24)⟩,⟨(R u101 Z1932 101),(R (R Z5141 u78 78) u112 112),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2925 57),(R Z6066 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3868,(R (R Z7163 u52 52) u116 116),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1348,Z4584,Z1348,Z1348⟩,⟨(R Z2195 u44 44),(R Z5293 u112 112),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3137 121),Z6513,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4150 u78 78),(R (R (R Z7328 u52 52) u85 85) u116 116),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1498 u85 85),(R Z4710 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2427,(R Z5472 u22 22),Z2427,Z2427⟩,⟨(R Z3288 u56 56),(R (R Z6744 u52 52) u116 116),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u80 Z809 80),Z4296,(R Z7589 u85 85),(R u80 Z809 80)⟩,⟨(R u80 Z1644 80),Z5045,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u101 Z2732 101),Z5716,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3462,(R (R Z6878 u52 52) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,Z7043,(R u1 Z101 1)⟩,⟨Z1140,Z4476,Z1140,Z1140⟩,⟨(R u37 Z1973 37),(R Z5170 u78 78),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2947 57),Z6169,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4056,(R Z7202 u85 85),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),Z4616,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5326 u22 22),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3180,(R Z6584 u99 99),Z3180,Z3180⟩⟩,⟨⟨Z618,(R Z4180 u78 78),(R (R (R Z7366 u52 52) u99 99) u116 116),Z618⟩,⟨(R Z1526 u22 22),(R Z4909 u78 78),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u121 Z2516 121),Z5523,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3316 u112 112),(R Z6766 u85 85),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z905 u22 22),(R Z4332 u22 22),(R Z7611 u85 85),(R Z905 u22 22)⟩,⟨Z1752,(R Z5074 u78 78),Z1752,Z1752⟩,⟨Z2793,(R Z5796 u112 112),Z2793,Z2793⟩,⟨Z3545,Z6907,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,Z6951,(R u1 Z17 1)⟩,⟨Z931,Z4380,(R (R (R Z7737 u52 52) u99 99) u116 116),Z931⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5100 u22 22) u78 78),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2831 u56 56),(R Z5871 u56 56),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z186 72),Z3792,(R (R Z7091 u52 52) u116 116),(R u72 Z186 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4524,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u72 Z2056 72),(R Z5193 u22 22),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2998,Z6262,Z2998,Z2998⟩⟩,⟨⟨Z499,Z4098,Z7255,Z499⟩,⟨(R u27 Z1399 27),(R (R Z4658 u56 56) u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2333 46),(R Z5397 u112 112),(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨Z3237,(R (R Z6690 u52 52) u116 116),Z3237,Z3237⟩⟩,⟨⟨Z688,Z4242,Z7520,Z688⟩,⟨(R u27 Z1559 27),Z4949,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2589 u116 116),Z5616,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3376,(R Z6815 u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R (R Z6988 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),Z4416,(R (R (R Z7772 u52 52) u99 99) u116 116),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),(R Z5124 u78 78),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2887,(R (R Z6013 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z300,Z3837,Z7136,Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4554,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),Z5244,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u108 Z3097 108),(R Z6411 u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4128 u78 78),Z7290,(R u91 Z554 91)⟩,⟨Z1447,Z4686,Z1447,Z1447⟩,⟨Z2391,(R Z5443 u22 22),Z2391,Z2391⟩,⟨Z3264,(R (R Z6727 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u80 Z752 80),Z4272,Z7545,(R u80 Z752 80)⟩,⟨(R u91 Z1597 91),Z5013,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,(R Z5688 u112 112),Z2700,Z2700⟩,⟨Z3434,(R Z6853 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,Z7014,(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),Z4452,Z7810,(R Z1036 u88 88)⟩,⟨(R u101 Z1938 101),(R (R Z5150 u78 78) u112 112),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2931 121),(R (R Z6085 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3881,(R (R Z7169 u52 52) u116 116),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1353,Z4592,Z1353,Z1353⟩,⟨Z2209,Z5298,Z2209,Z2209⟩,⟨(R u121 Z3144 121),(R Z6535 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4160 u78 78),(R Z7344 u99 99),(R u80 Z596 80)⟩,⟨Z1503,(R Z4718 u56 56),Z1503,Z1503⟩,⟨(R Z2432 u112 112),(R Z5479 u22 22),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3295,Z6748,Z3295,Z3295⟩⟩,⟨⟨Z830,Z4304,(R Z7595 u85 85),Z830⟩,⟨Z1659,(R Z5057 u78 78),Z1659,Z1659⟩,⟨(R Z2748 u85 85),(R Z5737 u112 112),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3479,Z6887,Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3754,Z7050,(R u65 Z125 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z4488 u112 112),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1988 101),(R (R (R Z5174 u56 56) u78 78) u112 112),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2951 57),(R Z6199 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z455,(R Z4064 u22 22),Z7207,Z455⟩,⟨(R u91 Z1382 91),(R Z4624 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z5337,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3195,(R (R (R Z6588 u52 52) u99 99) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z640,Z4190,Z7372,Z640⟩,⟨Z1531,(R Z4916 u78 78),Z1531,Z1531⟩,⟨Z2537,Z5550,Z2537,Z2537⟩,⟨Z3322,(R (R Z6775 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z910,(R (R Z4344 u22 22) u112 112),(R (R (R Z7627 u52 52) u85 85) u116 116),Z910⟩,⟨Z1761,(R Z5079 u78 78),Z1761,Z1761⟩,⟨Z2797,Z5814,Z2797,Z2797⟩,⟨Z3550,Z6914,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,Z6957,(R u65 Z21 65)⟩,⟨Z935,Z4390,Z7743,Z935⟩,⟨(R u108 Z1862 108),(R (R Z5108 u78 78) u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2840,Z5965,Z2840,Z2840⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3813,(R Z7099 u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1200 u85 85),Z4532,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2093 121),Z5198,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6287,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4106 u56 56),(R Z7263 u99 99),(R Z508 u78 78)⟩,⟨(R u27 Z1403 27),(R Z4664 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2341 46),(R Z5401 u112 112),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3245,(R (R Z6695 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R Z692 u16 16),Z4252,(R (R Z7527 u52 52) u116 116),(R Z692 u16 16)⟩,⟨(R u27 Z1566 27),(R Z4975 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2593 u116 116),(R Z5636 u112 112),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3384,(R Z6830 u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,(R (R Z6997 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z985,Z4428,(R (R (R Z7787 u52 52) u99 99) u116 116),Z985⟩,⟨(R u101 Z1896 101),(R Z5129 u78 78),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6026,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3858,(R Z7142 u99 99),(R Z323 u8 8)⟩,⟨Z1324,(R Z4564 u112 112),Z1324,Z1324⟩,⟨(R u108 Z2158 108),Z5253,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3110 57),(R Z6420 u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z560,(R Z4134 u78 78),Z7315,Z560⟩,⟨Z1467,(R Z4694 u56 56),Z1467,Z1467⟩,⟨Z2398,(R (R Z5457 u22 22) u112 112),Z2398,Z2398⟩,⟨Z3270,Z6731,Z3270,Z3270⟩⟩,⟨⟨(R u80 Z757 80),Z4280,(R (R Z7562 u52 52) u116 116),(R u80 Z757 80)⟩,⟨(R u24 Z1608 24),Z5034,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u37 Z2710 37),Z5693,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3441,(R (R Z6859 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R (R Z7031 u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4460,Z7815,(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 Z1959 37),(R Z5156 u78 78),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2935 121),(R Z6134 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3890,(R Z7175 u85 85),(R (R u72 Z402 72) u88 88)⟩,⟨Z1358,Z4600,Z1358,Z1358⟩,⟨(R u108 Z2253 108),Z5310,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3158,(R (R Z6554 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4168 u78 78),Z7351,(R u108 (R u80 Z604 80) 108)⟩,⟨Z1510,Z4726,Z1510,Z1510⟩,⟨(R u46 Z2438 46),(R (R Z5493 u22 22) u112 112),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3303,Z6754,Z3303,Z3303⟩⟩,⟨⟨(R u65 Z859 65),Z4312,(R (R (R (R Z7601 u52 52) u85 85) u99 99) u116 116),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5065 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z5754 u112 112),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3489,Z6896,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z7057,Z161⟩,⟨(R u24 Z1151 24),(R Z4500 u56 56),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2009 u99 99),(R Z5178 u78 78),(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨(R u57 Z2955 57),(R (R Z6217 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z466,Z4072,(R (R Z7218 u85 85) u99 99),Z466⟩,⟨(R u91 Z1387 91),(R Z4634 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5347,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R Z3205 u110 110),(R (R Z6613 u52 52) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z660,Z4210,Z7376,Z660⟩,⟨Z1539,Z4921,Z1539,Z1539⟩,⟨Z2560,Z5578,Z2560,Z2560⟩,⟨Z3327,Z6796,Z3327,Z3327⟩⟩,⟨⟨Z916,(R (R Z4354 u22 22) u56 56),(R (R Z7693 u52 52) u116 116),Z916⟩,⟨Z1782,(R Z5083 u78 78),Z1782,Z1782⟩,⟨Z2801,(R Z5844 u112 112),Z2801,Z2801⟩,⟨Z3566,Z6921,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40495 ok40495)
