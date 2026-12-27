import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s32002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 131951597060120) (lf 123708011454617) (lf 123708011454617)) (node (lf 17248559281) (lf 12013748250) (lf 17248559281) (lf 17248559281)) (node (lf 140203907735783) (lf 792721500045443104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 1135032460087623780) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 6493884492663606050824) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 11811815472) (lf 2040055) (lf 2040055))) (node (node (lf 10182981059645553131524) (lf 878300893987373086) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 864788446912512144) (lf 1135039057962696732) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16846151899) (lf 6493947545257412608012) (lf 16846151899) (lf 16846151899)) (lf 70926889590881)) (node (node (lf 18144022421519) (lf 900827140340645946) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751532957909018) (lf 1135039059975962682) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 55531981545509) (lf 738668409583337486) (lf 55531981545509) (lf 55531981545509)) (lf 3162395))) (node (node (node (lf 1335443) (lf 3195229) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 963857191340261406) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940565910645915652) (lf 1153057305299779620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140753663541484) (lf 10738073632) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 107214464483380) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 9371846792941266337816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 6493974564656153624584) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 129749620490308) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 878297596123529256) (lf 1253401) (lf 1253401)) (node (lf 12416622757) (lf 1080981568916996126) (lf 12416622757) (lf 12416622757)) (node (lf 1567320846086340636) (lf 738667309400621068) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 141304224751809)) (node (node (lf 122606352326807) (lf 1116999922857476160) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980123829) (lf 1135039060915486792) (lf 16980123829) (lf 16980123829)) (node (lf 13208400242012121219110) (lf 1071934784022298638) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457315))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682362613922) (lf 900815592649981998) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1477224663142154248) (lf 129754385449028) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2023635) (lf 8191147092427720228900) (lf 2023635) (lf 2023635))) (node (node (lf 88520417992845) (lf 878294296514854936) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318524477583) (lf 954848888547016732) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150857) (lf 74771488866312) (lf 14430150857) (lf 14430150857)) (node (lf 16980599021) (lf 1071978764487606342) (lf 16980599021) (lf 16980599021))) (node (node (lf 32437673631771) (lf 109964249595948) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 9371846801737359360040) (lf 1466519) (lf 1466519)) (node (lf 140202699579551) (lf 76971183226892) (lf 140202699579551) (lf 140202699579551)) (lf 3227907)) (node (node (lf 18144022470681) (lf 131955624009812) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228243487) (lf 9372081019704308629600) (lf 4228243487) (lf 4228243487)) (node (lf 1941739) (lf 8191093043734633545754) (lf 1941739) (lf 1941739)) (lf 3522869))) (node (node (node (lf 9740205143286557491204) (lf 3473779) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503515783) (lf 1144024266179592264) (lf 15503515783) (lf 15503515783)) (node (lf 1925315) (lf 2023504) (lf 1925315) (lf 1925315)) (node (lf 7852564533) (lf 1062939679261327396) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812127763) (lf 878294296783290396) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 9371783744745506291740) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101141145) (lf 8781650052977196253192) (lf 15101141145) (lf 15101141145)) (node (lf 141304358887647) (lf 1153052355081388112) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214830107) (lf 1035935128356700206) (lf 2214830107) (lf 2214830107)) (node (lf 3825541145) (lf 1135023662652096556) (lf 3825541145) (lf 3825541145)) (node (lf 8657838113) (lf 130851279847436) (lf 8657838113) (lf 8657838113)) (lf 3326221)) (node (node (lf 106113677910173) (lf 1144037463741677664) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 98415686582284) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104396091597) (lf 1153006175592693786) (lf 139104396091597) (lf 139104396091597)) (lf 3440961)))) (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 8265006124671624773776) (lf 783712106733486108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197630113) (lf 12013797408) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507191861423) (lf 87966299488288) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 122891) (lf 3506559) (lf 122891) (lf 122891)) (node (lf 101716705222793) (lf 139654084034686) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513262256791076936) (lf 8781280757807751200776) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2039929) (lf 8781650074967428808752) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 954870333990141982) (lf 5838675991) (lf 5838675991)) (node (lf 8855301943827497287824) (lf 7084306415907579953182) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1126021967331868826) (lf 84671790792716) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304359002361)) (node (node (lf 17044242358287) (lf 1026927929907249210) (lf 17044242358287) (lf 17044242358287)) (node (lf 2056379) (lf 8412724209487914467392) (lf 2056379) (lf 2056379)) (node (lf 13134604257418382426148) (lf 8191147080333092323342) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3326235))) (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 1134993977180651550) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 999895880608145456) (lf 56630687948871) (lf 56630687948871)) (node (lf 140753663525040) (lf 122056528871456) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 9961593105863866925062) (lf 116561319952468) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 696389) (lf 738665110243147784) (lf 696389) (lf 696389)) (node (lf 16980599003) (lf 1071978764487606340) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825410057) (lf 954870334661230632) (lf 3825410057) (lf 3825410057)) (node (lf 466983) (lf 1144046257351671838) (lf 466983) (lf 466983)) (node (lf 53332690001951) (lf 8707601870102859120652) (lf 53332690001951) (lf 53332690001951)) (lf 141303956250849)) (node (node (lf 87421577519247) (lf 963880284506996808) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551351525556) (lf 8412724220483030745172) (lf 138551351525556) (lf 138551351525556)) (node (lf 1108016365720846502) (lf 1062927584633421838) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424553))) (node (node (node (lf 4764803079) (lf 3506535) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682362613892) (lf 1116994971833925690) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 647179) (lf 7986610246) (lf 647179) (lf 647179)) (node (lf 1859795) (lf 999889283538518052) (lf 1859795) (lf 1859795))) (node (node (lf 97317584773263) (lf 878304192119652376) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221903) (lf 1134992876326191132) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950551) (lf 1062924286098440200) (lf 16711950551) (lf 16711950551)) (node (lf 16980549869) (lf 17180917830) (lf 16980549869) (lf 16980549869))) (node (node (lf 85232590957988797898440714) (lf 125357412614188) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 1135039058768003112) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161129118) (lf 1071933684510670860) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3514795)) (node (node (lf 53330676293663) (lf 1008923977362178134) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 806221308240166920) (lf 12953575599) (lf 12953575599)) (node (lf 2056427) (lf 792718202181648410) (lf 2056427) (lf 2056427)) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 1008923973939626070) (lf 22542605918217) (lf 22542605918217)) (node (lf 15839371404) (lf 140749501890640) (lf 15839371404) (lf 15839371404)) (node (lf 16712114357) (lf 129753378816036) (lf 16712114357) (lf 16712114357))) (node (node (lf 945853788618670227) (lf 900827138327379996) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1369129474381430824) (lf 8412670146501176623132) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1008923978503880856) (lf 8781713103371979554824) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9445881521099734106334)) (node (node (lf 2214830093) (lf 1144021519413788718) (lf 2214830093) (lf 2214830093)) (node (lf 12416622761) (lf 136355548954668) (lf 12416622761) (lf 12416622761)) (node (lf 15101321377) (lf 6493947546356924235790) (lf 15101321377) (lf 15101321377)) (lf 3260687)) (node (node (lf 123705863954585) (lf 1135032463510175844) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806492703664705503264) (lf 12013633548) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1080994218402152652) (lf 1071941381092147226) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10699552943005363372067) (lf 963856091828633628) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 581699) (lf 98417297096740) (lf 581699) (lf 581699)) (node (lf 8855513644349823500462) (lf 1071944679626932256) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206988890263601156) (lf 123158389325835) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 828759099802173576) (lf 1080949682676662296) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 639585918575034376) (lf 5839167571) (lf 5839167571)) (node (lf 1693423836756623416) (lf 5369282628) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10268893319) (lf 1026927928028200990) (lf 10268893319) (lf 10268893319)) (node (lf 417827) (lf 9150341752166807830558) (lf 417827) (lf 417827)) (node (lf 6107602973) (lf 6493974566855176880140) (lf 6107602973) (lf 6107602973)) (lf 141304358969585)) (node (node (lf 52231030431759) (lf 1144021520219095098) (lf 52231030431759) (lf 52231030431759)) (node (lf 16845856923) (lf 9371954901322555981888) (lf 16845856923) (lf 16845856923)) (node (lf 134156258156770) (lf 78070694838286) (lf 134156258156770) (lf 134156258156770)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 1008898685172187176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 12013060164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 111830139851395718072385586) (lf 129753110380576) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96217938927759) (lf 126456924602470) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 6420223628153316507676) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641372183) (lf 90169080578056) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114816699) (lf 17180917828) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805780631) (lf 1035935127954047016) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123072213014) (lf 7084360464600666636328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 792710505600253964) (lf 69825364418591) (lf 69825364418591)) (lf 9482770506747171700960)) (node (node (lf 122608365592719) (lf 131954818703432) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 1135039061720793172) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 8781650056275731136526) (lf 1925227) (lf 1925227)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 6912598055) (lf 1116998270368809024) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 2023494) (lf 1695949) (lf 1695949)) (node (lf 8389599349) (lf 1153011673150816292) (lf 8389599349) (lf 8389599349))) (node (node (lf 97317584773257) (lf 1008913529116033048) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040583343) (lf 9150368772665060474908) (lf 16040583343) (lf 16040583343)) (node (lf 16711868569) (lf 999873890375745544) (lf 16711868569) (lf 16711868569)) (node (lf 70927023726655) (lf 1062971565098647632) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 837756402579759250) (lf 138551552344108) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 954865381221548076) (lf 1515577) (lf 1515577)) (node (lf 6510338129) (lf 1062926485121794060) (lf 6510338129) (lf 6510338129)) (lf 3211529)) (node (node (lf 53330676293657) (lf 1117010368419266646) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 12013600776) (lf 12819325087) (lf 12819325087)) (node (lf 68726792429613) (lf 84667764604954) (lf 68726792429613) (lf 68726792429613)) (lf 3391803))) (node (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833158153) (lf 1144031962760986710) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449747535) (lf 15838576691) (lf 7449747535) (lf 7449747535)) (node (lf 16443547861) (lf 999895880608284720) (lf 16443547861) (lf 16443547861))) (node (node (lf 3557007385) (lf 1026927927893983260) (lf 3557007385) (lf 3557007385)) (node (lf 132503030849705) (lf 8265105201110486532124) (lf 132503030849705) (lf 132503030849705)) (node (lf 1117015867118911640) (lf 639588117598289932) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9408965512754617893054)) (node (node (lf 88521223397517) (lf 1008913530995081268) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 1144052852273938476) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 720654010268516366) (lf 6913040483) (lf 6913040483)) (lf 3227925)) (node (node (lf 88521223381137) (lf 1135033563021803622) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575585) (lf 806241099852414990) (lf 12953575585) (lf 12953575585)) (node (lf 1957999) (lf 129752707727386) (lf 1957999) (lf 1957999)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 131951865495580) (lf 1368227) (lf 1368227)) (node (lf 55531042021381) (lf 90167940087844) (lf 55531042021381) (lf 55531042021381)) (node (lf 141303419363565) (lf 1062937480237989920) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918820095555379332) (lf 107212988088350) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15704998062) (lf 9150341748868272947224) (lf 15704998062) (lf 15704998062)) (node (lf 14698602707) (lf 693629113969360904) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 130849266253892) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671546503) (lf 1116999920575774750) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 8265042151815214858270) (lf 1466531) (lf 1466531)) (node (lf 8389304349) (lf 8707583855704349605900) (lf 8389304349) (lf 8389304349)) (lf 141304358904001)) (node (node (lf 88521357615247) (lf 1008913531800387648) (lf 88521357615247) (lf 88521357615247)) (node (lf 12550840477) (lf 1080987069293789256) (lf 12550840477) (lf 12550840477)) (node (lf 134156258156708) (lf 1152999578522910734) (lf 134156258156708) (lf 134156258156708)) (lf 3244321))) (node (node (node (lf 303109) (lf 3375461) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 123154966773804) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 122057803939908) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007251) (lf 9445804910420125663264) (lf 2007251) (lf 2007251))) (node (node (lf 927837190414786694) (lf 138551552508028) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702695) (lf 9297915703657241051164) (lf 11879702695) (lf 11879702695)) (node (lf 14967038163) (lf 792708306576998408) (lf 14967038163) (lf 14967038163)) (node (lf 8658067565) (lf 129749620490310) (lf 8658067565) (lf 8658067565))) (node (node (lf 12416458905) (lf 1144021519011135528) (lf 12416458905) (lf 12416458905)) (node (lf 1515671) (lf 7822320299542938452008) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 999876089398984716) (lf 140202833862871) (lf 140202833862871)) (lf 9482770504547611443392)) (node (node (lf 8191210140627843104910) (lf 963886881576763476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 1135039062526099552) (lf 8523358271) (lf 8523358271)) (node (lf 7449960547) (lf 140747018862606) (lf 7449960547) (lf 7449960547)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 11745419427) (lf 1026930675867746376) (lf 11745419427) (lf 11745419427)) (node (lf 1695939) (lf 122053777408080) (lf 1695939) (lf 1695939)) (node (lf 8389566565) (lf 1071946878650204196) (lf 8389566565) (lf 8389566565))) (node (node (lf 792721505079378056) (lf 1116999920173121560) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 8781505959783715618958) (lf 7822257242551085383708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711852233) (lf 999873890375827464) (lf 16711852233) (lf 16711852233)) (node (lf 115457138711701987074490430) (lf 15972810832) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 981886983952621714) (lf 900827139535339566) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 131954817695788) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 8707863078881247084556) (lf 53332689952801) (lf 53332689952801)) (lf 3195149)) (node (node (lf 10625756967207516225560) (lf 1035951072684589152) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 1112477078286237708) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441399468076) (lf 1153006175592677402) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3522875))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 1117015862554853472) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5302181903) (lf 15973376110) (lf 5302181903) (lf 5302181903)) (node (lf 991351) (lf 999895880608301104) (lf 991351) (lf 991351))) (node (node (lf 5704687645) (lf 1144021518205829148) (lf 5704687645) (lf 5704687645)) (node (lf 106114751733905) (lf 9371954881531346681884) (lf 106114751733905) (lf 106114751733905)) (node (lf 1007707) (lf 8781289767206029213708) (lf 1007707) (lf 1007707)) (lf 70927023841345)) (node (node (lf 87971467575436) (lf 1116999922052169780) (lf 87971467575436) (lf 87971467575436)) (node (lf 16711622809) (lf 9371846808334429126708) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 8781370833098833657870) (lf 15369789603) (lf 15369789603)) (lf 3424537)) (node (node (lf 123705863938193) (lf 139654084452478) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953526449) (lf 1112485875318915098) (lf 12953526449) (lf 12953526449)) (node (lf 13503516619794991923246) (lf 90170691190816) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3227975))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 711654512695427100) (lf 123708011454609) (lf 123708011454609)) (node (lf 17248559265) (lf 1112479278651703328) (lf 17248559265) (lf 17248559265)) (node (lf 132507192058031) (lf 792721500716531744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716705222821) (lf 131956831551590) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972559) (lf 630578719186059272) (lf 14966972559) (lf 14966972559)) (node (lf 2089207) (lf 1062946276331094064) (lf 2089207) (lf 2089207))) (node (node (lf 10182981059645553180676) (lf 878304192522305566) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1080969475564880040) (lf 1144046257217454108) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967070875) (lf 693631312992616460) (lf 14967070875) (lf 14967070875)) (lf 70926889590849)) (node (node (lf 34636831121423) (lf 954870335869190202) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564859) (lf 8265042170506912530496) (lf 1564859) (lf 1564859)) (node (lf 64328745918533) (lf 90169483231246) (lf 64328745918533) (lf 64328745918533)) (lf 3195163))) (node (node (node (lf 1597587) (lf 3244381) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 1008893187614048286) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151028807) (lf 98418102403120) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507124990128) (lf 1062937480238071840) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 25840603750407) (lf 107214867136570) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926672416781) (lf 8412724187497681911832) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933445) (lf 720650712538939400) (lf 5704933445) (lf 5704933445)) (node (lf 8523833403) (lf 130849266335812) (lf 8523833403) (lf 8523833403))) (node (node (lf 1677910025) (lf 878300894658461736) (lf 1677910025) (lf 1677910025)) (node (lf 16443154597) (lf 8412724190796216795166) (lf 16443154597) (lf 16443154597)) (node (lf 1567320846488993820) (lf 738667310071709708) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 141304224686305)) (node (node (lf 105014166282383) (lf 1135014321366990912) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980123805) (lf 1144046260170244168) (lf 16980123805) (lf 16980123805)) (node (lf 13208400238163494748198) (lf 1152999578522927118) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (node (lf 1026913085091496068) (lf 900818891184865332) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646728) (lf 140754065293380) (lf 1646728) (lf 1646728)) (node (lf 2056419) (lf 96768029491236) (lf 2056419) (lf 2056419))) (node (node (lf 97316511015053) (lf 107212584615960) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221927) (lf 1026906483658686492) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711868629) (lf 74772159954952) (lf 16711868629) (lf 16711868629)) (node (lf 141304224719085) (lf 1153043558988234822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85231410240267290920763402) (lf 116561319460908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564839) (lf 8486511172588747358248) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194702) (lf 999876089399001100) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3252619)) (node (node (lf 35736342749213) (lf 1117009268907638868) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 1135043461646352504) (lf 8523341871) (lf 8523341871)) (node (lf 16846282987) (lf 90170288537626) (lf 16846282987) (lf 16846282987)) (lf 3359031))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8486285992611741450374) (lf 1008922874427998292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 135805524607056) (lf 1925339) (lf 1925339)) (node (lf 16980582645) (lf 1071946878650286116) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 107212853051420) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 1080969474154692636) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950489) (lf 129751499767816) (lf 16711950489) (lf 16711950489)) (node (lf 141304358756543) (lf 129757271130206) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1946378253) (lf 131954482987054) (lf 1946378253) (lf 1946378253)) (node (lf 8120639529) (lf 1144030862041055276) (lf 8120639529) (lf 8120639529)) (node (lf 70925010214945) (lf 140746884644876) (lf 70925010214945) (lf 70925010214945)) (lf 3162383)) (node (node (lf 123705863954589) (lf 1035953271707844708) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806208975238511067168) (lf 135799081926668) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 139104127590605) (lf 999883785980477466) (lf 139104127590605) (lf 139104127590605)) (lf 3473729)))) (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (node (lf 8265006124671624741008) (lf 837755302262030364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933327044768) (lf 16577200160) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773452463) (lf 999887084515262496) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 6789194545579406164104) (lf 1135043455203901560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184723389923400) (lf 9445363544462503018504) (lf 184723389923400) (lf 184723389923400)) (node (lf 1693423836756623476) (lf 129754184122416) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5838725143) (lf 963877533244899358) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564830864) (lf 7379454321087469649950) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 6510305365) (lf 8707556834106585333772) (lf 6510305365) (lf 6510305365)) (lf 141304359002353)) (node (node (lf 34636696870927) (lf 131954483085370) (lf 34636696870927) (lf 34636696870927)) (node (lf 16845856923) (lf 1080987068756918336) (lf 16845856923) (lf 16845856923)) (node (lf 13134604253569890156580) (lf 96766553096206) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3211615) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 1144001176435408926) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883271) (lf 12013928496) (lf 56630687883271) (lf 56630687883271)) (node (lf 1007733) (lf 8707863089876363362336) (lf 1007733) (lf 1007733))) (node (node (lf 9961593105864873598986) (lf 117660831580246) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189316623) (lf 8264852999531353325596) (lf 26941189316623) (lf 26941189316623)) (node (lf 16376307922) (lf 738665110377365512) (lf 16376307922) (lf 16376307922)) (node (lf 16980598971) (lf 1153043558988234820) (lf 16980598971) (lf 16980598971))) (node (node (lf 31338296188937) (lf 963877533915988008) (lf 31338296188937) (lf 31338296188937)) (node (lf 466967) (lf 954855485616783400) (lf 466967) (lf 466967)) (node (lf 69825498701855) (lf 8781388846397831544844) (lf 69825498701855) (lf 69825498701855)) (lf 141303956250817)) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551351525532) (lf 1080989269122383956) (lf 138551351525532) (lf 138551351525532)) (node (lf 135255434215590) (lf 1071934784022380558) (lf 135255434215590) (lf 135255434215590)) (lf 3457321))) (node (node (node (lf 1543626759) (lf 3539303) (lf 1543626759) (lf 1543626759)) (node (lf 1368103) (lf 1135009370343440442) (lf 1368103) (lf 1368103)) (node (lf 876611) (lf 16576544838) (lf 876611) (lf 876611)) (node (lf 1859763) (lf 11006410788) (lf 1859763) (lf 1859763))) (node (node (lf 88520417976457) (lf 878307490654584856) (lf 88520417976457) (lf 88520417976457)) (node (lf 11745419407) (lf 1144000075715149852) (lf 11745419407) (lf 11745419407)) (node (lf 15101255833) (lf 1071931485487398920) (lf 15101255833) (lf 15101255833)) (node (lf 1153060609606975724) (lf 1071986461069115462) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 87421711769747) (lf 126456924258348) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023591) (lf 1144046258022760488) (lf 2023591) (lf 2023591)) (node (lf 9371954918370892693662) (lf 1152998479011299340) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3547567)) (node (node (lf 35736342732825) (lf 1026938375871692886) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 98415418048520) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 8191147086930162090010) (lf 1941613) (lf 1941613)) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 131955757809750) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 140746079264848) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 130852890460196) (lf 16980549861) (lf 16980549861))) (node (node (lf 3556974611) (lf 954870333855924252) (lf 3556974611) (lf 3556974611)) (node (lf 1369129474381414440) (lf 1080980469271134236) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117015867253227672) (lf 6051171644292049518604) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9445881521099734106302)) (node (node (lf 270365) (lf 878307492533633076) (lf 270365) (lf 270365)) (node (lf 12416622745) (lf 138554572242988) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490593) (lf 693632412504244238) (lf 141302345490593) (lf 141302345490593)) (lf 3326223)) (node (node (lf 106113677910161) (lf 1144039662764933220) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268019740704) (lf 9396215820) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135039063399416012) (lf 1153006175592775706) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 1008892088102420508) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 135800692441124) (lf 1728707) (lf 1728707)) (node (lf 9372026984762365821102) (lf 1153009474127560736) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1206988891270258698) (lf 125357412614155) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 828759099802157192) (lf 6198817661073102192664) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430150867) (lf 78074452492296) (lf 14430150867) (lf 14430150867)) (node (lf 17249018101) (lf 122052099489860) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429659287) (lf 1035935127282958366) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 954849988058644510) (lf 417811) (lf 417811)) (node (lf 8389402709) (lf 720652910756888588) (lf 8389402709) (lf 8389402709)) (lf 141304358969569)) (node (node (lf 86441664369572614550798358) (lf 900827140743299136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953542837) (lf 1117024661869101120) (lf 12953542837) (lf 12953542837)) (node (lf 129757741858980) (lf 9530015758) (lf 129757741858980) (lf 129757741858980)) (lf 3522847))) (node (node (node (lf 106501) (lf 3440993) (lf 106501) (lf 106501)) (node (lf 99517145063587) (lf 131952670801960) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821732469624815622) (lf 7986528324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023669) (lf 130852622024736) (lf 2023669) (lf 2023669))) (node (node (lf 113811198713999) (lf 16107307019) (lf 113811198713999) (lf 113811198713999)) (node (lf 11142112670088899641358) (lf 6862945485923151052828) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12618104422856248672278) (lf 8781388844198808289288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 1153051255569743940) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893321) (lf 131954482937896) (lf 10268893321) (lf 10268893321)) (node (lf 1515699) (lf 7379508369780556333096) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 96766418878476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9482770506747171700928)) (node (node (lf 7010483411371519295630) (lf 1117002671837872200) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 1144046260975550548) (lf 4362592315) (lf 4362592315)) (node (lf 7449976939) (lf 9445732842930482954254) (lf 7449976939) (lf 7449976939)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 11342766243) (lf 1135012668878323776) (lf 11342766243) (lf 11342766243)) (node (lf 1679555) (lf 135805524607046) (lf 1679555) (lf 1679555)) (node (lf 8121131109) (lf 90165322760228) (lf 8121131109) (lf 8121131109))) (node (node (lf 720655664502898824) (lf 1026927927625547800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16040452239) (lf 9297942725255005323292) (lf 16040452239) (lf 16040452239)) (node (lf 15101239497) (lf 9127378952) (lf 15101239497) (lf 15101239497)) (node (lf 115457138711704186634747998) (lf 1071978764487606352) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 981871590655615122) (lf 139651063988268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 1135009369000722476) (lf 4362543157) (lf 4362543157)) (node (lf 8657838175) (lf 1071933684510752780) (lf 8657838175) (lf 8657838175)) (lf 3227913)) (node (node (lf 10625756950164884652056) (lf 1135024766928781398) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 16577003528) (lf 17114325179) (lf 17114325179)) (node (lf 1639378441399517284) (lf 999883785980379162) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440955))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339370061833) (lf 1026943870007279712) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465167) (lf 15839158380) (lf 5436465167) (lf 5436465167)) (node (lf 16443547829) (lf 11811717168) (lf 16443547829) (lf 16443547829))) (node (node (lf 5704491033) (lf 131954482839580) (lf 5704491033) (lf 5704491033)) (node (lf 106114751783057) (lf 9371909845535072895004) (lf 106114751783057) (lf 106114751783057)) (node (lf 1794139) (lf 639588118269378572) (lf 1794139) (lf 1794139)) (lf 2105473)) (node (node (lf 10805813403) (lf 1026927929504596020) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 8265042160611307880494) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 720654010402734094) (lf 7181492323) (lf 7181492323)) (lf 3277077)) (node (node (lf 106113677893785) (lf 1144040762276560998) (lf 106113677893785) (lf 106113677893785)) (node (lf 17248559295) (lf 98415820800014) (lf 17248559295) (lf 17248559295)) (node (lf 69826438324327) (lf 140747824168986) (lf 69826438324327) (lf 69826438324327)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 1116978479159509020) (lf 1859747) (lf 1859747)) (node (lf 11953940565910847266882) (lf 135800692539428) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132507192107185) (lf 1071944679626948640) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112159850864772) (lf 107213659177000) (lf 112159850864772) (lf 112159850864772)) (node (lf 15704998050) (lf 131951596240920) (lf 15704998050) (lf 15704998050)) (node (lf 14430134419) (lf 693629114103578632) (lf 14430134419) (lf 14430134419)) (node (lf 2056315) (lf 140746078863428) (lf 2056315) (lf 2056315))) (node (node (lf 14429708439) (lf 1135014319085289502) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 1080973872335487006) (lf 1466515) (lf 1466515)) (node (lf 1567320846489043028) (lf 9445453618654073847820) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 141304358772929)) (node (node (lf 105014166282395) (lf 1026927930309902400) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980074677) (lf 9150593976835685220424) (lf 16980074677) (lf 16980074677)) (node (lf 1892455) (lf 78070694854670) (lf 1892455) (lf 1892455)) (lf 3277089))) (node (node (node (lf 565253) (lf 3391845) (lf 565253) (lf 565253)) (node (lf 125905424130181) (lf 125353990062124) (lf 125905424130181) (lf 125905424130181)) (node (lf 40136939708425) (lf 557107) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 792723698934480932) (lf 2007219) (lf 2007219))) (node (node (lf 927837191354318991) (lf 139651064135806) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819243183) (lf 9371702679952213475356) (lf 12819243183) (lf 12819243183)) (node (lf 14967038103) (lf 8191147077034557440008) (lf 14967038103) (lf 14967038103)) (node (lf 14020102025499227619436) (lf 130849266335814) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12416393353) (lf 107214061027372) (lf 12416393353) (lf 12416393353)) (node (lf 2023609) (lf 8265042157312772997160) (lf 2023609) (lf 2023609)) (node (lf 140202833862863) (lf 9395798028) (lf 140202833862863) (lf 140202833862863)) (lf 9482761497348356702400)) (node (node (lf 8191210140627843072142) (lf 1008922877850550356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341807) (lf 1144046261780856928) (lf 4228341807) (lf 4228341807)) (node (lf 8255299691) (lf 9445795893325266255886) (lf 8255299691) (lf 8255299691)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 131954818285640) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 655411) (lf 1794255) (lf 1794255)) (node (lf 8389566549) (lf 1153011673150832676) (lf 8389566549) (lf 8389566549))) (node (node (lf 792721505079361672) (lf 1135014318682636312) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1450033) (lf 1080966175619760156) (lf 1450033) (lf 1450033)) (node (lf 14295834777) (lf 9127460872) (lf 14295834777) (lf 14295834777)) (node (lf 141304358985967) (lf 17180917840) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1286173) (lf 954870335063883822) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 1144024264971190316) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329633) (lf 8781650055176219508748) (lf 70925010329633) (lf 70925010329633)) (lf 3244301)) (node (node (lf 10625756967207516209176) (lf 131956429316192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 1112479277309526028) (lf 1581121) (lf 1581121)) (node (lf 139104127639781) (lf 84667764621338) (lf 139104127639781) (lf 139104127639781)) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145800) (lf 1135030261064368224) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7449862223) (lf 15972884590) (lf 7449862223) (lf 7449862223)) (node (lf 1040503) (lf 11811733552) (lf 1040503) (lf 1040503))) (node (node (lf 10182836931263069306884) (lf 878294296917508126) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132504104607913) (lf 1080989265364287516) (lf 132504104607913) (lf 132504104607913)) (node (lf 745499) (lf 9445372553860781031436) (lf 745499) (lf 745499)) (lf 70927023808609)) (node (node (lf 1302559) (lf 1135014320561684532) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 1080987067951611956) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504007331) (lf 9445453619753585475598) (lf 15504007331) (lf 15504007331)) (lf 3473689)) (node (node (lf 123708011454621) (lf 1135043458626453624) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953526433) (lf 98416626106394) (lf 12953526433) (lf 12953526433)) (node (lf 13503584176538449985582) (lf 8707601881097975398432) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3408201))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 7084274890716363292816) (lf 756690508969213980) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288670369) (lf 135800424022048) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203907735759) (lf 96767761055776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7379454317793767399556) (lf 3408255) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 136355549151352) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714383) (lf 630578719320277000) (lf 16040714383) (lf 16040714383)) (node (lf 2023655) (lf 1071953475720052784) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 878307491057238046) (lf 1237015) (lf 1237015)) (node (lf 1080961229026295952) (lf 9298275991627431346204) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569883) (lf 693631313126834188) (lf 14698569883) (lf 14698569883)) (lf 70926889394241)) (node (node (lf 52229017165839) (lf 963877535123947578) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325083) (lf 1080973874617188416) (lf 12819325083) (lf 12819325083)) (node (lf 59930162274341) (lf 792711604306575374) (lf 59930162274341) (lf 59930162274341)) (lf 3244315))) (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 131951999713310) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 98418102501424) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153054011731837104) (lf 1071944679627030560) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9961448981879698046982) (lf 107215269789760) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926403915789) (lf 1080989265095852056) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933445) (lf 87970057289736) (lf 5704933445) (lf 5704933445)) (node (lf 17114833147) (lf 140746078945348) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214797321) (lf 878307491728326696) (lf 2214797321) (lf 2214797321)) (node (lf 1098979476296319140) (lf 1080987066475216926) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 8191093036038052151308) (lf 1826911) (lf 1826911)) (lf 141304224686273)) (node (node (lf 122606352326799) (lf 1144021520621748288) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980025501) (lf 9372062992111659581512) (lf 16980025501) (lf 16980025501)) (node (lf 13208400242012120989734) (lf 999877188910710798) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 131953476108340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745551) (lf 5369282611) (lf 745551) (lf 745551)) (node (lf 2056403) (lf 90164651655204) (lf 2056403) (lf 2056403))) (node (node (lf 88520417992841) (lf 878297595049787416) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015240155279) (lf 131951864676380) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150809) (lf 999873890375729160) (lf 14430150809) (lf 14430150809)) (node (lf 17249050869) (lf 15838576710) (lf 17249050869) (lf 17249050869))) (node (node (lf 85232590831888008332066826) (lf 117660831105068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 1080987067146305576) (lf 1564823) (lf 1564823)) (node (lf 8265145767599913156766) (lf 9395814412) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326211)) (node (node (lf 35736342749209) (lf 1135023667417153620) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 1144050660901109880) (lf 8523341855) (lf 8523341855)) (node (lf 1958123) (lf 792718201376342042) (lf 1958123) (lf 1958123)) (lf 3408183))) (node (node (node (lf 9740205152083657170950) (lf 3375481) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1384489) (lf 131955623592020) (lf 1384489) (lf 1384489)) (node (lf 1053962173398220994) (lf 135805658841168) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16712114405) (lf 1153011673150914596) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 878300893853155356) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842879528) (lf 9371846795140289593372) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711753881) (lf 130851011411976) (lf 16711753881) (lf 16711753881)) (node (lf 140204578824415) (lf 140752387571806) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 237595) (lf 1116999921649516590) (lf 237595) (lf 237595)) (node (lf 8120639513) (lf 131956428505132) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450596896) (lf 9445795892225754628108) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3211535)) (node (node (lf 88521357598865) (lf 131956697751652) (lf 88521357598865) (lf 88521357598865)) (node (lf 11806492703664705568816) (lf 1112511163147206668) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9298240007368016167116) (lf 10335420442) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3522881)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 8265006124671490523280) (lf 900805697045331996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1597507) (lf 1112518861070893088) (lf 1597507) (lf 1597507)) (node (lf 9372026984762366017742) (lf 10737975328) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1155085) (lf 13086588939) (lf 1155085) (lf 1155085)) (node (lf 828759099802173604) (lf 1144050654458658936) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 184724396580942) (lf 6493893499862860808200) (lf 184724396580942) (lf 184724396580942)) (node (lf 13872528070710259515448) (lf 130853695766576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893331) (lf 1008913529518686238) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 8264898036627138740254) (lf 434227) (lf 434227)) (node (lf 8389402715) (lf 9445426597056309575692) (lf 8389402715) (lf 8389402715)) (lf 141304359002337)) (node (node (lf 52228882915343) (lf 1116999922454822970) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325083) (lf 9150593972437638709312) (lf 12819325083) (lf 12819325083)) (node (lf 130307497681061) (lf 8781442890692871716878) (lf 130307497681061) (lf 130307497681061)) (lf 3408159))) (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 900812294115098664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848834) (lf 16577331248) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1007715) (lf 8781650066171335786528) (lf 1007715) (lf 1007715))) (node (node (lf 81605370723245044522893318) (lf 123158389719136) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 9371657643955939688476) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 738665111048454152) (lf 1761367) (lf 1761367)) (node (lf 17114816747) (lf 15838576708) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330428900450345598984) (lf 1008913530189774888) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516135) (lf 1026913080728453160) (lf 516135) (lf 516135)) (node (lf 69825364451415) (lf 792710504794947596) (lf 69825364451415) (lf 69825364451415)) (lf 141303956119745)) (node (node (lf 122606218076303) (lf 1026930679290298440) (lf 122606218076303) (lf 122606218076303)) (node (lf 138550948823196) (lf 9298185950421209350228) (lf 138550948823196) (lf 138550948823196)) (node (lf 135255904018598) (lf 1152999578523009038) (lf 135255904018598) (lf 135255904018598)) (lf 3457325))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 3154452519) (lf 900825488254632000) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 135804584968262) (lf 876635) (lf 876635)) (node (lf 9224480056518695862450) (lf 1062939679261229092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 97316510998665) (lf 900827138058944536) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040452263) (lf 6862972507520915324956) (lf 16040452263) (lf 16040452263)) (node (lf 16711868617) (lf 1152996279988027400) (lf 16711868617) (lf 16711868617)) (node (lf 2089087) (lf 1153052355081388102) (lf 2089087) (lf 2089087))) (node (node (lf 102815008792731) (lf 16107724844) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 131953072652332) (lf 2023575) (lf 2023575)) (node (lf 9371950412022486253726) (lf 999876089399083020) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3383707)) (node (node (lf 53328528777241) (lf 1035945575126450262) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114341567) (lf 98415418064904) (lf 17114341567) (lf 17114341567)) (node (lf 68726792478821) (lf 96767358402586) (lf 68726792478821) (lf 68726792478821)) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3473785) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061861) (lf 1117010364996714582) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465223) (lf 16577708126) (lf 5436465223) (lf 5436465223)) (node (lf 16980549845) (lf 96761721421872) (lf 16980549845) (lf 16980549845))) (node (node (lf 5704458259) (lf 963877533110681628) (lf 5704458259) (lf 5704458259)) (node (lf 106114751783081) (lf 9150539909450900865052) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117010369560772760) (lf 6493893502061884063756) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445881521099733975230)) (node (node (lf 2214830093) (lf 900827139937992756) (lf 2214830093) (lf 2214830093)) (node (lf 16711622837) (lf 139654083887148) (lf 16711622837) (lf 16711622837)) (node (lf 17248821409) (lf 693632413309550606) (lf 17248821409) (lf 17248821409)) (lf 3178773)) (node (node (lf 123705863954577) (lf 131956831969382) (lf 123705863954577) (lf 123705863954577)) (node (lf 11806492703664302850080) (lf 16577036300) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1135037413930598604) (lf 122056126218266) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1026906486611935260) (lf 1351843) (lf 1351843)) (node (lf 1859779) (lf 90165322604580) (lf 1859779) (lf 1859779)) (node (lf 9372026984762097385646) (lf 87966299504672) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9887652997285959254020) (lf 107212585435160) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12483674274) (lf 7379454317788934766616) (lf 12483674274) (lf 12483674274)) (node (lf 14698586323) (lf 6051225685288554807304) (lf 14698586323) (lf 14698586323)) (node (lf 16712114361) (lf 573508) (lf 16712114361) (lf 16712114361))) (node (node (lf 10671546515) (lf 131951998779403) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 1026907583170314270) (lf 1482931) (lf 1482931)) (node (lf 6510256157) (lf 720652911562194956) (lf 6510256157) (lf 6510256157)) (lf 141304358969537)) (node (node (lf 86441664369572614550765582) (lf 954870336271843392) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953542813) (lf 1135039060378615872) (lf 12953542813) (lf 12953542813)) (node (lf 134155788370084) (lf 1062927584633323534) (lf 134155788370084) (lf 134155788370084)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 125905424130211) (lf 109960827043884) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768159698950) (lf 16576462916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056437) (lf 140748226822176) (lf 2056437) (lf 2056437))) (node (node (lf 783713206245908614) (lf 16107724944) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11142328850567662002214) (lf 1080956280014962716) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12618104419007622332438) (lf 9445471630853560107016) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9372081034554964132026) (lf 122052099571782) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 101715631349897) (lf 1116999921246863400) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 1080966176425066536) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 76970512121868) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9482770506747171569856)) (node (node (lf 8191075032088930599054) (lf 1135017070347386952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 9298185957018279116896) (lf 4362592303) (lf 4362592303)) (node (lf 7315742819) (lf 129751902421006) (lf 7315742819) (lf 7315742819)) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 11745435815) (lf 1144019868133081152) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 140754065293382) (lf 1794253) (lf 1794253)) (node (lf 8121131093) (lf 11006427172) (lf 8121131093) (lf 8121131093))) (node (node (lf 792713258540826760) (lf 1035935126880305176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403384938639) (lf 9371729701549977747484) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950549) (lf 1071931485487415304) (lf 16711950549) (lf 16711950549)) (node (lf 115457138711704186634747966) (lf 1153043558988234832) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 981886983952629915) (lf 878300895061114926) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639465) (lf 131954280759340) (lf 3825639465) (lf 3825639465)) (node (lf 6510338081) (lf 1152998479011381260) (lf 6510338081) (lf 6510338081)) (lf 3326217)) (node (node (lf 87046201075363972919820312) (lf 1144031966183538774) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819226783) (lf 1071955126732570632) (lf 12819226783) (lf 12819226783)) (node (lf 1639370194860933164) (lf 10335322138) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473723))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 89462576903014139050622984) (lf 1035951069262037088) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 6375989319) (lf 16577822828) (lf 6375989319) (lf 6375989319)) (node (lf 16443416757) (lf 1071953475719954480) (lf 16443416757) (lf 16443416757))) (node (node (lf 5704458245) (lf 1116999920441557020) (lf 5704458245) (lf 5704458245)) (node (lf 132504104607919) (lf 8412724189696705167388) (lf 132504104607919) (lf 132504104607919)) (node (lf 778331) (lf 8190993956846249820172) (lf 778331) (lf 778331)) (lf 70927023841401)) (node (node (lf 10537361549) (lf 1035935128759353396) (lf 10537361549) (lf 10537361549)) (node (lf 12416524441) (lf 9371846805035894243374) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 87970459942926) (lf 15504023779) (lf 15504023779)) (lf 3326229)) (node (node (lf 123705863938201) (lf 136355549569144) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 12013649934) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438291503) (lf 6493992592248802672672) (lf 69826438291503) (lf 69826438291503)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1134992877669023772) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 1112519960850972708) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141303419363505) (lf 1153009474127577120) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 112160656195725) (lf 13087408172) (lf 112160656195725) (lf 112160656195725)) (node (lf 128655344124066) (lf 9150395792063801491480) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698569875) (lf 693629114774667272) (lf 14698569875) (lf 14698569875)) (node (lf 8523849851) (lf 122052099571780) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429642887) (lf 1144021518340046878) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 9371846796239801221150) (lf 1482805) (lf 1482805)) (node (lf 1567305452923551772) (lf 6493992581253686394892) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 141304224751857)) (node (node (lf 122606352326811) (lf 1035935129564659776) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980074653) (lf 9371954905720602493000) (lf 16980074653) (lf 16980074653)) (node (lf 61029808365639) (lf 999877188910628878) (lf 61029808365639) (lf 61029808365639)) (lf 3326241))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 16107307052) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 1466436) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056439) (lf 792723699068698660) (lf 2056439) (lf 2056439))) (node (node (lf 927837191354310790) (lf 878287699444989976) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879702671) (lf 837755296490553372) (lf 11879702671) (lf 11879702671)) (node (lf 1108007568553951382) (lf 96766150443016) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224768237) (lf 140746078945350) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 828750302635278472) (lf 107214463729708) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564851) (lf 1080973873006575656) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 1062926485121695756) (lf 140202833862815) (lf 140202833862815)) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 1026937276360065108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 9298276029010826690656) (lf 4228341791) (lf 4228341791)) (node (lf 16040960235) (lf 87971265249306) (lf 16040960235) (lf 16040960235)) (lf 3424565))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419399) (lf 1117002668415320136) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 1466448) (lf 1925327) (lf 1925327)) (node (lf 8389566517) (lf 999889283538616356) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1144021517937393688) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 9150422815860589019164) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711852185) (lf 1071931485487497224) (lf 16711852185) (lf 16711852185)) (node (lf 141304358985951) (lf 1071986461069115472) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2214830107) (lf 1008913530592428078) (lf 2214830107) (lf 2214830107)) (node (lf 4362543129) (lf 963886874261880876) (lf 4362543129) (lf 4362543129)) (node (lf 8657838161) (lf 9445732841830971326476) (lf 8657838161) (lf 8657838161)) (lf 3260685)) (node (node (lf 88521357631641) (lf 1117015865977405536) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738356162593) (lf 98415686483980) (lf 35738356162593) (lf 35738356162593)) (node (lf 139104396091621) (lf 10335338522) (lf 139104396091621) (lf 139104396091621)) (lf 3375425))) (node (node (node (lf 7379382255801213173892) (lf 3441021) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 1144037460319125600) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989263) (lf 17181892736) (lf 6375989263) (lf 6375989263)) (node (lf 974951) (lf 1071953475719970864) (lf 974951) (lf 974951))) (node (node (lf 10182981046451145162756) (lf 107212987269150) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 132503030800529) (lf 9298185919634883772444) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376087579) (lf 5903651734897633214476) (lf 6376087579) (lf 6376087579)) (lf 70927023808577)) (node (node (lf 18144022454287) (lf 1144021519816441908) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 9371846811632964010042) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 738668408778031118) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 106113677861009) (lf 1144050657881211000) (lf 106113677861009) (lf 106113677861009)) (node (lf 17248559289) (lf 135800021450778) (lf 17248559289) (lf 17248559289)) (node (lf 13503584176538181550126) (lf 8781388857392947822624) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3162443))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 155655) (lf 155655)) (node (lf 8265006124671624773784) (lf 85771571003420) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 98417028759584) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203907735727) (lf 87965628399648) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 101716168319113) (lf 138554572406908) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513262256791076936) (lf 76974940848136) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023639) (lf 122057602613296) (lf 2023639) (lf 2023639))) (node (node (lf 2080579607) (lf 900827138461597726) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564880016) (lf 9372080982320913285148) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16846119067) (lf 693631313797922828) (lf 16846119067) (lf 16846119067)) (lf 70926620958785)) (node (node (lf 52231030448159) (lf 1008913531397734458) (lf 52231030448159) (lf 52231030448159)) (node (lf 1532059) (lf 9371846814931498893376) (lf 1532059) (lf 1532059)) (node (lf 64328208785445) (lf 792711605111881742) (lf 64328208785445) (lf 64328208785445)) (lf 3277083))) (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 1116979578671136798) (lf 55528357437477) (lf 55528357437477)) (node (lf 56629748359175) (lf 135801497845808) (lf 56629748359175) (lf 56629748359175)) (node (lf 140753663541424) (lf 1153009474127659040) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 9961593097067773902854) (lf 109964250185800) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1351139265060642852) (lf 1144046256949018648) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 7852433477) (lf 6493992579054663139336) (lf 7852433477) (lf 7852433477)) (node (lf 16980599019) (lf 14898937924) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825475609) (lf 900827139132686376) (lf 3825475609) (lf 3825475609)) (node (lf 516153) (lf 1135039058096914462) (lf 516153) (lf 516153)) (node (lf 69825498701911) (lf 90169349013516) (lf 69825498701911) (lf 69825498701911)) (lf 141304224555201)) (node (node (lf 122608365609119) (lf 954873085252239432) (lf 122608365609119) (lf 122608365609119)) (node (lf 105565599989916) (lf 9372081006510169096264) (lf 105565599989916) (lf 105565599989916)) (node (lf 135255904018658) (lf 9530114062) (lf 135255904018658) (lf 135255904018658)) (lf 3375401))) (node (node (node (lf 1006706695) (lf 3457383) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682161262724) (lf 1008908580776837178) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 876623) (lf 12013142086) (lf 876623) (lf 876623)) (node (lf 2056371) (lf 90165322743844) (lf 2056371) (lf 2056371))) (node (node (lf 97316511015049) (lf 878300893584719896) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458762415) (lf 1116978477548273692) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101255881) (lf 9127362568) (lf 15101255881) (lf 15101255881)) (node (lf 17249050861) (lf 15972810822) (lf 17249050861) (lf 17249050861))) (node (node (lf 85232590957989897477251082) (lf 123158389325868) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023615) (lf 9150593959243499175976) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161194654) (lf 1062926485121712140) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3416479)) (node (node (lf 53328528793625) (lf 1144030866671910996) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 1144052859924365436) (lf 12953575611) (lf 12953575611)) (node (lf 1925347) (lf 792718201510559770) (lf 1925347) (lf 1925347)) (lf 3424567))) (node (node (node (lf 9740205152083657170948) (lf 3408249) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26940786663461) (lf 1135023663994601556) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480269) (lf 140746078945331) (lf 15906480269) (lf 15906480269)) (node (lf 16712114389) (lf 8781650068370359042084) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161240211) (lf 878307490923020316) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430828) (lf 8265096193911231774748) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1117015867253227720) (lf 140746616209416) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140203773386943) (lf 130857722298476) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1946378253) (lf 1135014320159031342) (lf 1946378253) (lf 1946378253)) (node (lf 12953526453) (lf 131956696973356) (lf 12953526453) (lf 12953526453)) (node (lf 17248821471) (lf 6051225688587089690638) (lf 17248821471) (lf 17248821471)) (lf 3244303)) (node (node (lf 106113677910169) (lf 1117018065000661092) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806492703664705568800) (lf 9395658764) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135039063399416036) (lf 1062934181703188506) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 954848892573876252) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 1112519960582537248) (lf 565315) (lf 565315)) (node (lf 9372026984762366017710) (lf 1062937480237973536) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1206980094170578948) (lf 109964249595915) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 792726454291169416) (lf 1144052853481914492) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 184724396580936) (lf 639585918440816648) (lf 184724396580936) (lf 184724396580936)) (node (lf 1693419988264583224) (lf 140749300564016) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10671562903) (lf 1026907583170502686) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 1080956280149180446) (lf 483379) (lf 483379)) (node (lf 8389353557) (lf 6051252709085342334988) (lf 8389353557) (lf 8389353557)) (lf 141304359002305)) (node (node (lf 52228882882575) (lf 1135014320964337722) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845889723) (lf 9298167925027583557696) (lf 16845889723) (lf 16845889723)) (node (lf 134706081079461) (lf 78070023749646) (lf 134706081079461) (lf 134706081079461)) (lf 3440927))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 963862688898400296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 4698177587) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007699) (lf 9445732852826087604256) (lf 1007699) (lf 1007699))) (node (node (lf 96216999387271) (lf 125357412974692) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026184060943) (lf 756690502258327580) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641470535) (lf 8191093033839028895752) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114816731) (lf 15972810820) (lf 17114816731) (lf 17114816731))) (node (node (lf 88520954929289) (lf 1026927928699289640) (lf 88520954929289) (lf 88520954929289)) (node (lf 516119) (lf 1134999473395957800) (lf 516119) (lf 516119)) (node (lf 52232909938719) (lf 792710504929165324) (lf 52232909938719) (lf 52232909938719)) (lf 141303419248833)) (node (node (lf 122606218043535) (lf 1035937878545055816) (lf 122606218043535) (lf 122606218043535)) (node (lf 138551351476380) (lf 1117024663211278420) (lf 138551351476380) (lf 138551351476380)) (node (lf 1108016365720846502) (lf 122055320911886) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440943))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 6912548903) (lf 131954281414720) (lf 6912548903) (lf 6912548903)) (node (lf 12175328519692063621130) (lf 1466438) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007157) (lf 1071946878650187812) (lf 2007157) (lf 2007157))) (node (node (lf 97317584773261) (lf 954870333587488792) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819226767) (lf 8486285986010308657180) (lf 12819226767) (lf 12819226767)) (node (lf 14430052505) (lf 74772159971336) (lf 14430052505) (lf 14430052505)) (node (lf 70927023726687) (lf 14898937936) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 120409073885339) (lf 136352529055788) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361316282518) (lf 131953475354668) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 9395896332) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 53330676293661) (lf 131955758227542) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 98415418146824) (lf 12819325103) (lf 12819325103)) (node (lf 59930565189677) (lf 84667093516314) (lf 59930565189677) (lf 59930565189677)) (lf 3359035))) (node (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786647049) (lf 1135024763506229334) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1153057309192093790) (lf 6376005711) (lf 6376005711)) (node (lf 16980549813) (lf 96762392510512) (lf 16980549813) (lf 16980549813))) (node (node (lf 5704687635) (lf 1008913529384468508) (lf 5704687635) (lf 5704687635)) (node (lf 97318524493969) (lf 9298113862040845713436) (lf 97318524493969) (lf 97318524493969)) (node (lf 1117015867253129368) (lf 639588117464072204) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881518900173848766)) (node (node (lf 237581) (lf 954870335466537012) (lf 237581) (lf 237581)) (node (lf 12953526441) (lf 1135043453861691436) (lf 12953526441) (lf 12953526441)) (node (lf 140752589668512) (lf 84671925010446) (lf 140752589668512) (lf 140752589668512)) (lf 3195157)) (node (node (lf 123708011454623) (lf 1117019164512288870) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575601) (lf 1153057303689166860) (lf 12953575601) (lf 12953575601)) (node (lf 1135039063399366860) (lf 8781650062872800903194) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 1035913685866692636) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 98417297195044) (lf 55531042054213) (lf 55531042054213)) (node (lf 9372022478413690945710) (lf 10737991712) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85771571798148) (lf 107212853870620) (lf 85771571798148) (lf 85771571798148)) (node (lf 15704899746) (lf 8264898033328603856920) (lf 15704899746) (lf 15704899746)) (node (lf 14295916691) (lf 6493947543058389352456) (lf 14295916691) (lf 14295916691)) (node (lf 17249018041) (lf 129749620408388) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642899) (lf 131954482855966) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 1134993975837818910) (lf 1532083) (lf 1532083)) (node (lf 8389402653) (lf 87970325725196) (lf 8389402653) (lf 8389402653)) (lf 141304358904033)) (node (node (lf 88521357615255) (lf 963877535526600768) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123835) (lf 1144046259633373248) (lf 16980123835) (lf 16980123835)) (node (lf 1099008066820260004) (lf 1071934784022282254) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 116557896908844) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 12013142084) (lf 1646665) (lf 1646665)) (node (lf 2007267) (lf 8781713116566119088160) (lf 2007267) (lf 2007267))) (node (node (lf 927828394321764486) (lf 136352529252472) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 91277957943850287122137102) (lf 9150341751067296202780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248573974) (lf 792708305905909768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 655430) (lf 2072701) (lf 2072701))) (node (node (lf 10805780617) (lf 1135014319756378152) (lf 10805780617) (lf 10805780617)) (node (lf 1515687) (lf 1080969474959999016) (lf 1515687) (lf 1515687)) (node (lf 140202833862875) (lf 76971183210508) (lf 140202833862875) (lf 140202833862875)) (lf 9482770506746634698944)) (node (node (lf 8191210140627843104918) (lf 1144024269602144328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 1117024664016584800) (lf 4362592287) (lf 4362592287)) (node (lf 8255283307) (lf 130851414065166) (lf 8255283307) (lf 8255283307)) (lf 3309873))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 15503532199) (lf 1008916277358231624) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 122052099571763) (lf 1925325) (lf 1925325)) (node (lf 8121131061) (lf 1062939679261245476) (lf 8121131061) (lf 8121131061))) (node (node (lf 792721505079378060) (lf 131954482806808) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 131404458745999) (lf 1080962877084827676) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101239449) (lf 1152996279988043784) (lf 15101239449) (lf 15101239449)) (node (lf 115457138711704186634616894) (lf 15838576720) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981886983818403986) (lf 878307492130979886) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 1008916274136809516) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329681) (lf 122055186694156) (lf 70925010329681) (lf 70925010329681)) (lf 3178765)) (node (node (lf 10625756967207516225564) (lf 1026943873429831776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 806222408020246540) (lf 17114325167) (lf 17114325167)) (node (lf 1639378441399517228) (lf 1071941381092048922) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3506491))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920724719606218145828) (lf 131956428898400) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449731143) (lf 15972810803) (lf 7449731143) (lf 7449731143)) (node (lf 9298276040562678857908) (lf 96762392526896) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5704687641) (lf 1135014318951071772) (lf 5704687641) (lf 5704687641)) (node (lf 132503030849681) (lf 1080987066340999196) (lf 132503030849681) (lf 132503030849681)) (node (lf 745555) (lf 78074720927756) (lf 745555) (lf 745555)) (lf 70927023841377)) (node (node (lf 10805813389) (lf 131954483036212) (lf 10805813389) (lf 10805813389)) (node (lf 16711622825) (lf 1144046258425413678) (lf 16711622825) (lf 16711622825)) (node (lf 15772459235) (lf 8707583856803861233678) (lf 15772459235) (lf 15772459235)) (lf 3375385)) (node (node (lf 106113677893777) (lf 138554572824700) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 1112479278249050138) (lf 141300197744801) (lf 141300197744801)) (node (lf 13503584176538450182222) (lf 738678305187987488) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 1144000076923781148) (lf 29139809902627) (lf 29139809902627)) (node (lf 11953940559313576148996) (lf 1153019921904435236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141303419347121) (lf 999887084515360800) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 112160656171140) (lf 107214061830190) (lf 112160656171140) (lf 112160656171140)) (node (lf 26941055082509) (lf 1080973871932833816) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 84671522357256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615723) (lf 655428) (lf 8389615723) (lf 8389615723))) (node (node (lf 7895918115861830975622) (lf 107213658357800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363716797751741530148) (lf 1080980469405351966) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567320846489042972) (lf 738667309266403340) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 141304224751841)) (node (node (lf 88521357582479) (lf 131954483134528) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953493661) (lf 1117024662405972040) (lf 12953493661) (lf 12953493661)) (node (lf 61029808136231) (lf 9530032142) (lf 61029808136231) (lf 61029808136231)) (lf 3391779))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 810740302977712260) (lf 138548129792044) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535120437257) (lf 2023492) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 792723699739787300) (lf 2023651) (lf 2023651))) (node (node (lf 79724190736521) (lf 878288798956634136) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040468655) (lf 900805692213264412) (lf 16040468655) (lf 16040468655)) (node (lf 15101255893) (lf 8781442887394336833544) (lf 15101255893) (lf 15101255893)) (node (lf 17249050875) (lf 14898937926) (lf 17249050875) (lf 17249050875))) (node (node (lf 1269787) (lf 107215269134380) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 9150485872852442087464) (lf 1466535) (lf 1466535)) (node (lf 140202699612319) (lf 1152998479011282956) (lf 140202699612319) (lf 140202699612319)) (lf 3195139)) (node (node (lf 1318945) (lf 1035944475614822484) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 9372063005305799114848) (lf 8523341883) (lf 8523341883)) (node (lf 16846266603) (lf 738675006653104154) (lf 16846266603) (lf 16846266603)) (lf 3473717))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503581351) (lf 1135017066924834888) (lf 15503581351) (lf 15503581351)) (node (lf 1794243) (lf 974928) (lf 1794243) (lf 1794243)) (node (lf 7852564565) (lf 11006509092) (lf 7852564565) (lf 7852564565))) (node (node (lf 221203) (lf 878288799225069596) (lf 221203) (lf 221203)) (node (lf 35737416622125) (lf 9297996768450533867548) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950537) (lf 1152996279988125704) (lf 16711950537) (lf 16711950537)) (node (lf 141304358985919) (lf 1153051255569743952) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 18143888236557) (lf 1026927929101942830) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 1117009263874179116) (lf 8120705081) (lf 8120705081)) (node (lf 6510223393) (lf 129751768203276) (lf 6510223393) (lf 6510223393)) (lf 3293453)) (node (node (lf 88521357631633) (lf 1135030264486920288) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862583857) (lf 135799081844748) (lf 70922862583857) (lf 70922862583857)) (node (lf 132507057823949) (lf 1071941381092065306) (lf 132507057823949) (lf 132507057823949)) (lf 3408193))) (node (node (node (lf 7379454313395251101828) (lf 3539325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 131956697333860) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731087) (lf 6051162634893771505672) (lf 7449731087) (lf 7449731087)) (node (lf 974935) (lf 999895880608383024) (lf 974935) (lf 974935))) (node (node (lf 10182981059645553180690) (lf 878297595452440606) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 132504104607889) (lf 1117024659453181980) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967070931) (lf 6051225687487578062860) (lf 14967070931) (lf 14967070931)) (lf 70927023611969)) (node (node (lf 52229017165851) (lf 878307492936286266) (lf 52229017165851) (lf 52229017165851)) (node (lf 1414197357364863026) (lf 1080980471284400186) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 59930162520133) (lf 738668408912248846) (lf 59930162520133) (lf 59930162520133)) (lf 3522841)) (node (node (lf 123705863905425) (lf 1144052856904466556) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953460897) (lf 1112511164086730778) (lf 12953460897) (lf 12953460897)) (node (lf 140203907735787) (lf 792721499911225376) (lf 140203907735787) (lf 140203907735787)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p32002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a042c43d0915020e0418013010941462e2904f857e0a5a78ac0491fbd092619886311e2a1f12120c249002e0902826c05905aa02e20d4c1a9069d40a6814847508ee3b4a3e6c3310fce1f323c1c8750f05412e1a78059059602f2824c7510eb321d43ac48599332269437d89a0904b209442c87eea08f1abc376504589523ab2821c2cf069d1e061698ef68b87190c2e185ab0c2d1db63c080fd10e61db2820c137041540fe10a829a908b21ac422503d8b8a0a6242fc85f0c6140ee00e8242a073007411f502b85a617148154791906a1e423b7c8211015019e43a876e80cb019c0008064a06f04043b8c8630ee140d6019803b1a6940ce3c088730fd120664358818a063007414a502f80a202fc05c50078dc2401a816c8130f3b1f6c3ce502b853a007405e5029a04e3aec23d8eb4a04f11c42378ec09feb06747fa502580461192811c37d0535408628181549fb315ac7ec501f8dce152280ec6e10c25406e021809ea03310543265017842a0a527d5c1711f56026280ac3f704153eae22a8152889311242228faaa02700540ab50118086403e10a823e8ec31f6c3b0500d803a02e23cdc8590f35208643a8820a01717143095009802602da803c5670a91401605d80bd2007014406d500185a63ffe2e28f449ffb014405f80b69ff7042c7c54ff980a2031405b4ff78b8a0a727fac50302a53fce01580909fe31edc4084fef888e101a7f6c6870d0615327f5c45508a23fa634386830a853f9e22b82cb04320a5a7f2c1b107ae02f27f1c0c91fc30b2405c4fdf8056018a7eec15f1f8a037c7d3478790b21e1a7edc61d0c253f6637085489faf1afc362864c9fab0e2435a4fcf842a090a203cfcf01210fde1fb8407069d3f4e2298fd186360c640134fcf9e06175a1c7c38f0d693f3639d86070e693f2e16980b88f6f20b43db4fc99026209c24484450a393e8e01b8fa29f8f119c04f4fc5810e00cc0b4808e9f87067c0d1834e9dd3093c7744f698abe123a429c033012a3c0c2ea454b905a214a2a3c54b08b6151a302c45d08c615122ffc6050bfe11923b1c68307a63da2376c6830dd91d3e3b188730e9d3f0619c83350379201e403844e9f7f1fac4054fbd81223eee2448f878ec21f6c409475390c61d4a440cf871101213e43a884e9f7313bc27487111f6f199c34c4fb5879a1c642054381861e05041c04fb3861e0e027d8c88311011a6634083770d313ebe27e818d02893eb61a2840a9f57037c0a24fa99f4202423f5c8750fd53e9e0a28fa59e0e1d5a7d1c08f083a3e863b087db0fe53e7e33e8ee88fcb1f943f3887e8f7b21ac3de47cf91061f3a7cece811cf610e47394f9b84ae16aa7ccc7df07c512d6085849109693e5e34185390dda0d1425e4f958d021a627c9c13700f93d8e3408f629f2304dc1034f7b8cf20d647bd4f8f8d020ddc7b14f8d87ae18427c5c6790caa3bf434788159f0e2052789c27706623c4c3d34f378cde0c923e0c19306623cdc3c7474b8e961f027c4c6830d4a1ba27b5c6851ed51f0e198868f0f863e1e44188648e8f1d1c3e8837e9f030d8c33c8f808f5721743d54f858fc221a643588689f0704b43a4886e9f0309ec3478f7f8f5621744364f7d86c619e41868657044a3dee347831f03731eec43341b5836a0d140dc4cfd82ca33f27bcc1d30eb221d43cb4f778e961f927bac3e31ecb3d94096477990d61de27b9cc9f02ce321a7b8c81b108f21744234f6f8d0219947b583370d313db6340866906da1a627b5c5750b551eee43d87ba9ed31ac4376474d8e9a1f0c1984f678fc21ea643587a89083220c4204f658ef221ac3f04f638cc61a627b0c36104f604b43d5885d0ef53d7e33983249ebb1f741f14f5b826e02027acc43917991df608f834e8e931d243be4f57862e1a0c358864c9e9319f42b88f48864b0c541924f5587763d4e350837e9ea3089c13b4f4f9082220c3d34f4d910620527a5c6a50dd53d2621285a29e8f17047a2c215052d3d0e59880fc9e83084c1314b318fde1dce42c87728c6f0d7c1ac8b308b330ed41f583311e261f722c9c5930c6e1662787c44f012a3c3c3fe4f3f97262f0c37c8bc49e7b19c42c84f3b88ce3ce6021809a8fdb21443d7c8630fd912de33f84b6856f0adc19887af1e6f21ac3e347b190ba1ec2149c2570b590a3e147833705253cd601a829f01221ed6172875910ea1ed2799c2bf0c211d0e048875b0e861fb420f4f318a3e3cbe3ae8f2d90b22092795c40f0b0a107a794c40f0b0a00f420f4f278b7a11923d2c82d0f493c9625485209e4713fc3264385870a066c0a84f21855e02a278fc50308c91e8e01a87a30123021c0484f1d807a09bc21d8f1b8092018a054c08901513c6615e80b89e2f0dc42054817896618c440b8f1590f6217a3fac8730fe91ee619887b91e27220c3e14f11850a01fa787c8730ead3c3602780a89df70f643528efa9e171d5c784c8730ec504be097834e9e0f21cc3c04f058f0621d43b24f0390a620b43af47a3845e1d6c43187a29e030cac19783e69dff0ecc1bfc30f06fd3bf624884b29df71a0c29e870d0dd93be63428257069d3bde24280bc9deb08d411d80269de70edc0e483ea8c171a0c30585af84be16ba778c4bd022613c2777c3531ddb0c34115831e9dd70d4c1f24ee98ae21682345c6790d152a761a9835d1539) (ReplayFast.packedGroup 6 0x1aea88ec1850aaa447289cd1170ed6209a89bc5c908c908c60be8fdc81df03bc1185135819a026a899c58522213c660288f18a26304ec099834ea25f1d647e2512d88f61f1a895c417133544a616a82d7069d410e1659042a24f06bc0d8834e9e23010402880c71e2142ae2aa90aa9e33031c78c5125846e009a891c17f09fa0512832d0650e79435e0b490d7221910ce218843308ea12ca0d5c05700b20d3a0d4c1ab035144861278f4f1079207e3e6881f096620ec27b851ca14713ec0be90a30289447e3a687a704f5447688b81d30f361da288dc04100fa020414280d6a22f11f488b444982fa1124053511981be03f288bc185014d4456027847902fa057c889c0a71e16023a888c5b30ba93c7e2de8f1ea21f011c03050eba1d6023a886c12500c1442e2e28f1ea213119c80d5107818228b2882c4672207033c04e51019f4241c287fc7730eb943f614f8090a1d343a478650fb85720a5a87cc47d031a02aa87bc233004d43d60d284831ff143ce0628485209a3f0c7fc50f1818a43be0288fcb890a3f2a876c219004d3f8e2428fe2a1d73e8420f50e98eca1d6404850e781be058c41f50e584361652871c4310552166c30850e185a60a7286fcf6b0c21433e23e90cea1bb008412150d3853e09bc8698f14a14f3c248538f0ca1b7170414b47a380121e8a282c5050c9943661698f469003210c4008588a1af412404750d5853e3c74869d0491fe543460b784a910f5433e0c680a6a19b119c865c03f0196026a864c4a901f9431e775807aa18b12a420e50c38eae0252860cf0b012942fe39d87390d4a1bc285ec3d30d621bc2318c589105218c285dc45108ba17a285cc8470f8942de05b8057069d42d62de861b0bd1421623f9084a1671e1c22750b1881e012421d87450fe61072857c041018a014414290ad826e01ea7ecc4830a910c2627e88070f120512182c0410c360344142830506120c2c161812f1fb142ae27a851c825f04d409750a98ec2023a853c2a91e8d425e84b90a48fdb00ec3f650a581be05940a24119822a046401350a38f0e1da405350a181be051284fc3430519427633884aaa1371ae42ec50998ce2165a2e6c5cd0a41425e81990709e3f120478f502381be13ec0448785055202a43b287830022417410790228f0b0a5c14c820f06fa1d043c28148a12b41a420f509388a20262848c43b0839423e09b8082a11b010c04b508b8e9204b2844c56d0411421e82d807a8fdb17543f69070a10b011c79050838812034410550818ad2151283fc6170a8e166c2568434a0fb0aa47a2507b89f6051a3ecc7d9111541e60b78092a0ef005c14b50758a06217a839c18f0f9941c62548420a0bf1b8439b505d89f6415606f8148a0830104142807aa0570344820502987ea417a813c02b011d407e27e88729fbb011c0534fd9a0be01ea7d7c04701513e9e22e82969f47024400080a89ef70abc7864f13831a20fc77ec007014d3bc62d982af0bf53bae1408289069d3ba61be8883890a40aa31ec02b1e25170e31e85c290f7021c7d1487981163f72429c08710a51d0e01b874290eb1a1c778487380663e9a435c46d20a90216236808490c7195c7bd4861881e417242fc4811fb12176240901e896b19fc25a483f81163eba41ec67d1dd1168e33e85a28b4b19f42d245a18cfa168220ec40f0839108620784208837103c20d441f881e107a259c67f096520ee33f8efc8d2319e4348468d8cf21a32347c6790d1d1b5e33d86d68db319ec36c46d38cf61b4a36ac67b0da910d620884348287022c0a14149811605220a3c08b028d10b6208842c886710442194431882210c20a2c08b028902ae04480aa863f0c3418f40a581120292056c0890159029e04480a6885f1044217483587663baa047c087011d024e0438092812b021c04a47e7a05211b481347d98fce1f623c9c7e70f251dfe3f3877e8f4321ac3d047db90d620f23a2c7db0e891e263ed87888eeb1f6c3ba476b8fb61daa3e5c8750f95004643a8010903b20d440e421190ba0842414c85d107d1eb642e87ac900b21ec42f473f90f61cfa401c87b10f1200643d883a8fa321ec3e8478b91061e2a3a0c8630e811fe643187f88f8f21cc3e3473d90e61cf23ffc873105118c64308630889f200c22747fd9002113a3e5c7ff089d1f26402844e8f8f1ff422743318f960cc23e2c7c906611e863e383308f3f1f1419842118f42084239fc79f0421004639f80108e8b1d1400847418e82004239ec73d00213c3623c80891e193e6e3428f9a9e971a0c7a5463786c618da149c68505251ba634186e8953b0d7c54e46f18d061bc2375c6830dd5127e209849e8ddf1a0c37740e9863603a22d5c6850b5516be34285ae8b4f1a142d34eef8cc23bba2d4c6850b5116b634285ac897b1a1c25e504d890a4132837c71d1f1d41b606482bd033202ec835c45d1e893e9e043816301be3e9c04a50698fd61d4242dc57d0485066e14482810336065c1a7482d905a216a833c6cf0bf5419610f80faa0c7121416486109fc312147f05061826e083282fc40520b5417601b82a50b0a1d0a82dc05320b50c261fa82c7061141560439054a0b701541a750598b6617ea789cfdf00c20d847894f4f9e9e09da82bc7ed0ba9414e21c803720a6122a82ac02b20a91d563ed8754a0ab0214829c80b0eb2)) (q (ReplayFast.packedGroup 6 0x4b4e237848ca5a3100c1ff8626a59f11c42378ea8a01311c48628fbf20114b3618783bd0f994b2e12785710b454b26238848ca58f3cec0fc9108a04b0e1c14c438b8a0e0e2c81252b988f24ae2318c5b30b7618c2871c04f1e121fd487180a8a2b7030c15e915b0136004c00b8fa70171456e15e845108ae41dc8ad52c588ce0272961c4fb02c20512960c031087e107295fd02f257b455490452bb806e107295cc7f51e12013c21780a7095a488a95bc215070e0a6a95ac04908614ace1518090a563111c15285d4a55f0a8c7f752ad816e082c02b805907ed42a60b688278a3e42a441343f987f20a0c185521fa43e024a955c10b10754aa634e86d2a54f00cc0478f87247d4a96039837525424a8e1a48290a54301cc1ba813ca53f3c4c3ab529d90e21a3a94dced7253310e47625189a312018294bc87509cd4a56024843b00c14a4e13b92919efe1a3a947c215048d3eee7dd808ea51b15c4124528b82be4752944c43f19c540968128156a50f11c4245528582f63bda941c479085d4a060c68fdc941b283450784171429043608680e8a4ff1954346527d8a7a0f64377527b9b06364c2c28db4a4f319e41b281070f41496606f803324b2052293bcc610872314293acd9f031a3772088c111021a009a939c43f00620182938c037012149be23980a8a4db2f44935c43f187949a616682d1069d499e404848aa4cb20242464f139e0e3c2423e8f12a4c71d64930c80b0915497e30c91a2a4bb1a1c34084eaa1d700dc875525b822e009a92cc7870eba025292bc6750649495608a8026a4a7349c2c28d5ea4a30f541e88ff6910b200c4424f67876a0b841268f66a49f3ec4418524d88e602aa925ce9d031a3642924c4730915491e7df848aa48b122c01d91d8a293195c8a452438d421aea3a5c74b10fd21de3e78876a48300dc7d4841ca47f11b4245523d88c6116c91dc6850d06183291cc02f246f011c031523588c6115404f8017053548ce0238c9ea463011c8d24743881e1d0a917d0f9245b3c1441f522ba0b60202914c0150026047a90bc5b308e21f1a7edc6e11fb5392e90b8e4aa44f05cc8f45217a42e397a912c2a30bad488e0bd8544a42f485c90a91dea44305bc8f0921f9e5e147290ed1ed0872477290dd1ef1f894866254851d1e5a203c246521788da395290ac4391ca9484e27a846f0f954846405848ca41b102409b920ca41f013c218520d81a208328f5c7591e1247ac047520b806e462a904c07d00fe095489852079e5a148a89ac03f226948163678534a407005404c5201857a47fe1ff8306885f013c21750a589f642928fec5c1053547ee4128520a3f315b4201820ca3ef1e2441351f5834e082a8f9c41d23e3209428e51ef9f0e12327efc02b008e3ebc0538fdf00c20f0408382dd049a18f28f6c43922ed431e06890c6a3d7000405351e988ae11541c3815723cf008414d51e59016478e3ac91e1806605bc04751df8916477640587eb2189476e024842ea3b33efc20e51d782ce475601b808ea3a7103c01b84a902de023c3ab875b0eba1f1c3d78f2d0b9a10828e8c07d00fe043c7755093807e424c8174f6786b63d9a8e7c38702ad44d62339134a39b121481751cb849e09e2301cf6d047d17be329868a8bcf179c22b85ee8b5f180c2d751c980ba3e028e3c255051909660138fd104b20d3a7b3c27b1ece0faa354c107038e04b2353c6a70d5211928e2c1e5016206ea8e1c3c30da9470621c8488a37f1a9438686caa37b195c34751bb8d463eca8dcc69d0da946de38583d70c0e3d2a8dac6f907720f9a8d9c6010ddd46c61db83e6a35f17fc37551ad876e46ae381835f0d1a46a67c283e6a34f111c406848aa34b11cc245917f0151468e2de85ea9e571a9437647518eb61d643d78f2b0ea2107a8d0c48108c9467e01a919d854a02428cdc551090d466686f8084a2430f6437850098aba121a3fbc09b09060694804475180921d443fb806100c610c41b0912089ef012427a84f6a32f08a418f8277232b1eac3df519381920694105519185523c32886c02d2219463e8c68f8722ed4636015918b82da023a8c4d1750911461e09c8131069d113e2278f2d0a35461624181a5016d460e0ce8208a303157c0be847322f612228bfc76b102545f63e38808a2f720247848fdca2f305f405351778abe12228bac7551025435e024802b21ad437e3fc880ca09b16f430d82c9090a413486f85e8a2e700ac8b8c5d522df3c0c048516d9f0e02428b5c4fb0f950c2606f83089fb306947ec47b39e121eca8b4c47d030a02aa8b3cf0922ad459628181baa2c716f430950e18b8a438284ac43b006242528b0c57d0d6e17b23e4c2a10f91457e233809a8f9316cc3e49132a2b7030c8ad42b787760ada8aec1af016d456e15e809b0172115c00e8296a12b3c742c29094a26f140489b47c98a961f228acc03d0b0a10828abc04f08f2029a27bc4f909ee00c421d842f00c2042420e841f085e10c42538571102d45567fe83d5205d454e24181b11ff9454615780aaa29f00fc89a4f2188fe3c828a6c4a9218a2094855514b8d721584291514986b21a328a3c7ef0fe61dcc3aa9145a28a03f289fc03b009210ec89f5145800e0182891c0df2245450e35883d30dd54506023803b227f4434834d069218b00ec862513d890606b47fe513b9006) (ReplayFast.packedGroup 6 0x47a610a91e8a80f022c27d9305246b485c40451e9870e0a52809c38702ea47a491a9013013d1e7e3e8879ea15705ac25490aaa7cf022c9f3452fa80e114424184850a5e353ca04940d817e424e01f809a8a5f188c21b840f087e10e49f88cd31a8a3b1475f8ec700a202fc01f90930ab24b2403e8a771166056c40488130242132c90b879d03a614bc5354b2d99b6397c150858504de2cb2a05c5910ce608faa03c437280e353c95f94099d6e10ec66d5407886e10fc21c8cd31a8a4afe02880bf007e4afa892c23d2249437600a90dca2bb015c8ae54058886229aa01c45508c617aa8f8c4a923e24312a00c0c9058a068c05a53ffa18a40cc85253fd88e211b466a53fb85e21e5a7d0cfa121894fe601b93f7a2da122a9fac5c10bd1386e238846d1c354fce29e854109d538be2a8855d1c5d4fc621c8e16a7df05b48554a8f88a22a3a9f6c47723b54fae9c9935ea7d311bc9f3c4fd0f8d4f96092910d000e03ea9f1c4fb09ea378a0a3c4fd02fe051a9f0c5c1057a40929efc31b062e055a9eec43909154f6e21c923ea7b316c43e353d7850e01ea282c5070a094f5631385eaa7a7091c1cd85eca5a7156496953d18eb24f0a9e7c41d1f7f3efc24753cd82e606648f3c5c123cd4f2e0108150a79317042f653c788aa4f1623185eca787202c96a53c1a3de023a9dfc483034a02ea9dec019004a08fa9ddc32104814ee6228845d0bd94ede995848e8c8718d43218594a16f3f0c85b53b58d0e046c1a753b38b820a6c9cd90e4a0cf11ec83353b18cd616529d7c03708724e4c91f53ad88ea20229d5c41f1f7e466a9d4c57d274f1adc2f34797818a1e5a224c15d089142c601890b0a147058485150978076425a9aacf8926a94e9632c93509f4711cc7d14f65838a3d9299fc703267d47b623691eca4b3058c92c51ad8ca246b2217c479085d06e61ac81b8a747196477652e582c24b9298cc56b26314e86329868ea38b0f548e250d1881e4342108c31104211cfe188873ea0e300ec8384863861a218a99ec35926794b7e02092de9f5703047d5533587724cd29cfc0cf25c5483e23c920ea6530efc99451bd86b246f28ddc3bf237541d60ce9074a73b059482e5057a0ae107a7f2c4831fc94e6e2e0903ea4af0dac92b4a8f88ba17aa546c41f1f7e492252aca8d14aa1c0c5475399a726122a9cbc0d1272b0ffc18553939f7e107a9c8c3c905b1479e1c391e702a14e3e905938d8eb24e2e4059304a71319cc2c85387857e40927c6cf8d0c1940de01b8313061a47842549036a20300dc88091e0a70b1574246503782de40dc3ad487b881e21ea9c1c473081e02241898311008e10fc018848b0e8a204a939c04924e54e068ee9176a6ff11b421e92b4a2670a84899514d82d645321c2c17307094df61c182bb05294dee2e0838305314de62aa84f524414dde3b091e0a6eb0aa405653738b823d1c1e7903ea6e30abc79a4fa19f4241e29b7d3051f0e4c4a95ec051018a3e4a849c051007e0264849845125794db643487d288b7054c22d80b6a6d7185429a5049a09201929b4c06107820934083863ca33711bc8cd535f88de4d7a9b3c047222d451627a851ea033104c80c512382ba448a7e4c0c31fc1122622284888eeb157c21f8031095204940b58fc90eaa1dd48a2511982ba44629b2c02f04de4ba2983d3071e1911d620884f508ea1f1a9b1c53d0dd94d8627a8520a2f711cc8bd9176a6bf1564244442f887610ba9aec47322ed44b627a912ca6b701440638fe0a6b30a7c04a47d98902169a30ac3bf0d460dfc3ec86d48c1f185422e860e83734cf40dc9148a6af12ec2a253558dde1d8c1e683aaa6a70afc7ff52438cb2490a9a8c5d10d754d3e329934d86c61a32921c5d124854d2e1b2927ea6930d8c3484f65820e0d747b291b0a68f017413d53458ca21a329a1c24d04ed4d0632e831ea67f0d7c32886a10fcb0f9c3f286baa67b195c18f533b821e06ca99cc6a11f654cde1eb86eea66b1be4999c69d0dad4cc63dd831ea65f200c433532da2fe43e28cec037233a3e848ac51ab8ca246aa995d12f10154ca635186d6a64f186c8d1532586d219cc11c8324a64715f48755321809601343d050e388f2438a98fcfb10f4d4c763d787fca63722b40134fab833205c47d580990036114405b520987aa482298cc6e3034e152298bc6650d314c563b5882e9fe33fc4173531382da024a8e6c2d32399050e0be815f01561d943ac8783011e00140a1531180820c84143823ea61f00fc06592e2a61b0b941ad82e6a1fb00d487e530b869e410c1c18294a613157496b40e181c2041c0a2530785523ffa940c47d25011ece3d982e4a60b157c246530388c2185a980d175091d4ba6024843d25d14bfe1a4828aa5d34ba404252fd8b8a185a97dc0d1211d4be622b829aa5ef0df481f476f8ede147a97ac461004d4bce15e80b4a2fb45f424352f180960604053503b802640ea977c0411f9d4bb62ba85a6a5d711cc023848b25d345d403152e7887a02148ba8f14a5cb13ec0be8146a3c7056401082948f2f014414482811f8602d23cad1e30ec902960be81d70f2e1e543c18f090156029422280070289065e071819702a54b8e0bb8096a5c3140c803c481200d4b7e13f8213047d4b7614280d106154b6e2e092b6a5b3163c2c6864ca5af47bc8f052d58aa2))) (q (q (ReplayFast.packedGroup 6 0x3ff40098043230a29fc657d1dd233529fe6578a7f19c13ff606092e29fcf03047e5801325c53f4634386830a8d3dc66718f69818200fc9714f4f818243ba773d4151dcd3ce698e8f289dd315742474ee7a3be11b46a24c1d809218c6018806323b610c49398109183916e62dc86308f27010409a93d68a5f1a042774187a1ea355a001c52f0006061c3c94837a02637223c9cee71c41038686287ef1e5a1dcc3f48f070952059406f84fb27fe4e7407e851d0a4203841de86b9032a15943c9883697f32fe420f4ee7981e336a659c5b125ed32862d984770f8d32562d984770f95205e25384a3102d309e0bd8ee8981f00c409290c5095205ac8a34b31a18a2cc48644a65879a1bba0c3c0030a5e29946078187184e31c62388e8c984f303c0c38c71184e122a638cca1197e11c49c04c65a3ba121a629c80b1ed104ae40587eb1e5238f4018880b0fd6107c406875310121fd402492b524e6018c41e824f02563d3a0c3cc6518a6303c8008e05006217cc0c3841e98cb303c65e4c63a18a12a40b592070fdd314e7458c0f98c6314c8d38c0f1bf1318e60791dd250e40047194c539c62303e6078f69184f202c3f584a92581307641d8f711079306e22b8f44981f303c652401181160042607c40f181e338c8d38f691016306c6598471280e404c64a4c1b8f060b4c2e29013052e0a6464a816106fa0074942907a981f40048ee928719c930362d985d697f315f45fbc0431f9d03b6076873c900315c440085a094cb34cc532852f1abe469c6934be3a69e211c4364a659a2e14bc8008a651ac24a1c4068753024a49cc6a24a658006321a20cc805108620f20a5c84110ca1a3a001c52f0006052c5f18c63184e106460d8f2918ca1fc220cc03f017e19041a68c528297000c2978419029600fc05f809b08a23ff40bd809702ea4ffc5fc414b807e02fc320834d00a2303409d8bf7181e16cc532814b18052fde606813b0c820d346388bf7088e11c45328c1c97ef103c245880b0fd63ca460e9013280e2fda638c03f017e314e028814b842a423404d845108a63ff4013814b01d130366068c5308da4e0220ccbed000504ee24286830d0a0b4c97e400380063a04001852f027631c48e68ee7007e02fc028821501363f9c228845322aa3ff48178027022a1062773ced914fe397a20cc03f08323ce4773807a98e3000c6a7413b80063b5a008c4fb242d000e297800302760042590d235090d29fe2d98a6482770ba409d91cd017e29fa184c08b061129fe2c98a7e82773f446388051017e00fc09d8133059e2c827e8c2e9017e3f442c991cd14ff188c53f906b8b0a37e27e8c051017e00fc03d828704fe31c41678419042a026c228845324aa3ff279cc255007e0a1c20c4ee786d6403a638d06b205d2c962c2941a96430b2c20cc419069d2a0e071802694d73dfc3464a65807a16141509056948b3dfc13c4a3388da11bc73c45f38b0a390a215c62314fd10667e98f3885d3157c01d84a9279d0046001852f00210a4e238846d1d9500467188011030f1ebc4068f688023004405f803f1ffa114404d40119c623b148e68e8b0c4611b401f80bf081e4f7452d880910261e7400882e9052601e45418a010cfa10642c98a7f18e239a47718ee7007a161c2ac859f083a29dc26f84c7150a29ac1b2868f096221940c3874c88331ffc028803f017e22d47e8846d02f60a1c13f81a91be23b8c77393e70ab213f42f9853485d3296c028807b09c229dc2ac8ee2802311b49ee88110f6e014401f80bf116a3f44405848322a6457481782a91642164c53f801104ca0954146837706d20b941748a85148a0f8411581b88023164c53f88b51166103c03d8b25146604ec26784db04be09645358a651506037420c842b1cd208840084b2180b60874512807b164228cc27084e5049629dc542856306c609e47bf8690964b01ec6399130964301ec89881d9862a0c6431d864b0b2209120c3c3dd030e075c07981d88007000c6af4a25850e09fc1a7452d821e0d3a001cd330a5e000c296491580ea13aa296cd271a8a3ca423687af101a4f72001cd170a5e351423693dd10162044001930b0abe0aa441687b70fd62fa40208051081e085416982cb059e188c6b091310b6617ec2968915144a099403b82e9038a2802512c2430afa00ec20f491581022a7c13281c505d114b63668915144a2c6c59287cb0166131c279854d164214b46ab530b800602c45f4804100a2085416982cb2622188c98588b524a9000e6a2846d27ba2024028840f0006505c8028ef7090635846ab85b327ce50768f48d08a82f351423693dd10122fa4028840f283a0a1c13f8077035202e46848483090a022c6ab94171ac150760208ba1842a3d1411f82430b8e4e22001cd450a5e000c5acc5b11e89000e23693dd10161fac427840f16b2107c20d85d30006143c3e54b59808215f410a8b590ba2400414a82470c460e6c5d04b59a002188c5ac51a79e5200f42c282a10f5e469c82b541b8b66415aa0cc5410e69505e27e92168a5f49dc2974c658a9644cc8e68c64a1930584018812501be4322596c593051e2cb2656ccad22663372850c15d2141505621c8d448a5f14bca09cc5d0872313aa08c54d099615223e4c08b09fa1f22a07c2d703623bda16ac2d705aa44c23e4c40f0f91156e1f0855b03ad) (ReplayFast.packedGroup 6 0x3eba158c10707820ac431e448f806e123a653c15f02fe156a2fbc67b0cfa17da638c163011d2a962d991708e8711c4923473f88e24fda2f9c26f209243f22bfc5552289143e1548f34894b0144062879321e504ae132831d0481000e09580031d0110ce2b687368493100c0b9820681c70ecc124400382563adc2f980030546038c21d87430afe00dc959875b0ea62a941359241212a1d5c207843325661d5c3af854b010e16cc650850f244910ce001843b248200dc02480610fea021c20780ed094a048c108873f1036210c2d0843281c7038c0958cda954b10ec78a487382f6066443940ed81da0182439cecf203e3792428ca7f0e851ed675b8e2121ae336a071c5f30f6a04ac001887310a2318462e80e290a304ac2f988730c46000c15187b5026e00dc2c98a7f154a3b64888885110aa1ebc3b0842101e60252071d0f50fce0a8c09b80c500a200dc20780410f2601ec13f8fc31ff202d422c82152086009c0718ecf1db216cc6f293e702c6430a439d0f10f6b04ac71085f30f6a21cc0014a7f8b0a397a439c03725661d7479690aa8f6b000c2f9805b025602343da8eb71d9e120c80282a910e60b4c76c4873806e4acc3af882d0f6e152c15185b308ee44cc2fd9225261a0b9c2fc82e5266a167c98f82788f6b17cc001812b02f600dc95987571e0e3b3c0d68de509f642822f9c12b1dad06be25d9228825706bc09584391cf50b563358596835f000c095843f086e10e40d78cd308b6031409b82d5010510ae3da92b285ab09940628051006e3b1415192b30ebe152c3db82e5055202e42428e5522663b1a0d7c1af02560a4e21c843f19a506be001803705264acc3ac880b0ebe152c095843927e206bc72a858525624c120d7c439006e4acc3ac880b27e24b4c75f848318a2313c028875b0ee21d7c3db82a3086e023402081af200a0aa49c582e508e2099476382d5010106be0208c51189e014421b803702f606bc0d681b11bba28940af80810242037c43980fd089a105c4294293a53204ae00182931d16329c6388003052604ac745842b006e122c40587590fd6409c20f85f314fe058c6e64ca790c232ba318c08708da01249d7923f0c62173c9d6442b88560a4c65e4a0188e24fe23a8d16d247d04ae001842b052604ac6388003052600dc245880b0eb2023c0b48e04891f11b43a8412b9d1617c44309001194e37d471e808508da04aa149c003052600dc2474293800610ac1498a009be30a7c72b4a019402338a149d0010526477a53fc19919a128ce238918e940339a486a8ec490af0d9c1a7442b940237c453f80c510ae28cc2154c2d8c66190434084ab09d910ae2c985f3085528ce8788a7e90af28046f88a7f000630ac616813700a203143c990f1008201ec13f90f51466021c2078fc31ff202d422c82a91cf63a3474385b3042a410c01380dd01c6373427e93e902c63254403880910ae1e2424390590a5605126f8ca7f026e03140288003006e2804151886125661d7c3ac87b7101648fc245846b01720aa4172826500f6010472a4a01800629fc8788293026e031401b86231402122c40587590fd6023c07992ba9b97484c4054a7f800629fc73d846d010e38140b69052995f40047214a9f8afa1d0a53fc003006e29fc247c2a3256649043ac880b0916123c28992ae94ff000c53f8a9f1c323b2c656d32b250d2a7e53f8cad0526000c0438623275e48fc8298a5b0afa202c3ac87eb21fa4aec7348041042a090c03980f3153d32b60018a7f0526021c31193af247e414c2be880b0eb21fac87e92bb1cd2010410a824300ee01e40798a0094ff29fc16985c5204a37c253fc0031d8a40042368087247e414c405815f0eb243f46fd47c989f6425a070c04325c5000e3e480e1000610dc53f8caf2811116e02092bc81c31f240018a7f01823b9c71f80e11e9e004c021845b016e36fc6e484851e5216141508de90fe2152c88840e1800629fc0608e3f1dce1f240df840f01423d3c0098029007e010c8c280b708d612146e580e127fe3da486285290fe21fa42a587f527ce32b42d991db1d7538fe773800314fe03043e481991c7e37247fe8013008636fc79487f10a9644cc7e58de89c7f05ec9ff4dcb881e39fc71f8e8508f6372a7a7c0031ffa29fa659ccb327393b9e3e48ed699ab120c0d280bc99a34adc1c3817308c6055253fcd4f0f93000c7738a7f086e10fc3e48cd1007e32f2668d2bd19791f267f38439087e03047fe8013007e010c22d918527fa4a246688cd519361f246554f39997e47dc8524caf807e4af253fc0031dce32bc53f4dcb811613f42d98f38995f03047f38f4f205e3ff4009804308b646146578dca9c8315446324dcb881e39047448dcb1e5200443f4502f9e9e3f9c0608ffd0026010c22d9185195e469c2078e671b824056943801110113eae2a88f69a18a209465f4f4f81823ff400991851dc611bc245880b0fd64114960445b80260054060819902e2116a318c031010a202c404880d0fd61fd43a992c10c62107a65fc4fb0952059428e4cbb8ada405253fc0031dce03042078a7f1e9e3a2c7b493fd197e16cc7d58013008646146538cbb1e521fa49f39013192d3eae2078fab192e00447b8c7e921893da60018f691dcd3d3e06084851e9e3ff400980b702f606649ff8c9694ff03047b88f691fce)) (q (ReplayFast.packedGroup 6 0x1962e58065203e0434658806502be2a7c2884cb182be00dc4308d831dce397a519c4010615057e03285cb146604340af4cad862a0c6411f4a8d890606b405b410d818e04320afc06514660a940308f19057a11ac22e9025010e397c6fc8e551b86057c82946498b8a3cca086c2850082144410a937d262208fc18a83230b2218fc32484150aee421c82d8027256e0432519ca33151a01948178510951b28cc0328061006e35d471085110afa2a32519c2a500c2360c6fc8e5f26ba28067c3920a90af0c5442b448f857e3fda032c06500c21ed2032c0651402123c01b873f26a63392500c06510c232c2247c0611c7e32949a98cad19c904ae995848a80cb04ac2478a0100c24d4c0328e32891f00dc04882db1402123c4308e548c631b8415f900a825718c480f4065806e05a40928fc521d61d6c2be87530ee2019409593e48c63390c9a99027146618c4763502780c24d4c719928723d2202c6de875902c7058c8134e4380c20aa49189049055248c49a982bd2656390a817c57d205d412615e8d74a03f407c31e902f82da43aa80fc86100c237e2802cfb10dad3f8e2be903a80c3018406490d1086e3f8c8028051280202d40cf9413026e4bec7758687185940168688293852650227fec17304093fbe18b831905393f8e15e80609f9703249004bcf988e10ec5e7440581924efc1628569034a3f448c28059090610127ccc363252510168c390b7080a464a79bc3ff06013c5606482bd277d2d560648b549cd3155c2434c779fc600748284b5587fe2a9615e830094ff339c21d8ec8947b1eec7cc4a3b9cd2176231ec5851c95113e1d58f37074d08be23e87c680c318f49a9806114fe113c1178edb1cd2426a030c44f00c2172c21c843f0b263f7c51d8cd28c7b28f403084371cd62a9466d8aa5147a113c11780371b4e3b6c35c863c954b018421c8ec7089e00dc552857d08e2018421f8a3d089e08bc2e580370a22188467380910ebe1d642a5880b181a123438283ff16a928f6227822f0b9631dc31085cb0b262d9c2c28cb101a228f263bc061087e3f2a2e9c01d18ed113e1528061089e174c21c93531ca931de00b807c8ba74d4c72f444f87fe0a94030822f0b96188442892dd089e3c5466d444f80c208bc1528851010e10fc6d38edb1db211fc22791d31d9e13ec6fd8de4889f1ae42d98087081e154c27a912d089e213420b85d298bf19143654851a42a397a2fbc39b0535144614292ee80c31444030822f006e4d4c42883ff043a0b6c2e5862125ba31dc66d8c5f18b617dc76c406190a214441178fe726a60ffc16d85cb0c424b7403047a397a62f441a74061843a00dc76c8c5f18b6336c23f8061011e1e8c0b182a923d237927f3d1dd24913d3e2ae8f6890a321446d34e5784fa0ae418048518a224d4c6db822f201236e22e9c5b30ba5144672b851110a1173e27a851a8a2314441528e5e8a2300dc043840f08e63b9c924880b10121d643f5808f083e10742e785110f8d31ee0b18d6c8f4700dc043840f1f5e1d943ac87eb011e107c20e85cf0a221f2a31ecff31fde1d7c3ab854b1e1218f42eb45f780c23fca117c5f718f608bc152843701a2102401b856d026e020c1069083050a056c0bd808f02e61d5c6e18f07214908be63d85f71e9e10dc0688409006e15b409b820d2106020c0ad8265050a0a0414480950ebe1d5c3ad854b0f4a3c243d7817b086e00dc7ef8421094213a43d18e5f18ba08bc9da820f24a2444476c47a388721e8c72a4fdf8b0a485453f47a388e61e8c0534f4f8b9617dc63d8ecb24f6164c51dc0d114753b2e21b8e6b81a20a148474caf8d021a0c39c4c7b806e021c2078caf0c3a3b2c7ef8f4f054a31ec53f8e63083e16cc23f87e90f8e44b427d8e5d056236fa63dc037010e103c924880b101239ac3ac87eb18f6485a7a7c0371e9e29fc82b85b31db13f7e7658fe7006e172c765927b083e1ebc40687f30ec232bc30e85f701a2102482b8095088e16cc0ad8dab090e153c8304ecb8bee034420485cb00820a141808ecb042a0aec15c8fcf047e0c54339812f0c7e1642765c0d1050a102418080412082007481d823f26220c54339856d0b22420c31f83d520b532be2fb80d108123f7c6578851054a0c1c72f82a5006e021c2078473057e3b2c73548519e9e2142657cfdf195e3f9e1528d82995f3f7c01b85cb24f617dca0d80d1081232bc6db4fdf8bee102496e4fcb94fe397c76c82a50b6645ca71fc2a519610ac60ce8173070e4082030c47f008e1d5c3ad8f090ea6029c05482b100c117de2fb8e3e9cd300dc8b74e3fa8124342657c2bf060d17de2048e3f1cd23f2c1528cb1087e17dc30e8cae9f9738fc1498f4f806e3b9e048875910164922734ce3f043a4d4c73482931dcd3c5621c8cd29dcf00dc2398087081e17dc6728ecb8b66492440587590fd61f2c63dc08f0a2210722fbc03708e649249c1880b1022202440687eb105a3c243a9841f1fbe173c2fb8c7a9cd338fc9a9821d006e0b6c043840f01221d7c3ab87590a96202c63b843f19ca303490b850d259131de048875b0ea61d5c78484730e7e31dc6728c7b008e3ebc053936900c5395e4308d829c874a1c6db4e3fa1a210fc6494e198a0a05626fdc19d19a137d68ec848a997b04bc8434caf806e48c4154830304ca4baa31ec5b120fa) (q (ReplayFast.packedGroup 6 0x1ecc05451c785e2471a88ec16b223948d60c690a51e0a455a897d12f0ec93de60b48f791f89203e2a884f50a3a3cb440792d481db00b407652318902185c30886e10c5148a61519078a44f000c06a521b8afa179a77ec7831e123bf2546c0511519485601b840f010e13ec3e3875718e1482e00c809aa40f06b42a44631890218c2902c37d2739417e2b5905ea4031b1c92f47f781821fda8f9c175203515ee12d857b0b5547ae08392cd253947663958f94a3a31c0c0dc51c1838a46c28cfc31f232a09e220cc67d0ae210628ccca8f0c25294e37a8a52a32702e41ea80b6a31f05ac0b78d168a771a8c1bf45378a7614dc2324b1b97322c6c2958ba2822f126c08b80e89dcf46649bf4c1197ea2f3460080611dce304492488091e1211cc5e68c0100c245c45ea82a91f5e2f2a8b9c2a922e30c6418b82949dcf00d460082a51dce2fd28b7c783028945b60bb91089883140c18b831b1881459e240901ca2cb05dc9624fef818e000a639c317062a31ca693c317273531ce1ff83a6988306740ac4c3185b23fba600d07b18e52f3683d8c3118022f3416d8003188130c65e68c310546349c405915d8eb241e2693cd27189d30c66188be8a1c30c6418b90e09f47202c40487591e123e8a8aac2db21e5454e433868ca007121477b90030175349e91f9413187911162af803b270212a422291f2986330c45e682db21e600fc02880bf1a4d451e0279058a28b11b490e4c31979a0b6c879907b179a0b6c8a2800318222f2c137802f25d230c28a2c043179a0b6c19f833306320c54148823ea247026c886c457207d3ff621e8ffca1e70cfc19e8319062e0a5414d85c505b143be21e910c9813192c31d8319062a010c2c88246979b2f34600cc0918022fd286bd115000a428a863c80b23d62022600cc01218711cc3da5095a8260192600cbe92166430c84a8c00a18705d460050b382fa11cc06f92c30f0e203c98250af814e3c2440484732609426e239817d1fba425e78488092609123e18c8317091d425619e8341062e0c6c0a8916527bd424e8b38756a0f70c6418b91fca0c30aa47fb4fa7887e43425eac2851f4d2f366048c2b20f62f34935906117a92f366278ffd018e2f245e6816908da157c7dd4f59887e3d62841c06517d141ee8ad8c2aa0c30c6418b906097ab031c5ea8797179941de16484850b7a186c308506185923fda3d1c33f067a0ccc1a087a29f7700cc7dd505981be428a82bc46721254126152919f1e064442817c797018e40bc23890490f6a3212824c797205e3514238938d231940c623887b4a05f1e5c75b476d8eda4292816c6730c993b562aa8ed48e7f00ac39f4ffd80923ff40424797a2b61e5a63acc750eb51ed62af92d68f2f1e5c3da902d087211dc9c0502d9a2e1ed4806c43921a13ff6406875322193c4624181ad1e2120ae0bf912309fa20aa7e9c387204a0a5422e900c9e3310dc9db4f11857a0e1c81880bc8f6b1ed43cb8d3b1c1a30e621e90d68f6b031c6634797a2b63a7c3cb843b018e30e43da8d149873353c21d90d68f2f031c66d412ba1664292063c0c7025630fa0e9d02d03a5031e063812b26b63aba063c12b0f2e30c40958051018e30e45ee803f1a4f3f4c04d4c39825630dc6938ffd1871349e2a8847725ad1e5e6938051018e3c6415e845d0f2e41dc8564d27a2b604ac74f8ffd08e234ec706902f1d4d214e49e822912911d0e01980391a3d04ae3a1812b086e3c44428412ba2b604ac85787431a4d04ae8ad82bd00a2031c05c84830e8604ac22e8f4510a5349e0958d268e87456c3a14a3388723b1a3a1d35b025635840958d4f025631945198d5f0e863ca2592c03d16493ff62418f18946728cc7fe812b226a0af42e08fef17da1e5a7fec0c700a228cc8568017057a436a7efc41508a611842f593b10bd13e9e0208cac90571e0c415853498eb1ebc2104a33946644d40958c65a82a353a519cf19226a04ac2418d57229a345a429cd0f229a3492095cc6500a204aca00885300ca031c09b82bd146602d400b8319033e31d48634c6580a204ac42980c7026e31941ff8e5f057a170405a830706023fbc0bd93fb27fe2ff2632d35b025643d40289401026e0ffc3f38853018e0af42e090db016a0c1c1808fef04320a249fd93b50c66190434084ab09d6153c6324e5f83323ff2616c1370ada420a500cf5f07510f4650091ec8353043c0db412b818e014442982bd1e32117424180b51466005c10c83d10512302c095817b27fe06a2605ce21229a3b3a1e8c29907a201ec0878c2c94673c6415e8fa688d7187c519412b88d604aa0d4cc0b181206a46de4c2da04a06da429c2bd018e49dca098051016a214c21b90db26f6005c8e84853886e01440638c2d1e224d6c15e80b908d6120c8248ed71c42397c76c8fdf02d20a94429504988724fc475f902f8ab2486a429c5b310a5409e1148862a03f47bc0484c2d886e504c97d8281051204dc0289401018e4bcc7e193b51859402e8b2815684fb0a0c13e834e9dfb05f477e92c29bf3489c6fc85e89f7f083c39e4f8788da4702799c65f094616e26fcc5c11bf139560b38f129c87158c7644e3f85e20a5a6fcc3870bd61b249d94dc382fa4b0a6c1c2bb26f532c67df841e98a700dc0b6808f0eb2314a54fc47f09fa0634902415f830a455a086c3cd0c25) (ReplayFast.packedGroup 6 0x1c4535834b025e4f1c9dc825309c20d2c03883a10bce0dac42b8afd0c660bfc17d8a27064929260c68f38822f045c074849709cd289e020903b00fd04be9e3820103fa079c1f8812f080605549e28a20869701c453583a1278e0e7c1c9834b040207f40f383f1080605549e2885714431a043438a2117fe31bc5248a2686970dac09e425387964aec2b74071874201c42f3839305ea4efa038c25306d601c40fe813d00de50a492b83a10bce0dac1a1807103fa102c1cf813d00de3f1c06b807506960c5482d872b15fa4f1c1c984e71bda045c0aa80b1277d37b6a2290ec94c705840b38d1680e30e841cf836b00e2179c1a18afd0427298ca0a407180e20e842f39425073e0dac1a18afd04a64ee41c992570cea437409e84c503ce100ca1f815108aa151425586450dda28846f68a2714923b92038c25300e2495c10980410485292652491fd0282284c3808a1ca3fb292c3808a469493288c3808a28944f286c5248141144d01c61cf834306d60d2c18a905b0742179c9628253288a4ee42e58393026e102c7da86f300e247f4a149443064a18e432780e9027e463c50e8a0b143e0efc43b51fd8082392c8c78a05142a089c503407186d60e842f3839f06862bf409b8fb5072647f400a8071283e4f145318bb5141a3a9a8fec3a10bce0dac1a1839f04a62bf409b8fb506960c5482d839300fe133ca24802123f95126a0f93c51442298c5098e290abe3b3aa21c3430696510aa23c16b1a25511622984610bd9510e12c80b8a78b4ee451593c50a9143fe0b791e121fe040aa20c4970955094e12a825307260a52a1fc5e70bda16f49684afd84021cbc2054af595fa2ba42898af487030ef41c0543d8a560f1499948e991d2009a981c459260550ee4349348a873283c32a8a1a816b014405a4ae795ce1c045765437943a287c37a8a1aa86b195432d8b04a84f3ec4994542391021a2a7bfcf7f06c6093413c540985ba509a5daca13140614ac50f4bad88ce17925d4cba90a2a145c5d64ba9975214645da5123a3120362538c0432245298e0ad8a63281128ae22884550a912886a118a711456149c5104a718a5214ac538543383ce0f2c0db54318792097442b541f83ce507aa17cb010dea2c0a67dcd9921a233eaa16d42b285a43447068e9f1d4e4da474a542d9a2e353c6ab93691a8950ae0638cf721a2364aa14c2130485509e1268f98a523195494854258e563db2955c5312555494e9298d3aa84729f453485311445508634086830e612ab61498aad1d2a10f474f541f87962be224fc49f0d6a1932a0dc5dd0b2129ae34183cd10ad09d61b18a6b04e9402e1e4868504be215a57cc1b315e7402c0a84af18a32145c4dd4aad8526331a531c5190a2e298a555c68718da2aa65548aab15e214c457c4aab8a5614a45794aa995562aa42938aaca82f016416080b4a82b50245098513141d502650e8a670a2a29eaa00c7d11ea549ce12a80b124e54bfe1ba92a100e64bfa7dccfb90a854ff627a93fb8aa23c9a911c4510c21029e0448f090f8e029c2799222a7f33c2c88b50af88e605f48574fbf9f7e0a729fbc2bf20794fc603c837505e20a429f4c6530d194f9e7d886d8a7cb1ab43744c758b0a31d2793c4a9244114be12a82d8851319d41234281890a3c9a0d7c13725f60a2414081af034e06849da852f1dd506be97d813701a23f44105902907ea01f40d78eea822b1d8c1ec81b50376411c08a8156a7af195c8a4913ba276219a9dfc5c1053141ae8358e30a76f06140be8deca76308a472553af88e63bf49ae53ad88da4e360439052a717455c8bf8f86a70f06840d38a24a70306647fc5369809e4cfa8fbc7cf0a75439e8738f0525013eee0b78fba894f012425350498b0a41228e9c08709ea11f48e94c75854a31d282ad05523ee32fa77bc02102b103be041807f00aa44c2006c00d01dd0b5e16b8ef6a6bf05ec852535b98e2059c94f48778d421aec43b8fb2a4d708a48e84f51849a0b747a8525584aa495279fc3cb03de06ea1f6c3bd1ea50fa61f6832707d12e565ca8f3f24d62e5a99fd35f22fe445a995d11722fe4b4a78dc02f04de3c6a98fc26f1c952e563668b94971f1bf45c751c186ba4702985c03318e138be2af8e2ea5fb0ecc99f4ef188fe3bc28ecc37323b131ce0bb8c7298133cec604453b877e14ea979c46724014b8e2e29386a38b043c8e24c07979a301a811c16520451e160458784a0cb00e4832507f890241fa961c6ad08c948be06f8165245d425e23690971ef54aee265854c994310446504fdb89023f6a219c40908654ad601b84390ea14ac67f79239817e3cea77ec80b1dfa20223e0c02f04de018a28fc41f104a147a091c3c106c2093409187c0a313030c001507d84de48e25fcc2650fd62fe22dcc48b22ea443a27bd07d2349129e236843d2311128e20880310876107420f8f1d09ee128c25385b9100d48962d99224a2a311fc8a84df1854637c290fc4a902de487a798c16f1e6241e294ec39505354a4e30383d70dd54a261aa919ea50b005400d807ea4f7007400b807e9c7738ec7564b959e7e49ac5ca527387aa0b62935c6fd24d52e5637a8b94a4d71c0c5e3525587aa4ed25c7c6f50df62e3a227c33507e20f3c22752519a6a013c6774c75806e31d404a4e3b854a0a8c71d4d1f9d5a34b41508d1e8f67))))) (q (q (q (ReplayFast.packedGroup 6 0x12ca317c3810fa621a4285c3630d1d12ce26b806907262cac5af8b5106c61a842598b630dea142c0b291ba8a1750ec3e944b389ae0e4c5a8830f00d22d7c33c81db06d629ac26584b304962d7458983bd0702042c3cf44b3840214f453e813c893f14f42b74259a64a00520edc2590e361cbc37984d700d20e4c1d084b3093e21943e78fb10a1614645e381db1701142e5d98b7f0d4646ec9948381027e1494a198b1e89672f0c28c8bae893f135c1d0872f04ba1bcc345425d8caa19445d84259873e1bcc39783a1072601a438d8adb15fe2c0c58091f710ca194434541db87421a8c1c091bb265204fc2929433164d0756432934881bb0f343764069802a0e7c1c9836b1ebe08f4034910d013d01a66f6801509ba138c33991d9073e0e84034825901b903ee1e68715081503765758af70a262c02034c40f002a0dac7af932509ca137427184d11bda04f40ea806904ba0e7c1d0867323b21a042be839307b6048418e831501ae4aec2c68a8f28063db41f9871510ae150c25980b1225205543f38a63155238a4317808723aa00dc3ab875b0eba1dc43d7879b0842076c285849f01ba03ea285c5b10a161f1a317cd43243a3532259cf410b4e16f48cc425d88023db212cc885288d075611e93250d020e4c03f9431202d04be3578f2280db05946814015802a137403640718a8e31b45318aa880db005492b821d094201c41cf839307420dac09081d5211a01b409e84d7098a06fc0f38403025d095e085852904b104be18e812f04ae29ec5258a2914de14a40a083bd021609660c9878f0f1a20643e884b30c5e0e0212bc51714e6288c51c8a69148e29e432985d102820ef433f810b061e1a8443b8fb314d61f4c12587db0f4216241b185711462095c53a412f942a281c50e8a1b1426174438091fd1ac901b61cf801524ae075433a83a109ae136c513944100da08cc020812f2636225c28b88b884a7010412941d5802a495c1b581fd254204f40378fce81d3115422883cb079a153200ac0e9073e0e84876836b04b204f40ea80e917520e7c1d0825d079600543cc85d115b22aaa3cccba901d20dac12c813d073e025c50683a114cd00561cf839306d62b9c0638015283d09765d4836b04b203a409e839f012e075450683a115ea097416d879914cf299ca238a1c8f33174435c879915b32bf45d5851915f51e661f98d1b02d6285212ec36b1752283407481d504b204f45ff8af504ba174435c879907e62b0e1f78e8e8f330e7c074836b04b204f404b8a0d17522b0c200879917de215a561cd2d15fa12a45d5479987262b9c00b82b9052909761cf809707421e6479f83250c660fbc12e47999a5a3444254816b15dd097642b824b073e025c02d839307420c5479f8ae71dd60c9400a864f02a209745828f81157109760b58cfc84b303a412c41d581d2075412cc20115e907560748a0d175201c41cf839307420f6c1b58121063a04f45ff80971a3234f4561803b095205ac574810315b21dc42a78799104607548558cbf02f635648108d0a812f00fc04b40e986d607f4950813d00de01a41cf8071141a03a412e82591587346469e84a902d62b0212ec36b03fa04f403792a1158603a41b581fd027a01a403792a1141a01c41cf839307420f6c090831d04b2346469e84a9007605ac574810315b21dc42a7879903b503a61b581fd027a01a403792a1141a03a412e83ef1f9e392c15082591a6509761b581fd027a01a403792a1141a01c41cf825917da34ec8c78857095250a49298ae884b30e7c04f845708a60e4c7e7829905360c94010863304b103a61b581fd027a01bc9508a0d073e0e4c7e783250c6618e49a883c910ae0974997901301d14d4614c8457013e4cbe69d918f21ef12a45604ac38cd23f3c1924abfa3ee2192506cba9073e0e841ed8121141a07f487b808d231e2afc5618ac91582024c20b875d1c1a1e6c28981daa58b0be414752bb81b63fbc06b50ff853e392a87bca0d00e2048418e90f70066411487f50f783fa0dac09e806f254243da8fec03321fd43de1528fcf1c9528361d0839f21da2ea4038816f143a285450685d11d5943b651f8a070a3228da576c3cb079202d2573c31507de3cfc19286331dd603ba56ccaef15b22bb45739243265e17ba79fc285144d37b62018f6c98df07f409e4bff86d619a41928681062a289c7b683f314492ed61138e4a97530dac5d481fd00ea04f25d4c4e115e916e623985b895eb0e7c1d0821295572ea457a425d9556086412e82949557086497a829a9503117c0134a6794ce2a0420b8a5e84b30f2412c4a7d87963cfc063840a943f319469d488582d238321a5c463207d094e13f9428825f010403690f680e30e7c1a5825300e204ba129c03f1f8d01c61b583a107260e7c03893c702aa0f2c42b863327360c92097c253062a0dac1d08393073e01c4535834b025e4f1c9dc8bff18de29f45018bb5143a282c50a8a07143e284c35083bd0cb21bdc9a888850dad29f663783a100e229ac129831506d64ee49e38393073e0d2c0978bff278a179c17f8a7d07922aac42b4c6f862a0e840388a6b07260e7c1a5812f14c52ffe1e593b50a8606da43bc87714460ef45234a7d81ae01a405e4877944629ec53c8a4714fa050432886f510ed298e5318d0902da36f2129c3a10bce1cbc18a8393073e) (ReplayFast.packedGroup 6 0x209a514c43d21a5288e239843f248d28862e0846708c92876350838094374a040c684fd01be45bc3b24a1788721fa43d792b9101a153c7c34a158822013c8114a13a73a40cc8384a0d854628347184a118b920e2481f4a0d853e392c96d8dbd27360df49ce8fa52615282e3ab8f07273917f623e82af0d9e17f2504c50d2449281e233940c940b0a947f94a03a41202da444c4810c324072117c089045d026602180988f730c341db87b9268121de0e191b0902b195495588150d192016383880490330dcc7ca480586be073c8d4927e8fdb195424888048f63149c99a87b1096d14b61ea852c8fb707441f347d58a02150a3e8c10902591ece29883c525564ccc3d8c81d11111e660a680b103691e36334836d0649047608e925a8223044400d473fa7ca3e242f54615987a0c6618c8c008a0f16cc23f880686333174615825718562f34030829506322f5c5e48047087e45cc8d24319979a31cc615429598560c6418b8295185630f4600909517d10ace27a8551104d095e15e917082ab41ec0aa82130c4505560aa8c5d18e62f320aac2571c96055460082a517d10a5697c914e84af41ec325863b06320c5c18a8591052a09020aac1551801076e015840682ab076c12b80c702aa31748ad926d21062f7439f8bca852b0bc414a425798ba05540ed8bcd18020acc12b80cf181249b461e8b251c95095e15981db04ae2fa2159c1db02aa2f5460085b31c9630f415987ec82ab055463c43f3855e11fc3d94259887e4baa0f3cf092109076e0aa8c010b96188a0aac48f03ce096419f833306320c5c1488c2b17a231745e683f301822fd402384730a0e076c0aa4507862a40421f9c31714e22f440ed8e4b005e4ba462742b38b0a30f20f3c2b320f6079c62783f3091e2fc21f9c317063211e48308f0d1e1220241f993dd18790fce2478c2485670acc050915487df22ec1a5c6fd116d0ace8708bf484b343845fa8be906320c5c7fb82a9189e3c348ae876484af49b46084213a1c243ca0f3c0c71fde308a0edd31f0f45055683087b2827b0aa4784926e80e315041ec811b0dda191425e40698782041c3a6401b86d6006c637806880df2ee437a8bba80d3006c1b5813d002b01bc00a84c515e9005600a836b1ebe087499281e7037e01bc034839f07260e840388a1d1436282c5028a111406281c328867906c60c3c08583bd0d1e50244328a090e9a402c1278a1680e301c45238517149501c60388a230a2e28a2038c141077a055412b807114f5055653780718d4205041c087d310d201c453c8a7b14620d8c328868e80e30ef412b8a2f14da29bc1b180558e021a4200dc13700de00541cf8393074209640ed801b00aa19cc011845f0e2a055c531861511d6144c47b4055802a19cc1c980550c7e4ecc2c84055873e0e8403781db002a08dc11e801b004e015426d8075042501560778393073e0054034806f04b2076c00d823d046e08e4339831500aa15dc14d4055822e039c03f840101ae193428381550162405a00dc36b04b203bc1f9806f073e0e4c18a801b00aa014482d8a6b283e2bcc343807084eb10542ca4259802a0dac7af839f007e027c22b8393207d03be15980ee82a300dc7d4842081df0e7c0ed908d231e0dac0ed8015047a0964037839f07260e8418a8275098a136c159834b00fe4a14a0f805502a229ac2a3878d07de2884077478d88160f2480b42b386d60acc0ed4715882612aa30ac8ef22490ace1c982b284eb0dac0ed8393056609d2285c23d046e19cc18a912525ea2a0415a427586d60e7c13a862f143109d60ed821d04b2016c0378069073e0e8413a434b818e2bb420542759412281450e94391436284c50382dd049a1c0413a42b58d6a40620edc36b1ebe0052037c015264a01ba0eac2fb213e102a037c36b072600547af834b06d60e7c10081db099600547af823d027a07540378a63072613840ab928505671a8c80b425d88a617ac2cb41d5812e033404f840b01d215ba037c06f03aa0e7c034836b0402076c3518a1a83ab0e7c1b5820103b601bc3178ab507420e7c100836b03b601bc3178b0107420e7c034820109ae0dac0ed83c9081618bc1c981d5057229aa0eac25d285e4d3456d886716060efca00406f873e01bc55883a1073e2b4c1c98acd0d4201a456886510402076c1b5850b10ca1f3c0ea82db08160ec41bf41d584020e7c0348ad107422b4c32881db06d607547c0805b027907561d0839f15a6092c1278a6b159e2b5434286f51586215a037c1d503b6135c034839f07260e841b5806e84bb50d43288aee80df01bc5028a1d2872286c3c68a0a80df080412e840b07620f3438a806f05ba2adc5598abb0f3218542f8862680df1c547478799160a2b7455b8f55049a1f543d882b3056a02842f880d901ae18940378fc68f331e6455c86f515751e663cc8adf15de2c1ca1a8abf0a151e6632886f515c21e36285936d1ea91c5657f8ab5285e0b74747425d85fe0972259c8650a15097657f8b01156a097428588650f9e3d5456d41d583b601a41cf839307420dac2598a0703aa0bfc56241d584022abc55e8ac9158e102c1e68acb0dea47dc0ea46a387920bcc205462f87920bd420544b383b6135c034839307420dac2598b6b165e2dbc5b08b53147e195410082ff08163ed41e58b71162e1a8c31744b38a32)) (q (ReplayFast.packedGroup 6 0x9ae0048d631d92013c3b38b7101963b6c230826b09ee32d2135cec91d623b6c25187a71d1e00c4975826b04e600c4511841d083e013c239808527063b9c8d28809101a19f441e82ad1e121fd43a98c1d109641cc7ee476796e2032c10e87a71d1e339c221931f051e249a251c0890f4e3a3c758847f16ea42143b287671e121dac3f587530ff220249438c6b1d7a319c2514b7588fe1e9c74780091d622dc45ba8f7b1e1220249ee8cdf019635523d3c00916e2033c6b1427780d21e9c13b40099db63ac40048ec902de17ca563c551271517ce23c938c845b233c4848f6513290026758803716e22b1c5bf8e8f1702396c6d190fd053e03143af875b14fe335c3d28753248209bc2f987c1001203dc1164b8196fe2b1c758803716e236e4062800314fe2e047328c21183e11b453494450afa4e625c0ceb116e236e40628b7f1d1e435414f92b519bd2dfe0468eb116fe2dc2563cedb1d6202345b88ac716ff03440648a7f19f52b1e7588b7116fe49c43ac880b1b7203145638a7f250e4ad47664b7f9d1e3ac41518b7f000636ea5bfce8f08c2009414d8b7f05463004508841318fa4b625bfc46108a6009400c93d296fb114c9054b7588a6352c8658cd696e3006400f8b7116f23e4c00c801f215a016c0df807909be131c2698895116e22ac454934b06ca04247c14b7196e22dd45bccaad28092dd622990cb1ac52dc675880190046007c012931b006e021c76d8ec908da10e482985151be92dbe797852096d30ce47d64b6382ca341a5b0c17b0a352d7e2e083871dee0a6a5aec02505352d6e338894296a734ec2be939b0b824adc1be8a131a112d460b98b41833a4082597d3170c052cae018843f27551f567bd917f250d0c6e36e85690a024c643ea84bb099a289491540e78636039c96c47d988de39a22edcc6317b10ace12f8f6b0c19004e021857d002600a66a791011d3d004e0208043005215f42e58c010566004c2ed87d91a763584593c4a9087e11c46fa47d9a2023abc8f0875910162ab494344899b26101473942b38d6e176c1598d3b1aae12a4838843f0aa21222159d10105663a9a2edcc872202331a009c0130bb617743ec8b26856705bc1594b27890218323ecc685003216342ed85e30fb2119435384ff25b11c2628092d88daf1a0427342d7a1d63a5211dcb6916da1bec5b24013802601042214013a0f6178c0098041047616342ed866b0bba2ab416b40138d4a16342ed85e30cd6004c37386e120f61b5a009c23d008208ec02180130bba1c243638f4b079a0f5c7f28303155a035459347098e123d8c19a8f4a964f28b451a8a431efa297216bc2d70d8e3e2216bc04100861b1c35280130dae03741ec83d705ae0c0c52dc0d514b51b5e79580190d061bac09791a08c572fa48688c3c885718ac36b43f385460fcc157800108552c969fc8fc48a5b0dd42964b2186de0bec7da4b1f844e174432c934f10da219c41488030b1218b49d24b1d842a4c4258bc6650b210dae4b3870312c90cbe32891ab0d1a0cbc7c14083850e0104041927b06d608fa541c05315052c4e2818483240d2c1e32a868e95eb041c1db874c95cb0f24176840a863f1974112831f232a2bd2550c72110310ec63a5831e83bb2e940ee8b79076221c47bb88650f9e2e1c5ce870706be2a845d3851715ca0e645be8b0587663d4a550c3a515ca073c1f383b307362df21d8cb87173a1c1c1af869083bb2e945ce8b870e0e45245d28b87173a2c1455086570e0e0d7c43388710f763ddc18f81dd15ca21dc58e8a61021e07949508b1283bb21c47bb8ba5160a2a84383835f03ba2bec77983e907ca20d45ba8b1d037e0ec45be810f160d07765d2835f0cae219c3dd831f10e23ddc5828aa10e0e0b6c0ee81bf14c24a94589cb41044a2d6a0eed1b107ce2c741d883b5076607740878b7516fa2c1e0a681b301622982582c6570e0e0d7c8a481d110ce21bc43887bb0e923ddc18f83e91e02087416d812d00b609bc1478b4095fb11c45904afb876a0f9257bc225037109ee127827a95eb0b749a14af38cca4762577d26301252b6e56d87770d512bb6333881895d319fc198881d096d2b9e1b293a08faf05043eb41ab835602f256fc05d15bd2b560a08ad495c303e407988c682bb05bc0ae8d1295bf1984114919e82bb05746814adb8cfa2b6a56ec63510312b6e128806895b307f478b4ad5820e1f5a569c10725992b467c1868e8c2700f46fa425f8c1a097c3094acf8af616ac20a8026959b0ed4126835b223d2aee35c855d15752b2ea138830959313a47db84ee958f4d4c86c800295874cb496a452d84aa14b255fc1a5040d2af6239901e95774abc5584ab994224b6255bcbb717721c0c5c54ab3a3de43f2558d1ef25652abe201905e95531a1c2734a81a5663c2c7904a7d977e2f043818b9094f70d9c1b7824494f31184012929c94eb11842298a690bd529be1cc829a94db29a4a224a6b8d7a1b0c80c4a698d821b2480c42cb84320b2c86d4a6788ce17042f69109073a4e6a525c0c122c9291e236843d22ed28fe1a183350521147e2f585e90d6e15f428f4a39822612f23ebc3bd1f66064c3c8c7910fad28be3a688650d2121561da91aa8a3705cc8f344898fde1ebc796880d0912146a0d7c569035d21361519111109a215478487611e420004959482789ea) (ReplayFast.packedGroup 6 0xdd647b88f50e0223ba0aec461004a4a7468c8461004a342c15c837516fa118444e8d13256e057444b4d1b8a7a1d8a68cc3751169344e71d8d1e9a2311840128d0b85ea0a5a5ffc41517fd33f649b89e9276225ea67dc9e50ba227da442c415004a0064a0585928c0700242308025052e0a6c3518607072e0dcc66f406d82de01b21bac2b908be114c00c80231d5a0dd41ff81f703d639cc0a98dd5013e34ec151816711c50dd615c8ead14f211842298019013e34ec44288e305460a947398e4b05e63d1215cc00905720dd4132860318420f2467d8ad91d3e33f4706856314f2383474f8019003e3f1c69d80db1e32020267ec45f0032008c0fb81eb04063f1c0a98d3b1baa15740b388ee99f700243018c21079233ec61e8c3f06ea099415c8a69117222d430388bb0dea22dc1b9840b0032007c8568b7899f730f461f82b908c2114c53493d499bf337c67d89e10dea277a67dc6fb0e0227fa66fc9fb13fa1bdc4ee4cb587260a6a56ac90d11de261c56a88d098df0b6414b4c558cda12aa301ccb518aa0dd413282b9001224fc16e8957133e055461f8a69288a268c30189a10dea31bc4d24ccd882a16ba65ac2b91ce5214e4298225044e25ca650c24f1f01315615c8c551ce531ae63589ff0dfe277a635c7050df2278262ac00906ea0b8460883db05723154635836b18de2e72615cc2b13f61c1c4ef4c6b98aa00241f08e0d06ea0b8c1708c1118fa25443828c6a98fb118422985ea98d73db415c8c7d18d631bc4aa4c7d89c60de44ae8f950c6a4a4a635c37504ca006400f8c6b09b2135404089ab11a201746634c6b857231ac63cc9bb18e703dc4684c6b98d6256c637c6070c4d31ae07b80f9112a07e445e4c5580120dd41718c1118aa30947b689510e0a1be44be89e109aa138c4e38c6781ee237262ac6fd12a5310e26989c0984b27f437c89fa97eb00244d189a10dea1c044d2927d13312e9e1cb829a86eb2fd41ba8c11174e0f6c60f4ba780122e745d38932983f24cc1b7899e86eb30f461f8a69183e51141ba8b81a62e180a1bac009057239cc5fa8b81288a10542098baf06d20dd46128c43134225ac37a89a507523d5c3388c4f81ee2652621c3e10e0630ac70683af03f222da5c0c93713460ddc1b483e113f6383445c870717020eba615c7030e0a2772612c8d90e06232a60fcbf506de0dcc49a8009182224dc37a893906ce009400c9445047e190c60ed29318412fd661e8c3f14d2118422985eb183e2fd43038c2097eb307460f8bf52606471c61e8c3f08c2117c209944518473f5496c4a6d8d6a4b645364c1d987a30fc0048937183a2ebc7ca866514d9307660e8009183e308430389390dee24b4101889a984311840128296983f0ae43134c1d857239cc0048e0d07c22494205862f26f52fd620a8f9b1266304461e8c3f00122fd47b78a6c982330f461f8a68981326bc7cd892697ff18042d34bf5882a169c20a8f9b0c0224d449b86f512712e9e1bb8ba697e31a0c352901897df0d4c9a04be988c21164590836f0c5e185a5f1c51311dd2f761c9939a97af2c840fb83ac97a3080c5724bcb8c0e3d1a5e4c07708852f1e4d989b50dea26da1b5c36b12ad2ebe5d789368c07105401280190c062f0e33285949783139403d4b2f804a00645974bb1a62e08fa5d3c46108a63d8c7ca86650bc90ae661f8461004a2e9c5d88e3f05712eae5d589f0857311845d380250032007c15c8437155a01fc5d9c2f7052d0ae62308453174e055453485ed082a16543398bb30886055423080250032007c14b937d05720bdc5dfd13100f52ece4a0892712da08947254bb188c2114c5d3815514d217b42098ab8975f24943818934975727bc381899c9753264c4d9870313692e9e16d861514e92e964fc89f50dfa267a5cec9f713ea1c0c4cf4b9184e6276a5c0c1f913bd09ce4fb870113e909ae4fc86f913ed00267648edb04e600245c08d1b04d643447094b81801209cc5c88b811a7d2e4675883d11db52e1e0128019003e008c98d4b819a3645146aa4b7f997e44640e390a49407006400f84590162280a5bac45f08b250425b8cb71121a07444824a7f89f632823fcc66f048909ce1398eda89470e7414d4445a2562652139c2731d1e1fe4251845300322df4066809f02b605d45ba8a7f08892dd66668d99213637625b8c1c7038a26625aec46116b91fe622980190186026a251c2731d1e002400f8e1d094635ec7e487971c71128e0048e1d009e09ac2308025052e0aa48d24273801238d475884a305b609cc314476797c620f2139c009179a00648af8fc702b61d9c536857d0ff209cc6d18445017e29fa3fcc46d08721e9e01d93988ecf451462a44a380122f34251876714ea31548a28c428ecf00243b38d7b04d626c445a80bf08851d9e0048e131c3a11b4135846108b24f744048f0921c63dec71c44a3894626c416d800908c2009445a87670006036403b893309ee2534171929d133d1d9e2518e9b1d6611b4245880b0f0613dc2308175129a3764150939d25ee3942251c26b116a128c74d843d199a02fc6cc84f702ea42cc6ec44f788a6006404f44a384d60b6c22980190872000c6d1809f04e711cc0ba8de11dfa4c12135c0091c3a10e4709400996e23ac4004827304d6128c0608db8894700246b1427394fe032c6aa84391a95))) (q (q (ReplayFast.packedGroup 6 0x2e0423084530f22137c26c89bb0d7217b4822479180121bdc2d4879115a62bb44dd4ad382aa16a436687c309aa25bc569822b12852b4e00c8b81004a091c725479180121bdc0ae84170f2226aa3e1c68108c2117c334901907261ad23c8c15d082e138c7b688cd01ee25b22d4c6cd00e205740048e6909aa2654135cb8109be266c20b899280e3057400483db00e21b3437c8e69184a137c26a8b81136a052e4e2841713d101c613589ff00121e441ed89fb06be01c44f486530b52052c3dc45a984d627fc004879118560f6c4fd835f00e227a45698ba9098e274c329867924fa450c48d898f076e0c3c08587c300122e7420a824b139616a45d78bab04a2189c178836a95a727ec0ae8009082e27149d0886510e221047a687b924fa246c8a1898f15a612fc4e94ad38cf2042c9668acd8012105412585a917560944212836b096e149499b47b9973a17c4303860106d62eac1288f9e80e3308400483db0f2209ac4ff8b9d17fe2eac61589fb06be1ee40388baf13962ea41eb860725261bbc93e86b10a4a14e448d898f13a60edc187842502162ba24e5cb9d049e09345d58ccd06d501c60048b9d082a3e6c5d5807104a21b2c1b5407193f600245d484151f362eac0388acd13962712566c6550d1e21944208f4d0996274c21285a5096a17c4597407193f619e446d89cb138a2c1c43884ed0a7201c43b1891b15a6263a4e5c4150ce2165410e823910c625ea3dcc26b0f2227ec0048c2b07b62e744ff8bff0886138426384d31756016c46d89d3138a04243dc8baf179222e23dcc65506be093c5838f8110de0f848454791970209ac7b6897b092226d426c89c509ca1c1607b88da89233db44f4815d004a006420b89c50cce1a641228cfc84d70024382879104d612446358e5b252618d434c8c72892309ac3c8815d09aa2e043dc84df199a2bd426483d70c0e4a4c93e86ef0c6a1a6c358852509c61a642488f17076e272c49489bf119e26e456689829397105c49789e311a6272c4c48acd86b6093c0848425061e2ba2248c927134e26b446689a9130226bc1ad824f0cb6042433f8491061e0ecc94647b9970205747798f3e88333db44bb426b8f22057413587b909aa3cbc20c84df17022bd220cc15d0992346c93e8f010d36138c26f8b810be22b344d88927134e26b44d489810c02196c248830f083226ba566cef30c023d2c20b895f125e278c46989cb159a26227a5c95b125226fc46789b913062b36170867d00ba04245664f2f82ba4c5c26f8af51e0218d434c4af5936e27ac20b89c68f730024382815d0f7231ca135c79100121c141358af518e731cc5c089d6959b0c3c5664c738afa24b401280191eda09149d8897095eb0024382815d0f734c5c7b6869913ae25c433389bb082e26ac2728c7284d71e440ae841504d6137c7978b81288a135457a8f6d1f36138c7a585d12536256448389af12da233433e825106a608ac08387b89e9726f44b98f4181ee234a57ac26b1e5e1e4426f815d0032007c2718f6d01020a4c493895912da0d6c18f426b8f22002420a841304d6258c48b84d509920ed44e089cf0cfe3d044f293170cca24cc2718f5706b6093417088d7131607141878af51eb93d060ae84171e7f137c4d84f2f8f22137c0ae84d512823cbc98b8f3f1152105c4574f3f85fa51143144f2f89be006400f8efd15593c664af841712b53c5e48884171211302620a8c088f23002438183db173a30943c8898d183b1ac460e479186fa2d721bfc37f0c02181c5d5825106d50dfe1258009173a10542d48bab04a2093c1b58baf07ae4cdc178852505b202840ca879106fd3c061ec93629dfb138c0404efb882e275a779c9e5082e2702766c4130cea12aa759c97101f226ea570cae112de03c44674e6998d626944d186f7133136666cc899e9cb727dc38289da9bb319bc5f848599bb22162728c4d7119538ee01a8abc9c73117c01181571a36054a612cc250e061bf44ff4e138d061a940aa901882bb05740ad84530032384c0ae815b08be008c8e74e13813e01b26f6c41527112c5e20a8b169763009400c8bb1048d37864ed870713e937666ec89e10dfa27726ecc7070dfe27f26ccc9f90dfe276a46fc9d70e0e279a15cc3d70c0e14ba0aec8df057211840ae8d9914de268a15ccd99057136ee21289ec8573118415c88df14df009425142b9857229ba597d27d123529be00489fb0dfa27fc0ae8b9d0f7f118401282970d97118401292930d620a6a2c5c4150f7d0ae6012801905722cbc7b682468573237c15c84150d96162c3dfc6650b2d1b2e230802514dd162e36589e912a21184012897b0cc23bbc11587bf105227dc14b8ccd13e215c42c546cb8572118401286630d961aac14d48ed882a164246fc15d0572002447388df11ea23b438286ff11ee23e433186a50d9523b647688e511be23d434083150cd24064508878c91db23bc46f88f5082623b445e8d9911ee198c25580f711d5366615c80090d723ab2476c8df09c623d246fc15d11ce0ae4004835f0e061c1c37e88f711de23e48df8efb0cda19bc46f88eb11ca03dc45e8d990ade149429c8ffb11d9366647781ff112d35964fa89f90dea27da6acc6fb13e9347e33387148ff3009400c866b0ff134662308025174d342e1158862821b0f24086415d857234640ae83ff0c51) (ReplayFast.packedGroup 6 0x13540ae931705f20dfe45788a7082e22a21b5c1ef15da0dac1bf89b103c607bc1b9849113f203ec340815d05b60c6453a83bb0b162ec4332845f082a104c0118f57073e055c27b8a6311e50eee779815c87033bec4dd437f89ca13641b5841906d631e428989c086d707bc1b981ef03c618bc610426b86aa0c7a100c2ff113507ce126824f12c107be248807102ba26940f7896b03e6267c5c08bff0402266c4ce88cb06ae09ac20b89950cce1a64492824f15bd09ae03881f304d626644c9833189b207d2135c1f300e213544ca826b02b907ce004807103c62684380899903e615ba0fdc18d1b7907ce038800913421c044cc81ef12d6197424889a50a4a14e429e8997120a07cc46581fb175201c407b84d3132907ee03889a1061a0d640fd897f0662207443791bc866301c44d0810b0cf200245ce8491134a12dc212899d23d6180456641fb821601c44d0867900122e7424889a5082a104c3588f5722864a4c2f8860106d62eac1e082510f8a0cc4423881d1f3e20ec4cd8671132907ce0388491134a00244d08701133214e44cb853d120a042c29281ef12d60d6426b8f8b132907be0388f6d134219440048701133201c44d0800909222694766899503de2ea4263899703e618d43398f011336241408584e111960d945838f8b10ca149442087b90dd107ce5d48413082a3d5c4bf830f0d060c5480c869b098e265c5ce89a10cf22ffc2218bab09c2016c465836503e6266c2b88b070fda219a0f9c3650c86087411c8baf13964a4413c41ef80e23b344ca89a100122e7424889a502ba105420b899b0ce6165410e8239127e2ebca0489cb12ae3e6430382db0c4d078e03881e303de07cc0fd899884032e044cd815d09ba265420b84e5132507ee68f81f58a2626520f9c07103de0e040f7807103c613544ca851911cd07be0f181ef03f613541008f6d03e6239428c896e83e72b8447580f7117907be0f7849108c2009414d8395183a23e428b89e083df1184012829b072a078c68f8af111e507a622f845903424d5a0f1c009097e078c0f481f30e0212440f78b8683d30bfc1018b9083c712fc00481f30e0219e42488071082a007c5ce89a5133207a4465836503ea25fc187837f17ea078c1ec853d1e0207b42f886070c02186c7f08e39037a18d41b58bab0b2204141dd825113361f144238f9e86ff01c40f980090e0226641de81f5892201c450e89a483d300240f9870100e2266424889a5097e06fc230802503d207d41bf904f228512fe00481f30e02124403884bf134a26643688a1d8ad21d8a368c00903e61c0403884bf13321b440f688a48da301c425f800903e61c044cc83bd837e0dfc1c0c1f911490dfe038890512fe1a8400487011332239c1c087d30a32265472883bd061e124403889a500122e74083837f24f112fe00481f30e0206fc24880250032007c01184bf02b607bc66f8b9126360f340f58ad9121a234460e8987061e1a841de8a1d15aa1f4c292927914ca46cc30389d904a225720f7c0090e0212fc0df81ef0406080445a8899117622543688c1d11451b4608383cd116a0c3c35083bd07021f5c3e9852524f229948d986071162094444f44bf897e07ec1018896897f009400c801f004623bc0fb931a83e701c42308025134232d403889a112f21b440f984bf11b129b633885ec83e7277403889a103e6195e28b88f48a9b1ac49498296897f22dc0fb80f111e9124603880090d9a124466f8d650a9a1bd44d084bf0cae1b4610188b68caf002437a85a516ba0f1c4bc840b072a0dc447a80f111b112fe24880710012153437a89a10d9a359466f8461004a0d9c25f862f07260a722d2c2ff116d12fe00486f5037e07bc10081fb1232236447a8107097e0e4c4c644bf8d3a1f5c29889d10a3212fc4e1454d801212443668cdf00e2268c32b89c514da138446d854d03f603cc47b454d80e2268c2d2839f0da2002424886cd1aca01c44d185a506ce18bc66f8a6d08be007c22c80230ade131c2a683cb08160e4c17f80b915f11b4600484910d9a359403889a30da22da2536c657138a01c44d185a500121244366815d082a007c0118bc7082e27a4339839f14da006c1a6859515a70e4c2854a6d91ee271407988da8caf124403889a300121b346b286570da30bfc45c46578d9a00242488d6502aa01c44d185a50cea0ad466f83670cae102a15ac46108be0d1c1e382b48caf080c45c45a5892227ec00486cd1aca10543688f9b13e2337c53689c509a62f1c03889a305f60dbc4bd865706b20c3400c801f09ae169412582510522259c5e8807c8da329b44e2849100121b3466f815d0032007c2698bc709ae020414945a58cf6135c25f868f11b6274c4328109084a21043a686d10b4929b64bd80711346002424886cd1aca337c5748ad314d92ba64bd893715d208944a84ae9a77a392a536c0711346002424886cd1aca055466f846108be104c1b782fb051a2ba4314840b068e0f1c5364ae984021c12569c8b906860cdc17f85a98406102a248c6cd0b521e4424847c389c61c123c8c3150f85124600484910f2213544e0897709c603dc46b479193ee1bdc4ed44918f22124427284d911b63db44e280f712f512465c08791092226d23c8cb8102aa16a436680090dee1e444eb87c309c62e044b984d51e8226f23c8c0090dee)) (q (ReplayFast.packedGroup 6 0x14a45bc807d116222dc98d86510d1621947d882dd0572226444f92550a5a22ac2a1852718d914a602e872f0e560dbc05b869d0de610547cd8155004a006400f8023088601e402d88b1116e4c6c44a836500aa21944378fb10e920b7415c8899113e495445585270fa24ca40e688a3072a225a15cc5f5238502e612a9390816f017429480b700ba02e445d87110e2e09ac15c88a5037e017437980250032007c01188b72636227c1af86510392073c1da868d1132225c43283d9021e1f3c0d9813f029a4ce445142b9804a006400f80230c0501e603c8442817302dc45d826b00ba1c4445b88a510aa227a05bc2b91176116400f80b7017205543418a0316f10ae61b9853d08b2007c05c8255016e0174012801900460ae4221805b11761c4438b8607096e13ac31185cb0b164e6c14683510b4a1804301c8a52636074444a46018c02265c4e892fd130918063e888cb11924bf446c45a580ba1bcc3bb877f0f9e21c49a289a1160a26322c5c46108a610542098a6d1ead14f602e85298e3222ea28cc9fb27d227a226bc35f07d61f84434868d0ca2194c4f444b780e2104c08d84bd0ace5062038c07100ba268a248c05d092227fa259c46108a61054332849f8bd61642247ccfb1299106631a86ea877b118422985eb0b2637b410e81b912ed0dce1b988b508c2009471f437386e622dc5bc8019003e10621b9c8b9077a017444d82db0d121944247873306e62de402d8f80891f226c16d84150c3a169c5bc88b100b6328220ccbc100fd0ef6200805c86e71054126824f113e182c4584371882a193c32c86510b2e279a1b5c52913a90c7e02e86f3139e27d44fc89170ca24d3434e83c50a624014432430587660f9217dc41517850ad61e682b485eb00c494a40ef83be1e6200ac01501dd04be341812e85e3119c2f641e98ad207a216ec6f7287903ee1b980fa802b07f400a42b984aa4fc215bc2ef24e509ce3318aa08427123c109405d8d6e0172135c2f1057108060df902e83e728cc76c41ef882232520f1cbd5060901a602e8071134601a417988b880d3002402e89df00e2268c24889ff02ba0b6c18c806904e61184012801908b218447b789e9022a24dc4a882431769045620a8f9a80d30f343418025003e0bfc17a82fb0c02098c0348aad088626d2034c019003e2efa02ec00904d601745c88cdf03de078c230802500d2180c8a1829a80d30024135805d004a006400f8023116e1c0498d405d80ba13840f7849100d223745ae8393072a25f407888f880d31efc02e81ef03c6124400f89f9098e07cc33c89cf00d20b6c100897707260e7c4c588f31c720c3c27088d706ca042416e891724fa14f42f8811501423f8416482f912c624cc12682b685bb07040a08dbc8403017410084e111ad080602e80f7188507ce13589f483ab000c06c405d84d601744fa81ef092201744fc81e300e2057400c801f0ca226c403482db03aa07cc49983630d1e21943e7820112c61a8c03f82928403253418f8f5512ee0e4c4c541f383de078c24889f900e219444d8806905b60754230802515ca0a5a0eac41506e2307c46b91c9049a093c4b1860b13d901a60f7849113f20f340f1807108160d9c60f89771efa253202ec26b03de078c248815d082a055402e836f05f62c847cd8ae5081627f44f9896907960f1c15a86790ca2094448e899100d22bd433a897d06b247ac20c406985f60dbc0ea858f0c51017613581ef03c601745ff81f3126a24c410086510cf2104c7da86cb06a20dc41b389211182248c128830d0d1e219403488fb01ee3c044948635095507ce0f989b306c6229c17f8fb50d9625041b38959063e25b20f9cbff079a1a0c0aa815d004a007c16e8371099618bc7da826305b60bfc1a7810f116e194426b81f306d63d34259436b9f0210ec4558899096a22a216ecbff05ba23641b085a51f6a1b2c1b3896512f20c7c4a742dd8032007c04084590ca20d8c1b582a9049a0ef47da84b723920b7444e80d9093e02f225bc367118e0c7c46143bd85b60bfc8e4889486d719441b582db05ea23144b0824f23910dae7da83670d9625547be893a80bb01741358491001227f45e3893906d625f47be895286d7124413589fd0ca205540f781e308c2117c1b383930ce618bc35a82b512d24064205824d069a0b6c00d91c911b901760aa826b03de078c248815d00120dac4fe8af513d62f1c49c8651077a18bc4b4824d00ba25f433a84d7056a237420582db23910176114805d0833135c46e405d95ce01747bf43bd93d624e4012801906ce29ec9d8897c86d70ef400c801f03de078c135836b06e202040ae841901b65114891441986d60d9c45b889b115e409c45043bd9a2207ba1b5c019003e3ed417f807f16f109ae0f781e3092205741b9836b09aa09ac5c084df15ea3ed417f837e84d70dac26f826a8777214c49789230456247a135c36b09aa07bc248826b0f22271c4be84e318cd09ae1b584d503de0dcc34081e302ba03ec16d831914ea0eec1de84f716fa0e7c3518bb10b1609aa1dec1e303de0dac1b980fb0d02057416d831914ea0eec25b84d5077a2c5c1bf43bd83c607bc1b9836b003e116435180d3017a2b74780426b877a106420b894112b2249c135896c896f006400f8efc8833257c497894904d625ca1dec92912b6250c135896e8777) (q (ReplayFast.packedGroup 6 0x241c0878597a542165c4934853896e139a402c525252d1e7e27889ab1366264c38380090e1626d432888cd06e621c47bb81d106be01e420a8413235a21541f3890712b20ecc7e68981056e3d5c338879e8e1f264c4d589b70dfe00241df89b30e6a26ac4db870f114e269a387c35f07721bfc0128019003e008c93f880510ca23a41ce91f713010efe37f80090e3a26d41df888b1eee144c4d38853236a0744387485386ba1c3e26e88cc877f4cd416e85250a4e241c08d89a885730c3c03c82b9077e214c1e6870f15b226c40aa8bf10cda198c278485385720c3c4d589b713621c9400486fb04e626ca362c07908a600641d186c70806189604f92ba877f0efc03c43c385e60a5a1dfc2f318410ae64da805d05721c644d842b9936a0174379830f00f2117c00c801f08b226dc34e8625124e1b142a189a9078626bc42989b30e62194417f868b10ca3ec415c83bf12b2241c0f591c50162020406c43c38d8a26d402e8895136e26ac4d48527136a1a7402e86f313661cc41b18ccd00aa256443283c320092256395889a8d8b26d402e86c510a71cac4d846c5936a26dc02e86f31356009400c801f004626cc328868b10ca3ec416e890702361494994851713020e544744625936a26dc34e805d0de60c3c4d5826506de26c40aa872b181226cc32886250d8a21947d882b905ba256492a89068d8b45241b9896d119a044c00d46259366194402e86f31352149ca11869d00ba1bcc03c82b9077e4aa44ac89070be20ada187c30f13610fbe18c82db08150efe1e2853126650c3e3128927061e26cc1b183ef0de61cbc3918717132626d44db83b90ca21a34432886d10ce21c47d887ab10063ddc8dc83bf135a1b141f243bf8be21a744d986510de6249c1b183bf0c46172c35d43ef8c4a0c3c4d9805d136a0fbc3cfc927135a009400c8243176a25021dfc07905ee25647a88940861f249c03c8155082a0064209801f0d021ca427184c900ba233404089a9136a0d84084867f0cc62fc432689b70d361aac4c0830f077e214c4c9889505ee2564126879f1dfd225602e89b50d020554534862890a701e4229801905fe080c06d83a3013d189631289b30e5241bc02e89b48c4b10547cd807905fa0554429805d136a0fbc4d688951326080c1b78be9081618941a38a68912b194c02e89b5001205541af86fd0d1e26dc4338bf10f7619bc4b68eef1281214e1328c0900f21bcc39787230e2e264c4da89b706be194434e83b90d1a21944388fb11eee4cd436a82b90be2256415b89070a6226a426591c111991b161f789b500ba1cbc4c9859785c625021f7c07902aa114c391866b0bba165c0048bf1136e1bf44c982ff04060e8c80d92ba86970dfc4e14079925e1b1444a834b115222d40aa80790cda2fc4429892f07de002244ac4d511290dfe4d9841713cd0d2e250892f02ba225c36288af09c60d2c1bf48af912e1b144b284c911720d2c2508853125e057400488af15ea105c37e89b2917324bc362807908261a947cb434b90a624bc004834b116a01e433588b892cb225c250892f0d8a225427648a1919a105c469489790a61b1426f84e1112e0d741af88d8912f01e444b88a10cd622ba450c853116a24bc0048079082a228437e941b13cd2586335866f12e5228645a815500f22fc44b089ea912f197c429889701ee236434788c310ce1eec777489780f2225c4bc88d901e60e9447a489790a624bc00486fd112e22d40aa8079118e376446e489780f203cc44b83a51141258645a807912771054a0d492f8d8a01e439188b492430c54337864c91fb229c464d1490d1a19544b748c5929e254c4a188fd128a0d7c40a4597882a17742cb48bd9bc2267a362c6c500f222ee2308a6e916f1054452c4131fad214e42988a48d8b1b140aa88b48d8b00940118019003e4c6c36288bd0012214c452889700f210542098fd717e21a0445d88b70772201438a88a8917b214c45280790dfe22d445cce1311751b1642988a500f21b1433180090e0e22da458c0031a6d22b66ac89da9157198c5f848a78cda1c52451c66d17e1227e75988ee913b3d3441d489b882a1b2c2d348998cd6506a44ac15d1702137c1bf48539a3201e23f6c9f90bea27b23dfc97901ee236203cc0790032007c5bc807b00fe136c45488b90a2601e45bc8019003e01ec03f84e111591ee649689d712e2093c11492888f331494293811b13991dfe2e593d68da3118422985eb11091b2e2308019003e1164011825f159e1832351c977037227d2317c93d0372253a305c41508260c5481646039196313c4b546018d021a0c39945a591ae25dc07b89c08b17000c750453d847219cc13a4079916a01e445c452986724a8a08dc413023612f21b9c3650d1902de1b2835d134101f632e865112f101e603e8529016e1b3402e80250032007c01180790e6a4c6c26c8513115101e605b8529114a0ee403e8079112a0174379837308c2114c39484d3116e22a49a5886501ee3ec445091b9264a17c42f6862280fb02dc20a8f9b02aa01f2296c3cf273501f636684610032007c22c88b1114e2de403e853d0b1614b430b889f0bea07cc757458b91621b34209889916ea28e445584250a623afa29ec687115610946284529816e1a74366805d0de610547cd815508be009400c801f08b2008c1b7872b0e5e) (ReplayFast.packedGroup 6 0xae41af869110ce1eec28b851311d61c5433888f11dde238a075c0f9035201540aa81f504f6079416d841508260efc07589dd12f20d4c114898d1eae0f4c33889e704d6043c3f087bd1dde253a135c9e700aa05540fa827b00121c2c0f2807908a6009400c83b707ba24640ef93c9048e41aa087c07908c200941f383e5037e072446c8919021e1c3a114c3b30446279c1149243129d08a61a9807910fa21fc3de8f7717de0f9c1f2821d045206fc46c92ff1269088e209909c81d703e40d4807d00aa05540fa827b06be1a341df8413213a21c47bb8867100621b441481f506be0efc07c81a900fa01540aa827b00121c2c0f2807907d603ac4b982230d7618b42c483bb127a0b7c4aa8fcd056e195c48042238b0a174431740eb8a1a219c40187bb17de03ac88090710fd2088c15089488447224c004870b00f211842298415081a1aec34f87c70bda25241dd82df1f36257c4f1826b084646246a340eb90ce1eec5f7880300121c2c77785850d761a7c1118585007a118422984150bda0eec7cd894b1d8a223420684250846109c4a287fd0e82131407588c287d71eec4eb89711dde251a1dfc1e503ea03e40d484a900fa01540aa827b05b6270c4b7835f0d1a219c3dd8bef043a270c03c89431efa13c449481f125fd0dfe34d86ba835303e402a815503ea09ec0d483bf1d9a0dfc4e1835f0ca20faa1bfc05506fe19541af83eb8d1a21943e78b0507320faa32bc1c923610fae4c1841713110f9605b87da877f03e415c805502aa07d413d80090e1606a407c835f0ca21a344388f7706be0154766830510ee0efa182c8eb082e23c215cc65713b906a60fa80f903ca06a4992893505c6253a0d4c6830c161a6c02a815504f60d7c328868d10ce200c35d85cb1bd903e602a815503ea09ec004870b03ca1a0c4fd89df06be1a44432886710e21f3c3dd8f77057203e44c783b307ce06fc0e481d11236236c1ec830512f6182c34d86dd03510c1616d8079267a087497f830481f3002438582db0d0601e420a84130d623d5c305867112f6271407c80f711ee236c0f892a5060b24dc1718950857301540aa827b00121c2c4fd89df06be1a444388f7710ce1eec43287cf0d06105420989e9082e271415c897b0cea3d5c326898f0d361b7436f81a987663ecc1f3813f037e07240e8891b0352236a15cc0090e163bbc4a841f582aa01540fa89a311460c3c22241f5933201544d0870103ea266c2f788670f760c1434782b8860b266c20b8995082a104c7ab8675060907d64cc87010ca21adc20a841303e907960aa8415082607944cc89a107ca0c3c03889a30de619440fac68b10ce1eec1f58f570ce207d21f5c9a300e21bcc1f5868f8a263b344ca43eb92fe1a844b5877f12d61054289933d132a087484c43e583ca01544d081551336105c4ca88a300e21bcc2f7886710060fac0aa8417132a228c03886f30bde219c3dd83e487d7055445180710de6268c20a84130cea3d5c4bf9243127d0f960aa88a313460c164b58359274624fa15cc96b12fe1a8499e858527ad07960aa8055082a104c0f281bf04f6002438583eb13ba277c1af86510572275c346841710ce21c44dd87bb1eee0c144c38f570cea25c49d1894685732774004870b13be19441af81550d0601e415c868d137621c47bb8305130e1ac41e9860b12e203dc1f28afb113e23441db895d121a02c40a6933a87d70fac0f281c90f5224621f5c1e503a2072402a815504f60024385835f0d2221c47bb83eb09ae1a3c3d4c3d90d062ffc0aa805500f2009400c801f1f3a0a4c17e82f701021e7e13191308d1f0d7c004845f08b215141828903217a18747ce44d7896e131445f43eb80aa055413d81e50392002438584e7096e246c2898908877f214c78b427b98562fc4451866b11be105c4dd8707138507960aa805503ca27741af827b057226ec32a868f10e23ddc1f48c2b061f19ac5f842b993ba0d7c20a8413114619c461589df1eae19444c3868d1f0a0c1213dc9dd06be05544eb84170ca626ec4518c2b09ae1a3419683b7076a2194486895d108212dc66689c91e9227620f2c15503ca30ac3838bf10cda19ac1a541e580121c2c0f2835b06be02dc1a9893513f623644bc827b131a0fa43ef88030a26270c92b8239129e490c4f3427b8d06105420986b11eae182c33a834a83cb0fa402a80090e161f84434869113f61ea403c8bff13de079415c827b126a0bf470242b98876385a0f2c07903ca24d4127934711b207c432b41e580f20bf47ce4055861e26ac15c8993136207941df89b30e0e0d7c00483eb0f3e1c2c4da87dd07d21f8443480548fbb26d44c989b306be1c1c03c8461004a006400f8023037e073c0e488e9120e0f64087805510e23ddc18289810e1f05340d9842b81620a5a1f5c99313560efc4d9870700120d7c0128019003e008c39a83eb039e23a41d2839d12da23f44c08f8510690fae4db83b9135626cc383800906be055420a841307d610ac3438fd688571f747d887e110d226cc4d4852708561a321dfc9930b2e0efc4db459782aa165a0f2c9b102aa0ae4187870f03ca165e38888ab00e1079618782b913621c3c4c989ab13661c1c1af80090e1626d43cf805510e23ddc42a81e52362241a0f2c30f0572264c4d8870f0f3e043c03c81e50b2d215603c81bf0392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c540fa438180fa06e415cc68120f629a20e7c68114d106e603e868100f206e40e7849100e203ec1f282ff14e9073e03e868100aa105420986932826193438a81cf18ca08a418281e58afa44020e7c07d0d26114c02a87150372118488482fb0bca0c14394872b070211140e782b8837306e403e868100aa105420981e528261a4c32685910e2a0c1427b822988c2114c22c838b14c5079603e8055082a104c02e8491162e0eb40a586671ead06e603e8681062a105420986690c9a118422c8453071613dc0dc8a6300fa19a402a84150b223b3418241b989ee01f43408315082a104c334864d00aa11842298a690bda17ac5798b810366190c632823902de143203ec41503720f741de81b3113201f20d9c07905fa187c442407d884e0ef41ee86f3037201f402a807908c2114c20a80250032007c29581e504522ab492f808124ee08fc2d385950ce206cc39a856709960f9c8e2829687cf0fbc1f3849f118906ce00c801f010204cc0aa807908be009420984590e5e139c43a8549079644c413180b101ae06cc2a6c1751f8d08a62958427003206e401282288a732684492896b15ee24fa0f2c0790ada1cd40fe81e48a5706e46f681b90ce6109c03e805508c2114c20a8019003e1164011829324ee165404081330c16142c09b801b07320e2c7e38a630a1b238447388e3093f0b8c7ce442780aa0ef40dc83dd084e49dc03c829300e6055403e846108be104c11184ed09e2159c25e83390692308c146442787ba114c0dc84151e7a15f402a807908c2009400c8293000601cc278854f0ada159c95d809f02b60a6c1be842708723afc6cf847d09ea4862213c1750847284c6f243ef87de24a21f3c9a1132a265c4d283e712090fbe49a892b127223ec1f3c63710290b86494899505c2256a1dec3dd03720f9c37983bd13e90fae00f802315a64ef21f3c3dd0372105433586c70b210f760dc807d00f2105400484910cd60f745d2831d04060f941f382f906de16a41a38a690b210f9e03e800907ba2e940dc84910cd610542ca859117ba4ef21f2c333067a0fba1eec1b900fa12441e9c66b12750efe47c88f50dfa239a1d9c2af06d700dc874432d8776392a18ec8ad13f1097645e8739001106e612e88a700fa097402a81b9065a0c742308453004a00642f682470c7a4a6a196c07d04ba0cb4766897c865b09741968ecd12f10cb612e832d1d9a25ea196c07d09221bcc02a825d0372194c3458867100621947d888410526105400c801f0d3a1aec2e5863d0b0a0dac0408f9b050a3b3435189750c4617c47cf832d0da90dae03c8025003201cc76682448373124437984a113d6279c4f486510d161a7443288671f62200c35d81b91d9a25ca0dcc29300f206e48ac91010fe21fbc632854b1e5a032c06682b91f3a42ac89986d286b30d644f0836b12390d661ac890d0a4e242a1acc52b0a6227221a5c395013d0ae670b84391c4109761a5846108a617b402a807d15ea097415c834b0922188c03c8415004a006417e861f05ee090c2d3929b03e63c6431e85f513c50d2e12e834b00121c8c0aa841508262aa47eb434b8572097403e8af50696015403c86f30dfa111417f8626857301f457a834b08c2009415c835907661bf45d3899a87670d641a58055057226f432a85f104ba01f457a841300121c8c392844506be0ee4273868d10ea219429293e686b30d2c15c89bd0caa01f424886f32846097403e849100aa2bd40a5869d0de60ae42f880790daa470c36983b9078a257c292899b1e2e1cbc8e284f0857317c412e807d15ea0d2c02a8417057212440a586f30d3a17bc43288411f621b548e1832d12b63e7c66689be8573015412e807d15ea0d2c230802505722e9c22242b98ca617c4209835f0dfa0ee4346800910ca1c8c7d888050db109ee45088ce81d73d645e740dd955a015203ec05500fa0374075846108a61794135c48f25350976779805484571054209892081d7037403e805501d6228c77941f594c60c12075d41300a9037602a80dd28260c3a06ec07d13ea01f407581f501ba2e740dc821d08c2114c2f58592845308fc2c940dd8e3601744fd871b00ba118422985eb045603747808229123508ae20a86350b2108a61ac8461082a149429c89d30216218c7c5821d138a19c412e41f580fa2e44004873b08061004229807908c200642f592bb14f2027a0f2c22309e103ae03e897700fa03aa0d4c65106be44ec34640eb8ce611842298415093d01f6341807902aa01f41e6871905fe2b64004805d01d60c3c46d89fb01f225ec1b383930c163ed44c7869b037e080c0f581f713be246c47b81070aa61f5a07cc71902aa0c3c23080250a9a0c7403c871900ba25445eb8f7d126d03ae03e871900ba01e417f83cd15b203ac4a888db13f627a41b28ae70ca6219c3dd80f91dda25ea07cc461004a32d2075c461004a46dc14b407d82aa01f438b807117e2228c187866f069603ac4b780f91379043e16f8a3d1ddd03e6685894281d701543378079082e258443180f7043a22840ff83bb05fa4bfa03ec0f900aa05540fa827b035201f407582b906be043c477897115e207948a987bb10062fbc35d85850446275a0f2caf102aa1a0c20a84130d36193433889d723a208ac4a3410f81f206a4075810f0a2e2392087c05502aa07d413d80f901d6) (ReplayFast.packedGroup 6 0x55c0db824483eb117c22c8fe9068e0d34343807903ea46240dd824586b231b20fac02500320c3c1228437077643445ed41cf8d8e073c07582b9061e006401285dd0486114c04f815503fa06e408f84370d6e002442c83a10776052c53481f50ac6300a0e7c2b902aa073a15cc2b90372047c18e86c7001107f6075807903fa09ee065844283fb06e408f80eb00f209ec00482f903fa139442c42f981d6110c0dc80eb023e09ec17c8305040e002403c8025003201dc139831d1276090c1d0832c860b002403c845f08b2008c0f58d9910b205547ca81f1099a110c19c83350d56150c062815703790be613d80790372047c0048663063a216417f86c90c5109ee07582f90d8e09ea17cc07901a2110a13dc0eb00f2489c03a81b9086e104c62a8415082649743158fd683b310dc2218567285906e607584df0372008c17c80eb00320e8408f830504f62e9400481d908a6027c18a854f086e1adc22f841508260e6c7eb8157061a15f42b68a6321d6176a186c079004a006418641d9874219bc18a841508261e341928ba50676076213dc4e109a60e8439184df00120efc13d83770dfa03cc46c437781e62372187cbc900f10c160dc82f901d6138400c84d30742114c04f811f134a232c4ca84df016e131c4cb810906090c365e48242860b0e844d088e700f2117c011839b02ae3e2c2988a6303da241217cc3a503710b564d082e3126906e607581b9088507d66318c02837303ac03c80770372138408f84df09a6131c1d181f512d625f44bc86fd00121c8c2d241f5861a07d443282d501ee237446c88cb0dfa002439188d685ab271c4678995125226e413d867b077202dc08480090e9a1c8c127889b137d07d616a80f711ba23640fa88ca85ab270c13d914883eb1bf48a441b983ea1aac0dc83a683eb06e40fa83a684f7271c4e186fd132907d60fa8009062e03ac21b8453082a0064209809f1fae43445f641f5862e07c40dc811f00f211840128ba51766047c18b81f103722e941df86f300f2117c22c81f504f629a43648fed0ade07fc38a8ae084f71bcc31441f580f211842298025003207b404f842b01ad07c63408663203106e622f802303720e5c0ab41b988a6006403c82030e4e027c1f2854f01d610dc35b8461037229a419d83470b520bfc2ed8a63264617a20dcc0790406153c075843708a6006404f92bb05f24ef40dc83bb03e2031c22141f1a1a2348c6908ceb19fe343c0be938a83b33f5c00441b9882a0b520a5d0d11a45047e34186a5045603ac03c84371792047c80c87f9061e0cb208fc0190632317460085cb234e076472540eb80aa01f433180eb28262fc2075c055052603ac03e8019003e047c040837700fa198c34090190d7e3e5208fc137037103ae0dc805500f20c6407580c5026e0b6c0aa833f067a118400c801f08b2020408a860d1861037603e81f500e2037400c801f037201e40a581f1010204540fc80d10d020154230845f08a61054209845928261a4c326811f04f61e3451282390dbe17b439b86b50c460f3c30b427b80f2052c0dc81f500e2037402a807d0d021a4c20a84132826193434d8019003e07c40408377022a07e40ef80d100b61bcc0df827b05f62144146825505fa0c1418dc3b7076a23fa182c30506ba3d9448d89110cb218f43f2430591a6236c463863d0b0e0d4c3f242fd919625ac4ab899d13322414186835715b509ee08f81b900f207d403880dd00aa01f43408693082a104ca09864d0032007c0a581f10102118422f8a250dbe0e3a08fc07d0d0207d403880550d26105420994130c9a1a6c06e8019003e06e403c814b03e202040ef805b0de6008c08f84c304f60bf458b427b80aa3c5c2228f6504f509ae22f84590dba150a0a5c1b901ba04dc0fa807101ba06e403e868100aa105400c8413003e116468f808106ee504c349856d09d21934103811b06360bec1828af1029507d60dc8403037201e40fb820300ba277c47b807d1a3e14544e241b980fa01e40dc805d03ea124403880fb05fe27da0fac07d0cc607d40dc8019003e1a6404080dc83eb09ac03e846108a607d433186650bd909ae0dc807d04d60eb4038866303e90eb603e84dd00ba1a0402a841508260f943268b170cc6052a135c63503eb01f41bc8f950373015403e941303721a0420a84130d26193434d81f514d609ac17d82fd07171a042308453004a006400f80230bd608fc38883990a150bf603e82fb043a172c02a829300b61bcc03c8453022a08e403984b324be1c4457981f305fa27fc4f889a311b617d47b28967056e246a17ec07905fa0e044be8975118e17d47b28955056e24021c0c65d17de1d2c35d42fd92d6232c32e835707621aea135c05500fa504c34081f514d651120fac07d00aa1054349929b0b2207d41358711091d09ae0fa841500fa015434985910d02504c209864d0d2e06e4230845f004a006422c86b504d60bf43118381022a185c8e38399048d0e0602a807d004a00641c042fd80aa01f403c802500320bf41c0c24310a21e341dd426b83ea105403e80550d26164413541f580aa105403e8681282622920dcc07d0d02015420a8413037207d4a098fd683eb00240fa815506320f9460383e1133d07d61c0807d0372198c340845f082a104c011864d0d56055c58b807d0cc601542298019013e)) (q (ReplayFast.packedGroup 6 0x3ac00480710de601e403e830f0886016c03a81d90e6a1a0c5ff84a903ee02dc46788d91196234c46088d506be0174935886d118e1eac33a91cb2032161434d81a8816f01e403e830f0886016c03a81d9001203ac038873517fe12a40fb81cd016e03e44d0899b124a267402e886d0f56472c113893e81f301e403e830f0886016c03a81d9001203ac038873517fe12a40fb81cd039e2dc40e880f913ba27643288ecd0f71073e00480b7095201f4221805b039a03ac0e784b7098224244de89c3020e194c56841cf801202dc03e844300b601e403a84a903ee07f400480b700fa110c02d8437039a24d44f389d113de04243e8824f0eee1dec7b088410f560b8c96591cb248210a43098e21039e353a0fec0eb001201c4379832e83ef01f40e6800901d6268c4e289df126e27ec46d89e9098207441ad865313a6042456841d980fa03ac26981d9095227120ecc07d01d6002403884d3061e073437984a9137a270c4948b1f128507561af868d11024cd20e6c1cd082a16540ea85930c7618cc53a41d5839a0bec03e8437082a165433986710b2615f4075800900e201e40d9830f0c32110c03a81d50fce0ea41d790bd0e6a131c30181f70f4e07620fbc079004a03bc86d41d981d6002403886f307de23141718e8083ab073417d807d00f203ac0048071082a1654338844300ea159c39a80f900b603ac00480710de612a411641cd81d6002403880790826088c0ea81cd03ee05540d981d90886159c03a925d0e6a1b8436e92d90c4507de0ea80eb00f22f2436841d983aa03ac0048071061e076444286190fce073c21b857d0f4e302a0ecc1d5086e15f40ec815b21d62d4c0ec81d500f2110c03a805b01d6002403881b3039a088c37986231bda4aec0df81f903be1cd47e68bff05fa0c6c54e81f711921efc4e141f781d6002403886f3235107c64e1851313f507660ea830f01d6002403884370446009400c81d90ada13dc11f81f70452182c0b781f083ef12a447541f197b245345f241d981d601a20e6c1d501d6088c26f806901d60024038869303aa23b403c8bc9071506e67698db11c5a4ebc6f7405d81d6002403886f30ca20dcc346835f119500260e6805d03b21cac03e8437037245340e6805d0372100c71081cd00ba0764395807d001210dc250846f248906e60dc81cd00ba07643958719001201f4260845f080611642a18e290372117c0e6805d03b21c6422c872b00fa002426085431d9e073402e81d90e5601f421b82e883b303ac230845303aa07641cf81f10bca0064012824700f202f403b92c483e30024075846108a610542f58f3c83b3002411180eb08a6073402e8461003217940ec84031c6207dc0b681f083ef114c23080eb0bca076400481d5086e128400c887b03e3027c6af41d981d6123a0e6c00901d607344fd84d903ab03ac06e41cd81d60024344807d061e088c23084531d9a17b405e41cb8bd602f20dcc00909aa134c03e40fb9eae0a7207cc4eb27e6046a05ed3bd0b260cb2004c1cb017a03ac22f84530032008c004871b00ba271407c897b07260e7c0ab809f14c623da07cc71b00ba03ac3e180eb00fa1384382400994f20022034c0690371002605e80f90396002438c88f3039613dc8c7406995e22f8c4754009879a03ac00481cd172203ec40c80690831073603c82ff0c51072e0758079040607dc201805d037327140e588f681f302f407581b9039a03e20e7c27b00f1073603c81f708a6080c0dc84610bd617b438c8af3001212fc1ba89c5039714544ef41b980f2118422982ff0bd503e605e80eb08c2114c07d85eb0bda1c647da805d06ce27ec07c897a817b03ac03c8491017a080c396872f00fa072c63e81b8839701e422180cd03b106e605e807901d61244396807d08863fbc5e4872f098e159c10192bb126627dc18f9013036902f607580dd00f202f40dbc075088502f607581b701d6117c0dc925d00f2124439882ff061e055423080bd20321ad41c980eb00f2118422980250032072c11f92bb04ea17b205ec07901d6124422981b90e620bfc2308019017a19cc1cf809f0bda4aea05ec0eb08be06e424887310cee13ac2be863300f20bfc1878155086e11641fe81cd2576035c30c858f25da02f405885490fce2d745af81cf072a298c47088e5044a238a0e7c7a7029502f6012801f08b202f41319127023507360e58b5c837303ac24881b70d2610dc075849108861cac03c80770f2206e4340846108be31f447692bb03961ad480c848f1801072e2298019069506e6075807908c2114c0128019019a17ac58b8247091e0eec8688d28836f100c248411f8f322762075c8bb0372047c03c8461004a06dc075825d078606e408f81b701d6097436281f081d707c40db81cf03fa06e4075807908be008c3908245062e0d0419e831927be301c5e68bfb05b60754001807517e62be40e588f302fa073445f424583e207d634088b683e306dc0fe81b9023e114c00c8009063a3664340866307ca406404f822911e506de0e7811f00f211640aa81b70cc61c740f88f950c4218a419b82f70b8506de0e781fd0372047c03c8453003206dc004885905fe18920dbc155082a104c0db8fd6839723bc46881cb133106de0e781fd0372047c0758633127607d422f81b908b23fa41a3834d0d0e07f408f80230736) (ReplayFast.packedGroup 6 0xd7c34688651f621b54075c00902ba1bcc20681a909ea2bf2042c01f00462ab4042855f1355021602e8009010a057200fc02300ba007c0aa800902ba01e42308453082630fc74a8ea71d3e03ac75686190c3e29ac7578e73212e4b546c9880b017e1d6469d90fd1c962ae42f640eb80123a5403c92d3101620243ac8f0902be364c06380bf1ce634ec1519312810b1c8c39487170e5e00240ae86f3136e26d44d9899300fb19440ea401f8012008c02e815502ba118422f80250032007c22c856701d602047dc80f90a9201f41b79255052d01f622f8459001205742b3802301d6017400c801f01023ee407c8549082a3e6c61f8155082601f44f089d91fae1cd434b925512ba4c0c042407d88be1164004815d0ace008c075805d0032007c0408fb901f2152420a8c3f02aa104c03e80fb09863f5c25b40fb801205742b3805d09e2265438e81f680fb00240ae8567187e105420981d11fae1cd446d84c300f903e6004815d0ace017438c87110e1615042788b7109ae23440e488ca81d703ac004812102ba159c74a802308be11642a4817b02d63a7c236855f03a64c12075c00902ba3a5461f802300ba055403c86e10dc62ffc757822308ee0bdc73980eb1b2602fc74f87b51a7503ae0048e95212e3a7a042c5f51d5d008e02e81550012057403c845f0032007c22c80fb004615ac98c8fe9010a034406581e9026e020469d8e7301d60aa403c80fb010a0314068802300ba00240ae8461082a006400f8d93026e0abc0408eaf1f36186491840eb84ca289479a8e4a810b2ab4004805d01f23ab407580fb00460374004815d0ad6055422f84591d2a331c69d8085005620243a892b90546122207cc0eb01ba117c01184590012057407d856b1fd201740aa8a6b1d2a2ab46638d3b136a26ac28b886a81d703ec01180dd08be1164004815d0ad601e40608e95155a364c23692b924cd008e06e80fb001205742b6802301f603ac256805d0012057420a8019003e3a5407c8aad084a04dc27780810e56165c7cd8359023e27ca07cc5511355008e07d800901f2008c75340f9801215b40ae402381f60174004840d082615444d58891139212f41a28349004603e475685b31b964b2207cc5f10012057403c861f1ce62ab40628d9305b20abc4ae402380ba00240ae80231d5a1864757402381f6154420989c9097a04c4468811b121a0d240828891135611bc004815d0de61034246880b101213d43e587ff0b6a16dc29983c50daa221c42287790012006400f80231d2a2b3c21e89d9025a0ca42d04071a02636f202ec0f900ba132c46b8071138200240ae80f90ada01742b380fb023603cc07b891711e625dc0e2839f133d03ee0048e0c80bb00240ae80f900ba1c3436680fb00e213b42b685670a9e26c403c8aad1d3e383474a8ea700e611b44158dd50226117c011815302b2118422983990395044e00480fb00e213b44d88aad0266057407c856d1c1a0174341812103fa159c2a7845902f60f640dd8f79257e287a02ec9b10012226c02e40fb83fa03e44d8800902ba01e4230845f0032007c01186810d261a5c27184c90e261c7c80c8aad11361b2c35a8081039a073c12a82b7079e1df207cc071001205740ec81fd01f2044c349901901f61b7c15a873681f7105403881d903fa00240ae81130d26406405b85a7039a11840128413029a03ec0e7422380f2009400f80730f3d053603881d903fa00240ae81130d26406434b89b1155a01e400c801f029a44c404082ef14220a320a6c1fd00e20764004815d02261a4c80c8415016e169c4d88aad0032007c12a814d0101044e4d88aad0012057403881d903fa03e403c841309ce13c439d873110ea044c039801b0dba4064368867683fb002461e41d98d0e1b5a0e7c7ed12c507360048eae829b0024268805d80ba3a5207cc009116e0572075c0091d4d01c6038800908c2114c075866d0ce21794077c48f1d5903ae0048c3d02ba1054209901901d63cf47568fd7091d03ae004815d08c2114c35e85ea81bb002474f40b78012057436d86ca80e3002461f405d9b76273a02ac46d1f0e437c218400988a611840e680eb00ba17940048071016e015406e85670ada110c7f7848f1d8a38c46da8ee326d23b5a06ec415001203ac02e80710e6e104c39d86931eae2d7205bc0eb086e037202ec0eb00ba03e4075800900e201743948069095203ac0048071082a01742cb8729016e117c06e844308b213342a1846102aa1a0434990190d6a053407781fd0b4e18742d5824b0b5e0d640ec81cf0de6271c494899513720b844ad867b06b60424614859883fb27c44df851313b103be0ec80ee829b0734075807908c2114c0ef814c83b303ac230845f001201742cb81550d0201c406e869320321ad43948459099a150c2218453016e07340df8b71029b05340da80c70bda000a077c1d901d6118422f800900ba165c0aa868100e2037434990190d6a1ca422c84cd0a86110c02d81cf0de601e44f089991376277c4e4892d0f663d9c48680ef12b9076600480eb03b226540fbc5131345076625480b700ba03ac004807101ba1ca422f859708b213342a18437138e27144dc81090a4e1ec476784292489073e075830f01b903e626c80dc816f03ac004807100ba1ca406e84e509b2236c468807d8a26233a02ec155039a))) (q (q (ReplayFast.packedGroup 6 0x10c7a3939b042a299c05980af1442009c359849d25b1046e35b8bac821700bc0248411101202f4404810b0fea19f49bf4115a0ee03b62bd905080c700bc4058809101a1fac3a9841f083a018c11080ec81c7038c719410b811200bc024846d087a10444058809101a3c243fa87531e1a455c9bf91db00c609441e0810b04e21e843e6878f109616842b987cb242613ec0c941138aa23eea084cee704a210f497485b906c209da082c463200d03ee01880fa8207004403840ff9c2e03fc0188e0c81ff383407dc46d087a03e62548df481df11b421e93db273237d47738809101a197c2b8824f0fea1d4c2c4880127da0bd441c8109113903ae8ba919a81c71e5c70b40dd8b820a7205ec31106261cf205bc04f215d027e0c6847d02ce444a042ca0d24e101f637c86fd15150016081800501fd01e6027847921ad01d6330919680d3002412d8261004d0176004904725861bb2012c43d1e35008e0438a09242d007e1c3817327960a7200cc2971e8a4392004c019004a117c230800902ba007c011868100ba193c03a8155061e137c38e871120321ad426c807d05f601a411f407580ba193c03a85cb11da01e44f2407d80ba01f44f4865f138901f602e865b0cb226f203cc05d0046007c32f84d9138101d603a8c7d020901d60048c0100461a040ae8a6b1d590176011800902ba017403a87210e3a267a03ac05d00460024230845300ea008c00f800902ba137c39589990662268a02ec05d06b60d74011801f013e1394460405d801230f402e800902ba07d4011405d80461a0400f800902ba118422f805d062a19a480c807909be1c4435a84d900d30e64034407980ba0c5401186810cd2406434d83db003e00240ae84150826136426f84cd0e6e09ac05b8f570b4e01e433f8e9518763abc75384af096201f44ec89870b3e1674071407d8012154474f407993a626e428989c880eb17ac58b80ee80bb0174011800902ba118422f871102aa1a043498fd520310176011801f09b213942d24023803e01d4042807d0012057403c873300ba114c23080230bca134c34292ed0db6138430585a480f30174011800902ba105430c85a680eb0174042807d0012057439d8bff0e690176042807d00ba007c004815d0de601e44f789f1133a19441af80bd13b2110c346805b00ea21bc46a874903a21aa43e88913096e273205ec05d13de01f44ce835f010a27c432880230b9600240ae86f3017a1c5c4f9868d0d3a44ea05ec05d13de01f44ce835f010a27c432880230b9600240ae86f308c2114c2f286010d1a219c40180bd06fe182a05ec05d003e138446a897501ee134c4df4085810a008a03ec00902ba01f4363802280fb01f42298461004600240ae87190bca02f408a86d0817b0174004815d00fa1c644f6407d803e01e40db80230012057420a807d0b4e186444d407d8046172c02e800902ba1bcc4f789f113e62354328869d22760dca011c07d00463334610402380fa01744a5801f061e24c40048ead02aa057420a80250032104c011824313c6089c2e88c131fae27c203ec00902ba105404f8885020a01f461f80bd091e169c44d86db0455027e187801e80fb27b402ec00900fa3ab404f80dd00ba007c004815d0de610544a7895101f214f43288673123e110c2ca824f06c64d3402d821d1489037602e801f00f20374187844300ea24f407c93bd118609d407b8b5a81bb041403ec07d0b96008a03ec07d013f027c02e894c813f00240ae84150826055461f8fd680fb007c004815d0de6027c18780fb00fa044c075801f061e08742e5805d06be03744328841123e20f44a4411380ba253a075c99b0ece249203ec01f013e123c07d805d0012057403e871701d6136c4a889470a26250a075c00902ba1c5c00f830f043a172c379891f129e24fc4a8894711860d8c06e81d110e20cbc7bb826f07d10376004815d0de614641b8868c80fb03ec02e800902ba1cd44a9854f01f6017406e85f10226202c4278c0d0d3a007c21b800902ba1bcc4a7893f111a03ac03e40fb8b36123c02e80fa8227007c21b8009250e122c2368e9881f700240ae871900f20bfc1ed801f0b9610dc23084591d2a188c74f8e730c2e11b41548ff10915027e725830d003d017600f800900f2118422980250032017407c80fb020a33ec1878243052e0a6c17b8d13013e0e6405e410580123ab207dc00902ba10542098c3f187a3f5a07cc00902ba118422985cb0bda300407c405d801205742308453082a0174132802301f604142f581b31ce60b5439789dd0226165433881f08227118422985eb0012057438c8c3f07d50416011805d04ca00240ae80190826041207dc02300ba093c132800902ba006420980fb020b1af40828cad187e4b62082c3d31fbd03ee1b18265003e00240ae86f308c2114c20a80190bd606cc2218e7300b60b8c348886d0f5609e410e829f0b2a34ec339809f14f214e202ec02300120574230845300ba17ac61e80f9987e29aa042c0091821017600f800902ba1bcc03c841502aa0c3c1e98443126e24d461f80750ca21a2c4608867100601742ca86710ce624a407b892280bb172c004815d0de6104c1bf92d88047007c03c8bc91109007e06e801f155a008c042855900ba00240ae86f3111e26ac39187290e2e1cbc4da89b3136e264c328869d0772) (ReplayFast.packedGroup 6 0x39346be8049005a405472785c505a61e12012c46d09160a04208880b101a1e0c3a990a5273a00940bd837d1992220c80a8cca85034d946474275821609ac13a427b82ee3f1a13ac08d002243340468011198e364c1478443263e441a085c08d0022042c9878275193d042e046801104d6042c01f80cb22be013c0d4846d08223ab424591a51016202415582ad0f06090c3fa939d0b6e16d490785a10e8e210a085c04f0352023400881bf0216331a0c9c193233509d69b28e4a821711b424580890216392a135c46d23bd098e01f939e84b740ec85641ef81963cea0e2c0cf22c906ee2218a2c81ff013c07f417582e23fd2059cfff1bad015628081ce80230154059801081df0aa480140b380e202cc2af846d03761232029c01d00a650c411f40bf8b8a4ada059d00102ea01c2008c05500e2004405f80b319ee0224027855f215e3584964880b101207bc78484f31e1a455c154817b03023422059c07101de157c0599097259220247848f0d0552096c0e291451ce5096e2af92c9101a1d4c027914521de331a077c46d082236dca03826a817f015400880bf043a01c412d8b531ac234ec50f8cf7212e4da469980ef0a22321a12dd1451a7909162e082f082eb45146c940bf80e20a0405f91451d5902fe03880b3017e44d48a28d93212e39ca05fc071228a331a059d1451d5d00460388055048a00448a28d3a802301c405985cb0abe11b42088ffd002216cc3cb94072592098c40582752426096c05f86231165004613d915b0b96000c73a8ccb002202fc6eb8175211909ee75492b119c109d68098dd281672f341408275256202ca130c03127d5091602a824500e209842e5828122b6000c13d42819ffa01c213dc46d08223abc6639407227a3752130c26100e23ff413acead2472331a130d2b10a4a08745e680ef016709845e980b31e7509c60018db481df00c407792e884c71e5c00142619fde0a3400141d5a6021f020e0c2a903030e1c8f1405584c2015403881811c96070469d418184c201546af40b7870e409414d80b11ded015602a818100e2392c0e080b72026375205bc46d0822501c75791cd016e364a04bc0cd012d0046208846d0abe123440584f510261e7440487ff0f060584008817f028e156c9b5405583aa01c413180551d59025e0ba809680ab11b498288091e124bc478687f5009e4cac044855f082210e4140803d00aa4f3c9418581017a19f4128883b102e206c27c884704f645f2131d1451c9907560c08db51fde3ab20c1c48103aa09d20c0c0711c96060c0c08ce30382331a0c1c0710abe392c23684110306338c649848d101620248098783193e004427d939d2142309c67241c18c7a0a020c1c26300e1060652388091e123c343fa937f04a219f421e846d23b620343a9880b104245ec0c08183009e4cfc044855f082200bc91b910f017a09c40e0881e856b19f433f842c853b120491e8fe8851b1e5c6744109809e4a1c40491a51e1204248ab427b8b761682130c26104f644d4122c2451a750a0621c91ed007a4e4a13dc0711c96091466382638abe098a0f4c48103d209d2061c4670186413213cc57d08ce4fd2130c2451a7611b4038846704c200fc7e3940d02ea364c8a38dd484c3392c0388e7304c2331a13bc2d3052d09d6240923b1e46073a135d0131add098e0178125094d097612e8e4a84c3291c8ba802484bb4d94663425ba0263262125c0d922bd046e2d8811a848b45140384243811645aa116d131245501c60388e16820b04147ed422b87120a6a114c0351c95089e0bd82a920fd00260048a828233002408c41118012044208ec0090239088e0048a208443002414041fd80123c7a0fbc0090a6d07d6004912483e3002488541e980121a9a0ecc009235d0756004913683a700242ff41d180123bd20e7c00908c9009e0048026839b0e0c167829880bb002490085bd090a0a04169937b207a436c1c4821b0af6193430b84ff00b9006e00d92de80e301c48068e0c8373486c87541b381ca4b620aed0a70ead01c60388d1682a7025c1428a710732404208fd1fb083503fe91690ce80e3385c0a9807081371874318407180e203fc0d9811f1c2e00fc8af8097013605d422884551c1a36f4208843902ba073c80a81cd0371073e21c8e2b039b285c86241c59836453a0a6c473029901c603880cd01fd06a615791a480e301c4702415988723da2038c11f01b201c470b8153a02606cc0ac8dbc820711b40e240718352040c70b815309f601c20a9c08902a61d94784880927b6383c0f78e1082a7022470d811f1ef6054a081ce1b023e35cc6bc8d711aee10449ee8103101106a601f8fc702ea36f4045815b08ce047c0d492f309f607347038d731c3a11cc0e5855d242107360e6815982b211b4245880b10121e0c7848f0d05524e741be903c839b35c46bd84391e9d06a60d48e16839712a420788210fd61f2c29090710b6245820d4c11f0396386c0ac81a90915072e70d8d731ae2071621c91de837720247849306836f12a428e41b3823e35d20d4c80b10121fac7848f7b218a38420c9cf13101105760c68ac682a710446bc8e111c6e013c21c91a727b646940a9880b05522d643e54159887238320a9c7d51bf905367bd917f27b9047e8ad811f0b96000c706411f81fe281c7f78e0e81ff03fc65240b38012)) (q (ReplayFast.packedGroup 6 0x4e9c291411f80ba186c07785bd0022053c5568e9f1a9e336c254828302ba120485d8a8f220a3b3c2be86b702b613d408f414f802244d46a7405d80ba004474040ef80ba004474081151b4d029613d824a80bb01742de8011014a061c74f803701de392c14f90fd21d21d5c1548f0700224efc812837d1bca059c82e40ef80223d1c1548f0d0eca1d648eb92b71bc9029605280111d3e392c0778cdb155a41a478e40ef802201740278479007e09ec2a68e2120b23792052c46700ba013c2de80112212056c05285e92346163c2c686b718ba45b40f48e211d9e44e42bf40a580ba00448b68e210c323b6c884815b08ce16f41f085611ffe40fc1548609014a073c0a78de480bb00446d3848500ba16f416986110af609da02ec5cb00ba00446d380111d3e03bc66d90d521b2392a077c0110c323b6c86c8e4b053e43f43af875d0f6e1e6c878808d05b638840b6856107c203bc0eb42fb80ee01cc56442f99eda403a170c6af0d064b642c784ff092a1264376856f066a3e5448a84e6851b1d8c9cd4283a1c63dc2140c15f208d017609d805d00223b5a109c21319b5017602e818684274c7c74041878022353a09dc0111b4d017623382210b7a12141698213027609dc02e9025003a15ec31c86350a121e0429f861682bf0d0c7b58f8c82bb303c710414d99a2327a012c3ff042a0af49be8b551cae0a5c141845d216d00461468187002221ac663802502ba01c40a680d1009e057c1428f3705523b2c8d24025829a009418f427188c6089a0a6c01102de0532135c2a315dd05360a6801108da09ac2f982711f3a0c4415191e100660be475792d70eae0b8475385c50a9e0bec7584271802217cc73982a3050109ae0af804102ba01c41878437087209aa0aec01108da1ed20a6c01102ba4034756410382ba040c7458ead029a09c2187d2a700210576146810300220c3c03881870066023c3ac880b02ba4b5418a8d92861f40c40084187a75a0042081c103030e0c3a18fc0c7285610e46c9428d82de0042140c01100661d42081c1031d5a0a040aec01102be05748f04281850201c4146830f82063aba146cc0102be040c61f84a51b250a06008827105020f44757427184e23ab2140c15f228a43646c9402d96a61442008c02d037e0042077c17b01de0b9a0c3d35302bd042630d80d1050a4e5207dc5510b9d00b607d802d0b8a057c012903f256e3d141be8d0905520a3207dc02519ee00b4800815e805b00946b080fb00e2057c012818705b60c3c67b8d5f005a0a04765815f004a104402791a5202a0aa4a0e402d804a2f9c5f5815f043a10f40168108861f00940af8411018e357c643843d202a41b46844187804a057c2368411030e0224027831f1e42357c3b285b30486484c6848dfb1aad061e0128187000634ea0c3c02519ed03ee187818700e2009407d828106520c7c0128cf7029a34ea194c13702be0094068828520822d4c81d431f804a34ca02ac5bf00a9061e0c3802501f703ec69d418780e2009418f818705010c7e2a880251ac24b2440587eb1a76287c862406980d22b3a18ec5c120490ab606882ac863715b490642ad8c360afc82893f7060e15ec1fa84090c92183c24086b10dd9097615e85c10f09057e725831b055a4034725815f04b907069e891e082bf00d4236831d02da462c61c8757198e3c240638d93009e4454889815f1e1a37540bd8ea70a06070218ec03508da01c418e82a51d5a0ffc18f8d93009e0ca46ea816718e2027c88987591d4e05ec405856920562ab491f43298a3605ec0b79112863f0ffc06380c9063e331a18ec071006a02443ab87591e12202c1948d9322ae05ec1968aad06390cb661682e11d610ca616d8615018e1014556919b1d4d0c960bd850316bd0c7e552826525cd0c7601a875084bb097472540ff81be03fa12ec25d063700f4236843901f10b3e90993c284bb39cc1568e4b21fa1d5c78482cf1ef61d64405829f08da09746c9936f25aa01c418ad0f51d4d04c609c813120950b3e1678eae8627157c0b693c086230a8c2368f7b055e1d947d18759109e1234049851718190c3e0128d60859f0ab47398e4b21fa1d5c78382cf1b260a7c514846d061a331c24293811ff24d7c6ea430da6de01c2182c1a50b8a1e0400e827685ff158c55e42cf859e39ca17cc55108da4b5a167c2ad08da0b3c72590fd05ee1d5c7588ea70ace0be217ec5bd11110bee370822685f31b842e2822685ef0a7c01a82e18aba2af216ac4fb24b2037c1be8fbe859f0ab42a88e4b057300d415bc29f15790ab60128d3a844f013c78487f50152089c8ab4281804a321a135d2bd1b2500960468011261e2ab401240b389ea15443b792d4804b404c046801104d6375401280b304d60a04155c0cf01c10a0614080c71b26392c01c804f05550a060b280df09f610446638049005a456c14082ab1b2e40546ca42ab882213ec06f8165273e05dc00b910308ae1e1414d82a906fa0a367868f0527390a0615f85c50f0909d61be93be8167009404681c500210096012826b011a004405982751b9902ce13a82811ad6013c059428181820382059c1a9234a0aa4059427588da104493087831966090a085c55f00e10096012826b1ce500961358dd5021609ac13a8411004a364c7569015239a3aba012c16501be13ec20880251952) (q (ReplayFast.packedGroup 6 0xf4e1ca80c286933f3c061401580820d2419b827f25be005484343938726403a040c041245602041b3903887a339dc6978e6d18a638021e1cd4b22023a6a1dfc05d077d047624d811c877f15f46a291011d290ef693b8c3486d316f422885df0565092e06a824b1eda20641c042bf88860afa17ec55d1d6d0afe15f876305f90afe15f83bd155a0174125c24b1d9109561b48254877b030c17980ed077e030c17980ed0b7a4ee41de438194be290c5308a4d0d3a1be41c043bf9eda0d8c1208635147e1bb215fc0ed018616f417982f1057d0ef67b6836304821a5412a43bba58e15ba125c24b14bd0eb675e8cd71d362cac761431597be30d462583ad18990bce02e857d1d6e334c75f8b2b1d290b0e06182c305e60c521dbc819262e0c2a08ec11d09790ec66a290d11d290eb601b93aa872b3db49474383870638bc2a985611c3d0dee5ee834a826b0a1c19083fb026a0dea037c06f176d0e3e5c58b6505c62d121c5c4ff0e110dbe1b793ba87130e549cd43839c5e3b54713437f9eda4c5c80743779a0e48bc67943759d9e37946d38cdb21ce353a1b9c5531d390dc60b78b6286c73db434c8240852305940b78d0c84ab28fc29482911df2095430b43618aa6157473f4113822601b40b291011a190d7e95b817886b72a1454486f5150d0d665dd8bb90df22e2a1a6d1011b223a747898dd08593181c164434b8082403a089c11303d10d065278a850dfa2a22196cbcb00f90bf69cd80c285a72a1c5428703149d0b265c182df16e50afe86c80d480fb295403e8a5314a10a0e86c80c28497297437a8a6083fb29f45c78bbd0df22e320f4cd5522023a920f0c1df03c20c2a077c0ef1a99034e18583030592034a0eac6e10ad61ce20ddc1f91731051e5dd8bb70dfa2e2a08fc0c3023e051c14280d2822706ec8758eab08de044a0e1cd6319ce3e9c75841bb9aba34fc6458031275505fe2a8855d1aba440475541478c360b1c8b183cd0605047e30d82c722c60f3418340eda6a6030e061824a81d7011c23e92370e9e02a206dc16b036d030e72580db08ce047c02e92f301d607f40618cd7193615745568f691981030e06d92f3023e01740618aad028e01c452580ec828f1dd474a40c3805e036c2e58c0101d6119c2de8481039e13cc0fe92f3023e186c0e280c3216a4c9c15980710afa1b240f48aad088607dc29f85750c22157c52b8b1905e62e0c0e1814681db05fc7398d931d62011c076417fa18a1ebc4068a231dd236e20a3c1471c6a38342ae81b6828f157c28f8d9323023752075c11f00ba03ac6694115824a011c88e40eb81b64bcc233811f00ba16f45568443028e0a3c73d826f02fe292c75f811501d6363a0bfc56f1c5e2cea0a3c467038a030c85a80710afa05fc13081bb1b1d0456017843f022a09bc12c81d50afa051a0eac5ed0d6e36bc2548283233506ee023933e82ff1dd474941639b723b949178df2828f32c49cc85510aba11cc6d941159b16018c74340db81b6092a04fc047013d036e06d8e4a81db15740ea40db865a03b408f805d022a051c0bf843f0376036c2ae805d02c5036e02e811f065a03b408a814702fe10fc0dd8e7b1d7e0a3c221826f02ba2cec2b480da837700d42de846f0aa2466c7de880b053e1d64169902523ae371a0b1c2d302c505fe02e8e94828f017466940ed823e017407682db01aa351402e811f19a6051c6cf90fd0eae3c2423982f71f5e0aa40b1cebf05fa3b220a3cd9f21fa1d64405855108de4e1413787571e120b6c9b38071051e3b242b68a3081d703ac83e40ed823e01746a2814702fe39ec02e8cd31bba3afc6cf81630eae3c242398faf055216f430d80ec82ff017401a817f1bba058c0b387571e26367a0bfcc9b26b632420a3c05d25c639ea031c43f081e011c04480632335047e1258e4b0376281c196805d03760d340a382bf21fa1d743cd80c700e205b4169805d20060bf40bd811f1d91051e1a68071065a0d2c1a0805d0be205b42af90fd0eba1e6c3ab87ff1e0e3afc6ee846f09fa05fc0a38ca726d50d061a081ba869b43c40dd434b837616f416990248683017415fc0c71cf506ee0dd824b80ba3ada0ddc05d1b3e0afc125807100ba06ec6ee8e9505ff157c0be8f38857f0afc125805d1b3e392c0388e7b0b7a3a5401e8d45053e0d0417f82a91d920a5c30c92010af6488a15fc61b057e4fdc86d857b043619243078481151e42ec3b186c30b290d0601a90fd05fe1d5c7648f09249a05ec0be81851bba4b8475f424ba19a092a0dbd071104a06da19dc4f51e4d0c460b783108663059c94f91d684eb0aa413a42ad88e6155c78992648497017475b805d055a3514725805d1b3e39ec23982f721fa3b243ab86190ada04dc3ff824b08061b1c75f87370aa213d4366853502f6092493a432f9ed6183a196c05d1a890ca623784731b390c56142804100a644c482043118aa613d48f8430f826e47e2141c80b104203ea13dc18d214909de82d80e5004d092e30c86c7155d07ee21b908e83af1bf458141bb807e15320c3c18503f5057655681ba829f069c42e411f87c215840eb40ef8aa63552076c48101da184202ec011023e017455690d11d3d017608f805d01de013c0088e9f23c2440425487570eba15f47848f2d1e1a0aa40a782ad1c41053e0b7861b164a3b3c17e8edb0ac2) (ReplayFast.packedGroup 6 0x4a3a034c0c300d201cc2e58c0100fa01ac2de8041022e4a3a039c0c300d64bbc034c07300d2172c02e8c0100fa030c2de90d908862ab406a8a4d1d92034c2f080ed00ee3e3c52e40778e0e1bf452b81f714c101ce034848100d6172c02e8c01018616f430d923b02be010496e80c7050a094c08f83b1277610dc1164069818601ac088910902b63cec23390b50b960174600807d00d23e3c35b83bb016601cc5568443147e029479580c10706053a039c0c3022207bc1c18f3b00d201dc02e85cb180201f435b910902b616f403580e50166119c85a810f0776010c7c786c90d820e94123821700e6055c1648b56814b010c05240b39d7a02cc761411181864364088415780ee01cc0a741118b96300403e81110b7a030c0348117846617da088c5cb00ba300403e80c300d2044408b804100d64a3a039c07300ee0ef432682fb092613c20a7cb9b17061bf40ee41179f1e09945568443147e03547958a5d149a298437e8ebd1d36335c6d1803104b1044603480c3050a057a034c0c300d62fdc034410f9cee02cc73c406981864364061806b00ba01a497780ed955a110c0ae40e588ce17a2069caad0886296a034c06b0b96300403e80c30b7a186c85a83032176437481d8467058e48ec79580e50c1a034c020806880d7172c600807d018616f42c6858f0bba178c0c1806a81cb030c02e81e301b32ab41d8406b821e053c2e58c0100fa03642ee85e3022203b42b7838300d6039403b905702ad01ae08785cb00ba300403e83830ade1b040a78f8f01b217742f1811101da030c21b83bd02ae020c79d91f3068a01ac08b81d0832730d493b83148107020c96c415781ae29da0a7c10f0b960174600807d0bba03b42b78383071e39ea09ac58f0b1a15f42e58c010d824c3c09a8315029e05cc28280e7032e0e140ab834f07364b7a0a7c193026705bc1a4410f80ba03649878ebf1d923a5417e833b1a8903662e5805d180201f42ee85e3022203b406180130afa03647c78a3f1e5602941d680d506810366556805d0afa036406185cb00ba300403e80130bba03b417c85e3021e04462de848504420a04159410f8bba15f41468443155a043c79d9109258e07741d681bb0dfe2e12087c0d506823b22074cc35189631346028bdf006e4faa072c56f07062e6206cceb719a63afc74a82611c2d01f62de80e50902043c2de807d0bda076403ec0d900fa03940618111026603a402890f5281e0dbc20540e981860444099845501b201f407281f5029e0dbc20583cb01d2131c42e414f88aa120406185691fd6053c0f5938703a507ae2b482530482096c42b81eb26ad07d606180e500fa036402081110bce04cc12a805d08ce07d406b8ec906de102c7da83c707964a3c1cf94372042298a0fac11101b2030c07285e70266119c125823483a74d5c51241118186036403e80e50b1e0da440c86830dce1b9496c808301da0d2c0418041046e0d9c088905b0816421c0fa8203092e126c27541338c36179a06cc0c321b2074c99385bd0bda030c55680e50b1a163c22180d90266296a10ec1a52101074e233815e80fb039424085bd00fa043e30c86e10566179a03ec0c321b2043c11e807d00ee030c02e81d3043a01047648395065901f62de81d30bda0874061810f047a09fc143805d0b7a074c178861b01ca092c06b8ec904ee01f434186e72262416c88d42778186043c0e9825580820e52125c455090204dc2b48feb029e3ee425d8a24847b030c0e992ef021d08d60208a2720763d6c06b421d83a6179a0fec55d1a81074e0e985df03b3030c072848100ba16f40e78c510715074e061858f0b1a03941df81338b7a119c0c1412f80e23852087c0c321b2110c55685bd03a604cc30d80d905e2035452c8a3501ca030c5568a5f149a186c240821d00ba16f42e5812f0702043c30381bf14820b7c1e8412f9eda095452e86070e06290416f8e8e821f2934521838106a6181c52083b5021d036630d80e50902030c2de85df025e3cec88481cf01b207e40ef8fd1071504be2ef80c30b1e163430d8aad01ca087402e85cb025d074e556805d0b7a074c17885e70c36057606a815d149a28d41718e7a83a7030c55680e5043a01742e5858d0b1e0764099861b0bbe036479d812f849604bc0e941d98186039424085bd0266177c0ec83470716073a0ecc1330bbe186c061858f0b1a2ab4072821d00ba172c0fe823d014a07620fec5df0c36030c2c7858d155a039410e805d0b960ebc0bb81d984961b9409781d882bf2ab402e83b082672ab48d1846701864d4c52d411d86860f341e4832e81cb030c08e86190bce497c2de8a8f2476057c1b486db25b207f404180e4803744c4099801a81070104143823504ee289203fc04100fe020c82d40e5818607f4020811d0c3216f4547923b0bce497c1b486db25b2057c80782370642416c01380e5069e0b347a3419385ae350c6a08cf1032634120fec11d0c320bcc2f3411d8186017408e91091d920e2408e82bf01863cec06583830b7a0bc423391a307760c8c0fe82e103a50c8e020837e823b0efc15f80c3023a0a34191425b8082096a191c0c300820c8c5ee928e86930594682432380ba030c0208ec907a601f208ec2bf018601041df834907a604740208323251d0476061806b00e601dc020928f0466009c08e944109d9))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1578e4721fa1d5c78490f901ae374204fc063009a34c46c38e6f01ae0cc46e4406d81660136036804d00223672026c0e5002a0134036809f01d211c49c2880b01db1fac13c907081d311c49c288091e1242148668cc481cb018c0368e86813f0044760406d80da1b3c2ab804d0de6004c0318015013e0356233916501aa1cfc5dd8b6d04060b7c5cb40d588ce45940bb873f17762db45bb8203089e2e5c29782e31695027e036804d00c6027c6c2930f01a6323204fc063009a01b404f86cf0aae119c0df86f3002a459439f8bbb03fe07b41018aa716522e5c083819106ba0f8c3f08779025a034e21f9008813f155c96a88090ffe2a7c8098dc480db013400a8db700da11bc2ab848d10161fac410840f011212a483882cf01f615f408d406da5aa202478491650196404c04f404d8de6004c031801500da0134069847101aa03946c48cf50aba2aca072ce8705ee355a06ac4711a4a00dc2ae93c102ce035c6e040d39d12399c6ad82f71b6101362ab846f00c601b4072804d01a62acc67b40d3807a155c676846f2782059c06b8d68809b0394036803d00c61bcc00980d30d9e11bc2ab80d5055e0044246880b1022202441087eb105a3c243ff85fd20ce45447908573089a013429985a31092207400884b501f64ea421040d581ca01b401e80630de6004c06986cf0aae005406a846f0aae123440487ff153e035c68040d588de06fc9e0815b26aa2eec54481ed040603540ff8b29172e016c5538191031e0d747ba40e58de6004c036846f0aae039467580372782059c06b8d6681cb018c379801300da034c237855701ca0abc24688091e1243e407480d719fd03a6237855725ad03960088e3c81a711bc2ab801501a603946c68ab319f1039600a8d61007a155c15b80111cf9034e0088e5880db1bcc0098063002a1574967848d10161d640368e711a7243f4724406d8aba00543798013259e1d0c06b806d01a64f041568cee81af17046fc40d380da4f046814063838a018a061c0c31b5629246f440b3802a3b6203ed0bd266e4efa037d281262a2a7a031c6f300c501ae27d8f3080c700540358f8907fe01bc06c8013068203440f681f90166018c03e816f1a6d018e00a806b1f120ffc03780d9068207e400980d103da02cc8f380d300c63dca069c0d90a9e4b3c246880b0eb2034c725802f01ad034e0698ca880c7392c7d38cf700c6355a06bcd3b18e23752069cc83193200d4638409f9d52365c66592811bad01f68f38e4b1b4e3b3c6a78de519b600f404f406f87fe01ac7b68f631f1e0de4185807d00de13540f681f923ce0dc4072406f80d601f41ff8f8f272e3d8c1bc8f6d00de0e9c10383871f8101f600a83ff1f1e3d8c185837906a23db416d8f89037e172c008855d00fa13540f681f923ce04cc072407d97162d945dd8b7b168a0ee41f182250fc61eb4153406f82e60dd2035c06b151e500c111406b802a01ac06982d314ca0d6a035c01300d6005406985e70c861ba45ca8203047601bc1b0807d002243fc07740d3802601ac00a85e70cca16547ca85790aee0cdc19a8c6e80d700541ff85e70afa190c3748b951eda199498b83af076e0c0c0ad81f902e60aa403580d30066023c1a6875680d715741ac4013a2da01ac00a801301ae01049cd8f47079e14bc1cd900e81cb2a4457580f715ad03660a380d90e0e1bfc5e240d9828e2e5c37d8b9281af004c00a806b1f1203549cd8f47079e0b6419b83971ec60d049cd92db073a0a4450c40d386ee3532066cb85173e1bf45d1401380263d1c96d82a902c5004e00a806b1f120ffc7a385c1042a17dc066834105de403c0098240819b08542e085f70d923e3c1b18013201d030e2a98ed2817305bc9e040b395fe075c57140a580223b22040c52d0a5d01fe37786e9066a18d47ca406b802a020403f806b1e8d01fe040916d00fe0dec069408387264e6a040d37322da01fc06985e70afa00542e586ef01022e541e1810303d102068b6807f01a6179c2c78b1d1f2901fe2f3801522da163c2be83ff25ba2ab42218d830dde01fc34c8239172a0ebc0b9811280ff1bbc1ff92dd00fe2e540e181e880ff0ffc9ca86ef1f2a0db41d781e103f22e640bf8b1b1a9a440474e407b897201ea03ec55d0aa63ad203ac35500e901ee241821c80ef03340a940738b9208aa035c2ed017101a601d8b7e80bb0224283405386523ad423e8d9a803704640de40158b96300403e86c70b96300403e80c300d200541d19108802b0a0c03485cb180201f4061801500ba0104029801a80bb01740358015155a3b2406a84431d2a3adc6a282fd18a6295c2b4807080a716f42c6858f0bba014a035c015090201a42e58c0100fa030c2de861b021a48ec0af8041050a0b0c1d086110af608fa029c5e30305005602e80c30b96300403e806901b20054020801b87424a3a00ac05d0186172c600807d00d203642be85dd023a064c00a86c1010500562e5805d180201f42ee8069023a3cac035857d0326030c06c804100e610dc00d8077002a01ec7b580530c1d01de06c8273026a035a039c07f15b20202035c0690b96300403e80c302be0a14084806b07420902035c0c3050a010430d80690b960174600807d0afa047479583a1047e15ec30782c3186a49dc074406980d2172c600807d0186010c0359109074a) (ReplayFast.packedGroup 6 0x36ac6f484110277013c09d414788f2089a089c053090243d42e282b102263a3c76f8ebd1aaa36b46f582a30822021c0199079009e1d5c784813ba3220b52089c6e10806044c306905f0af6128a089c5c50ad20a7424086e122ce100c306825f1f2207542d581a10d2e192c934405380a643340894135806a4d6208dc0a51db5044e08d80a50225046e089806d00a6044c363856d0806005439b90bd075605cc08d8c650022350c7d58d04825b4ffc684411b8022377475f84fd27f5044e02981131db5046614f83b2822715b409b85cb0232046c20186c70e761cdc34986970226300474e8e911ba204b4062820b05963f0a096d2351b21044e6a78e81002a42f41d5815b022604dc00a80c50416067c8908645097a12ac274811d886e4342089c015023a366c0898eb4823b47543ab8f09023a06e208cc56d002a100c0b98118823f39bc7bd8d90823b07cc7bd8da682371b1ca1041198d8e1cdc85e83aa822f353c089d1d50eae3c247898dc91bb63dec6f44111a126024a087c1091d01040e0bb830e80a7040c0298108821b0a9471d4109802239ea081c0531d0103fe98f8b3c81e71edc4168f09009503ae75b80ff1bc9018e09d8d9a80a7018c02980e880c73b5c029c06300a601b60088e9480a7018c036805301d6030c96a880b1042154400180f3202603ee65f8d6e81e74b5440484f5081e08bc2d892d510123c248098f45055249bc561923280db018c061805301e601b403840f38196154453b80110ada3b22075c5930c7a392c1508b6680c73a7c03180031b4d02d620780b52109018e061805301e6018c55684f519b611f42078031008e3adc0778ed91ffe0aa405480eb17f21d92079cb2d00c73a7c75b80c30006014c07980fb1b4e13d4207804f01de040c88b80630ec9040e7128fff20260aa49178dbc81f7369c2c9863d1c96388480982a1030a06d458a40f3a61e014e02980c301e6070407cc0111a6903ce02980c301ae0392029c0531a9d03be05a8f7a80a73a7c06184f5054649c43ae8f2d081e000c04387570ec203b4029401f810e3c2472a84751e1a455c6e885b1003d014e27a847500a6201a06bc46f006e035a076c16f220212a42e640e980223b12072c0111a89035e2a88ab081ab05bc6a7401f855205ec00f40d3805642a2066c2a10546348a061cecf00223afa05cd09d051212aa025c2a30b660abc23f884d07e63c847788f7b22a24c342fc824f2596012c1e290b8816b1dac02e409f8a26054203fcf471c950136379804c80fb11fc118406f806e42a2036d2d31016018e41090aa809b2eec5328f8900fe2ada009c013279a013400980631d3a378c9f180150de6292c6a6803702ce3f2c73f85c1039a1bbc036806f1cba0a7c04a8b6d0eba1bdc7968f2480df292c6a6939b06fa282c8eb406d949635347e58e7f00da397414f921e80db292c6a6816727360df482a4063809a004c0318a4b1aad018e026801500c601b42ae8471013d01b600880151d81018e9679308809b01bc031804d0026035c52586f301de1b3c00a85c1039a1bbc5dd806d16c62c0a037c04d00261b3c37980150aa617040e686ef177601b40b78b0280db07e454440638de6005403e806d00c601343678013016a01bc367855708f6292c5dd8011151232140f68ab3006e4f040b3814d195502d602d843f08862e8a036c6f3002a01f4031804d0026155c3678bbb08f6004454480c103da07e45818d351566059c7228cd11b9d018e03680130de6005403180b9016a004465b40b980c602e4036804d0d9e004c037855701ae325c0ac8cb680db01b402685570d9e1bcc00a802f017210fc3ec880b0fd64b0420f857d01863e242f340c397762e8c54484e103f22a9c0798b028173018c0088e6c816b031405a406f818a2a22036c06f009a004c00a8a4b00da02e468e80c718fd02e652585cb18021b3c37980b9190201440628a890dde3e24547919280db004c525806f00da3f2c68e406d80b6004c525804d0b96300403680d31a5901b600986f3002a03241ff91ff00da4cdc3408aad0886033205ac6ef266e068c05a40b9818e2f4c036406f809a155c23d92d6809b02cc026846f0aae004c00a8a4b00de2acc6b0406f802a004c2ab846f00de292c04f8d2b0172322422d843723ba1f6205cc46f006210fc07c409f806e02e2037c0111d3101b606491ff058a0b041ff830b07f209f485b805721762a3c0e886c10365018e7e58012809b004c00a8fcb1d19004e026806d002a3b4c0318e7f1b4a3a740098d4d22ca032c66c908501da1d92009c04d00da1bcc0098e5d002a3b4c0318e7f1b4a0abc62b8e9d18b20a7c9b8927104da1d7c3ab80d70f6e3c247838de3169a0b9c79093e302ce4cdc1ef800726422db40a487d30a7501b6031806d013e01bc36786f3002a45b42a980d480df027c036804d00c60d846c39165019632e40378836813f01b402680151d46005480980c280db03a4036809f0d9e0134379801501ca33cc14f807d16d9039607480e5013e01b402686f301f603bc08180d71a0d040e0c68a9f105e1dac8a840fb855e11ec3679037053e43f49b8836b0ebe1d5c13682670f6e20b478482e70bfa17ec8a883df0cfa15cc2d1818f217103a6072804d0de603a40098d8081d3004c69180d7066236fa072c06d013e01343798d371b22)) (q (ReplayFast.packedGroup 6 0x17b200dc0df007613ec0b081b720e21f240e38f42801308549cd8041072200240738a251f9d000600081090035014e23980ad22fe121a00dc0011d01004e06f808b0202051410f80a30e890006000801300a600a2009c01b00da0244632801321ea006c86287af101a466c6ab40918026006c87a801127fa3afa041c01126123a6a009c01b00da004c041401f8546007c04840138026025400a809e814b00446cf409f8082035204ac01b0022367c00086230052006c23980370022016c04a82a30122035c55887570eb61d7475f816f09523c1c3b88f2d20ea0292009c01b0026005400080290022367c2b6813700b600dc0088e4b013e43f415c816f095205ec3ab875b0eba092478387711e5a02960258ddc813f00447258ec721fa023e78591508027164c00080290de6004402d81370ada100c009408381ca006a009c0e91be2004a00dd30f0002006c37980298c520054313401f8ebe03cc3ab401b9d3e353c00f8051018a006c00a813700020554313856d005201043c990ad04fe4b441058fc300c718cc32084ab24b900a600d80150002189c2b6801f026e00a414f8851029500a687a80c524e21d7c3db8fa103f6099417583db10e6082a00fcd4f0036005403180b3002a018c6d380151db2007c75a92db02de045a00fcf7b0eca1d648ea92db06e1006e000862321e2000400d862920ea007c6e88ea11d2234dc6c88167054603ba00fc01b003e353c000862920ea3b5c01b92b30ebe1edc15180410b8a3ffc81f82a906fa0b941328fcf0afa108a00fc01b003e3a947508e911a6e04446c8401f9a9e006c2b481370002016c3148593080600a200dc001003e18a46a78e9f0ada100c00d82a31dad006e938875f0f6e010410a85c5256e3ffc81f82a905a20b9400d82651f220e64807401f803e3a9476f8e650b0a07a200fcd4f0b2615b409b805b080600a47488e471b223a7487e801f0ead00a676b80cd002718f40a884a114761adc0098aa3171229cc7b28aab03be2c8a009c63d013e28ea000c00102123a04000c029002a000400990cd011e010487a8082811f032c00880010052004c87a8015014a33c46bf8da10aba023a052c0cb00220004014801508e602946a48d3503fa4e14405880910423c2465f915116c23412065c0290196000400990f500520054020800101071bcc7a3939b042a15a40409143047e020c7b680d88167010487a80b301d63a443ca811e81d7005406acf47042a4404040885a8197032c8668028819700a4000801321ea00546a7806380c63a7c75b8e4b02323b62052c55d08e64b5a035c0111a4100a6987802900d6042204ad29923ca122a035c02900d603a2047c471156501ae035806d005101ae03580e5005101ae0148001006e2aea014ce81261e00a4035858b1b5101ae01480950546000404780a5000643d41b98dd10d7201aa052cd911ada31ec25486b909f62dbc83c408f826e00040b98da7018a023c72f4095916233ca014c089005202546a88ea11d72103c01b804f0562379c0b780df23aa1d5c7848f070e7a3dec786820f1dba0aa49028ff6812b353c000802905621ae41518089245200cc3ab875d080e3c24796844b0b6202546e8813b1d21025622680ec811f1ae45b583a115362b140788b4e805300a41b880eb1d9d00a60b98001026e00a435c80d50de62a44580808f15d612a407a83731d3a209c69b408f98aa19b462f40299aa23a84768929b0621000600080a50051000600080538196040a011c0111d8d000601480a50052004473d802901ca00a40088023002a014c87a808f000243446c74001826e15ac0ab8000811f00a400880530046005481a8137012a11c4099816f278205bc047875d1e5a1d6c3b887571e0e016c74a8ddd0952012a099c56b02ad0006924880b10121d64784813303524544000817b011e056c2018f908267004474c91d71bbd008e011814c809713ec06f90a5273a148407e810107da0d5c3e987790d51008e014802300223a5c6a3929921a1008e01480a500a615a409b802921ea004420181570266351400882a3029e024c3af87570eb2152c3db882d1016367c784801108e649242468023185e30cc0258e988047103c0118a3282af0674124414f8546004483a905f02661adc049875f0eba152c79685d90bae111c226826b0a42105c74a414d821200a20a4c3fb07e20d3a04ac1f31d3100a69878edb012a1b1c2f3857d0051044e0ce817304110446151816f01df1b842b584790222024c0bd875704e2217a04ac11300a643d404a8e8f1dbe3b8475e8dad082203bc27d82b11bd50256089805321ea02547418d311d0a39dc6c384110562372427d937700b902560a7815b0226014c2b490f50562100c04a8d5119e635046a981571a0d025604a91e10eae3c240a6875f105a152c3ab8087244a1adc39b86cd1de2366c53f8d6c812b00cc0438edd1d7636ac6f482a3012a104423c84fb02924f643ab415789f6054e20880ee829f044c029856921ea0ac42018f9102f6053c7418e851cee361c6e485b3082211dc0a99156829f014c2b484031f2205ec158811321ea053c6a88cf31a82354c683847922a210442d9815384861d920a7c0530ad2100c7c8817b056243d48f087571e123c1c8528de922a235b20a6cda91ef63ae20a4d0790eae3c2401980871d76) (ReplayFast.packedGroup 6 0x25c1318117003603ba07fd0710fde3cb4254801b229603fa0c3d3b7030d07d631e814a83e700040ac4119941a04620f7d35300d507b63b89118832f452c08d4035815a392c7bd8035218105b63b28f2082c305840b6819683af3dec0eb915083d7090c3b2917883d3292407d41e3a0260752025c1650095004e01c8012804b095c01241e1843243ea03dc4ff00f501a6254806883034094231818083bf103c23f80890b664c748ac41dd82b20ac407d4187830e05720ecc14b00c206420ebc17d01f103ae28180ea80134e6c1c680088023004410941d580224f8a0e9c01116c50746008924a839f004476e41cd80223b620e4c01118b9070e0088bfc838300445f041bd8022354a0ddc011189106e60088c46836f004471241b3802231a20d4c0111889068e0088c148343004460c419f802234520cbc0111a0d064e00885648323004476b418f802239820c6c0111d7106160088ed083070044711417f802211020b1c0111cdd057e0088e8482bb004470f4159802233620abc011198505460088ea0829f004474e414d80223a920a5c0111d3d05160088e088287004461b413d80223a8a09dc0111da504b60088cdc823f004477041198022380a08bc0111bc9044e0088e26822300446e8410d8022379a085c0111b7d04260088bfa820700446f140ff802237aa07dc011193903e60088dda81eb004466d40ef80223882072c01118b503660088c6081af004475d40d580223ad2066c011199d032e0088e52815b004475b40a58022350204dc0111ced020e0088c4a8103004465140718022391a036c0111cb901ae0088df680cb004473140638022305a01fc0111a6d00b60088d4e804700446d340199b36004600c8015004600b403680370022036416d800108e20c4c038401181b200440638108802300446c5801101b200b4046831f1b3d00b600c80d901ca281c0528011802211cc036938f01ca006401f9109005a036402080a1002a014e9cd8f47042a0e64040823e805b00b48618010805b036400c9135005a00fa008c07100a6018c00c80d90002034401f8285002201042e58c011cd610dc8568c35249201148148809027a0c02031c03701b20004068803f050a01042398e6b086e42b47f19398807f020c01f806b00c60044239809b00ca4e3c722409b802211cc9c78e6c807f026c239801901b202b401f84671f8e056c065848d101620843f59071095215f407785228197157c03140ad80d6018c0508019002a0084081409b80c603e406c803f0032153408b4065857243f414f875f0eae1edc784806480d7018c04d806b015a11cc01e831280d7026c0318473271e036400c913500d502b607f80188137018c23980ad01ea026a056c0d9003244d407c406380e2018c02940838022006400a8ec680c7020c03180d9000211cc00c85cb1802434421b81af27fa02b2041c06308e6020a031c0d9000211cc00c85cb1802187c616831b02f6056c8639249086e06bc031409b80223912031c0d9000215b4204801901a2005418382bb217e1e3405986c70195014e02980630136033471480d50032036401f8fc702b612a440740d581b200fc00c80151c22382c6ff82af158615346de40cd80a6018c68b409b80a6018c06c8019226a345a031c0d90032000489a80f918ca036400c8001226a11cc7208d5680a701c406c8019000244d406885cb180204dc0d78569086e0ffc089809b0416018c0bd81a11dd611ac18082a9025a028492880531a7d006600880191d89026e2b491f48033004403680d91fde367c07d801905b60a8c23980d900020c32032c2af22a20724173401982120364032829501b20a1402080fb002211cc288900f019a19cc2e38019207e0aa41be809b00e2050c95b8ddc813703642888041050a403c33980cd0b8e006415d821521f618fc0688b1d1979019607d801100ca38f47368f9d10c1019607d809b021601c400880d7006e019442880d51d7d035e0088e4501ae3a4a06ac2a50219026e08580710222004406a803700ca214451982a50136390c55e40d58022391474c8035054a026c06a411180223a54032904910a1042e00880611d2903ee06c80fb000201b400180710022042c06c800100e23194174410b9b3e42cc07940fb81ca03ec03b80d881f701b406c80e5018e0444038810b1c9603ec21c8d9f012e0bfc6ee40fb81b2031c79487ef0f5e3cb4406935d012e03ea00dc4a90035045e85980111b9d044613180d880a71574029410d8ab22af2081d0b30022341207fc01101b244d46a240f5806a0c4a06cc0d900d903ce8098ddc81d30b6c14780fe81cf03048c240d98022334c07480d901ce0b6c00180a4811f4a2c0be808e81e33f1404240d98022036466940ef8d6e4f22010d2db0041036606c877500e1036606c8a4b01de00c459340ef887e00546db8a232189039e00880e71cf503ae2e081ce81cf039c8ad80eb014903b60b8918281d701b4074c43f1fcd039e03680d9887e434407240258192009206bc5590219035655e85631d3503367e79389201d032e85e83a881671b1c05940c5827232ea059c61f086502b69848ee48147032415e8fd2813f05cc844409582ca286a048c5ed0d8e00a2045ca8d0a0602da010d07b0b820c741c3829b0042086410d82d927220d1c19a83d516be386422a86c91402))) (q (q (ReplayFast.packedGroup 6 0x33c8b2800b02a1003e01a80070016033c0e280e1031d002e03980890b66002c0078017003e00e4036912d0fd207d48384039803e078c00b80730952077a00fc01f000d005e005800700e6007c0a784f500ba404c3c4827b0221003e01a82ab000d002e207807308fe00d4003801f029e003c00580a102ee4e7c881801708ae404c088816503a220fc3c3876926ea0a5a003c0ef008601cc01c80070025010e809818703aa01cc23f80431b7a42943c387890ed201147ee8080808b00d403991350306025c0a24043a026061c0ea803500e6010c08190a50f0e1e243b4807d02b244d40c28097029d010e809816b014206d40c381d5006a01cc23f8043226a155403b80451e72036c08685850215011608881510b660c240fa8593121d010e08a8555202607a40ab8115029d001e003800b08fe010c003c4fb0b6611fc0f5805d000e1e246e14035806a01cc08782af008a404c0238dbd002648bc0ae4047a02600d4039810f055e011c086801f245e0612023d013021e119c00f804703aa01cc23f808903e6040c0a7908502ca072c3b2404780e60abc9178116808b404c01a8013037e01cc087818722a21d944108783006a004c0df818703aa428408190ab022100d608780350002404c039804501f6007c0ea80b50221011603982af09f6007c9178159016a053a01ac039021e13ec03981530069010e00790a2806b01cc2d9847f1c2e04ac00590588027004c0c840338876107a009c073002600cc23f85c12026010c01a8045009e03e427d817d21421e1c3b49151013644d4066404588fe416401cd013022d00d601a806b1b7a00e450a812e808711fc01a8047008601ac01780350066404c6de80df02ca13ec2338089008a0aa4054876503960512022c5c10f0a104409740438066404c023847f20b2045a009c0330026028479d9109008617047a2939b00a60e641779010806b0014016801f806a043c022814b006a0c640098569003e070c067817707fe0274104820d08ae069c0f09186808b052c2b484a9007600860b280df019e05dc1ff8209041a05ec090876c803f033c0ce817100422d0400f9143145500d616d80010296004c01a812d019a013c0b6852503ba1e0c0338821007612a40254035955a43143f481e7039900ce002802c8043033c20480ec803f05c490181748013024c7819224800b018402d8073000a002414f801f02d200d200fc145076604ba004c00500e6016c16d801300c200cc050807100d606840d1808f003e042c010818e800b018402d80050eca1d640048085028900268978005842a016c039800500663c847bd804500be06e40d480cd010606ec020801f004e0024059405f80e6016c7bd806103ae04ba02dc013039a016c03080ee80b7017c7e287571e0e3c2423f807500b603e40be92e504ea02aa03acfc50eae3c2423f831d055245a40558f0d064a035202fc14b000a3f143af854b0eb601d4027807f00be001c3b88169006644042c190d1082e05fc07e81010ff6049c998407f80ea013c0c6407580ea4a6c868407588fe3f143ab8f0901521d7c2a5800500be0aa407a810f1c9601041428ba080bf16cc15285850ba9003633e867f086a06ea002c005021e011c00687571e12004c053400d800a01847f98fc5023100160a5806101de011c7e287571e123c1c224800d002600140e6847f1f5e3f74154817b030201fc0864005824a011c0198fc50eb61d4c02f877102d2434416d82692202105c03a8004801b103c02380610066022405e82a5140a46742c2875f0eae1d6c3d287530ee203bc0b4812500be003483240bd80c203bc00981cd008e3f143ab8f091e0e1124868843b08fe3ebc1548e4b23d203e2059c013039e0abc7868ec480c3052c05980bd0552018402380330112103c8f0875721b61704107873d01be409408b40bd80c2011c0198013032207640e68a81021d02ce030807308fe1e547d740a79e42073204bc40f00b90186030814a80e7004c0e6406181ea000404b813705b618540688061002604740d785d30322045c0618d8300e629242a986f10166046a04bc0d1026e0ffc0b9820505b6185406c819b023a4bea04ac19f040206f203cc5c11582022c0bc405b80f2045a01bcacb032500c622184f0802700540a58191006e025402d8aad006215a405691410902004a018d14101dd004e21d90c50fd21fd421784ad08f20ad43f987550fde1dcc01880470112103c05e8f071e1212a429292b922ae3c3417a9237012e029c279818b0312093409480df02ca16d400987c5042242c204bd1571e1a443c0919236812b02548e980c2812b030c01b802d2026025408b403781ea052c04b80bf000203bc056808d08d200dc0279115164a045c0f880c2817f434494d8061017e05bc2548c7503dd02fe0568fc50eba3cb43ab8f0902d23c348ab82a902f602fc2548105032d02fe0278b250185025e04b802d0322000401d80bf01e601ac2c284a920e21fa43f78f070ee63cb48098dbd0097012c65f40f3817e03fc0658585003603ca07fc0bf009e11e42e2901303ee12a40b59059021616148ac80ff0fd21b842b3814683ef013c23c93b722ae1d9441090592156040a05fc00101de02b42e28fff207e0aa41be8f0d0eca1e0c97280be8257022427d817d025502fe05f8116812f4d4c01681910c7a) (ReplayFast.packedGroup 6 0x22005c0a3002d002600b8f11002e028c00b808d0012031c07a856f07060044310800f0016013427a86cf036e073c35c80d280234f8400b400f802e00240898201023d002e00580168013002400892e3001d004600b82db0c2a03240cc84090ada505c657820b230e0b14183400f81de0036003800f002d002600b861d000e100400480c90332027a004c017039a08040714007a2b6005a002c017000a0c1424180092286001c06080e7004e0074356829a800f00b4182800521ea03d478a80110012450c003815f01ae04f486a939b00c9001e78a810f060a001487a80f51e2a00440049143000e0a7c5a88013206e4e6c01580cb021611dc638800d2429001e87a80f51fe61d7c41687b7060a001478a80110012450c009801f21ea03d400283050012450c366939b00420aa40038cd4804317ec172847704de032a00fd0370b6200349cd80cb04de143c14c400d888e1d6c3d787570fea00ac024803321aa42440068f328023000c0a8814d027a058c01f82a30d7216cc0ed4009800a3c5401480091e2a043a004c305039a3c5487a800900220082004c1a50ad228ac3fb80231e2a001400485691fb20694515801f08c63f441c585e88013000c01f814d02a21ae400440238ad206945158b1302b600ec0608098804306942b4854721ea03d40108023068600c42678aad01d100c60ad81a50ad2151c25d8fd1003e052455f40238042008c0d285690a8e12ec7e8801f0069008e0ad856902720fec55f4021834a15a478a90f5037e14941478b0f168a2ad45a580211692008c01b839d1669008e37f83a3166d008637b82dd249e064a00fc005060a43d40d2831706660cf419f864702aa185462086eb05b604243d181b30ad23f6423180430516018c1378b0f168a2cd45a581410dfe1bdc55a8b3707462d22002c1c9004600c426184bb098a3c5401081a50ad63f44379830521ea06fc2928011051e007c1548cd500b216b41fb800503262c345a38b43152e0f0433c836504a2041c0728a2e800b20cc41888690f1600f4002832b020e1a4454c403d95262c24588835d0d2100161e08004803f43d40188023034a15ac26280211e2a00447e88483255a030400f40319e2a00842b586f321ea06940df8525006200441478443155a2cfc5858b3b1672064c419883110d21e2c93f832706560012018cf150046008487a84cd09a200441478aad006100d6241904a80632a5459c80f70f1a2cca011c023034a15ac2a386e309063f4487a803103561a5c22184ee80630aa40d2856b1fa2120c01192ad018243d478a80210022007e725801f0059008e0d2856b0a8e1b8c2418fd10261008602280210046124c25540238042011426281a50ad63f44241863b255a030401190f5155a1284016887b0295008e099803a80433c5401e8023034a15ac7e88d2700ae3d1c82180af0041008e87a80f5008206942b58fd10046120c22a9319008a12ec87a8cd50262410c34b803080474614064814b000601ec0d2856b1fa200d42e08022808b06942b58fd1090618142a284550a0213fc78a80430296008c0014043862e40fa020c0e7038206e401c814280474b64011403d8006052a01dc16f03a5009e37581b1004d00be208802f0b6600b40438f0e80430ce419b80c48003008400040398876434201ac48300a9009e1eb80ba804702442f4401988ce005c525801901dd00860638016803703d400b802101ea00e400d80170a0606b45af8034803700b407a801b004612841148027231500e60168161029647543ab875b0eba3c1c3b88f2d00d2045a00dc01b01e900d67f7814a804f1d7479693ef0185006e10a8041002e014401380228033005c00c90130296006c01684a926f2030a00dc14b003200d400d8201000500d600c814b006a005c00a8fef01ea0a4c607403581ae44fc01a80f51fde00e450381bc807300d407a8fef095205ac8ea875d1e5a4fbc09d801b890603aa00cc117003203d40a5816b0046128400d803b09f6475443c92210eb6071c0f6401b8296006407a80171fde281c016401989f605ac0a58039007a006c864857d0ee61dc43ae8823231a148435b8019014a456c1228002807b12a40a5403988762cc2013c027092e02e2009d39b002609bc0384013a7364efc03882a9002500160028194806b00146db4019800a0062011c14b002e031c021803d02b6008c0008fef006a00e48ea875d1e5a42ac00b80c7000205e42e0835f011601b201cc04500d500d60218035053e005c0638001004600f40bc80470072012c2548a368097005c7f780c70002170405b808b09e64f1c35b86c7070601ba01cc035007a056c0118043026a1d74796829f002e031c0008179008e3fbc2e080390952057451b9361016e1adc9e3404783ca010a022c5c106bd010e011802c807b008c016814b02de00f400b8fef022e0c748f380b10952283a01ec0350046005c0638001027e298c0a5803d141a43da01ec0f10eae1d6c3ae8f070ee23cb40344039802e3fbc01180c7000228342548078806b005c063810e8047005c010c14b140e3fba00fcf35021d005e002802280273cd401f400f84020732005c15d040204ea004c2a30011001e00e80dc800b0014016800b006a0714003400b801e005c01e800b000e00d400984a9030a404c08680210a9e292200bc035000e)) (q (ReplayFast.packedGroup 2 0x45c0b38006801b005c006800b000a1f9c003808d0012031c07a81cd0322045c06180ad054a13f40b3802e801b392c00b800b01b20092005c0ef001a005c005861d002a001c00480c701ea064408b80ef023613ec35c856101a5002e2e29051002e15ec8314007800e00b2004d2e3000e005c005809525c6) (q (ReplayFast.packedGroup 1 0x6c07740038296005c0018017001631dc0068017018e03d405684110092005c0078009022e002c00280c309fa031c07a80070056037c12e400f8012) (ReplayFast.packedGroup 0 0x40018019005a052c01c80ac8003001400080f4800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32002 : (runProg 6 (evenMask 217) (s32002,get4 s32002 0) p32002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 49] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h52 h56 h74 h85 h86 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z822,(R (R Z4747 u8 8) u56 56),Z822,Z822⟩,⟨(R u94 Z1647 94),(R (R Z6278 u52 52) u116 116),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2837,(R Z7425 u99 99),Z2837,Z2837⟩⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,⟨Z1021,(R Z4892 u8 8),Z1021,Z1021⟩,⟨(R u101 Z1998 101),Z6719,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4204,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1248 u86 86),(R Z5188 u56 56),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u101 Z2316 101),Z6920,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3276⟩,⟨⟨Z729,Z4476,Z729,Z729⟩,⟨(R Z1470 u30 30),(R Z5703 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2551,(R Z7087 u104 104),Z2551,Z2551⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3743,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R Z4776 u8 8),Z887,Z887⟩,⟨(R Z1737 u38 38),Z6400,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R (R Z7464 u52 52) u104 104) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z300,(R Z4000 u8 8),Z300,Z300⟩,⟨Z1108,Z5020,Z1108,Z1108⟩,⟨Z2117,Z6781,Z2117,Z2117⟩,⟨(R u57 Z3112 57),(R (R Z7745 u98 98) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z565,Z4260,Z565,Z565⟩,⟨(R u94 Z1344 94),(R Z5288 u56 56),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6950 u99 99),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3303⟩,⟨⟨Z757,Z4544,Z757,Z757⟩,⟨(R u94 Z1539 94),(R Z5784 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2616 u52 52),(R Z7143 u99 99),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z931 u86 86),(R Z4816 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6558 u98 98),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2937 121),Z7507,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z381,Z4060,Z381,Z381⟩,⟨Z1180,(R Z5093 u86 86),Z1180,Z1180⟩,⟨(R u108 Z2251 108),(R (R Z6839 u98 98) u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u94 Z3193 94),(R Z7789 u99 99),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z621,(R Z4332 u86 86),Z621,Z621⟩,⟨(R u91 Z1385 91),Z5381,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2427,(R (R Z7001 u99 99) u104 104),Z2427,Z2427⟩,Z3321⟩,⟨⟨Z778,(R Z4608 u56 56),Z778,Z778⟩,⟨(R u27 Z1570 27),Z5852,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7315,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3570⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3839,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z982 91),(R Z4867 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1899 101),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2955 57),(R Z7543 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1206,Z5137,Z1206,Z1206⟩,⟨(R u108 Z2267 108),Z6876,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3245,(R Z7817 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u46 Z675 46),Z4404,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1402 27),(R Z5479 u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2451 46),(R (R Z7032 u52 52) u116 116),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3380⟩,⟨⟨Z806,Z4672,Z806,Z806⟩,⟨Z1626,(R Z6070 u104 104),Z1626,Z1626⟩,⟨Z2793,(R Z7369 u99 99),Z2793,Z2793⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z827,(R Z4754 u8 8),Z827,Z827⟩,⟨Z1652,(R (R Z6334 u52 52) u116 116),Z1652,Z1652⟩,⟨Z2842,(R (R Z7445 u98 98) u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3885,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1032,(R (R Z4900 u8 8) u56 56),Z1032,Z1032⟩,⟨(R (R Z2033 u8 8) u38 38),Z6729,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z3052,Z7680,Z3052,Z3052⟩⟩,⟨⟨(R u27 Z522 27),Z4220,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1252,Z5197,Z1252,Z1252⟩,⟨(R Z2325 u110 110),(R (R Z6928 u52 52) u116 116),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3291⟩,⟨⟨Z735,Z4492,Z735,Z735⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5732,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R Z2563 u52 52),Z7113,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3449⟩⟩,⟨⟨⟨Z35,Z3750,Z35,Z35⟩,⟨Z898,(R Z4782 u8 8),Z898,Z898⟩,⟨Z1782,Z6473,Z1782,Z1782⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7479 u52 52) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4016 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,Z5065,Z1148,Z1148⟩,⟨(R u46 (R u10 Z2135 10) 46),(R Z6796 u98 98),(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,⟨(R u121 Z3137 121),(R Z7761 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4280,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u27 Z1364 27),(R Z5309 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2389,Z6956,Z2389,Z2389⟩,Z3307⟩,⟨⟨Z761,Z4560,Z761,Z761⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5796,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2642 u116 116),(R Z7149 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3791,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z935 u86 86),(R Z4846 u8 8),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1881 37),(R (R Z6571 u99 99) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2942 121),(R Z7526 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,Z4076,Z387,Z387⟩,⟨Z1184,(R Z5100 u86 86),Z1184,Z1184⟩,⟨(R u108 Z2255 108),(R Z6845 u98 98),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u94 Z3202 94),(R (R (R Z7793 u52 52) u99 99) u116 116),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z643,(R Z4348 u86 86),Z643,Z643⟩,⟨(R u91 Z1390 91),(R Z5413 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2432,(R Z7007 u99 99),Z2432,Z2432⟩,Z3337⟩,⟨⟨Z787,Z4624,Z787,Z787⟩,⟨(R u91 Z1584 91),Z5954,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7335 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3577⟩⟩,⟨⟨⟨Z172,Z3860,Z172,Z172⟩,⟨Z992,(R Z4876 u8 8),Z992,Z992⟩,⟨(R (R (R Z1957 u98 98) u104 104) u110 110),(R Z6626 u104 104),(R (R (R Z1957 u98 98) u104 104) u110 110),(R (R (R Z1957 u98 98) u104 104) u110 110)⟩,⟨(R u121 Z2976 121),(R (R Z7561 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4152,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5159,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),Z6881,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3258⟩,⟨⟨(R u10 Z682 10),Z4420,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1422 91),(R (R Z5503 u56 56) u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2468 108),Z7056,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3386⟩,⟨⟨Z810,Z4688,Z810,Z810⟩,⟨(R Z1630 u30 30),(R (R Z6086 u52 52) u116 116),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2802 u86 86),(R Z7375 u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z852 u21 21),(R Z4760 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6362 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2855,(R Z7451 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3946,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1040 u116 116),(R Z4917 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2067 57),(R Z6739 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R (R Z7733 u98 98) u99 99) u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z546 91),Z4232,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5205,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 Z2336 46),Z6934,(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3295⟩,⟨⟨Z744,Z4512,Z744,Z744⟩,⟨(R u85 Z1493 85),Z5737,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z7129 u98 98) u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,(R Z4792 u8 8),Z908,Z908⟩,⟨Z1788,(R (R Z6534 u98 98) u99 99),Z1788,Z1788⟩,⟨(R u57 Z2929 57),(R (R Z7483 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R Z4032 u8 8),Z334,Z334⟩,⟨Z1167,Z5074,Z1167,Z1167⟩,⟨Z2188,(R (R Z6802 u52 52) u116 116),Z2188,Z2188⟩,⟨(R u121 Z3144 121),(R (R (R Z7765 u52 52) u98 98) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4296,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1377 27),Z5341,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,(R Z6974 u104 104),Z2401,Z2401⟩,Z3311⟩,⟨⟨Z770,(R Z4576 u56 56),Z770,Z770⟩,⟨Z1553,(R Z5812 u56 56),Z1553,Z1553⟩,⟨Z2700,Z7165,Z2700,Z2700⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z954 27),(R Z4856 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2947 57),(R Z7530 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z396,Z4096,Z396,Z396⟩,⟨(R u85 Z1189 85),Z5112,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2259 108),(R Z6851 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3220,(R Z7809 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R Z665 u69 69),(R Z4364 u86 86),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,(R Z5445 u86 86),Z1394,Z1394⟩,⟨(R u46 Z2437 46),(R Z7013 u104 104),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3352⟩,⟨⟨Z796,Z4640,Z796,Z796⟩,⟨(R u91 Z1591 91),(R (R Z6014 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2771,(R (R Z7354 u98 98) u104 104),Z2771,Z2771⟩,Z3591⟩⟩,⟨⟨⟨Z182,Z3864,Z182,Z182⟩,⟨Z1003,(R Z4882 u8 8),Z1003,Z1003⟩,⟨(R u37 Z1961 37),(R (R Z6689 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2980 121),(R Z7647 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4168,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1234,Z5165,Z1234,Z1234⟩,⟨(R u108 Z2275 108),(R Z6892 u99 99),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3263⟩,⟨⟨Z699,Z4444,Z699,Z699⟩,⟨(R u91 Z1426 91),(R Z5508 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2490 57),(R Z7072 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3415⟩,⟨⟨Z814,Z4704,Z814,Z814⟩,⟨(R u94 Z1635 94),Z6122,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2806,(R (R Z7392 u52 52) u116 116),Z2806,Z2806⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4764 u8 8) u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1732,(R Z6371 u104 104),Z1732,Z1732⟩,⟨Z2887,(R Z7458 u99 99),Z2887,Z2887⟩⟩,⟨⟨(R Z295 u69 69),(R Z3984 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4949,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u121 Z2102 121),(R Z6769 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3100 u116 116),(R (R Z7739 u98 98) u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4244,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5270,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2348 46),Z6943,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3299⟩,⟨⟨Z752,Z4528,Z752,Z752⟩,⟨(R u94 Z1532 94),(R Z5770 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7136 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3471⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3775,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z924,(R (R Z4806 u8 8) u86 86),Z924,Z924⟩,⟨Z1819,(R Z6550 u98 98),Z1819,Z1819⟩,⟨(R u121 Z2933 121),Z7488,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z349 u69 69),(R Z4044 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1175 85),Z5086,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2197 108),(R Z6821 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u46 Z3172 46),(R (R Z7773 u99 99) u104 104),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u108 Z610 108),Z4312,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1381 91),Z5373,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,(R Z6996 u98 98),Z2414,Z2414⟩,Z3315⟩,⟨⟨Z774,Z4592,Z774,Z774⟩,⟨(R u27 Z1560 27),(R Z5848 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2712 37),(R (R Z7169 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z973 91),(R Z4862 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),(R Z6611 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2951 57),(R Z7537 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z404 u104 104),Z4112,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1199,Z5129,Z1199,Z1199⟩,⟨(R u108 Z2263 108),(R Z6858 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3236,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R Z670 u69 69),Z4384,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z5469 u56 56) u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,Z7028,Z2444,Z2444⟩,Z3373⟩,⟨⟨(R Z802 u8 8),Z4656,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1598 91),Z6044,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7361 u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3596⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,⟨(R Z1013 u52 52),(R Z4886 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1971 37),(R (R Z6694 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7655 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z478 10),Z4188,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1244,Z5177,Z1244,Z1244⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6899,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3268⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4460,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u91 Z1430 91),Z5616,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2523 121),Z7080,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3434⟩,⟨⟨Z818,(R Z4720 u56 56),Z818,Z818⟩,⟨(R u94 Z1643 94),Z6248,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2829 u56 56),(R (R Z7407 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z823,(R Z4751 u8 8),Z823,Z823⟩,⟨(R u94 Z1648 94),Z6296,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2839,(R Z7426 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z192,Z3881,Z192,Z192⟩,⟨Z1026,(R (R Z4894 u8 8) u56 56),Z1026,Z1026⟩,⟨(R u101 Z1999 101),(R Z6721 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7664 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4208,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1249 u86 86),(R Z5189 u56 56),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u101 Z2317 101),(R Z6922 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3277⟩,⟨⟨Z732,Z4480,Z732,Z732⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5710,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2558,(R (R Z7091 u52 52) u116 116),Z2558,Z2558⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3745,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,(R Z4777 u8 8),Z892,Z892⟩,⟨Z1771,(R Z6454 u98 98),Z1771,Z1771⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7465 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z317,(R Z4004 u8 8),Z317,Z317⟩,⟨Z1111,Z5036,Z1111,Z1111⟩,⟨(R u46 Z2122 46),(R Z6785 u104 104),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z3118 57),(R (R Z7746 u98 98) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4264,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u94 Z1351 94),Z5292,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z6951 u104 104),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3304⟩,⟨⟨Z758,Z4548,Z758,Z758⟩,⟨(R u94 Z1542 94),(R Z5785 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2618 u52 52),(R Z7144 u99 99),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z932 u86 86),(R Z4828 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R Z6568 u98 98),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2939 121),(R (R Z7508 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z382,(R Z4064 u86 86),Z382,Z382⟩,⟨Z1181,(R Z5096 u86 86),Z1181,Z1181⟩,⟨(R u108 Z2252 108),(R (R Z6840 u98 98) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3195,(R Z7790 u99 99),Z3195,Z3195⟩⟩,⟨⟨Z639,(R Z4336 u86 86),Z639,Z639⟩,⟨(R u91 Z1387 91),Z5398,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2429,(R Z7004 u99 99),Z2429,Z2429⟩,Z3322⟩,⟨⟨Z780,Z4612,Z780,Z780⟩,⟨(R u27 Z1571 27),(R Z5869 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2740 101),(R (R Z7316 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3572⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3854,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z985,(R Z4869 u8 8),Z985,Z985⟩,⟨(R u101 Z1901 101),(R Z6620 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2973 121),(R Z7544 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4132 u86 86),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1212,(R Z5144 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2268 108),(R (R Z6878 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3247,(R (R Z7843 u52 52) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R u10 Z676 10),(R Z4408 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1403 27),(R Z5480 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2455,(R (R Z7033 u52 52) u116 116),Z2455,Z2455⟩,Z3382⟩,⟨⟨Z807,Z4676,Z807,Z807⟩,⟨(R Z1627 u30 30),(R Z6072 u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2796,(R Z7372 u104 104),Z2796,Z2796⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z828,(R Z4756 u8 8),Z828,Z828⟩,⟨Z1657,(R (R Z6336 u52 52) u116 116),Z1657,Z1657⟩,⟨Z2850,(R Z7448 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3886,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1036,(R Z4901 u8 8),Z1036,Z1036⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6730,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7682 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z531 27),Z4224,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1253 u86 86),Z5198,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u46 Z2330 46),Z6929,(R u46 Z2330 46),(R u46 Z2330 46)⟩,Z3292⟩,⟨⟨Z738,(R Z4500 u56 56),Z738,Z738⟩,⟨(R u94 Z1483 94),(R Z5734 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2565 u52 52),(R (R Z7114 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,(R Z4783 u8 8),Z901,Z901⟩,⟨Z1785,(R (R Z6478 u52 52) u116 116),Z1785,Z1785⟩,⟨(R u57 Z2915 57),Z7480,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4020 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1154,Z5066,Z1154,Z1154⟩,⟨(R (R (R Z2168 u74 74) u98 98) u110 110),(R Z6797 u99 99),(R (R (R Z2168 u74 74) u98 98) u110 110),(R (R (R Z2168 u74 74) u98 98) u110 110)⟩,⟨(R u121 Z3138 121),(R Z7762 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z582,Z4284,Z582,Z582⟩,⟨(R u27 Z1365 27),(R Z5318 u86 86),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2392,Z6957,Z2392,Z2392⟩,Z3308⟩,⟨⟨Z764,Z4564,Z764,Z764⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5803 u56 56),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z7150 u104 104),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3792,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z936,(R Z4847 u8 8),Z936,Z936⟩,⟨(R u37 Z1883 37),(R (R Z6572 u99 99) u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2943 121),(R (R (R Z7527 u52 52) u98 98) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z390,Z4080,Z390,Z390⟩,⟨(R u85 Z1186 85),(R Z5101 u86 86),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2256 108),(R Z6846 u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3205 u110 110),(R Z7794 u99 99),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z645,(R Z4352 u86 86),Z645,Z645⟩,⟨(R u91 Z1391 91),(R Z5414 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2433,(R Z7008 u99 99),Z2433,Z2433⟩,Z3339⟩,⟨⟨Z789,Z4628,Z789,Z789⟩,⟨(R u91 Z1585 91),(R Z5990 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,Z7338,Z2753,Z2753⟩,Z3578⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,⟨Z995,(R (R Z4879 u8 8) u56 56),Z995,Z995⟩,⟨Z1958,(R Z6627 u104 104),Z1958,Z1958⟩,⟨(R u121 Z2977 121),(R (R Z7562 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z462 10),Z4156,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5161 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2272 108),Z6887,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3259⟩,⟨⟨(R u46 (R u10 Z684 10) 46),Z4428,(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u91 Z1423 91),(R (R Z5504 u56 56) u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2471,(R Z7058 u98 98),Z2471,Z2471⟩,Z3390⟩,⟨⟨Z811,Z4692,Z811,Z811⟩,⟨Z1631,(R (R Z6087 u52 52) u116 116),Z1631,Z1631⟩,⟨(R Z2803 u86 86),(R Z7376 u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z859 65),(R Z4761 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6364 u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2856,(R Z7452 u98 98),Z2856,Z2856⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3950,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1041 u116 116),Z4921,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2093 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u108 Z3090 108),(R (R Z7736 u98 98) u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u91 Z548 91),Z4236,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5213 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 Z2341 46),(R Z6936 u98 98),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3296⟩,⟨⟨Z747,Z4516,Z747,Z747⟩,⟨(R u94 Z1527 94),(R Z5747 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R (R Z7133 u52 52) u98 98) u116 116),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3467⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3760,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z911,(R (R Z4795 u8 8) u56 56),Z911,Z911⟩,⟨Z1789,(R (R Z6535 u98 98) u99 99),Z1789,Z1789⟩,⟨(R u121 Z2930 121),(R (R Z7484 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z336,(R (R Z4033 u8 8) u56 56),Z336,Z336⟩,⟨(R Z1169 u21 21),Z5076,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2193 u44 44),Z6804,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3150 121),(R Z7767 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4300 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1378 91),Z5342,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,(R (R Z6978 u52 52) u116 116),Z2403,Z2403⟩,Z3312⟩,⟨⟨Z771,Z4580,Z771,Z771⟩,⟨(R u27 Z1554 27),(R Z5813 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2703 37),Z7166,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z964 91),(R Z4857 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),(R Z6592 u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2948 57),(R (R Z7531 u99 99) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z401 u104 104),Z4100,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1190 85),Z5113,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2260 108),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3232,(R Z7810 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R Z666 u69 69),(R Z4368 u86 86),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1395 27),(R Z5452 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2438 46),(R Z7014 u104 104),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3353⟩,⟨⟨(R Z799 u8 8),Z4644,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z6016 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7357 u98 98),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3593⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,⟨Z1006,(R Z4883 u8 8),Z1006,Z1006⟩,⟨(R u37 Z1962 37),(R (R Z6690 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2981 121),(R (R (R Z7648 u52 52) u98 98) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4176 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1235,Z5171,Z1235,Z1235⟩,⟨Z2276,(R Z6893 u104 104),Z2276,Z2276⟩,Z3264⟩,⟨⟨(R u94 Z700 94),Z4448,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1427 91),Z5544,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2499 57),(R Z7073 u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3417⟩,⟨⟨Z815,Z4708,Z815,Z815⟩,⟨(R u94 Z1636 94),(R Z6138 u104 104),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2817,(R (R Z7394 u52 52) u116 116),Z2817,Z2817⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4765 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1733 u38 38),(R Z6372 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2889,(R Z7459 u99 99),Z2889,Z2889⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z3988 u8 8),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R Z4962 u56 56) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u121 Z2106 121),(R Z6770 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3105,(R (R Z7740 u98 98) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z557 91),Z4248,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5273 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6945,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3300⟩,⟨⟨Z753,Z4532,Z753,Z753⟩,⟨(R u94 Z1533 94),Z5771,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2594,(R (R Z7137 u99 99) u104 104),Z2594,Z2594⟩,Z3472⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3776,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z925,(R (R Z4807 u8 8) u86 86),Z925,Z925⟩,⟨Z1822,(R (R (R Z6553 u52 52) u98 98) u116 116),Z1822,Z1822⟩,⟨(R u121 Z2934 121),(R Z7502 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z350 u69 69),(R Z4048 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1176 85),Z5087,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2203 108),Z6824,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3180 u30 30),(R (R Z7774 u99 99) u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4316 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1382 91),Z5375,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2416,(R (R (R Z6997 u52 52) u98 98) u116 116),Z2416,Z2416⟩,Z3316⟩,⟨⟨Z775,Z4596,Z775,Z775⟩,⟨(R u27 Z1564 27),(R Z5849 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2714 37),Z7171,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R u91 Z977 91),(R (R Z4864 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2952 57),(R Z7538 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z405 u104 104),Z4116,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1201,(R Z5134 u56 56),Z1201,Z1201⟩,⟨(R u108 Z2264 108),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3239,(R (R (R Z7814 u52 52) u104 104) u116 116),Z3239,Z3239⟩⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨(R u27 Z1399 27),(R Z5472 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2445,Z7029,Z2445,Z2445⟩,Z3375⟩,⟨⟨(R Z803 u8 8),(R Z4660 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,Z6048,Z1606,Z1606⟩,⟨Z2784,(R (R Z7362 u99 99) u104 104),Z2784,Z2784⟩,Z3613⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,⟨(R Z1014 u52 52),(R Z4887 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1972 37),(R (R Z6695 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7656 u52 52) u99 99) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z480 10),Z4192,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1245,(R Z5179 u56 56),Z1245,Z1245⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6900,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3270⟩,⟨⟨Z724,Z4464,Z724,Z724⟩,⟨Z1446,(R Z5634 u56 56),Z1446,Z1446⟩,⟨(R u121 Z2529 121),Z7081,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3436⟩,⟨⟨Z819,Z4724,Z819,Z819⟩,⟨(R u94 Z1644 94),(R Z6262 u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2830 u56 56),Z7408,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z824,(R Z4752 u8 8),Z824,Z824⟩,⟨Z1649,(R Z6316 u99 99),Z1649,Z1649⟩,⟨Z2840,(R (R Z7430 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z193,Z3882,Z193,Z193⟩,⟨Z1027,(R (R Z4898 u8 8) u56 56),Z1027,Z1027⟩,⟨(R u101 Z2000 101),(R Z6722 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7665 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z512,Z4212,Z512,Z512⟩,⟨(R Z1250 u86 86),Z5190,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u101 Z2320 101),(R Z6923 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3280⟩,⟨⟨Z733,Z4484,Z733,Z733⟩,⟨(R u94 Z1476 94),(R Z5713 u56 56),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2560,(R Z7108 u98 98),Z2560,Z2560⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,(R (R Z4780 u8 8) u56 56),Z894,Z894⟩,⟨Z1773,(R Z6462 u104 104),Z1773,Z1773⟩,⟨(R Z2909 u104 104),(R Z7466 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4008 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1114,(R Z5043 u56 56),Z1114,Z1114⟩,⟨(R u10 Z2126 10),(R (R Z6789 u52 52) u116 116),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z3132 121),(R (R Z7747 u98 98) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4272,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1357 u74 74),(R Z5294 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2382,Z6954,Z2382,Z2382⟩,Z3305⟩,⟨⟨Z759,Z4552,Z759,Z759⟩,⟨(R u94 Z1545 94),Z5787,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2619 u52 52),(R Z7147 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨Z933,(R (R Z4834 u8 8) u56 56),Z933,Z933⟩,⟨(R u37 Z1879 37),(R (R Z6569 u99 99) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2940 121),(R (R Z7522 u98 98) u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z384,Z4068,Z384,Z384⟩,⟨Z1182,(R (R Z5098 u56 56) u86 86),Z1182,Z1182⟩,⟨(R u108 Z2253 108),(R Z6843 u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u94 Z3197 94),(R (R (R Z7791 u52 52) u99 99) u116 116),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z640,(R Z4340 u86 86),Z640,Z640⟩,⟨(R u91 Z1388 91),(R Z5399 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2430,(R (R (R Z7005 u52 52) u99 99) u116 116),Z2430,Z2430⟩,Z3327⟩,⟨⟨Z783,Z4616,Z783,Z783⟩,⟨(R u27 Z1572 27),(R Z5870 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7333 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3574⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3858,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z989,(R (R Z4872 u8 8) u56 56),Z989,Z989⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6624 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2974 121),(R Z7545 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5156,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2269 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3251,(R (R Z7845 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R u46 (R u10 Z678 10) 46),Z4412,(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R u27 Z1404 27),(R (R Z5490 u56 56) u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2460 u44 44),Z7035,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3384⟩,⟨⟨Z808,(R Z4680 u56 56),Z808,Z808⟩,⟨(R Z1628 u30 30),Z6084,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2800,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2800,Z2800⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z829,(R Z4758 u8 8),Z829,Z829⟩,⟨Z1659,Z6340,Z1659,Z1659⟩,⟨Z2853,(R (R (R Z7449 u52 52) u98 98) u116 116),Z2853,Z2853⟩⟩,⟨⟨Z247,(R Z3914 u86 86),Z247,Z247⟩,⟨(R Z1037 u116 116),(R Z4902 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6736,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z3074 u52 52),(R (R Z7683 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z541 91),Z4228,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5201,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 Z2332 46),Z6931,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3293⟩,⟨⟨Z739,Z4504,Z739,Z739⟩,⟨(R u85 Z1487 85),Z5735,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2574,Z7116,Z2574,Z2574⟩,Z3462⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3756,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z904,(R Z4789 u8 8),Z904,Z904⟩,⟨Z1786,(R (R Z6480 u52 52) u116 116),Z1786,Z1786⟩,⟨(R u57 Z2923 57),Z7481,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z326,(R Z4024 u8 8),Z326,Z326⟩,⟨Z1156,Z5072,Z1156,Z1156⟩,⟨Z2170,(R Z6798 u104 104),Z2170,Z2170⟩,⟨(R u121 Z3142 121),(R (R (R Z7763 u52 52) u98 98) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4288,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1371 27),(R Z5321 u86 86),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2394,(R Z6972 u98 98),Z2394,Z2394⟩,Z3309⟩,⟨⟨Z765,Z4568,Z765,Z765⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5805,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7151 u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z941 27),(R Z4849 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R Z6584 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2945 121),(R Z7528 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z391,Z4084,Z391,Z391⟩,⟨(R u85 Z1187 85),Z5103,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2257 108),(R Z6847 u98 98),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3211,(R Z7796 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z647,(R (R Z4356 u56 56) u86 86),Z647,Z647⟩,⟨(R u91 Z1392 91),(R (R Z5427 u56 56) u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2434,(R Z7011 u104 104),Z2434,Z2434⟩,Z3341⟩,⟨⟨Z790,Z4632,Z790,Z790⟩,⟨(R u91 Z1586 91),(R Z5994 u99 99),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2758,(R (R Z7339 u52 52) u116 116),Z2758,Z2758⟩,Z3579⟩⟩,⟨⟨⟨Z175,Z3862,Z175,Z175⟩,⟨Z1000,(R Z4880 u8 8),Z1000,Z1000⟩,⟨(R u37 Z1959 37),(R (R Z6676 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2978 121),(R (R Z7643 u98 98) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z463 10),Z4160,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1232,Z5162,Z1232,Z1232⟩,⟨(R u108 Z2273 108),Z6889,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3260⟩,⟨⟨(R u46 Z686 46),Z4432,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1424 91),(R (R Z5505 u56 56) u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2480 108),(R Z7060 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3412⟩,⟨⟨Z812,(R Z4696 u56 56),Z812,Z812⟩,⟨(R Z1632 u30 30),(R (R Z6088 u52 52) u116 116),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R Z2804 u86 86),(R (R Z7388 u52 52) u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4762 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6369 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2857,(R (R Z7453 u99 99) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R Z272 u38 38),(R Z3976 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4942,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u121 Z2096 121),Z6765,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u108 Z3094 108),(R (R (R (R Z7737 u52 52) u98 98) u99 99) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4237 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5216 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2342 46),(R Z6938 u104 104),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3297⟩,⟨⟨Z749,Z4520,Z749,Z749⟩,⟨(R u94 Z1529 94),(R Z5748 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z7134 u98 98),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z913,(R (R Z4803 u8 8) u86 86),Z913,Z913⟩,⟨Z1791,(R (R Z6536 u98 98) u99 99),Z1791,Z1791⟩,⟨(R u121 Z2931 121),(R (R Z7485 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z347 u69 69),(R (R Z4036 u8 8) u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1170 u21 21),(R Z5084 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2194 u44 44),Z6805,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3155,(R (R Z7771 u99 99) u104 104),Z3155,Z3155⟩⟩,⟨⟨Z608,Z4304,Z608,Z608⟩,⟨(R u91 Z1379 91),(R Z5359 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,(R (R Z6992 u98 98) u99 99),Z2406,Z2406⟩,Z3313⟩,⟨⟨Z772,Z4584,Z772,Z772⟩,⟨(R u27 Z1558 27),Z5841,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2706 37),(R (R Z7167 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z967 91),(R Z4858 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),(R Z6600 u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2949 57),(R (R (R Z7535 u52 52) u99 99) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z402 u104 104),Z4104,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1193,Z5114,Z1193,Z1193⟩,⟨(R u108 Z2261 108),(R Z6854 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3233,(R Z7811 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R Z668 u69 69),Z4372,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1396 27),(R (R Z5460 u56 56) u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2439 46),(R Z7015 u104 104),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3359⟩,⟨⟨Z800,Z4648,Z800,Z800⟩,⟨(R u91 Z1596 91),Z6022,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7358 u52 52) u98 98) u116 116),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3594⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z1010,(R Z4884 u8 8),Z1010,Z1010⟩,⟨(R u37 Z1969 37),(R (R Z6692 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2982 121),(R Z7650 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z474 10),Z4180,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨Z1236,Z5172,Z1236,Z1236⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6896,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3265⟩,⟨⟨(R u94 Z705 94),Z4452,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1428 91),Z5550,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),(R (R Z7078 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3420⟩,⟨⟨Z816,(R Z4712 u56 56),Z816,Z816⟩,⟨Z1640,(R (R Z6154 u52 52) u116 116),Z1640,Z1640⟩,⟨Z2824,Z7399,Z2824,Z2824⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z4766 u8 8),Z883,Z883⟩,⟨(R Z1734 u38 38),Z6396,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2894,(R Z7460 u99 99),Z2894,Z2894⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R (R Z3992 u8 8) u86 86),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4988,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2109 121),(R Z6771 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z3106 57),(R (R Z7743 u98 98) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4252,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,Z5276,Z1307,Z1307⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6947,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3301⟩,⟨⟨Z754,Z4536,Z754,Z754⟩,⟨(R u94 Z1536 94),Z5773,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2606,(R Z7140 u99 99),Z2606,Z2606⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,(R (R (R Z4809 u8 8) u56 56) u86 86),Z929,Z929⟩,⟨Z1825,(R (R (R Z6554 u52 52) u98 98) u116 116),Z1825,Z1825⟩,⟨(R u121 Z2935 121),(R Z7503 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4052,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1177 85),(R Z5090 u86 86),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2222 u99 99),(R (R Z6825 u52 52) u116 116),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3186,(R (R Z7775 u99 99) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z612 u74 74),(R Z4320 u86 86),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1383 91),(R Z5378 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,(R Z6998 u98 98),Z2418,Z2418⟩,Z3317⟩,⟨⟨Z776,Z4600,Z776,Z776⟩,⟨(R u27 Z1565 27),Z5850,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2729 101),(R (R Z7303 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3566⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨(R u91 Z979 91),(R Z4865 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2953 57),(R Z7541 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨Z1202,Z5135,Z1202,Z1202⟩,⟨(R u108 Z2265 108),(R Z6861 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3240,(R Z7815 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u10 Z672 10),Z4396,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1400 27),(R Z5473 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2449 46),Z7030,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3376⟩,⟨⟨Z804,Z4664,Z804,Z804⟩,⟨Z1614,(R Z6062 u98 98),Z1614,Z1614⟩,⟨Z2790,(R (R (R Z7366 u52 52) u99 99) u116 116),Z2790,Z2790⟩,Z3614⟩⟩,⟨⟨⟨Z189,Z3876,Z189,Z189⟩,⟨Z1016,(R Z4888 u8 8),Z1016,Z1016⟩,⟨(R u37 Z1973 37),(R (R Z6700 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7658 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4196 u86 86),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1246,Z5181,Z1246,Z1246⟩,⟨(R u37 Z2291 37),Z6917,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3271⟩,⟨⟨Z726,Z4468,Z726,Z726⟩,⟨Z1447,Z5671,Z1447,Z1447⟩,⟨Z2541,(R Z7085 u98 98),Z2541,Z2541⟩,Z3437⟩,⟨⟨Z820,Z4728,Z820,Z820⟩,⟨(R u94 Z1645 94),(R Z6264 u104 104),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2831 u56 56),Z7409,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z826,(R (R Z4753 u8 8) u86 86),Z826,Z826⟩,⟨Z1651,(R Z6318 u104 104),Z1651,Z1651⟩,⟨Z2841,(R (R Z7444 u98 98) u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3883,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1029,(R (R Z4899 u8 8) u56 56),Z1029,Z1029⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6727 u52 52) u116 116),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7678 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4216,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1251 u86 86),Z5192,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u101 Z2322 101),(R Z6924 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3283⟩,⟨⟨Z734,Z4488,Z734,Z734⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5716,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2561,(R Z7110 u104 104),Z2561,Z2561⟩,Z3446⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,(R Z4781 u8 8),Z896,Z896⟩,⟨Z1775,(R Z6464 u104 104),Z1775,Z1775⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7467 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4012 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1117 u21 21) u30 30),(R Z5053 u56 56),(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u46 Z2134 46),Z6794,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z3136 121),(R (R (R Z7759 u52 52) u98 98) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z577 10),Z4276,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u27 Z1363 27),(R Z5308 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2388,(R (R Z6955 u52 52) u116 116),Z2388,Z2388⟩,Z3306⟩,⟨⟨Z760,Z4556,Z760,Z760⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5788,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R (R Z7148 u52 52) u104 104) u116 116),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3789,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z934 u86 86),(R Z4842 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1880 37),(R (R Z6570 u99 99) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2941 121),(R (R Z7523 u98 98) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z385,Z4072,Z385,Z385⟩,⟨Z1183,(R Z5099 u86 86),Z1183,Z1183⟩,⟨(R u108 Z2254 108),(R (R (R Z6844 u52 52) u98 98) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u94 Z3199 94),(R (R (R Z7792 u52 52) u99 99) u116 116),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z642,(R Z4344 u86 86),Z642,Z642⟩,⟨(R u91 Z1389 91),Z5400,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2431,(R Z7006 u99 99),Z2431,Z2431⟩,Z3331⟩,⟨⟨Z784,Z4620,Z784,Z784⟩,⟨(R u91 Z1580 91),(R Z5871 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7334 u99 99),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3575⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3859,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z990,(R Z4874 u8 8),Z990,Z990⟩,⟨(R u101 Z1941 101),(R Z6625 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2975 121),Z7559,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5158,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2270 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3257,(R (R Z7849 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u46 Z680 46),Z4416,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1421 91),(R (R Z5495 u56 56) u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2467 108),Z7054,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3385⟩,⟨⟨Z809,Z4684,Z809,Z809⟩,⟨(R Z1629 u30 30),(R (R Z6085 u52 52) u116 116),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2801 u86 86),(R Z7374 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z830,(R Z4759 u8 8),Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6344,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2854,(R Z7450 u98 98),Z2854,Z2854⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3934,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1038 u116 116),(R Z4903 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6738 u98 98),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7684 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z544 91),Z4231,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5204 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2335 46),Z6932,(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3294⟩,⟨⟨Z742,Z4508,Z742,Z742⟩,⟨(R u85 Z1488 85),Z5736,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2585,(R (R Z7128 u98 98) u99 99),Z2585,Z2585⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,(R Z4791 u8 8),Z906,Z906⟩,⟨Z1787,(R (R Z6533 u98 98) u99 99),Z1787,Z1787⟩,⟨(R u57 Z2924 57),Z7482,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z332,(R Z4028 u8 8),Z332,Z332⟩,⟨Z1158,(R Z5073 u86 86),Z1158,Z1158⟩,⟨Z2181,Z6801,Z2181,Z2181⟩,⟨(R u121 Z3143 121),(R (R (R Z7764 u52 52) u98 98) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z596,Z4292,Z596,Z596⟩,⟨(R u27 Z1372 27),(R Z5325 u86 86),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2395,(R Z6973 u99 99),Z2395,Z2395⟩,Z3310⟩,⟨⟨Z768,Z4572,Z768,Z768⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5811 u56 56),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R Z2646 u99 99),(R (R Z7163 u52 52) u116 116),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z945 27),(R (R Z4855 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6586 u52 52) u99 99) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2946,(R Z7529 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z393,Z4088,Z393,Z393⟩,⟨(R u85 Z1188 85),Z5110,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2258 108),(R (R Z6848 u99 99) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3219,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z654,(R Z4360 u86 86),Z654,Z654⟩,⟨(R u91 Z1393 91),(R (R Z5439 u56 56) u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2435,Z2435⟩,Z3351⟩,⟨⟨Z793,(R Z4636 u56 56),Z793,Z793⟩,⟨(R u91 Z1590 91),(R Z5998 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2760,(R (R Z7353 u98 98) u99 99),Z2760,Z2760⟩,Z3589⟩⟩,⟨⟨⟨Z178,Z3863,Z178,Z178⟩,⟨Z1001,(R Z4881 u8 8),Z1001,Z1001⟩,⟨(R u37 Z1960 37),Z6688,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2979 121),(R (R Z7644 u98 98) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z469 10),Z4164,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1233,Z5163,Z1233,Z1233⟩,⟨(R u108 Z2274 108),(R Z6891 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3262⟩,⟨⟨(R u46 (R u10 Z689 10) 46),Z4436,(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,⟨(R u91 Z1425 91),(R Z5506 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2485 u104 104) u110 110),(R (R Z7064 u52 52) u116 116),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3413⟩,⟨⟨Z813,Z4700,Z813,Z813⟩,⟨(R u94 Z1634 94),Z6100,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2805 u86 86),Z7390,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z866 65),(R Z4763 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,(R Z6370 u104 104),Z1726,Z1726⟩,⟨Z2858,(R (R (R Z7457 u52 52) u99 99) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z3980 u8 8),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4945,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u121 Z2100 121),Z6767,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u108 Z3097 108),(R (R Z7738 u98 98) u99 99),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4240 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5220 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2345 46),(R (R Z6942 u52 52) u116 116),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3298⟩,⟨⟨Z751,Z4524,Z751,Z751⟩,⟨(R u94 Z1530 94),(R Z5749 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2592 u98 98),(R Z7135 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z918,(R (R Z4804 u8 8) u86 86),Z918,Z918⟩,⟨Z1818,(R (R Z6538 u98 98) u104 104),Z1818,Z1818⟩,⟨(R u121 Z2932 121),Z7486,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z348 u69 69),(R Z4040 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1173,Z5085,Z1173,Z1173⟩,⟨(R Z2195 u44 44),(R Z6820 u99 99),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3158,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z609 108),Z4308,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1380 91),(R Z5369 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2411,(R (R Z6993 u98 98) u104 104),Z2411,Z2411⟩,Z3314⟩,⟨⟨Z773,Z4588,Z773,Z773⟩,⟨(R u27 Z1559 27),(R Z5847 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2708 37),(R (R Z7168 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z971 91),(R Z4861 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),(R Z6609 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2950 57),(R Z7536 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4108 u56 56),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1194,(R Z5123 u56 56),Z1194,Z1194⟩,⟨(R u108 Z2262 108),(R Z6855 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3234,(R (R (R Z7812 u52 52) u104 104) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R Z669 u69 69),Z4380,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5466 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2443,(R (R Z7027 u52 52) u116 116),Z2443,Z2443⟩,Z3372⟩,⟨⟨(R Z801 u8 8),Z4652,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),Z6030,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7360 u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3595⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,⟨(R Z1011 u52 52),(R (R Z4885 u8 8) u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1970 37),(R (R Z6693 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2998,(R (R Z7652 u99 99) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u10 Z475 10),Z4184,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1237,(R Z5174 u56 56),Z1237,Z1237⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6897 u52 52) u116 116),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3267⟩,⟨⟨(R u94 Z711 94),(R Z4456 u56 56),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1429 91),(R Z5583 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2519 121),Z7079,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3432⟩,⟨⟨Z817,(R Z4716 u56 56),Z817,Z817⟩,⟨Z1642,Z6240,Z1642,Z1642⟩,⟨(R Z2827 u56 56),(R Z7403 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R Z4767 u8 8),Z885,Z885⟩,⟨(R Z1735 u38 38),Z6398,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2900,(R Z7463 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z3996 u8 8),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1107,(R Z5017 u56 56),Z1107,Z1107⟩,⟨Z2112,(R (R Z6775 u52 52) u116 116),Z2112,Z2112⟩,⟨(R u57 Z3110 57),(R (R (R (R Z7744 u52 52) u98 98) u104 104) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z560,(R Z4256 u86 86),Z560,Z560⟩,⟨(R Z1329 u30 30),(R Z5281 u56 56),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6949 u98 98),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3302⟩,⟨⟨Z755,(R Z4540 u56 56),Z755,Z755⟩,⟨(R u94 Z1538 94),(R Z5783 u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2613,(R (R (R Z7141 u52 52) u99 99) u116 116),Z2613,Z2613⟩,Z3479⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u86 86),(R (R Z4811 u8 8) u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1831,(R (R (R Z6556 u52 52) u98 98) u116 116),Z1831,Z1831⟩,⟨(R u121 Z2936 121),(R Z7504 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z380,Z4056,Z380,Z380⟩,⟨(R u85 Z1178 85),(R Z5092 u86 86),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2250 108),Z6827,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u94 Z3188 94),(R (R (R Z7787 u52 52) u99 99) u116 116),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z618,(R Z4328 u86 86),Z618,Z618⟩,⟨(R u91 Z1384 91),Z5379,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2424,(R Z7000 u98 98),Z2424,Z2424⟩,Z3319⟩,⟨⟨Z777,Z4604,Z777,Z777⟩,⟨(R u27 Z1566 27),Z5851,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2734 101),(R Z7312 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3568⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3835,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z980 91),(R Z4866 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1898 101),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2954 57),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4124,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1203,Z5136,Z1203,Z1203⟩,⟨(R u108 Z2266 108),(R Z6862 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3241,(R Z7816 u104 104),Z3241,Z3241⟩⟩,⟨⟨Z673,Z4400,Z673,Z673⟩,⟨(R u27 Z1401 27),(R Z5478 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2450 46),(R (R Z7031 u52 52) u116 116),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3378⟩,⟨⟨Z805,Z4668,Z805,Z805⟩,⟨Z1615,(R Z6068 u99 99),Z1615,Z1615⟩,⟨Z2791,(R Z7368 u99 99),Z2791,Z2791⟩,Z3615⟩⟩,⟨⟨⟨Z190,Z3879,Z190,Z190⟩,⟨Z1018,(R (R Z4890 u8 8) u56 56),Z1018,Z1018⟩,⟨(R u37 Z1974 37),Z6717,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7662 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z482 10),Z4200,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1247,(R Z5187 u56 56),Z1247,Z1247⟩,⟨(R u101 Z2313 101),Z6918,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3274⟩,⟨⟨Z728,Z4472,Z728,Z728⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5676 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2547,(R Z7086 u99 99),Z2547,Z2547⟩,Z3439⟩,⟨⟨Z821,Z4732,Z821,Z821⟩,⟨(R u94 Z1646 94),Z6276,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2834,(R Z7424 u98 98),Z2834,Z2834⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32002 ok32002)
