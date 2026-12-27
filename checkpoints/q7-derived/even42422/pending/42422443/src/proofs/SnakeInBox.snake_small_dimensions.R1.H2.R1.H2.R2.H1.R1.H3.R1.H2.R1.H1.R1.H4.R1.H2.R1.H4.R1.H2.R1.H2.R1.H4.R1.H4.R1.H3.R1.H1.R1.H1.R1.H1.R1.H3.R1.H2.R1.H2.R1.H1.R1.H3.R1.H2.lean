import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1966147) (lf 57349) (lf 57349)) (node (lf 89464347826477860678582308) (lf 9298023798844391161900) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16174948553) (lf 8190984947447971807240) (lf 16174948553) (lf 16174948553)) (node (lf 8121131061) (lf 8117360116132747804708) (lf 8121131061) (lf 8121131061))) (node (node (lf 10470137988) (lf 126455380754476) (lf 10470137988) (lf 10470137988)) (node (lf 3288719399) (lf 9371909865326282195008) (lf 3288719399) (lf 3288719399)) (node (lf 53332690001951) (lf 8781587002582412951560) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 140753327095916) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86871888846994) (lf 16107995236) (lf 86871888846994) (lf 86871888846994)) (node (lf 1466535) (lf 1062947927477813256) (lf 1466535) (lf 1466535)) (node (lf 130307497681061) (lf 9445804899425009385484) (lf 130307497681061) (lf 130307497681061)) (lf 3195157)) (node (node (lf 87046201075363972919820312) (lf 1080981568782778396) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819325087) (lf 990890336124108848) (lf 12819325087) (lf 12819325087)) (node (lf 139104396091565) (lf 8707655920994969059354) (lf 139104396091565) (lf 139104396091565)) (lf 3211601))) (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 9297996778346138517550) (lf 128105521225897) (lf 128105521225897)) (node (lf 134155184283858) (lf 6051225685288554807304) (lf 134155184283858) (lf 134155184283858)) (node (lf 974951) (lf 8707854084876131860516) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 13423247412) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176731410598) (lf 131955758268502) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8657838175) (lf 84671790792716) (lf 8657838175) (lf 8657838175)) (node (lf 14167680482238421467232) (lf 9445732879214366670928) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 270365) (lf 7822122132363240767512) (lf 270365) (lf 270365)) (node (lf 12416622745) (lf 1112516660705427468) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777123) (lf 8781370833098833657870) (lf 131407277777123) (lf 131407277777123)) (lf 3326241)) (node (node (lf 1335331) (lf 9150368779262130241576) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 16577691740) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114734831) (lf 8781587012478017601562) (lf 17114734831) (lf 17114734831)) (lf 3244383))) (node (node (node (lf 2617368583) (lf 16107405340) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966965370914) (lf 9371981913024715604014) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8120967193) (lf 8781370829800298774536) (lf 8120967193) (lf 8120967193)) (node (lf 8523849851) (lf 8117504237917893689392) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893319) (lf 116561118134336) (lf 10268893319) (lf 10268893319)) (node (lf 132503030849705) (lf 1080987070233313366) (lf 132503030849705) (lf 132503030849705)) (node (lf 123710025212065) (lf 8117360102938608271372) (lf 123710025212065) (lf 123710025212065)) (lf 9482770506747171700928)) (node (node (lf 18144022454295) (lf 900822190256504856) (lf 18144022454295) (lf 18144022454295)) (node (lf 137451504287898) (lf 1062947927880466446) (lf 137451504287898) (lf 137451504287898)) (node (lf 132506789404901) (lf 122055320911886) (lf 132506789404901) (lf 132506789404901)) (lf 3178801)) (node (node (lf 95119098552453) (lf 1026930677478359080) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 17181892736) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057856689) (lf 8117360113933724549152) (lf 132507057856689) (lf 132507057856689)) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 105564391079976) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315267629) (lf 9298276004821570879540) (lf 7315267629) (lf 7315267629)) (node (lf 68725987057749) (lf 108860778528776) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 129756331606096) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 828750302635278472) (lf 17047289982) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466531) (lf 1144050660901109880) (lf 1466531) (lf 1466531)) (node (lf 15504023779) (lf 9445624755439914237964) (lf 15504023779) (lf 15504023779)) (lf 3260681)) (node (node (lf 122606352326799) (lf 6641611578635998052380) (lf 122606352326799) (lf 122606352326799)) (node (lf 8388976669) (lf 806241101328810020) (lf 8388976669) (lf 8388976669)) (node (lf 8855486620552901755048) (lf 8560280120191559106574) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935)) (node (node (lf 15503532199) (lf 1117024660258488360) (lf 15503532199) (lf 15503532199)) (node (lf 1712271) (lf 1062977067421630568) (lf 1712271) (lf 1712271)) (node (lf 2007267) (lf 8707755003485306273824) (lf 2007267) (lf 2007267)) (lf 3408249)))) (node (node (node (node (lf 155655) (lf 1008911876090257472) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 1026930677746794540) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430150867) (lf 9445363544462503018504) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 120957285662756) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171471) (lf 98967723868206) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 9371954901322555981888) (lf 61026184060943) (lf 61026184060943)) (node (lf 69825364418591) (lf 9445732839631948070920) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881518900173848766) (lf 8560226107782356140102) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 1153019920025387016) (lf 2023615) (lf 2023615)) (node (lf 1099008067021611234) (lf 7305604285601620901902) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326229)) (node (node (lf 106113677910173) (lf 131954818400286) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1071955129416925232) (lf 1581121) (lf 1581121)) (node (lf 131957302001836) (lf 120956614574106) (lf 131957302001836) (lf 131957302001836)) (lf 3342673))) (node (node (node (lf 73733) (lf 125354526933016) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 1080969475362652206) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6376054855) (lf 8191047997842755108872) (lf 6376054855) (lf 6376054855)) (node (lf 2023655) (lf 108863462883376) (lf 2023655) (lf 2023655))) (node (node (lf 3556974611) (lf 16107601972) (lf 3556974611) (lf 3556974611)) (node (lf 1071961176664227982) (lf 1117018065336205412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 70925010329633) (lf 8781343810401557757964) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358969569) (lf 9445732885811436437596) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 6241394717) (lf 9150287705672744402968) (lf 6241394717) (lf 6241394717)) (node (lf 16711688377) (lf 738668407637180430) (lf 16711688377) (lf 16711688377)) (node (lf 9076870068535266394278) (lf 7674584203072756809742) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326245)) (node (node (lf 15235063971) (lf 8264952085320225423400) (lf 15235063971) (lf 15235063971)) (node (lf 869299194036617376) (lf 16577708126) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132507192107241) (lf 9445732849527552720922) (lf 132507192107241) (lf 132507192107241)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 95668115193886) (lf 9597689991) (lf 9597689991)) (node (lf 3288702989) (lf 8265006135112823734324) (lf 3288702989) (lf 3288702989)) (node (lf 6376104027) (lf 7674584199774221926408) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 8191345257408394657840) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429642887) (lf 16107700288) (lf 14429642887) (lf 14429642887)) (node (lf 132504104607917) (lf 1117024664016584800) (lf 132504104607917) (lf 132504104607917)) (node (lf 141302345474257) (lf 108861046964236) (lf 141302345474257) (lf 141302345474257)) (lf 9482761497348356702400)) (node (node (lf 18144022421519) (lf 1008916277895102488) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140539) (lf 806241100657721370) (lf 8389140539) (lf 8389140539)) (node (lf 132506789404841) (lf 140747018862606) (lf 132506789404841) (lf 132506789404841)) (lf 3309873)) (node (node (lf 125906229502117) (lf 7896161319033439420456) (lf 125906229502117) (lf 125906229502117)) (node (lf 127557309112518) (lf 1044943977214443590) (lf 127557309112518) (lf 127557309112518)) (node (lf 141303419314385) (lf 8781442900588476366880) (lf 141303419314385) (lf 141303419314385)) (lf 3244399))) (node (node (node (lf 756688309476966532) (lf 125355600674856) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926403915789) (lf 9371810782835944980538) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839492372788973043740) (lf 127552476479496) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653533) (lf 127558113624156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828750302635278472) (lf 138552693194836) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 434213) (lf 806229004821676040) (lf 434213) (lf 434213)) (node (lf 59930430972003) (lf 9445669791436188024844) (lf 59930430972003) (lf 59930430972003)) (lf 3195149)) (node (node (lf 7010483411371519295630) (lf 7084360458003596869660) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658900736126092673052) (lf 16577232932) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 8255283307) (lf 8560009910810986151962) (lf 8255283307) (lf 8255283307)) (lf 3211591)) (node (node (lf 15503581351) (lf 900815594528817196) (lf 15503581351) (lf 15503581351)) (node (lf 1958111) (lf 1153049059969204328) (lf 1958111) (lf 1958111)) (node (lf 2023651) (lf 8707800039481580060704) (lf 2023651) (lf 2023651)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 131955623100483) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 8486529189186280128556) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 78074452492296) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 130852890460196) (lf 16980549861) (lf 16980549861))) (node (node (lf 148437157003279) (lf 117659421818926) (lf 148437157003279) (lf 148437157003279)) (node (lf 7449468943) (lf 9298276011418640646208) (lf 7449468943) (lf 7449468943)) (node (lf 12913288357932668993566) (lf 78074720927756) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70927023841345) (lf 8707854103567829532742) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 51129505521691) (lf 138555109113976) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 806241099718197260) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1099008066820260004) (lf 8707556835206096961550) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277083)) (node (node (lf 123705863938201) (lf 6862963506918730334248) (lf 123705863938201) (lf 123705863938201)) (node (lf 8657575985) (lf 16577511494) (lf 8657575985) (lf 8657575985)) (node (lf 1957999) (lf 130852219371546) (lf 1957999) (lf 1957999)) (lf 3178845))) (node (node (node (lf 303109) (lf 94568469331996) (lf 303109) (lf 303109)) (node (lf 3959808045) (lf 1117002670428586030) (lf 3959808045) (lf 3959808045)) (node (lf 1108003719927611542) (lf 9445426594857286320136) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955258445950943288) (lf 127555160834096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981059645553180690) (lf 13423296570) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11215908654132681343016) (lf 136355549610104) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 70925010313297) (lf 90169349013516) (lf 70925010313297) (lf 70925010313297)) (lf 141304224751841)) (node (node (lf 6241361933) (lf 6641584554839210524696) (lf 6241361933) (lf 6241361933)) (node (lf 9150449853405299277976) (lf 806241099852414990) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1908841) (lf 96766553096206) (lf 1908841) (lf 1908841)) (lf 3522857)) (node (node (lf 55528894308389) (lf 9297996775047603634216) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027619828400288) (lf 16577790056) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141303419363561) (lf 7674584212968361459744) (lf 141303419363561) (lf 141303419363561)) (lf 3408231))) (node (node (node (lf 11208351879) (lf 117658348077086) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 954873084245606452) (lf 7315234853) (lf 7315234853)) (node (lf 6376087635) (lf 8781388844198808289288) (lf 6376087635) (lf 6376087635)) (node (lf 2072701) (lf 122059079008326) (lf 2072701) (lf 2072701))) (node (node (lf 1677910025) (lf 14228717652) (lf 1677910025) (lf 1677910025)) (node (lf 1080961229026328744) (lf 9372063005305799114848) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1153045214564942032) (lf 127552744914956) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260675)) (node (node (lf 52228882915343) (lf 6641584557038233780252) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389091373) (lf 1062947928685772826) (lf 8389091373) (lf 8389091373)) (node (lf 132506789388457) (lf 8560181040999756775438) (lf 132506789388457) (lf 132506789388457)) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 8412679160297501147176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127557309112456) (lf 999913478498795600) (lf 127557309112456) (lf 127557309112456)) (node (lf 9445818464107210014928) (lf 122056528871456) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 138549740404776) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304007577741) (lf 9298167921729048674362) (lf 130304007577741) (lf 130304007577741)) (node (lf 123160135106716) (lf 8117459179931387346952) (lf 123160135106716) (lf 123160135106716)) (node (lf 1153060609606975708) (lf 127558247841886) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 50031738740763) (lf 139652339056726) (lf 50031738740763) (lf 50031738740763)) (node (lf 134152566751396) (lf 806241099449761800) (lf 134152566751396) (lf 134152566751396)) (node (lf 64328745918501) (lf 8781641047976964751372) (lf 64328745918501) (lf 64328745918501)) (lf 3326221)) (node (node (lf 8191210140627843072142) (lf 7822284264148849655836) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 1062947929356861476) (lf 4228243487) (lf 4228243487)) (node (lf 876643) (lf 7674584209669826576410) (lf 876643) (lf 876643)) (lf 3342663)) (node (node (lf 22542605918217) (lf 7084360466799689891884) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1153051258992459884) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 8781641058972081029152) (lf 2056403) (lf 2056403)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 139654083887171) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 7084360467899201519662) (lf 128104984289445) (lf 128104984289445)) (node (lf 134155184283858) (lf 8190993954647226564616) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443416757) (lf 8117504231320823922724) (lf 16443416757) (lf 16443416757))) (node (node (lf 1204243) (lf 136351119769646) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 1026937276695609428) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332690051153) (lf 8190993956846249820172) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590881) (lf 8781641085360360095824) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1946378253) (lf 6420169582758764707864) (lf 1946378253) (lf 1946378253)) (node (lf 3825541145) (lf 16577036300) (lf 3825541145) (lf 3825541145)) (node (lf 61029808365639) (lf 7305631307199385174030) (lf 61029808365639) (lf 61029808365639)) (lf 3178785)) (node (node (lf 1008894837821505688) (lf 7084333443002902364200) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268019740704) (lf 16577593424) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1648378493627318318) (lf 8560181047596826542106) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3293533))) (node (node (node (lf 1105927) (lf 13423050780) (lf 1105927) (lf 1105927)) (node (lf 1342104577880981538) (lf 8486529190285791756334) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8120885333) (lf 7305631303900850290696) (lf 8120885333) (lf 8120885333)) (node (lf 9445854497302812360888) (lf 7674737344151785357360) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2080579607) (lf 16107651130) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526761) (lf 1080989269122383956) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510223393) (lf 8781388846397831544844) (lf 6510223393) (lf 6510223393)) (lf 141303956250849)) (node (node (lf 121506840682637) (lf 900818891721572376) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001528610971) (lf 9530433550) (lf 138001528610971) (lf 138001528610971)) (node (lf 66527500738601) (lf 8781442890692871716878) (lf 66527500738601) (lf 66527500738601)) (lf 3260715)) (node (node (lf 88255274414894044026257412) (lf 9298023796645367906344) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1468220762288046086) (lf 16577822828) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 141303419363505) (lf 8781388857392947822624) (lf 141303419363505) (lf 141303419363505)) (lf 3178861))) (node (node (node (lf 1188963496369373188) (lf 136350046027806) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288703013) (lf 8265105214304626065460) (lf 3288703013) (lf 3288703013)) (node (lf 8255135771) (lf 8117360100739585015816) (lf 8255135771) (lf 8255135771)) (node (lf 8658067549) (lf 140750776959046) (lf 8658067549) (lf 8658067549))) (node (node (lf 204809) (lf 15436677222) (lf 204809) (lf 204809)) (node (lf 417827) (lf 1144046262049292388) (lf 417827) (lf 417827)) (node (lf 1153045214430625952) (lf 7674737324360576057356) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3383707)) (node (node (lf 105014166282395) (lf 6862963500321660567580) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389140533) (lf 10738393120) (lf 8389140533) (lf 8389140533)) (node (lf 136905372803241) (lf 8191291195521168441358) (lf 136905372803241) (lf 136905372803241)) (lf 3195197)) (node (node (lf 6912548903) (lf 9298167911833444024360) (lf 6912548903) (lf 6912548903)) (node (lf 181426532859970) (lf 1071971072536854608) (lf 181426532859970) (lf 181426532859970)) (node (lf 9445818463007429755056) (lf 140748226822176) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3506547))) (node (node (node (lf 147337511018500) (lf 105564659515436) (lf 147337511018500) (lf 147337511018500)) (node (lf 129754184654988) (lf 1008916280579457088) (lf 129754184654988) (lf 129754184654988)) (node (lf 1826911) (lf 8117504215927661133832) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 129757942218856) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426501156891) (lf 136354475212896) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515687) (lf 936847137911209992) (lf 1515687) (lf 1515687)) (node (lf 13134604255219359170596) (lf 9445732841830971326476) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3260687)) (node (node (lf 35736342749209) (lf 1008916278163537948) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 12013928496) (lf 12953575599) (lf 12953575599)) (node (lf 13429788191944845590572) (lf 96767358402586) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260747)) (node (node (lf 31338833158153) (lf 9297969755648862617644) (lf 31338833158153) (lf 31338833158153)) (node (lf 22549364817) (lf 6493884492663606050824) (lf 22549364817) (lf 22549364817)) (node (lf 1728691) (lf 9445732852826087604256) (lf 1728691) (lf 1728691)) (lf 10201096216))))) (node (node (node (node (node (lf 155653) (lf 810733699330375708) (lf 155653) (lf 155653)) (node (lf 89464347790445215167578120) (lf 954873083708735532) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 132506252353737) (lf 8559919828922833928200) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566565) (lf 8191147092427720228900) (lf 8389566565) (lf 8389566565))) (node (node (lf 11543879812) (lf 16107536428) (lf 11543879812) (lf 11543879812)) (node (lf 4228259887) (lf 1080987068756918336) (lf 4228259887) (lf 4228259887)) (node (lf 69825498701855) (lf 8560280116893024223240) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106334) (lf 140753461313646) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 102265185861787) (lf 136354743648356) (lf 102265185861787) (lf 102265185861787)) (node (lf 1466519) (lf 1071931485487259656) (lf 1466519) (lf 1466519)) (node (lf 134706081112293) (lf 6051225688587089690638) (lf 134706081112293) (lf 134706081112293)) (lf 3227925)) (node (node (lf 10625756967207516225564) (lf 9297915704756752678942) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 999897535378866224) (lf 17114325179) (lf 17114325179)) (node (lf 139104127590573) (lf 8781442897289941483546) (lf 139104127590573) (lf 139104127590573)) (lf 3244369))) (node (node (node (lf 89070240841860) (lf 105563317338136) (lf 89070240841860) (lf 89070240841860)) (node (lf 128104984289417) (lf 8265006131814288850990) (lf 128104984289417) (lf 128104984289417)) (node (lf 16376365269) (lf 6493947543058389352456) (lf 16376365269) (lf 16376365269)) (node (lf 974935) (lf 8781641061171104284708) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (node (lf 1071953480082833550) (lf 1117015866312949856) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510338081) (lf 8117261023746805940236) (lf 6510338081) (lf 6510338081)) (node (lf 14167680482238421270592) (lf 8781713142954398154832) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 6241394717) (lf 7895909108658213191704) (lf 6241394717) (lf 6241394717)) (node (lf 16711622837) (lf 1062947927746248716) (lf 16711622837) (lf 16711622837)) (node (lf 128108608413863) (lf 6493992582353198022670) (lf 128108608413863) (lf 128108608413863)) (lf 3195173)) (node (node (lf 303139) (lf 9371729708147047514152) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 14898937907) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114718439) (lf 8560289133987883630618) (lf 17114718439) (lf 17114718439)) (lf 3277151))) (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 1144046258425413678) (lf 1417261) (lf 1417261)) (node (lf 1549291054145634328) (lf 6493992579054663139336) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615707) (lf 8191291214212866113584) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 123158187999296) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607919) (lf 9371954913417183887446) (lf 132504104607919) (lf 132504104607919)) (node (lf 141302345490641) (lf 8191147079233580695564) (lf 141302345490641) (lf 141302345490641)) (lf 9482770506747171569856)) (node (node (lf 18144022454287) (lf 7822257240352062128152) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362559541) (lf 1071955127135223822) (lf 4362559541) (lf 4362559541)) (node (lf 128108608659657) (lf 127552879132686) (lf 128108608659657) (lf 128108608659657)) (lf 3211569)) (node (node (lf 125905692598437) (lf 1035937876733116456) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 936857586157355078) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419347153) (lf 8191147090228696973344) (lf 141303419347153) (lf 141303419347153)) (lf 3342701))) (node (node (node (lf 110511187370119) (lf 13423149096) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 8265006138411358617658) (lf 59926672416781) (lf 59926672416781)) (node (lf 12839492374438441861204) (lf 114358336749576) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180253) (lf 130855843250256) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87971199107208) (lf 117661971955796) (lf 87971199107208) (lf 87971199107208)) (node (lf 1466515) (lf 1144052859924365436) (lf 1466515) (lf 1466515)) (node (lf 15504007331) (lf 8117504218126684389388) (lf 15504007331) (lf 15504007331)) (lf 3293449)) (node (node (lf 122608365609119) (lf 7822203199355556839452) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658630516849915559964) (lf 11006271524) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 9150666052579047833768) (lf 8707854072781503954958) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375425)) (node (node (lf 11745419427) (lf 1144046258022760488) (lf 11745419427) (lf 11745419427)) (node (lf 1827015) (lf 1112518865902731368) (lf 1827015) (lf 1827015)) (node (lf 2007251) (lf 8117504229121800667168) (lf 2007251) (lf 2007251)) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 123158724870211) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 1035937877001551916) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916691) (lf 5682236760618164142088) (lf 14295916691) (lf 14295916691)) (node (lf 16712114405) (lf 122056797306916) (lf 16712114405) (lf 16712114405))) (node (node (lf 25840603750407) (lf 105564793733166) (lf 25840603750407) (lf 25840603750407)) (node (lf 3154436111) (lf 1117024661869101120) (lf 3154436111) (lf 3154436111)) (node (lf 12913288357932669026390) (lf 8781713103371979554824) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 9408965512754617893054) (lf 9445669823322025230406) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214830107) (lf 16644964472) (lf 2214830107) (lf 2214830107)) (node (lf 1368215) (lf 806222408020246540) (lf 1368215) (lf 1368215)) (node (lf 9003074085041039229092) (lf 7674539167076483022862) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162395)) (node (node (lf 106113677910169) (lf 1080990365010149406) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356162593) (lf 13288128563) (lf 35738356162593) (lf 35738356162593)) (node (lf 138554573168812) (lf 122056126218266) (lf 138554573168812) (lf 138554573168812)) (lf 3227993))) (node (node (node (lf 2483101701) (lf 16107372568) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123400) (lf 9298023799943902789678) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5839052823) (lf 8559982879317617229832) (lf 5839052823) (lf 5839052823)) (node (lf 2023639) (lf 114361021104176) (lf 2023639) (lf 2023639))) (node (node (lf 5704458259) (lf 136351522422836) (lf 5704458259) (lf 5704458259)) (node (lf 1450033) (lf 1144039663100477540) (lf 1450033) (lf 1450033)) (node (lf 6510321745) (lf 87970325725196) (lf 6510321745) (lf 6510321745)) (node (lf 141304358904033) (lf 8781695135152958406748) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 237581) (lf 8264852997332330070040) (lf 237581) (lf 237581)) (node (lf 12416524441) (lf 806234502782550030) (lf 12416524441) (lf 12416524441)) (node (lf 9076843046387410583718) (lf 8191093037137563779086) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375401)) (node (node (lf 1017911383462019235) (lf 9150395800859894513704) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231119024) (lf 15570108467) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141303419363565) (lf 6493992592248802672672) (lf 141303419363565) (lf 141303419363565)) (lf 3375461))) (node (node (node (lf 10134560903) (lf 102265185058846) (lf 10134560903) (lf 10134560903)) (node (lf 7315267629) (lf 1080969475765305396) (lf 7315267629) (lf 7315267629)) (node (lf 6241869907) (lf 8117306057544056471560) (lf 6241869907) (lf 6241869907)) (node (lf 16980598971) (lf 8781650074967428808752) (lf 16980598971) (lf 16980598971))) (node (node (lf 7895918115861830975622) (lf 136352327729216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 1135039062526099552) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709890896033) (lf 114358605185036) (lf 123709890896033) (lf 123709890896033)) (lf 3162371)) (node (node (lf 52229017165847) (lf 131954818351128) (lf 52229017165847) (lf 52229017165847)) (node (lf 3959857197) (lf 12013748250) (lf 3959857197) (lf 3959857197)) (node (lf 128108608430249) (lf 7674737325460087685134) (lf 128108608430249) (lf 128108608430249)) (lf 3326257)) (node (node (lf 6641602578041397330052) (lf 8265096200508301541416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114362699792520) (lf 1112516664597741638) (lf 114362699792520) (lf 114362699792520)) (node (lf 141303419314353) (lf 108862389141536) (lf 141303419314353) (lf 141303419314353)) (lf 3285391))) (node (node (node (lf 900803497552822404) (lf 126455112319016) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315234829) (lf 1026930678686318650) (lf 7315234829) (lf 7315234829)) (node (lf 12839492374438441811996) (lf 129751499767816) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527069) (lf 129757136912476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101165808427144) (lf 123159664394326) (lf 101165808427144) (lf 101165808427144)) (node (lf 101167217918116) (lf 738665109102297096) (lf 101167217918116) (lf 101167217918116)) (node (lf 59930162520101) (lf 8191345237617185357836) (lf 59930162520101) (lf 59930162520101)) (lf 3244301)) (node (node (lf 8191075032088930599054) (lf 900818891990007836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 891811143516471332) (lf 4362592303) (lf 4362592303)) (node (lf 893035) (lf 9445453626350655242266) (lf 893035) (lf 893035)) (lf 3227975)) (node (node (lf 15503515783) (lf 8412499018511429255212) (lf 15503515783) (lf 15503515783)) (node (lf 1826959) (lf 1153057309863182440) (lf 1826959) (lf 1826959)) (node (lf 2023635) (lf 8191345248612301635616) (lf 2023635) (lf 2023635)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 131956428505155) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 9150611975841031946284) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241820755) (lf 7305550239107557474312) (lf 6241820755) (lf 6241820755)) (node (lf 16980549845) (lf 140748495257636) (lf 16980549845) (lf 16980549845))) (node (node (lf 1215997190170861574) (lf 123156980039726) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61026049777679) (lf 9372081002112122585152) (lf 61026049777679) (lf 61026049777679)) (node (lf 1144037465621446814) (lf 7305550241306580729868) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023808609) (lf 9445732873716808532038) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1946378253) (lf 139654620758136) (lf 1946378253) (lf 1946378253)) (node (lf 8120639541) (lf 9395658764) (lf 8120639541) (lf 8120639541)) (node (lf 1099008067021611172) (lf 6051252710184853962766) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3293467)) (node (node (lf 123708011454621) (lf 7084324435803647606824) (lf 123708011454621) (lf 123708011454621)) (node (lf 8657575969) (lf 13959299123) (lf 8657575969) (lf 8657575969)) (node (lf 69826438324327) (lf 140747824168986) (lf 69826438324327) (lf 69826438324327)) (lf 3195229))) (node (node (node (lf 9463472261) (lf 95667980976156) (lf 9463472261) (lf 9463472261)) (node (lf 3959791651) (lf 8265096203806836424750) (lf 3959791651) (lf 3959791651)) (node (lf 1108007568553853078) (lf 6051252706886319079432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 129754184122416) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981059645284696068) (lf 116560715481146) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1369121227842879528) (lf 138554572865660) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53332555735073) (lf 7305649320498383061004) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751809)) (node (node (lf 88521223397517) (lf 6420241640352802766872) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 792711607729127438) (lf 1531963) (lf 1531963)) (node (lf 66527500755045) (lf 7305703364793423233038) (lf 66527500755045) (lf 66527500755045)) (lf 3162411)) (node (node (lf 55528894341157) (lf 900825489865179176) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 15838576691) (lf 581699) (lf 581699)) (node (lf 132507192074449) (lf 8117306070738196004896) (lf 132507192074449) (lf 132507192074449)) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 368653) (lf 131954818580532) (lf 368653) (lf 368653)) (node (lf 8255168603) (lf 9445471630853560107016) (lf 8255168603) (lf 8255168603)) (node (lf 8389615709) (lf 127556637229126) (lf 8389615709) (lf 8389615709))) (node (node (lf 2214797321) (lf 14362935382) (lf 2214797321) (lf 2214797321)) (node (lf 1080969475564880040) (lf 9372081019704308629600) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1013431976714698912) (lf 129751768203276) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293443)) (node (node (lf 86441664369572614550798358) (lf 6862945485923151052828) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389091357) (lf 806234503990509600) (lf 8389091357) (lf 8389091357)) (node (lf 136904835899593) (lf 8707754993589701623822) (lf 136904835899593) (lf 136904835899593)) (lf 3473719)) (node (node (lf 8412526040113556504708) (lf 1080981569588084776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745539) (lf 1044949474772582480) (lf 745539) (lf 745539)) (node (lf 8892402629997261095088) (lf 127554087092256) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3391859))) (node (node (node (lf 900812294652502148) (lf 95669054717996) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739076749) (lf 1135039059975962682) (lf 130303739076749) (lf 130303739076749)) (node (lf 1135030266232471708) (lf 8191246156226359771144) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606910172) (lf 129757271130206) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 50031738707987) (lf 125359358771296) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123072213014) (lf 9127223304) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 13134604257418583777378) (lf 8560289126291302236172) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 8265006121918684200988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 1071955128611618852) (lf 8523341871) (lf 8523341871)) (node (lf 1941613) (lf 8117306067439661121562) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 31339370061861) (lf 900818893063749676) (lf 31339370061861) (lf 31339370061861)) (node (lf 22549364817) (lf 1153052358504087662) (lf 22549364817) (lf 22549364817)) (node (lf 2056371) (lf 9445723845626832846880) (lf 2056371) (lf 2056371)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 8412526041208705155118) (lf 101716168319113) (lf 101716168319113)) (node (lf 14765695186) (lf 8559928836122088685576) (lf 14765695186) (lf 14765695186)) (node (lf 2023543) (lf 8191291207615796346916) (lf 2023543) (lf 2023543))) (node (node (lf 188435) (lf 139649654702126) (lf 188435) (lf 188435)) (node (lf 105015240155279) (lf 131955624050772) (lf 105015240155279) (lf 105015240155279)) (node (lf 70925010329693) (lf 8559928838321111941132) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590849) (lf 9445723872015111913552) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 51129237069837) (lf 6641530511643681980440) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 891811141905858572) (lf 8120639529) (lf 8120639529)) (node (lf 61029808136231) (lf 7674566188674247294990) (lf 61029808136231) (lf 61029808136231)) (lf 3211553)) (node (node (lf 1008911880453079196) (lf 8264925063722461151272) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691323553) (lf 14764703795) (lf 106115691323553) (lf 106115691323553)) (node (lf 1648386740300103726) (lf 8707755000186771390490) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3342685))) (node (node (node (lf 1006706695) (lf 116558702215196) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966160048162) (lf 9150611976940543574062) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8120967255) (lf 7674566185375712411656) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 8117459201921619902512) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838725143) (lf 136351925076026) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783085) (lf 9150611997831264501844) (lf 106114751783085) (lf 106114751783085)) (node (lf 8657838113) (lf 96766418878476) (lf 8657838113) (lf 8657838113)) (lf 141303956250817)) (node (node (lf 120957017759898) (lf 7822230218754297856024) (lf 120957017759898) (lf 120957017759898)) (node (lf 104466155454618) (lf 891811142040076302) (lf 104466155454618) (lf 104466155454618)) (node (lf 1621353597059760168) (lf 108861181181966) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3309867)) (node (node (lf 95119098552483) (lf 9371810772940340330536) (lf 95119098552483) (lf 95119098552483)) (node (lf 1468229558381068294) (lf 15973376110) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507191877809) (lf 96767761055776) (lf 132507191877809) (lf 132507191877809)) (lf 3195245))) (node (node (node (lf 1188972292462395396) (lf 139648580960286) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941055082509) (lf 9298167918430513791028) (lf 26941055082509) (lf 26941055082509)) (node (lf 104576584825608357357961242) (lf 8191147077034557440008) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 120960238452816) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214797321) (lf 1966280) (lf 2214797321) (lf 2214797321)) (node (lf 417811) (lf 1117024664419237990) (lf 417811) (lf 417811)) (node (lf 6913040483) (lf 8117459182130410602508) (lf 6913040483) (lf 6913040483)) (lf 3178761)) (node (node (lf 122606352326811) (lf 7895981168451274506268) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362444829) (lf 16577200160) (lf 4362444829) (lf 4362444829)) (node (lf 132506789159081) (lf 8707800029585975410702) (lf 132506789159081) (lf 132506789159081)) (lf 3277117)) (node (node (lf 3154436131) (lf 1080989266169593896) (lf 3154436131) (lf 3154436131)) (node (lf 1712327) (lf 1153035865829670992) (lf 1712327) (lf 1712327)) (node (lf 111830139851395718072385586) (lf 7674737335355692335136) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539315))) (node (node (node (lf 147337511141389) (lf 13423181868) (lf 147337511141389) (lf 147337511141389)) (node (lf 129753983254668) (lf 131954818678848) (lf 129753983254668) (lf 129753983254668)) (node (lf 69825498701915) (lf 8191291192222633558024) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023726687) (lf 130857453863016) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10404369013426366930962) (lf 138553498501216) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515671) (lf 990890333439754248) (lf 1515671) (lf 1515671)) (node (lf 13134604257418583777316) (lf 8707908114877520871436) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3293455)) (node (node (lf 53328528793625) (lf 131954818383900) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 11812134960) (lf 12953575583) (lf 12953575583)) (node (lf 1639378441399468076) (lf 7305703371390492999706) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3293515)) (node (node (lf 57727112224777) (lf 7084387488397454164012) (lf 57727112224777) (lf 57727112224777)) (node (lf 22549364817) (lf 76974940848136) (lf 22549364817) (lf 22549364817)) (node (lf 9224480056518695862450) (lf 96768029491236) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 10469531676))))) (node (node (node (node (node (lf 286725) (lf 954848888547205148) (lf 286725) (lf 286725)) (node (lf 89464347826474012186542088) (lf 963880282963492908) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 131956429430984) (lf 8707493781512778776584) (lf 131956429430984) (lf 131956429430984)) (node (lf 8389566549) (lf 108862657576996) (lf 8389566549) (lf 8389566549))) (node (node (lf 11544002701) (lf 136350985551916) (lf 11544002701) (lf 11544002701)) (node (lf 3288719375) (lf 9150593972437638709312) (lf 3288719375) (lf 3288719375)) (node (lf 69825364451415) (lf 8781641045777941495816) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106302) (lf 8117504250012521594950) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 102265051635858) (lf 138553766936676) (lf 102265051635858) (lf 102265051635858)) (node (lf 1564839) (lf 1071955126732570632) (lf 1564839) (lf 1564839)) (node (lf 130307766132901) (lf 6493947546356924235790) (lf 130307766132901) (lf 130307766132901)) (lf 3277077)) (node (node (lf 10625756967207516209176) (lf 1080969474288910366) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 1044933531652653104) (lf 12819226783) (lf 12819226783)) (node (lf 138554573168868) (lf 108861986488346) (lf 138554573168868) (lf 138554573168868)) (lf 3260753))) (node (node (node (lf 1089541) (lf 13423018008) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 8412580084404233699374) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1761367) (lf 84671522357256) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 8781650068370359042084) (lf 2040055) (lf 2040055))) (node (node (lf 945853788618670227) (lf 125356405981236) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1071961176731410574) (lf 1035953272043389028) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 70925010329681) (lf 8191048000041778364428) (lf 70925010329681) (lf 70925010329681)) (node (lf 14167680482238152835136) (lf 8560289170271767347292) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 2214830093) (lf 8264843990133075312664) (lf 2214830093) (lf 2214830093)) (node (lf 12953526441) (lf 1071955127001006092) (lf 12953526441) (lf 12953526441)) (node (lf 131407143297191) (lf 90169483231246) (lf 131407143297191) (lf 131407143297191)) (lf 3227941)) (node (node (lf 319523) (lf 6862999535715749363752) (lf 319523) (lf 319523)) (node (lf 141300197695649) (lf 14899634270) (lf 141300197695649) (lf 141300197695649)) (node (lf 17114718383) (lf 8707863086577828479002) (lf 17114718383) (lf 17114718383)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 92369580261406) (lf 4764917767) (lf 4764917767)) (node (lf 3288703013) (lf 8264979113515059462196) (lf 3288703013) (lf 3288703013)) (node (lf 1549304248956272664) (lf 90169080578056) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8523833435) (lf 8707800048277673082928) (lf 8523833435) (lf 8523833435))) (node (node (lf 14429642899) (lf 125357211287616) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 1144046261109768278) (lf 106114751766697) (lf 106114751766697)) (node (lf 123710025113761) (lf 8560081960708442816524) (lf 123710025113761) (lf 123710025113761)) (lf 9482770506746634698944)) (node (node (lf 34636831121435) (lf 900825488791437336) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362559533) (lf 1153019920428040206) (lf 4362559533) (lf 4362559533)) (node (lf 128108608659625) (lf 129751902421006) (lf 128108608659625) (lf 128108608659625)) (lf 3244337)) (node (node (lf 125906229469349) (lf 131954818482216) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 990900781685899334) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419347121) (lf 8560081971703559094304) (lf 141303419347121) (lf 141303419347121)) (lf 3162479))) (node (node (node (lf 92919001325701) (lf 117659019165736) (lf 92919001325701) (lf 92919001325701)) (node (lf 3020201997) (lf 1080969476167958586) (lf 3020201997) (lf 3020201997)) (node (lf 12839366271999406669852) (lf 120955406614536) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719085) (lf 140751448047696) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101165808427158) (lf 123159530176596) (lf 101165808427158) (lf 101165808427158)) (node (lf 1482805) (lf 2023475) (lf 1482805) (lf 1482805)) (node (lf 126459139874978) (lf 8191291194421656813580) (lf 126459139874978) (lf 126459139874978)) (lf 3326217)) (node (node (lf 87421577519247) (lf 7895990175650529263644) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658900736126495326236) (lf 12013830180) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 9150666052578913616040) (lf 8781650056275731136526) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3547567)) (node (node (lf 15503515811) (lf 9298275998224501112872) (lf 15503515811) (lf 15503515811)) (node (lf 1958087) (lf 1071984266676387944) (lf 1958087) (lf 1958087)) (node (lf 2007219) (lf 8191291205416773091360) (lf 2007219) (lf 2007219)) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 138551887888451) (lf 548871) (lf 548871)) (node (lf 128104447402149) (lf 1117002670294368300) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430134419) (lf 5903597689503081414664) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 127554355527716) (lf 16712114389) (lf 16712114389))) (node (node (lf 148436083138566) (lf 13423198254) (lf 148436083138566) (lf 148436083138566)) (node (lf 4228243471) (lf 1135039060378615872) (lf 4228243471) (lf 4228243471)) (node (lf 12913153249393756520478) (lf 5682236762817187397644) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 2105473) (lf 8191345269503022563398) (lf 2105473) (lf 2105473))) (node (node (lf 18143888236557) (lf 16913399932) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023591) (lf 806229005090111500) (lf 2023591) (lf 2023591)) (node (lf 1062977070778040484) (lf 8191048001141289992206) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195163)) (node (node (lf 123705863954585) (lf 6420241649148895789096) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362543137) (lf 13289021510) (lf 4362543137) (lf 4362543137)) (node (lf 138554371768492) (lf 127553684439066) (lf 138554371768492) (lf 138554371768492)) (lf 3277145))) (node (node (node (lf 106501) (lf 86871887822876) (lf 106501) (lf 106501)) (node (lf 8560118009301034107016) (lf 1026930677881012270) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1108007568553951430) (lf 8707556831907562078216) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 120958090969136) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069306884) (lf 138550545711156) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 35737416622121) (lf 131956832010342) (lf 35737416622121) (lf 35737416622121)) (node (lf 8657838173) (lf 7674566187574735667212) (lf 8657838173) (lf 8657838173)) (node (lf 141304358904001) (lf 8781713149551467921500) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6241361933) (lf 9297870665461944008728) (lf 6241361933) (lf 6241361933)) (node (lf 16711622825) (lf 738668412200583182) (lf 16711622825) (lf 16711622825)) (node (lf 9076870068535266164902) (lf 8707601871202370748430) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408169)) (node (node (lf 1351717) (lf 9297969753449839362088) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119008) (lf 15570722920) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132507192107217) (lf 90170691190816) (lf 132507192107217) (lf 132507192107217)) (lf 3391845))) (node (node (node (lf 11208302727) (lf 105563719991326) (lf 11208302727) (lf 11208302727)) (node (lf 368677) (lf 9150449850652492824628) (lf 368677) (lf 368677)) (node (lf 8255152219) (lf 8191093033839028895752) (lf 8255152219) (lf 8255152219)) (node (lf 17114816699) (lf 114362497499206) (lf 17114816699) (lf 17114816699))) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (node (lf 864788446912544936) (lf 1144046261780856928) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 141302345474209) (lf 120955675049996) (lf 141302345474209) (lf 141302345474209)) (lf 3195139)) (node (node (lf 52229017165839) (lf 1135017067461705752) (lf 52229017165839) (lf 52229017165839)) (node (lf 3959857181) (lf 16577151002) (lf 3959857181) (lf 3959857181)) (node (lf 136905372803301) (lf 8117459183229922230286) (lf 136905372803301) (lf 136905372803301)) (lf 3359031)) (node (node (lf 8412526040113757855906) (lf 9150539916047970631720) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249747592) (lf 1062958375723958342) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789224625) (lf 114359947362336) (lf 132506789224625) (lf 132506789224625)) (lf 3309935))) (node (node (node (lf 900812293645844612) (lf 16107503656) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318390243469) (lf 1035937877941076026) (lf 97318390243469) (lf 97318390243469)) (node (lf 139103322218653) (lf 130851011411976) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 130856648556636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (node (lf 134152768102578) (lf 806234502379896840) (lf 134152768102578) (lf 134152768102578)) (node (lf 64328745951333) (lf 8560280119092047478796) (lf 64328745951333) (lf 64328745951333)) (lf 3260685)) (node (node (lf 8191210140627843104918) (lf 7896017197248293535772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 936847139790258212) (lf 8523358271) (lf 8523358271)) (node (lf 8255299691) (lf 90170288537626) (lf 8255299691) (lf 8255299691)) (lf 3260743)) (node (node (lf 8486285992611741450374) (lf 8486285994806401679404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1958031) (lf 1071986465699643500) (lf 1958031) (lf 1958031)) (node (lf 2023603) (lf 8560280130087163756576) (lf 2023603) (lf 2023603)) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135030259721961539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222821) (lf 9371972904725949218860) (lf 101716705222821) (lf 101716705222821)) (node (lf 761941) (lf 7674485120582419595272) (lf 761941) (lf 761941)) (node (lf 16980549813) (lf 7674737337554715590692) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745353871) (lf 126455514972206) (lf 11745353871) (lf 11745353871)) (node (lf 91277957943850287122137102) (lf 963886881912307796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1843297) (lf 7674485122781442850828) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 9445777909713082318918) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 237595) (lf 139654889193596) (lf 237595) (lf 237595)) (node (lf 4362543145) (lf 12013633548) (lf 4362543145) (lf 4362543145)) (node (lf 1892455) (lf 6493974567954688507918) (lf 1892455) (lf 1892455)) (lf 3326235)) (node (node (lf 123708011454617) (lf 8412490009113151242280) (lf 123708011454617) (lf 123708011454617)) (node (lf 35737953509409) (lf 13960110160) (lf 35737953509409) (lf 35737953509409)) (node (lf 69826438291503) (lf 7674737332057157451802) (lf 69826438291503) (lf 69826438291503)) (lf 3244381))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (node (lf 7181131821) (lf 1080980470479093806) (lf 7181131821) (lf 7181131821)) (node (lf 9076798001593970114710) (lf 6493974564656153624584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 130853695766576) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182981059645553131524) (lf 123157785346106) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1369129474381430828) (lf 1080987070099095636) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 70925010313249) (lf 7674584201973245181964) (lf 70925010313249) (lf 70925010313249)) (lf 141304224686305)) (node (node (lf 121506840682651) (lf 6641602569237720039448) (lf 121506840682651) (lf 121506840682651)) (node (lf 483355) (lf 9529876494) (lf 483355) (lf 483355)) (node (lf 57731273498665) (lf 7674638246268285353998) (lf 57731273498665) (lf 57731273498665)) (lf 3195179)) (node (node (lf 88253503491431971867082756) (lf 8265006128515753967656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 15839158380) (lf 1630279) (lf 1630279)) (node (lf 132507192074417) (lf 8191093047033168429088) (lf 132507192074417) (lf 132507192074417)) (lf 3539303))) (node (node (node (lf 1122313) (lf 125354929586206) (lf 1122313) (lf 1122313)) (node (lf 892973) (lf 8265096207105371308084) (lf 892973) (lf 892973)) (node (lf 6376087579) (lf 96766150443016) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492573) (lf 129755660517446) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3825475609) (lf 15034024032) (lf 3825475609) (lf 3825475609)) (node (lf 1080969475564863656) (lf 1080990369707769956) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9445746397716005126304) (lf 130851279847436) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3318163)) (node (node (lf 88521357615255) (lf 7084306414808068325404) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362510381) (lf 10737836064) (lf 4362510381) (lf 4362510381)) (node (lf 128108474212521) (lf 8781541969884674048014) (lf 128108474212521) (lf 128108474212521)) (lf 3522871)) (node (node (lf 8412526040113757855876) (lf 9150548923247225389096) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876611) (lf 1112516665268830288) (lf 876611) (lf 876611)) (node (lf 9445818464107209818288) (lf 129753110380576) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3424627))) (node (node (node (lf 1155085) (lf 98967589650476) (lf 1155085) (lf 1155085)) (node (lf 96768634421388) (lf 9298276008120105762874) (lf 96768634421388) (lf 96768634421388)) (node (lf 138553499295900) (lf 8560181037701221892104) (lf 138553499295900) (lf 138553499295900)) (node (lf 1139548161054703836) (lf 130856782774366) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10404224882845128286226) (lf 126458870415456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515699) (lf 12013600776) (lf 1515699) (lf 1515699)) (node (lf 107598678076773038304280612) (lf 8707863078881247084556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211535)) (node (node (lf 1318945) (lf 1080969474154692636) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 1153019921904435236) (lf 8523341855) (lf 8523341855)) (node (lf 1639370194860933164) (lf 8191093043734633545754) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3195211)) (node (node (lf 26940786647049) (lf 7822230229749414133804) (lf 26940786647049) (lf 26940786647049)) (node (lf 22549364817) (lf 5239505895649074839560) (lf 22549364817) (lf 22549364817)) (node (lf 1859795) (lf 8560289137286418513952) (lf 1859795) (lf 1859795)) (lf 3211649)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 9297969756748374245422) (lf 128104447385737) (lf 128104447385737)) (node (lf 134155184283858) (lf 8707502788712033533960) (lf 134155184283858) (lf 134155184283858)) (node (lf 991351) (lf 8781587017975575740452) (lf 991351) (lf 991351))) (node (node (lf 221203) (lf 102266661453876) (lf 221203) (lf 221203)) (node (lf 131404458762415) (lf 1117009269243183188) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332690051105) (lf 8707502790911056789516) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889394241) (lf 8560289163674697580624) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6241361947) (lf 7084252369413516525592) (lf 6241361947) (lf 6241361947)) (node (lf 12953526453) (lf 936847138179645452) (lf 12953526453) (lf 12953526453)) (node (lf 108203214782563847118798886) (lf 8117288046444081840142) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277089)) (node (node (lf 1008911880453079192) (lf 8412499016312405999656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744817) (lf 14765416540) (lf 141300197744817) (lf 141300197744817)) (node (lf 1648386740300070958) (lf 8117504225823265783834) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3162463))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965370924) (lf 9371972905825460846638) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6510272537) (lf 8560009900915381501960) (lf 6510272537) (lf 6510272537)) (node (lf 1121531563521933496) (lf 8191246178216592326704) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268893331) (lf 138550948364346) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 1135039061720793172) (lf 132503030849709) (lf 132503030849709)) (node (lf 70925010214945) (lf 7305703363693911605260) (lf 70925010214945) (lf 70925010214945)) (lf 141303956119745)) (node (node (lf 120957017759884) (lf 7896017195049270280216) (lf 120957017759884) (lf 120957017759884)) (node (lf 137451705688242) (lf 936847138313863182) (lf 137451705688242) (lf 137451705688242)) (node (lf 1621361843598311464) (lf 114358739402766) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3326251)) (node (node (lf 99517413499043) (lf 954873083440300072) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504384708614) (lf 16577839214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 141303419347177) (lf 7305703374689027883040) (lf 141303419347177) (lf 141303419347177)) (lf 3244397))) (node (node (node (lf 9740061028098481635332) (lf 95668786282536) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416805) (lf 1135039059573309492) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810525) (lf 8560081958509419560968) (lf 1810525) (lf 1810525)) (node (lf 8389566573) (lf 122059750096976) (lf 8389566573) (lf 8389566573))) (node (node (lf 88520954929289) (lf 16644636792) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 1144046262183510118) (lf 1482931) (lf 1482931)) (node (lf 6778806307) (lf 8191246158425383026700) (lf 6778806307) (lf 6778806307)) (lf 3211529)) (node (node (lf 88521357582479) (lf 8264916049926136627228) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389140509) (lf 891811143248035872) (lf 8389140509) (lf 8389140509)) (node (lf 9150666052579048063176) (lf 8781587005880947834894) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309885)) (node (node (lf 6912598055) (lf 1080990365681238056) (lf 6912598055) (lf 6912598055)) (node (lf 1827025) (lf 1112516666074136668) (lf 1827025) (lf 1827025)) (node (lf 2023669) (lf 8117459193125526880288) (lf 2023669) (lf 2023669)) (lf 3252619))) (node (node (node (lf 1206988891270258692) (lf 123156845821996) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1062946280693858444) (lf 1117002671636545600) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332690034719) (lf 8560226073697495678984) (lf 53332690034719) (lf 53332690034719)) (node (lf 115457138711704186634747966) (lf 140753058660456) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023609) (lf 1044933528968298504) (lf 2023609) (lf 2023609)) (node (lf 130307766132963) (lf 8781695091172493295628) (lf 130307766132963) (lf 130307766132963)) (lf 3326223)) (node (node (lf 10625612834976808796184) (lf 1135017067730141212) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114341567) (lf 891811144321777712) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091621) (lf 7674638252865355120666) (lf 139104396091621) (lf 139104396091621)) (lf 3342667)) (node (node (lf 57727649128457) (lf 9297996777246626889772) (lf 57727649128457) (lf 57727649128457)) (node (lf 22549364817) (lf 7674476113383164837896) (lf 22549364817) (lf 22549364817)) (node (lf 8389599349) (lf 7305703376888051138596) (lf 8389599349) (lf 8389599349)) (lf 11677491246))))) (node (node (node (node (node (lf 548869) (lf 1134992876326379548) (lf 548869) (lf 548869)) (node (lf 89464347826477860678582280) (lf 1008916279237279788) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6107619411) (lf 8781280757807751200776) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 114360215797796) (lf 7852564565) (lf 7852564565))) (node (node (lf 94568470126724) (lf 138550008840236) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449485359) (lf 9298167925027583557696) (lf 7449485359) (lf 7449485359)) (node (lf 69825364451359) (lf 8707863076682223829000) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099733975230) (lf 8191291226307494019142) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102265185853586) (lf 16108011622) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564823) (lf 1071931486091722760) (lf 1564823) (lf 1564823)) (node (lf 134706081079461) (lf 84671925010446) (lf 134706081079461) (lf 134706081079461)) (lf 3293461)) (node (node (lf 88521357631641) (lf 1026930676807270430) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325167) (lf 1062947930162167856) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399366828) (lf 114359544709146) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3293521))) (node (node (node (lf 872488965) (lf 116558433779736) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 8486367060699206123566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5839151175) (lf 7674539163777948139528) (lf 5839151175) (lf 5839151175)) (node (lf 2089207) (lf 9445732855025110859812) (lf 2089207) (lf 2089207))) (node (node (lf 1946361875) (lf 126455917625396) (lf 1946361875) (lf 1946361875)) (node (lf 8781505959783715618958) (lf 131956697792612) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332689952801) (lf 8559982881516640485388) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002305) (lf 8781650099156684619868) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 51129505521677) (lf 1080949682676662296) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 1153019920293822476) (lf 12953526425) (lf 12953526425)) (node (lf 9076870068535266394310) (lf 7305649321597894688782) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309861)) (node (node (lf 11208532131) (lf 7084360464600666636328) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 14899142750) (lf 141300197630113) (lf 141300197630113)) (node (lf 1144046262788341934) (lf 8781650062872800903194) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3342687))) (node (node (node (lf 4765048839) (lf 94568603549726) (lf 4765048839) (lf 4765048839)) (node (lf 401453) (lf 1080966177230372916) (lf 401453) (lf 401453)) (node (lf 1549304248956256280) (lf 7305649318299359805448) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8523833403) (lf 8781587024572645507120) (lf 8523833403) (lf 8523833403))) (node (node (lf 14429708439) (lf 126456722931776) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833321) (lf 1080990369439334496) (lf 132503030833321) (lf 132503030833321)) (node (lf 141302345490593) (lf 8707655913298387664908) (lf 141302345490593) (lf 141302345490593)) (lf 9482770504547611443392)) (node (node (lf 52229017165851) (lf 954873082366558232) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362559517) (lf 806234503587856410) (lf 4362559517) (lf 4362559517)) (node (lf 132506789404873) (lf 130851414065166) (lf 132506789404873) (lf 132506789404873)) (lf 3260721)) (node (node (lf 99517413499013) (lf 1117002670025932840) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035209) (lf 999907980940656710) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057660081) (lf 8707655924293503942688) (lf 132507057660081) (lf 132507057660081)) (lf 3211631))) (node (node (node (lf 110511187370117) (lf 123156577386536) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234853) (lf 9150449853951027707962) (lf 7315234853) (lf 7315234853)) (node (lf 12839492374438441861148) (lf 122054918258696) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719069) (lf 122060555403356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101165338640520) (lf 16107864148) (lf 101165338640520) (lf 101165338640520)) (node (lf 466997) (lf 806222407751811080) (lf 466997) (lf 466997)) (node (lf 1876069) (lf 8781587004781436207116) (lf 1876069) (lf 1876069)) (lf 3178765)) (node (node (lf 105014032031887) (lf 1080959578549895196) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900732827557789724) (lf 11006828580) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 7449976939) (lf 87971265249306) (lf 7449976939) (lf 7449976939)) (lf 3162439)) (node (node (lf 11745419399) (lf 9372080988917983051816) (lf 11745419399) (lf 11745419399)) (node (lf 1630351) (lf 1112519965414375528) (lf 1630351) (lf 1630351)) (node (lf 2056439) (lf 8560226086891635212320) (lf 2056439) (lf 2056439)) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 1008922871206674499) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 1080987067414741036) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661972979858) (lf 6051171642093026263048) (lf 117661972979858) (lf 117661972979858)) (node (lf 16712114357) (lf 129753378816036) (lf 16712114357) (lf 16712114357))) (node (node (lf 148437156880390) (lf 116559910174766) (lf 148437156880390) (lf 148437156880390)) (node (lf 7449600047) (lf 1144046259633373248) (lf 7449600047) (lf 7449600047)) (node (lf 12913288357932669026334) (lf 6493893502061884063756) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70927023841401) (lf 8560280150977884684358) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2214830107) (lf 17047617662) (lf 2214830107) (lf 2214830107)) (node (lf 2023575) (lf 1112473779751305228) (lf 2023575) (lf 2023575)) (node (lf 1099005867797004452) (lf 8559982882616152113166) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3244315)) (node (node (lf 106113677893785) (lf 6641602578033813061672) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362477601) (lf 13288529990) (lf 4362477601) (lf 4362477601)) (node (lf 1135039063399366828) (lf 129752707727386) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 92369446043676) (lf 2483134469) (lf 2483134469)) (node (lf 3154485283) (lf 1035937877135769646) (lf 3154485283) (lf 3154485283)) (node (lf 1108007568553951382) (lf 8781343808202534502408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034793) (lf 122057602613296) (lf 8658034793) (lf 8658034793))) (node (node (lf 10182981046451145162756) (lf 105565599039546) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11215908654132681343016) (lf 1117019164847833190) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510321697) (lf 8560009903114404757516) (lf 6510321697) (lf 6510321697)) (lf 141304224751857)) (node (node (lf 761885) (lf 6420223625954293252120) (lf 761885) (lf 761885)) (node (lf 16711622809) (lf 792711603165724686) (lf 16711622809) (lf 16711622809)) (node (lf 9076870067985174806694) (lf 8781388847497343172622) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457321)) (node (node (lf 55528357437477) (lf 7084387486198430908456) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231053472) (lf 15570231400) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132507192107185) (lf 7305649331493499338784) (lf 132507192107185) (lf 132507192107185)) (lf 3457381))) (node (node (node (lf 13355786375) (lf 13423067166) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 9371810779537410097204) (lf 3020201997) (lf 3020201997)) (node (lf 6241869851) (lf 8707601867903835865096) (lf 6241869851) (lf 6241869851)) (node (lf 139654890217658) (lf 120959567364166) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 2214797335) (lf 139650862661696) (lf 2214797335) (lf 2214797335)) (node (lf 8855301943827497320616) (lf 9298276029010826690656) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 141302345375905) (lf 122055186694156) (lf 141302345375905) (lf 141302345375905)) (lf 3227907)) (node (node (lf 34636696870927) (lf 6346391615862070296604) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389091381) (lf 990890334647713818) (lf 8389091381) (lf 8389091381)) (node (lf 132506789388489) (lf 8191246159524894654478) (lf 132506789388489) (lf 132506789388489)) (lf 3408183)) (node (node (lf 8412490009117514285188) (lf 8265105207707556298792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127556839325832) (lf 1153030368271532102) (lf 127556839325832) (lf 127556839325832)) (node (lf 141303419117745) (lf 120957017227296) (lf 141303419117745) (lf 141303419117745)) (lf 3342703))) (node (node (node (lf 7379454317793297612932) (lf 136350717116456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 131954818629690) (lf 130304007577765) (lf 130304007577765)) (node (lf 138553499295956) (lf 140746616209416) (lf 138553499295956) (lf 138553499295956)) (node (lf 1153060609606975724) (lf 140752253354076) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 32437673631771) (lf 16107880534) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098979476296319140) (lf 738665113665699848) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 59930430971941) (lf 8707854071681992327180) (lf 59930430971941) (lf 59930430971941)) (lf 3293453)) (node (node (lf 8191210140627843104910) (lf 1080962877084827676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 990890335318802468) (lf 8523341883) (lf 8523341883)) (node (lf 909419) (lf 7305649328194964455450) (lf 909419) (lf 909419)) (lf 3293511)) (node (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 1071978771065127054) (lf 1112519965682810988) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056419) (lf 8707854082677108604960) (lf 2056419) (lf 2056419)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 138554572243011) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 6862999539014284247086) (lf 97318121808009) (lf 97318121808009)) (node (lf 958549) (lf 8117206978352254140424) (lf 958549) (lf 958549)) (node (lf 16443547829) (lf 8117459195324550135844) (lf 16443547829) (lf 16443547829))) (node (node (lf 95668115988614) (lf 16107552814) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318524477583) (lf 1008922878186094676) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510338141) (lf 8117206980551277395980) (lf 6510338141) (lf 6510338141)) (node (lf 70927023611969) (lf 8191345275000580702288) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6241361947) (lf 5829873772398985314328) (lf 6241361947) (lf 6241361947)) (node (lf 8120705081) (lf 9396215820) (lf 8120705081) (lf 8120705081)) (node (lf 61029942616135) (lf 87970459942926) (lf 61029942616135) (lf 61029942616135)) (lf 3440927)) (node (node (lf 864779649745649816) (lf 8486276985408123666472) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862469153) (lf 13959618640) (lf 70922862469153) (lf 70922862469153)) (node (lf 1648386740300103782) (lf 8191246166121964421146) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3277149))) (node (node (node (lf 11074117765) (lf 102265050841116) (lf 11074117765) (lf 11074117765)) (node (lf 7181033507) (lf 1080987067548958766) (lf 7181033507) (lf 7181033507)) (node (lf 6510272597) (lf 87970057289736) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315284712) (lf 140749300564016) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182981059645553180676) (lf 125356808634426) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1369129474381414440) (lf 9150593983432754987092) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8657838161) (lf 8191093036038052151308) (lf 8657838161) (lf 8657838161)) (lf 141304224686273)) (node (node (lf 121506572230797) (lf 1080958478769815576) (lf 121506572230797) (lf 121506572230797)) (node (lf 1007675) (lf 12013649934) (lf 1007675) (lf 1007675)) (node (lf 66527500754985) (lf 8191147080333092323342) (lf 66527500754985) (lf 66527500754985)) (lf 3244331)) (node (node (lf 88255274378863047984037892) (lf 9150449844055423057960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468229559387742274) (lf 15838666860) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 141303419363537) (lf 8560027928508030550048) (lf 141303419363537) (lf 141303419363537)) (lf 3309929))) (node (node (node (lf 9740061028098481635332) (lf 16107421726) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234829) (lf 1080980470881746996) (lf 7315234829) (lf 7315234829)) (node (lf 6107586587) (lf 7674638242969750470664) (lf 6107586587) (lf 6107586587)) (node (lf 8658067565) (lf 130855172161606) (lf 8658067565) (lf 8658067565))) (node (node (lf 270361) (lf 15302459492) (lf 270361) (lf 270361)) (node (lf 1466419) (lf 1117024664285020260) (lf 1466419) (lf 1466419)) (node (lf 1153045214564843680) (lf 140746884644876) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326211)) (node (node (lf 88521357615247) (lf 9297915703657241051164) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362510365) (lf 12013797408) (lf 4362510365) (lf 4362510365)) (node (lf 136905372803273) (lf 9445624756539425865742) (lf 136905372803273) (lf 136905372803273)) (lf 3178813)) (node (node (lf 3154452519) (lf 9150593959243499175976) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 1062963873282097232) (lf 876635) (lf 876635)) (node (lf 9445818464106941382832) (lf 130852622024736) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3473779))) (node (node (node (lf 147336437276676) (lf 102266124582956) (lf 147336437276676) (lf 147336437276676)) (node (lf 129754184655012) (lf 963880284305670208) (lf 129754184655012) (lf 129754184655012)) (node (lf 138553297895580) (lf 9445624753240890982408) (lf 138553297895580) (lf 138553297895580)) (node (lf 1153060609204256988) (lf 140752387571806) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10404368998033204142098) (lf 16107962464) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564857) (lf 9127780360) (lf 1564857) (lf 1564857)) (node (lf 13134568226422340206628) (lf 8781650055176219508748) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3244303)) (node (node (lf 18144022470681) (lf 954873082634993692) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 11811577904) (lf 12953575611) (lf 12953575611)) (node (lf 1639378441399517228) (lf 8707601877799440515098) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3244363)) (node (node (lf 57727649128485) (lf 1080962878158569516) (lf 57727649128485) (lf 57727649128485)) (node (lf 2752593) (lf 5903588682303826657288) (lf 2752593) (lf 2752593)) (node (lf 1859763) (lf 8781650066171335786528) (lf 1859763) (lf 1859763)) (lf 3309953)))) (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 1335431) (lf 1335431)) (node (lf 101716705222793) (lf 7084387489496965791790) (lf 101716705222793) (lf 101716705222793)) (node (lf 16376307922) (lf 8781289765007005958152) (lf 16376307922) (lf 16376307922)) (node (lf 1040503) (lf 8191345250811324891172) (lf 1040503) (lf 1040503))) (node (node (lf 679955) (lf 105565196386356) (lf 679955) (lf 679955)) (node (lf 855780697969049742) (lf 1035945575461994582) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510338129) (lf 9445372553860781031436) (lf 6510338129) (lf 6510338129)) (node (lf 70926620958785) (lf 8781650092559614853200) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 2214830093) (lf 900805697581842456) (lf 2214830093) (lf 2214830093)) (node (lf 12416622761) (lf 1044933529236733964) (lf 12416622761) (lf 12416622761)) (node (lf 108203214755541699262988326) (lf 8707583856803861233678) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293473)) (node (node (lf 1008911880453062808) (lf 8486285992607378423848) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744801) (lf 14764925020) (lf 141300197744801) (lf 141300197744801)) (node (lf 16175194343) (lf 8191291202118238208026) (lf 16175194343) (lf 16175194343)) (lf 3211615))) (node (node (node (lf 1543626759) (lf 125354795368476) (lf 1543626759) (lf 1543626759)) (node (lf 1342130966965354530) (lf 9150620984139798331438) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8120967253) (lf 8707583853505326350344) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315186360) (lf 8560181059691454447664) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10671562903) (lf 13423345728) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 8412724221582542372950) (lf 106114751783081) (lf 106114751783081)) (node (lf 141302345490653) (lf 7674638245168773726220) (lf 141302345490653) (lf 141302345490653)) (lf 141303419248833)) (node (node (lf 1302559) (lf 1080962876816392216) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 1044933529370951694) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1621361843598295080) (lf 120955809267726) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3440943)) (node (node (lf 99517413531813) (lf 1008916278968844328) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 17181335680) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507057856721) (lf 7674638256163890004000) (lf 132507057856721) (lf 132507057856721)) (lf 3260781))) (node (node (node (lf 1188972293469052932) (lf 98967321215016) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3288702989) (lf 1144046258828066868) (lf 3288702989) (lf 3288702989)) (node (lf 68725987057755) (lf 8707655911099364409352) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389501021) (lf 127557308317776) (lf 8389501021) (lf 8389501021))) (node (node (lf 101715631349897) (lf 16913072252) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532083) (lf 1135043461646352504) (lf 1532083) (lf 1532083)) (node (lf 7181492323) (lf 8560181039900245147660) (lf 7181492323) (lf 7181492323)) (lf 3227913)) (node (node (lf 105014166282383) (lf 9371720694350722990108) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389042205) (lf 936847139521822752) (lf 8389042205) (lf 8389042205)) (node (lf 9150666052579048063144) (lf 8191345238716696985614) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326269)) (node (node (lf 11745435815) (lf 9298194933431208296488) (lf 11745435815) (lf 11745435815)) (node (lf 1958097) (lf 1062971569863491678) (lf 1958097) (lf 1958097)) (node (lf 2056437) (lf 8560181050895361425440) (lf 2056437) (lf 2056437)) (lf 3375481))) (node (node (node (lf 94568470126724) (lf 125355869110316) (lf 94568470126724) (lf 94568470126724)) (node (lf 1433647) (lf 8265096213702441074752) (lf 1433647) (lf 1433647)) (node (lf 69825498701911) (lf 8707800026287440527368) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634616894) (lf 130857722298476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 837756402579759250) (lf 126459138850916) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564851) (lf 1112516660436992008) (lf 1564851) (lf 1564851)) (node (lf 128108474425509) (lf 9445777877827245113356) (lf 128108474425509) (lf 128108474425509)) (lf 3178773)) (node (node (lf 10625756950164884652056) (lf 9150539909450900865052) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325103) (lf 936847140595564592) (lf 12819325103) (lf 12819325103)) (node (lf 132507057823917) (lf 8191147086930162090010) (lf 132507057823917) (lf 132507057823917)) (lf 3178833)) (node (node (lf 57728185999369) (lf 8412580083304722071596) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206729) (lf 8117197971152999383048) (lf 15101206729) (lf 15101206729)) (node (lf 8121131093) (lf 7674638258362913259556) (lf 8121131093) (lf 8121131093)) (lf 1638467))))))
set_option maxRecDepth 524288 in
private def p31863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4a810c04d0621407e2b3859a86333db402c82018632080280ec25700f9406e328846ea01f00a4807501982723eaa80bc02720291b963b086e4a02b01dc378c6f10ec21e241fb50138f023ffc03b501180ee1ba43f586dd201f036402c4073844601c6038801700e5403632f8466a01700f47b64edd807a3fb20eac2f30bb63b743a741cd83aa006c0e6416582ca0c42804c00f01f53f6639d87128eab0bcc3b287548e1b1fac386471d9fb21c72803c325075140162b2856309c214ba319c6330d91400e0fe805ea0031b747ffc7eb0dd13ff60e182269ff7036c071882a9ff300a47734ff7807a3fd60148fec867f0b7c19f4ff38cbe15da7f8c9e513b21a4c4f34fef882a02ba7f5c37b1fd605c27f6c0db00b13fae17d83a89fd307dc1584fe79f2205f27f2c38f05693f8e095812f19c51d2e3b0874a8fa71f4c2ed4fe18cb223327eecfdd01f53f7e00f81ce9fbb003c11f4fdb89ce15d27ecc7cb0dc13f5e20a84649e9302fc7a44fd581ae06127e9c7930f011eee3dd87eb0f013f4615a87431f9f1fac3748fcd825601ea7e5c3271f930ea418380e69f8f1b74380c7eb0e011b7e3ee86df00bd3f1618383a89f87035c05747038fba1c0a7e0c09d01f53efe06c805f8052017a19ec2df06791c2e38587e90e313ef6024803300d93eee06989269f731e24390c7610e413ede1c781829f6b0d2411e4fb3849615da7d8c09d01593e6609c8f989db3016c76c87ba9f5f00d406f821b00e53eb6325833c9f5700cc0404fa981b606127d3c0d300ad1d663f587589f4b26c41a189ac9e770174399cf3b0e653e8e19383a89f43126c2334f9f9df21ee27cec02900b13e6e13c88829f330204042803704ed3e5e199823c8eb71f2c3ad4f958ec21bc27c9c11900f53e463e5871c9f1f1d0c15a4f8d8e661fa43a047938fd61e4a218c62b08613e2e3c08f8989720ff27c3c7bb0fd63dc27c2c79708cd3e0e25883fc9f0312f41fe4f7f8c2619ba7bec4b707f93dee092807a9ef304e40404f77804e01e27bac3fd056e3dce3a487869ee31e041fe4529860217dc2944f6f85ca07427b6c02700b51c463e587109ed712e46554f698972373a7b3c1f71dfd3d967ab80789ec7197c13581311ec315dc75d807a9ebf15dc7aec7c10f313d6e1cf83a506213d6617182e100453d5e75d85769eab12ac25c8dea9ea7009c0fe8efc9ea319442bb47498f4a1d227a7c78907e93a6e7a78e9b093e12ac7544e9b9e9e3a6c24b8ea09e9f128425b84ad1d2d3d3600c80869e9700b408f80769e9301b4035832b01c93d1e0ae815f06213d160ec81c09e8712cc1fe47c18f4a1f027a0c0c5085d1d3631383830e991a1e31386869e7f0b7419082ec86770b7c19d4f3d80b21bce3798f3b8fd21b6a79cc2fb05ee05ca79bc4c108e93cd601d8f3380f21ba43f586dd00b11df63be83d89e6301e4797c3f51e5b1bc43b0878886770e0419d463b8c4a18ea795c7dd0dbd18fe312863e9e5315dc793c6f51e4b1fac3dd4ee38c4a3b8a791c32f1dc51fc617b80e48fdf1fc43f7432d8c4a0cb431c4f2188aa054407b4f1f83260eba78ec09d01ed3c6e3b387b89e3303dc78bcec10dcd3c5601680769e271dac3ee86f69e23078429541df86f2077a787c4fd0bf52556312832d12a9077e0ef82bf053d3c3631289549e1715644dd4ed5864a0df416583aa840308041798ed50e55328e0978ca29e13189c324868295bf0b7418e861505d91cbe3e8872e85e30b7417849cb85be272a0b7c57f03a105ae0b5830702dd2a2e30a867093970ddc19d47b38fa21eca4ddc6250c1e0c8c31c49b789c214aa3a6c64d0d0d1b6636c874d05e52556304863885df17cc18842a585ba0bba151c2a3060a0a92382c1a703d919de3e5870485d70b7417546738cee177c339476392aa269c1a689ae86830b7c32583408a270b7c19d439986d60e641798ed50ec5143631289ca876318a40f284e30a5103ae28685e10a25038e07582fb01c50ebe1d882f7075d26d64dd89b50d2626da3dbca8b15be1a4457043a387460e7418846d58daa1eda783c273006e020a782c30507551cfe194863e852b0a54179873f0fc61d424eac625065a18fa211c9d5060e1a2220dc41b0bc6108a4ebc26d01052756313842f0be21a0a116c1e10a59089e11382f90459273e196863c939b0cbc31f49cb865e18f24e4c9c913aa275c21b89cc939327244e784391395272621d843f13913c0e0f484e10a513c0630586369dff00bc12d8efd80f23bee15986e90fd61d0a77cc7e90e653bde18e83ac9deb1bb43cbc7cb0f2d3bce01581fb00b51cee36a873a9de30c9411247278f4a1c9a39ac7eb0e693bbe0218eed8512023a775c08f1d7b3af439a4eb9805e3ae403c4ee983ea3b9e01e805a9dcb15bc143823a9dc7182431d4ee1803e006c76fc22300d93b763f687d28ecf1fa43b34edb8e463b663f586dc9daf15ac2ba4ed58fe21d32769c37905513b4610b806c9d9f1ccc3f486e69d9b010c0474ecb843a01b2764c51714153b1e3738ec58fd21bca761c0dd06213b063f4870a9d7f1c3475ec7eb0de93aee3e087a50ddd3ae60db8eb78dd61c963ee87249d6b13bc2ba4eb38c520784188433f8706193419f4eb1864e063c0724eaf83d214ba4f0cadb0a6a2782108c22104220c420e0c4db0a3906ee0dd81c10045) (ReplayFast.packedGroup 6 0xd40248ed0881b103421850a5893a42928a8cedd007a41d62149074a257009c8958edca29f051c8a6c45501ed400608f90011fd9059e2b7823a82cb059c0b2514b8e1605fa848c44f0286424407b472b803e0742103c6d90e56081a7e1c4151f85452675e8090a28f093c03e5145829a05fa8a1c14d0946450689d817f227f3e4437c513781ae44da89ec143011944ee0a6808ca2730e0419e513781c6209289ac08d22673b1c03b513187021d92897c1fb1dcd44b619080e8a2571b74894cfff1e95449e7958fec8153068c12281b501521b3a892c273006e021a891c27101094486381870ea23f096c03c511d8cd23b8a879c60f21e51de60a88778a12f00d484b511b8c1e0bb288cc4292219445e0369115803e4422889c15101214446214907d21fe4432887c4cd08e9443628b83b6a06718bc819510b813a044c79051098396073c28382eca20f1714882c6690b15440e1428ecd0dea3ffc880c24920b143fe3b58794a1fb10a41dc50fb8e6a43e612790658ade068c83250f7849215bc7bb8f950ef943d62b787728b1f14142e0826f0432163c2b281cd0cd619a4879c3230c7543c601081cea1df0c8c17650ed804e1bd4875cfff21d3092403c50df8076009c86f50e786fe1d9278ec1131e3943961248f76a1c700f4808c027025a4042800d00100ed438613790b0a1bf0a4481b80d91e7943760a8808ca1b7093c86ccf770dce435e762903aa1ab1f4c37350d38e761c1a868cfff00f9433e2cc87c70f921cd43b58ee5219b002c1dd50cb8cca17ea864c6690b091f5637786e70e763b143ea50c7805e068c03e8ecf1dc9409e1379026a18b1f44861c6f51ffe01ea860c6cb217542fe01790b4a17b07d406c805ca16b068c85a50bb8dce01f285cc51507753c3e1c1864d0d15140e2818f0ea16f1ecc17950b580fa3b3c11d50b39e563efa858c5af0b1142be0198082a15b1c441ec50ab8b521622854c6191e7d429e8298790a04f00d42d7821705a20a7416a82991d86409a852c44908c93b0e06f8ec2a0fb112483e50a38c5e2ada850c5c10a0a162284fc48d213b1e8c3b6509b8ece1b6a84cc03704da01fa84bc21d00d1425604e811701ed424e762808ca1231c4437c808ca11f1bd4046508d82b2422e0829089867a1d942f890878bbe107c23b508581263af411d508382720212840c01d00d541fe0d1823aa0fb125c232507b8d961b6c02d5079809e008a81fc24b050a40fc37a808ea07f1cd42b58285207e1dca83bc56b03461b5e36b877ca0eb1b6c3b383b8a0e70a1477587f6a0e31d443dc506da0da08ea837d02100d141b639e877c8ec319fc3b087f2a0d700ec776427b84f60b52272c1a909c941a61d3819ca0cf088c1695065852208ea831c6e700f541862bb870587ae119a292c5250e09417e34086c4a0bb03743ee505b8f9a1662829cec1089e414c07b5059825a01ea82bc74f0fe54156760844f01f6414e0088750a0a3113c7e0504f8a2e0eea826c59920971f343b75047806a411a824c03b00b1411e10b8068a08b009c03b504388521f6a820c4550ef140fe009823aa07b00ec0465027a04e01a2290c2631eed13fe1318fcc89cb13fc29084e4a07700ec81cc291011d40de01d808e9f5b01e47a2c001011d3c6614280908fef15ac142823c8fdb19341c1833c8fd70544790800901191fa62b382890b351f8e00580928fbb083c10f83108fb7010c1dc47d980761b9c3ebcec5011d1f56047800b04751f4e76287d1850a3b323e5c03b0f530a140474319804e0c623bcc02d1e3118c63108f448847189c21141c18c42070228fc6210a3d1476310851c8c3b1874318467f8c3e19fa33ec61f0cf90ef61d983bc876f0ecc1db43bb87660eea1dcc3b307711d9616f8fac8e631d9439847618fc61de23a7c7e30e9d1b5e3b086d68ebf1d843af473d8ec21cf2394c7610e511c563b087148e131d8438446fd8ec21bf23b9c7eb0ee51b363f586cc8e471fac391445b8f52116a3d7c7d10f5d1f163f687d28f5b1fb43d647a58f4a1fda3aec7a50eb91e363e5878c8d9f1f74367478b8fba1e2a3b5c7dd0ed51d463f487508d971fa4365479d8fd21f123c7c7e90f39176e3ed85da8ef71f642ed47798faa176a3bbc7d70bb5116e3c7845a87b31de41ec47758eee0f623b9c77507b11d4e3bd83d88ea31dcc1ec42f38ea60bca3a7c75105e51b463a782f2802b1b4400a46cd8d9a005236bc6d700291b4e36980148d9f1b3c00a46cb8d96005281ac13301013c8e3128f229e2318a47884f41881a3d024dbc629136d3b563568ed4939b18944e64f018c4a3c0239fc6250e7d273e31289ce9e0718a4781422d8c5208b2341c6270d051a2e313868a8d0b189c342463d8c4a18f231cc6250c7118de31286368d13189c34440a585c60292176c2dd05d914ae314852a9d5f18a4757452f8c5214ba293c6290a4d14b6314852c83570b840d5442d8c5610b221ac62b086910be315842e886718ac21945298bda14a23d1c7cb0f453c66089809d1e3201f2374c0d9004e00ec02c86e90db940ce33d8ae0a06318bc485502f81be087c034502d88520f641dc87750fd61da2815c2970e091f363d287cca05319ec2cd46e98fd61ba2813c3a120411ba63749022a04b1b7437a8059011a033409f8198a043012c810502384ae01e214ec39b053a)) (q (ReplayFast.packedGroup 6 0x4af463582171c1e03ac47f81b3114e3c2c484869f11ea100c46c52bd9dce0094013808319a54aee1f08d44a1370f846a28e7f213631ac1e192b98522223284dce7f07c235140f7803b2136334c041802500b61b6c95bcec52071426e73f8f6d21ae1b6a773c03d1dce426c82752b58932126c73085cf1d01083e024821f041e3d1c04b52b38cb20d92958c24919a54abe90586f4a55b10a44b652ab87a600441ea92a5066a4aa638992a78e7608fa952c335023a03ea8b0c14322c2060a0aac0a102aa0402951c31f05d54a8610581a703954a7e77a807aa53b085c16a52778ade49da280c5070a0217ea1fdc49907f54a6e1488f3ca5330f441ed83cea52f197c2b38f56a52b076428fc4db0a3d4a4e25c80db24c11fce3f9867ea523141413990aaa51f15ac12a833507b21d4c388873b251b03ec007920ea5170e3c15b518da086010c8c68770a51300f4214909f07714a1e094849d250b11248065283849615ac8f6c3f90f7615d20e0d1ed03814a0601e83baa4ff098c03c527d8a0a161a932c4b901b649941fe527b81b6208293cc02724c140560169014886b0f6c1ee8434a4ef19ec2cb4337866e0752800c03b200113ee39684faa4eb17342b2527382321faa938d1c907f149be3c283f4a4db3cbc03b526b8076403a48dc2e912353ea61c98fa8a4d30064080526782423752932d1b900bd498e18382f701d11f863d687e0a4c300ec8f18058a4bf00ec799c0271e654976421843f1079496e17488a0a3ef47dc1dd5139820a44e4080525980420742920c4a707e91cae39580689403035c41349fd8ab6089a1a2c345113d27ee0a8903c93f304ac8a344319a4a35142778d42885f10c41f1842e915322a44648343117127c6137858a8ccf0274016924101f518ce333863293df27bc50089f9068627f24f7c9ef13f60d3c4f849ef86920d644f7525784c238a292ac1151af1030606080bd00453cf601d8f3d011d494e595803b15d949463bf83f6a49f13bc66847eb9d823b143f5524d8e221e12925c5ab0b15492688992310dea000c868524780864802922c0c50045490e0e885e105d9490638886ed00f90e6615681d70731270627789c0a47f010c049523d9cba054469e4601893e0fea189c601062548ee01592398076016a91bc2b5246b1d248d6523389de2d924c4c2b523423b32077ca6f12f603bc4c45231a22648be75f8f20954f27145538539156148b620a9226a457159c3a851c7a38e0fe2914c2630aed489e09692091dea1192912c78107ed488e2248772a443010c1dd521f89560fd2908cfff1d8a484403b4f859f0a0f6290ec03322e1486e33d848ea43300640404f579eae01f290bc135020142562279094a0fb105483e52158ebe1e6a909c7150f3542368468100a4230004046520f8ad608fa906c3f50f02482e7ff9209805a04b403b5207807a0ee2902c6890d060bdc2ef863aa407008c7ac81e3062119f61b9867c9d770a1c11e4aaf827211c2554c02f09de3aea4e3c5dd0bd6107a4e1caa9138e270c29989c095532aa429c853715492aa65578535155148061fb91c9011d47fe32486869f4311247d051fd805e09a403c51c1876647028fdc03d23f347dc827453b8a761b543b751f7a3660fda8fac12720263d0a8f9c6510b15477609991dca3e304dc04251ef8ea21ee42bb49d7806e275a8f6c1a503ba08ea0b0c161033947ae09a84708e5b1eb43965129a2521e028f4c6f320793fb625c91e31fd9479e0938076a3cb00a476ec4b91dba478e8dc83f4a3c304e489151df8ca211d28eec15b0331476e795900ea127424c36d51d987b21e5c23151d78c4a157a8eacadf0399474e10c826f05a9430612781a3218145ae83e844922d53dbe0ad819a81673dbc059443d9ffe3dc401e86e70dd61d9c795843ca3a3068c36651cf81b202ba21ec059087a0ee28e6c3a705a9472e0a191c5a38a0fd28e4c6fd0f11471e3a8877ea38b1dfc762903ca38709448e1508f813a423a8e1c56b09de15d48da87298e521f0a8e0d04f0ace1dd28dfc77f07e546f6015912f23770fdc8dcc6e50f11468e2b5803d07ee1e043bf87831e4a1d9c795857523460eea800c027200146de334846ea36b068c0db51b38ed61e0a8d8c5750f760fda8d7c56b1e4a15d28d6c78707ed3aee2ba8ebb00f146ae0138f2d87ee3cb403c51a9889e1dca893c029224d469e1fb91a59f9e1e028d1c5351dcd46867628740a33f0a147628ef91dda46760059186a3370c8407251999d8a463a839c24b20e5465e37e877ca0b7416c3a95195a15a03ea8c9c02b22a14646214848ca31f010c04647758ed61dd28c6c6fd2275462e2b58772a3130a2404851878ad6092c11d5185850a460e2b5823aa26304148988100a30300cc8b9517f801e08ea189c3130c3945f61488ecca2f70c2c1505179815e002402c464d813a453a1c1c64d07061a128bbd03d224e1bda8baceeb20c945ce09b8080a2e309c4041471d8e3a05fa8b7c291210945060a6849d228145b601e8029209e426c7f6516b8f2e0f628b4cf2522b9459e8328ebd1d994596014803b1fda1b6c762913c9e933d240354437886e0ee28b1c099066604128b0d13f0121457e3b5870ea11f0ecc02181430d9a423a063c0c7086545762b38574a2b711543a851598e121e6a8abc2491dc945560249046a2a7) (ReplayFast.packedGroup 6 0x3db2934c3e71a8927f602f805513fa49a470752c186420baa934c02b00be38cc0fa8867080639841fe87831e56016c01d803d21363512893c05f1c66090c7f2508b81ae05fa82ac56f0346093c2cc87cf04753f86893808e9f53013c03641778086413a03fc0491f56061c04b405f80fe39841fb807f02ee3f8402f8e810b960f4202fc05f1baa3f84635807f1cc2422c3c48721097a3ea281cc3350ade41527f0d0392582334c019805f1baa422c03f8e611fc239ac09b808313ae363c1218e0f066a00c41748f8b02f30274380870d0eb202b407a817906c53f8603f8e612582334c02f8dd51e861e040198fe10105499e20a888e9fc31cd412182c904da383c7f085b91cfe41942b78d4507ce0fac72a8e730766488a7f0c45d1d0219cc1c98fe0a0734b047d58cd29fa7113c952405fa582334c03f8e6100be04cc09c8d8f1cd620fe912844f013a1c34952482f896219647c181af9fa6119a02fd2c119a6422c0bb805f213220bc7079267107e06bc41882bd10663eac63581fb1cf216d473f829120723512933c54f01d5422e9608cd3211649a28bbc03b22ed422e0849267025e04547358d8f1ef2056400c908aa58717c42ef841ea4d30424933812f022a39ac6c792691ef14b0603f8e61257b0fdc3c08fff005a04ac03b512f885223aa894d12907f940e603f83e70795065e89483f6829300fc0a4808c82ef065c6ea817700fe398425c88d491a7183c79f419782ee065c66988d511a6351481c8e6b210640647bc8139059231ac012819f033600ec066813f2127424c02c503980fe39840bb84ab11a9065e0bb807f032e39823ffc7ff1a89234e4698f6f87d639ca469c07f093e39823ffc3eb09c3127c739419791aa0fdc3c08fff005a12dc24f80771d0239cc0848113074e3dbc6c7417780fe398402f81771cf216d40cb8d45092a0ff43bf8ec51cfe138481d8c6a89c312541fe877f1d8a1e047ff87ff00da00d427047ff9cfe00e481c4197892a01fc73083fd0f023ffc02f819718d601248a9806d09c3383c019888119a5065e0cb8dd502ee39e42e58e8109c20e4c45f44e1892a01fc73083fd0efe1d9c0bb8e790b6a39fc2e582c3111a0f9c72a803d07761654470837d07d61a220cbc49500fe39841fe87811ffe05dc73c85cb0b6a065c66984e1241239aa270ce811cfe1304739867b11c2108c1f388d3085239520cbc49500fe39841fe878102ee39e42da8e7f09c239ac80c8f7918d6005c06c8197104913863ff83eb0ade488c7394197831a064404b82bd010905de03f805f02ee35141f684e082ef01fc730819719a612541fe87811ffe05dc635853100be218c8978039000201b403c80351c1e03ac0d788d6a25f01fc730849507fa1dfc762808f225e0a4473f512f80be05dc63580710a624af20cbc49500fe39841fe877f0ece05dc635853100be00cc036807110c600e40278e55209e0eec73f85370b72273446e4177892a01fc730805f225e351401d83fd0f021dfc7ff8ec5011e09fc0bb8109032e41146698863059a07ec1368e0e9f3b00ec7fa419782ee01fc730912f1a8a00ec24a83fd0f063cac0c98ff51ba905de8978d45007601fc730849507fa1dfc762808d0f063cac7ce80cd027e017c0bb8dd510c6065c0fd82c91c1e21ec84c822f84a6334a053c22f014e1b320bbc17710713e7601d8f9ca57f050c6c752bd8b7227340d98e8089c314c4270512f87da14c403f805f09c3174435c853110c6237429c853711ae236427083e70a4d01fe03f8c6b0b7639fc2e78e81225e2ade33d8ab69fbf005c7ef512f9cfe0f846a2903b0ade0a44893c6fb0f9a166a826c02b225d12ee826928080ff16ec73f83e11a8a0a441f08d4500be16ec73f85cd1cf212ec8938cd300fe01c41e18e550086413c3b886fd011d449e4eb90af1c1e090c148856f20ca25fe2cc87cf8e7a1f3a25dc51707b6395203fc5cd0b9e3a0473c89cd0c5e01fc6ea84bb11ba100c47c407f9cf23a0431789cd12fe39ac20084cb00fd2ade1ee8e7295471384293497f88ba3a0473c80df0c7e106c09684ad0c5e105455b819112fd1c7612790f91d9e41621a8c05d1f8e02b20d9c62f11b9017e02f81b31cc101fe1ee8aa3094239ca02fc05f18d601fc66982171c1e087e01783f702c31e047ff89f880ff1c746ea82c700be31ac10f8217059600cc80c807f1cd6042409982eb1b1e058438e8dd500be31ac80c84ab1cd5058622783f30f021e4c386846720a21944199835113dd017e38e8dd5059607bc5da8bb9224e35141f38e55007a05841fb877f0f061d9c795805f032e05740af82111cf2413c95ac3ed1cfd017e066805e82c3449c6a283e71caa00f438e8dd505960b1c0f78109202e334c84181331cd6363c19a905100521c3c3888f2b0f0a01741f980cd092a4ad40b08e72a24f07bc0148f6c9f4f0ba44564f6d8076229e1fb91b900b51c7616382c103de06cc73088a718d61c746a283f7005200ec3c18f2b1f4d3c2e1fb91b91ed91c7638e8cd31e16426e1f38e549e170fdc8dc900a8e3b020c00b809707d604fc06980851ce6017c08484a70e39231e8938782914f085c0d98e61058e12e470783f90f023ffc44090af19a5220601789f88d3f145c1e488d883670b2c16382c103de17342e785bb1cf23a0473f909b1caa08b428b88c71102))) (q (q (ReplayFast.packedGroup 6 0xec4a38eeca54b173420252858852010c1d985670892125c3be83d90ee61bf43d1876909160ef42ca808ea383010c8e0520d881210b28cac4490ea1452614484e0a18b0cd42b791948c8f126491587912509187618d861c86df0dbc32350098c2a0a927e4c6b306523b8a78cc217039d3c4e0ca82d49d6f0e1c344423d9df23b0411e823907ae40225dbd14920c92ece75b81b8956f1e043bf8fff1d8a3eb2484c30b055119fe2d789f08c8f191c241867e8647183c191463d807e01043a74323864618f236bc3230c1e0a921b3c119066a01f41b3875b0dd908d61278f30846708cc11a86d691c712541fc48cb801a023a462c2492189017e193818f1f91011602283e11a8a0f6c72a805f1c660f7c73f8eef07ba1ad4739450d8c1a1432433ce551cf2218677780431e26413a3f2c9cd13aa01c235ac6f70ed6410a27bc6fd0f4d13860a88f211d7e48fa1cac44f066a4a947ec8eba808b39840228cd300be38cc1ca86b51a8a0fdc1b2c7810efe3ffc76282851f59011635a8d4509ee01141b28c6b2032375427084f706ca31ac80c8dd50d6a35141ca805f1c663c6437d8749050a3f923f0c09123420ad23d5c6f100f51b6625391288d6b0fb402244f79cc239ac27b8cd30bff12ac90644f79cd613dc2ff46ab8fa238ca2ffce61243e1e043c98d8f089e12ac2ff81091fad17fe1b28fab18d513de73584f71baa0d942accc6b0a3704cc7d544f79cc2017c7198f4309661dfc762878f09ee3c646a283e707d639547398449232113ee093807a89ef01141f68d4509c3053438f4395872a334c1218365085742bc635439580be092471940459cc239fc02283e71a8a10ac735921f0f021dfc76284e1072913ce15983150569138602f8e331dda00342b792228857017c71983e71a8a0a242158dd509e60fe41f184e089e70d94635901919a6017c71983e71a8a1e043bf8fff1d8a09247d6442b80be38cc1f38d45084f0a2425c83f90efe3b14048814d072b0f8c739438b84b23f9218bc137010d01167308e7f00be174c72a85d5008a3514021805f1c6607561449200808b0d9463580491caa2adc6698033256a01146ea83eb203203747398e6b083610cc214841511c501161b28c6b009200cc95a80cd0a62017c7198bb717660754707821d1f7a153c2ab8547257612e41fe877f0f061d9c3c584270a361464022844511f2240c21586bf09ee232c3d5838b072a1b62022c68d0bfe10e41dc804509e61afc27d831b062d13ee30e87df0fca1b64397838b040a2182279c86711e60c6c27d820483ab0d94635804900664ad4066868d0a62017c7198bb7176615642a7855b0aae151c95d84b907fa1dfc3c187670f16109c28c81d510ce23e4479831b0bfe13cc3f0861c83ab1a3435f86b50d560752213c90908720eda0eac51b0a322314213842b087221bc46589131206244418a838b0c82181c0ea48c58772111402285ff258a18743ef87e50db21ebc1c584f311894b160f98317862e21822acd2c506ca31ac01980490a62017c7198bb7176601b42a885490ab212e446e88d711b20ff446a88d10bfe136c28d877f0d7e10e42798767117e0ee43d5838b072a011436c52c588224aee1b28c6b009200cc95a80cd09720ff43c1878b088610a47b752b580d6156c0344ab7956e48928abc1a31dc9447e017911e956f1cd47ff805f1c662adc0029156956f017c8748e3286cb017c719836519a6009c55b8e6121d70fdc872d0eb0f013c2e01d81fd1e152ade02f8e33156e0a1495d4ab780be38cc55b8e7903fa43941b28cd304920aca55bc05f1c6616cc2e48e7f1d020f846a2803b051215bc55b8fe0a1cb1d0c7ff805f1c660d948728cd293fb096494547ffa0d60a243ff436593fa39841b292b39d8a49421b2c3651a8a017c3e58e3293fb017c71983651a8a27f483591db87be39fa4fec03b128f476c37b4401822a050c1c780d30801208e3d487ffa3420aca38fc3e91ce510060be913f20790d961b288231b1d0d9602f8e3313fa3754200810906ca125409b8e6b0ffe00dc069838f030a1c7c7c887490f0a4b1c0418243128d208e02f8e3313fa3754200810906ca125402a838f256639ac06981850e361c343268e73097e3c7c0718822a56727f46ea805f1c6611743ff80370106090c19a83e1258e1e0439a8ebb256927f6200810900be38cc09c81331cd61ffc6c78037089e02740418243066a4a9438987110e761d743c28ebb256639fc74085b707ee3982200c4011baa4b2c02f8f79006e4b12200d2c900be38cc02a8e0f080207d406989fca5971ffc964c03701014b1e7a18e60a5670e449594ebb8ade3aea4a3c05f1c660adc15a81fd050e39e42d98e7e86cb0f8473083651cd64b1c01b808102124b246ea80d3128d4b2608481331b1e113c04e833501f6449e388878507ed251e02f8e331cc20e3c25981851f221e144a3436580be38cc96380370106020408482431ef204dc6ea8d8f01a60e3c014833506ca1c6c3a18185224e129c1438e7320370fa473f4365813a1c043ac80af06ca104480d52c780be4b162008e331c1e07d402a80d913fb20941958862937b1e0c7c4494787fa3982453c03d114d1ffe735840100be38cc70781f500aa106c06c8415128e26f4195c32b01ce0c2c11244019c1e27f42008e610ffe017c719802b03ea) (ReplayFast.packedGroup 6 0x4fe60a6918ea7ef0cbc07253f5a7be1eec7be536f8a2a4dba305d0f30c76182c0e84f8b9ffe3e2a9f9c4c308094fc631486250ac54fbe16e82e103954fb60fd91b487470e8c169539785ba4e5a79ac6e5209105ee03c8fff0f021b9c7628f35207a05ec1fa53eb8ece1b9a9f4c2571e594f9e19a920f001e03d29f2c65707260da29f1c217006a4c6a9f0c3a70b96419a9efc65726c54f762da82d0a7b712941f953d98caa4d8a3ecc7d91eed4f5e30b8f3e87b30f649eac79708d14f4e10c80351f514f4602783be95ff19ec7f04afd95fe2bf418853cf899611d2849c03b21254f3631385a6a797112423153c78ace4f1a9e4c4c508094f1e32b8f64a78b1cd411d53c38f023c949b1429380761b9c3758ec51e560234047829300b114969e1819e85330a6429253c3817e066a9e0c5cf27714efe1e888daa77b19e436253bb85221f563ea8078a773133c20253b780f21bbc373873b1d8a4e4a9dac3c708094e4e9c9808e9f530f147d450c19d8641ba18cc13121810a4e05c837105260c629d9c335023208f485d461f8c3e18842cb53b1871206129d7c11300ed4eb6089915b21754eae25193508167003c0d080b2a5b3127496c53a980923b2a9d3c33504794e9633c86c2a74704d408153a183364e7e1bb8764a73b04d4990539b825a19547ab4de7827e055c6ca90411d0d02ae05580588adb3a246f3912b18f9114e2b684530ea14e660f4852c877700241dd4efb9df649fa22dc09f013a116a9cbc31d06213b2e01a8ecaa7174e2c81a53958ca23eca9c9c00b23054e4606c8117015d3aee19a8ebaa71f13342ea538d8ace16629c5c01902ae04cc08053898c0246cc87e5387850e15bc0d1906ca70b197c08e8466a707055c90b53818f061802984c61705d911ce85482ed0c2a11ca06fc03501be4c229bfc37907553ec608780d305d23ec29bec767259d1c2e2b391948c9b043c326870b2685453e386914ea6f73b947c69360a6f3159c3b953778d7e0eba9bac74926c14dce1c7937181ae4cd28f7c2610cbe47ba3a3cf910e8d3d461be86888ef704dc0438f5108ed116e22d877aa6df09fc2d34f5184863d429b6c1a326d70ba40da528b84c24a2a7d9c56b1f654da61c793608f8b0a1c99545718ae21f129b3c26126cb197c9b1c5670aed4186130865f025241829b0c287048e0ad2055c0ab0d9518c63e287b10c614d3639d8767269a08ea9afc44f245545ee183917aa6bb1124947535b850e225a323c4490c8d4d6622a90c4a6af0b7417081d09c9312cc7245355806609dc041535385ba0b842f285f70a1207427a4c30b05f20392368c517264d0a0e1e48f4885030a0414186d0a6a310a4999534f8ace456a9a6c00b21f93f961308fe4a687051c9a1534b8ad6094483f53498f0e1f349935347889e04749475345894e3d52995c24726554c9e2b79326a687043c7db534184c23fca99fc6570aed3b5e1258ed6a67b0a1c2cd51ef8ace47ba3afc75f0f854cee00780b4814302fc0508100a6734b4c3c89286a66f04dc23b533582420612986c247021e0cd475d8fd926194cce0a38455091942b622a90ad25ad4cc6943865f1ebd4cbe7928742a65b043c947532b871e043c19a82b5047a1d02994cf9f1dc94c9e1438598a64b04940c15323809200d47ac50f1803243c2990c1570205421e0ab81350202040c00e80a3263e0cf43b29086a63f0a6c0af809684430e8411082d49bf312642588df8a63b04b46f6531b879201b20b3c1a302cd4c6661392d718f54c5e224856f0ea14c5600480aca627170493e5311807a413a987c44f0892367a986c455028e03e2985c2e305be0412754c4a7097a3aa2984c21b00d14c1e3c083fa888f18bc22353058c2a0bb2981c73d0f110a9630b82a4a603177c2f7850ea3af18a48eb4add8a2e19ec56e52ff8cf6243a97ec3c922a54a5e969877e86cf094c1b35039823a40e2860c26b252d0e6618a8398a12300bc8604111822242425dbc291176d0e5612383948ef311543bc46678226199a554c26915514aae0219072a18f092486341a984de06a276fc3c71dbd4a8600992aa9f2709ac7c951d38b82474a850c26f21411fde12587f69dc30f1c7705295806a4a82828c53525293d0608b90508c6314d431846b18d623c8a48ac62b1e81244e2b7823e919f244c467869b12294bde02783c31da106a611185c1006a14140e690e1039e069c0d485870cd24bf400f92f6a5fb0f1429790f30abd4bde97b806ea5f704d423a52f9831a485a97bcf230ac94bd61bc82a6a5e7087403852f1827e041a977c6cf0ded3c6601a8f189e270f1c03985cd04463c4c202415982b20e6c0cd52ed8e76483a975c7090f114ba686980aca0bb4ba4035905d00d94ba6026804b1d861f7403852e780121c6c38080aea323128c8c84ed1806a3b42972c63b0bc2182c2978560a5c70cbc31d52e18a2e241a96fc4b921154936920924d25ad48c614492308fa71f4c3bf519d8efe3b143c08735050a46743d452dda45646fa96dc7250e6d409601d9024a5b3112423352d7821619328bccf4f0dca1c248bc52d58c1a18da969c3b323294b467958783243d4b3e01e90fca4df1b9c3b390fc88cb11943cb926e9f7f46e47df52cd83f600ac7b652cb83ea4b1e01d802b258a016a8f4d1e91fe94b1636d8ec50f514aee2658404928f)) (q (ReplayFast.packedGroup 6 0x36d42a98fbd8ed64e027bfcf2d000247e27b7c25104ae32c255fccd104d2383252cccd11ba61b64738499589de265213dc42900fa4fac88640bf8be219ba04ac049044602540198069017e4c7c065cec3052e01fa05fc095006602fc1218082817f088c0248095006601a40668fa9243a032c70780451caa375405f856f034609fc11d87370e061dac13d8a558062048452a427b801243f47b740cb812a0fac02480331dbe088c7d48fbd00d24b0406580cd018609ec2b382231c16374425c93f507e639dc3c085cb0e6a4ffc05f427b8ace088c0198fa904f64604040810914b2372c9268d8494b30ecc30087810efe1c043b3915b21fa35b4000800914ab0ba4056427b89a6106c300878104f6372c9988e4e84f70ecc13d85cb0a9e155c9118e091d3610a452c8abe84f7127c2148ac08187030c21940cb8ace381c72683b305d20fac6e68e5d094642b46c3918109a6106c72d841514a9025602480950ace032c1f583e107ce09ec6588ccb199e33241d986010f021dfc39a915b1942055c04b82671efd09ee04a825704f51d7e815875f1ad940ae08993ad00fa0ecc377873b26b91d7e0b393030c0109ee06580950ae64ccc13d83e10ebe0fac9e3816d1ced1d7e9e38e6484f7088c1d385cb04f5032e04a80cb1962094404a80cb0ebd25be1f38cc88ebf32ac658812105d225bc2e58cd727be1d7c9f2496f87d632c41748cab02420f8466584b901ae4ccc667896f078a0fcc66487810efe10a43808767262a0ee24b7ccb105d2088c03892c114a5032e1f080952666032c4b78e069bb3068c489496f87c2373406b8269023e01f437587030dce1d9c17480ad00120fac72e90fd127b0f9c72640cba6664fa404ad333012a0fac1f080cb1cc2383c6698e73053709940b6c12b00fa3ffc3c0860081970fac11185c10536032c0b68ca11962333c1d1c455022a0cd4177c1a30ade0934177416d8446170414d80cb07c20fac129816d1c0e39746c381a30ade04ac22a833505df4aa47e0429b80924c7c761829705dd05b6024931f266605b413f82971d86032c129812b00fa1bbc39d93b302ce35b20b6c5c104460b4c1d082eb0b820124111809705a20b4c9f08243031204ac03e896f1ffe0ba43c08f7d1c2502561f080951cc237540cb8cd282cb0ba40dc40958b820124999822302ca3ea403480bf052e05b46588cab0ade025417d812105d209341f5829a812b01241f0816d1996088c0b285c100d202fc7d4933307d60254815416d84461704024816500d202fc13f93331bb2065c6d682530ade04ac85a409581ca05b427380bd012a439c2c24165874615bc1f08ccb195632c42e0933302ca0bec17c812105d209341f583e70537332465580d70446333c2198429053609fc83f87370e061daca0980ac85370a6c05f82d3272e24f21d1d333074637629aec1671c0937662e0804907c2088c6e68e07049e047c06b807d0dde1bb439d8f9102ce09fc04b82d307d604fc1c48e5d094606021d1c5c12666088c0b282fb05f2065c6d68253025601f43778fff0e761e040b38f7d04fe0e8c6ec5333805a00c46584165804a0fac1f3902b09ce05940b6c16d199e32ac6648ca10ade4b0e1d990ac82db065c6e88dad1b96359c2b7824f07664eb20b2c01b00320fac11185c1053601242c28765012a041c96182d302da0592815c3eb2056333c65881a305d209340dc87270f0e1802815c1971b5a093c0d18bb382560ba45d9807c94b310a44e481b114b11e86214814726661154087879f0f421c343b5941301ed0c3e08b935c841f00cc181830f041e0ae40414547842e45548a9804920560a5c2a382eea85309549f354279fb203d2a0dc79720f92c3e019804907ce0f2404182b900d90a0e02483e70506025a325c049263e055c04b810728364c04325858d057a1612586cb0f161a0c42065c04902ae025c0658072a84b00d49f754238e1a1e7c2475421827a0402961c2230b8202fc0384f7f84fe059a1d6d0a1075a454a6dcd2c100e12fbe0878cae8537012414d809706f60b4a4caca11132a14dc50945539b5e36d488c8db8885b2fb45f7831086633dfc961847085df012404b818b05a5032e14b8223009201a400c85c1078a428498f83eb02ae0254a0d87650be2177c2c58585085a0bc415d855301960cc4177541fa6063df2a0ec3a7099a067a804c429076d161e1278b70875b0f9c1e441ed854a40242c34095812a041a0b6c37b06160be40f6816d075a150c2c287650cd204f408249cfa706055c0ce84d12836041c2ef864b1e1e273c360541b867a041a754c4b31d5112d625a8e9685df179c1774f7f88e23dfc23a495b92ba253c240895a817f012404b82d3017e506619380e4a82f2ac45568537138903e607a80f9001e0f5c11f4447896e111a55dc62f15754f5e9eb81ca842b08541048310a82b04fc84952759d9e4192757c76b0e6d1ac62e085850d6249d227ec5c105a24fec2c584fd0d623abc2b1496b85d225aa6b2cd6507ca353aa09c00921f9504690181e7062127de17489f6a81f0b3ca06c2f928193c8e7918fc9033d503617b82a8a8170c341545409a5321012a03c6591f4150161e58564a8071d942c24ac38cf62b0aa00c37705a54b9620293f109920f7c9729004a7ff09fc83f53fd9f1601da9fdc5c10b11486e22a81512435) (q (ReplayFast.packedGroup 6 0x20d63e69276887b025421e8c451b5a44ac658443da666025441a803d02c210f465580d300b23cac3c18f43199a3e0466b8cab01a60ed407183cb097245444a484bf199d10f6999843d13f120d604a8c63186e065c5fd481b88524b3c33d876d0f46122a3e4c09d066a1b3c39b8dd88a77093429d47af90ea4b044104453876647cc229428f80560a3a3bbc8352582206a397c3b501c618ae1e588248a770cd46ec4337a7b239da147c1fb1dcd080e1d984490eea4b3a0f8c51703f613bc29d9280813f0ba40d180310e0e1bfc393873b0d9606e40da934b1226027c04d84eb09e207c40fc828f066d058610181608c3704bc2a3c65f08d5080e04a80e3076a0f841014453a62e1e4496c43ad8c2a0bc2101c0951c0e0f2c06b82e912720bc4175831d0bbe185417b8945067a25341a4894082c30f846e6409587da05845de809502c20fb45dd83ac812b080c0b0809507da375c0cb89d719a9080e0b083ed07c2398a0b0c16107ce2e44101845307e205841f38095042e00d4024931b21422ee2101c45307e20ecc04a915500920fac0b083e70c36454c10b8035035a01541558ae517524c6c24f86010f021dfc3c1918b0f16080a229c16107c22e62228c5670b321f1c3e487350ed643348c14161812a058499183ad812a45541f38049263e085c01a8ec30a8e0f8498d416182c2025455f809513ae114404a816112d60fc41d68cd288a302540b0845113ae25ba228c62b076625ac0b0809522a6085c8aa81ad00aa0aac4eb8b17162612e41f987810efe1e0c9bc878b0406105e1f58cce84071d9c29883b3076a033423c842908a6114487e80c3076e110c0238519082e1ddc3d7872f09f2080c4e8854f13a52afe4eb8caa92d7058404a8abf12d64bdc4eb8cc8957f058455f862b876a18aa55fc095006a012476f896b93ae332a0b0c161157e0f9c6e5416182c20fc404a896b032e0eb46ea496b92d62afc561c3eb1ba12afe0cb816092d7058412b86010efe1d9c87e849180023cb20b0c16107c224f21c6c38d20ad05860b084908c570f843154647a7de09bc9a9462ba5fa0252248c3e1205505861da809522a605841f083c882c3025401a80491dbe37340b08257214239820b0c4a30ade01240b08097027e3dec2b784290dde1b9c39d87670f1e43f41db84910016165411d416184fe00b408f807d0dde4d34373409587da02540b08bbc8bd33e2c440453d8daa14f214dc1570149058604a83e717220ecc1f08b9902c20fac5d4829b1632487480c938b17722e845a681170c8d0a6e04a816116d200bc1f58ba907ce2e441d9856f049e4eb43ee8b4d210e2e820b0c09507c22da42f485dd16b6058458c921d0a220a6c5cc921d17722d6c253862b05822ec2315cb9916b6129c23c83e71722189c315822323ae172c21484d715862f020b0c09502c20a6e1f58ba882c302541f08b9916d200bc0b0924084f700bc14d409584f60254471c3ed07ce395a394c7290ae91b6652a90d3241d0b0612882c0861f12e406b83f325d62952160c56b09de47b213dc3ed012a0ecc1608cd5243a39fc13d8dd707d640649c58e751cda0c3c6c8427b87da487473f827b0ad60ecc8568d9123024ce473642c187c20fb404a8e111cc6093c1f682c11bae0fac73a86d91cda1f7609690590ebf506c37646d987da0fac73a90871b22199e22a83350ccd0b061f68f4b1ffe1e04920827b87d639d204ac09504f60ae61f38b8c84f701245b283e104f62c540198f5884f72e5413d83eb174909ee1d982df05c609ec5a582b9173a0b045ab864b82ae041a160c3b31e964c5c37342b985be1b649ce8b5684f700c42b7824f2759083e08c815d805e451a065c4d3225d0256024827b263e0254019815d019601a20aec049263e083c3ee409587c205746db827b02ba0ae44b7804904f60fac04a83e7012e04fc0ab8e511b0a093c820409584fe00c413d83eb012a0f9c1e48e510ade093c160875e857300c402483eb199615bc0d1824f025601f4377873b047609fc1f38de7012d057615c815d0c960fac52c8e0a8573057470341878f0e238a0aec09504f60ed41e4864b07d6012455f818702ba025a0c3c517076a012498f83ed052e3b0c29680710572093c505415d809209ec98f815d0fba01c40c392c112d52afe6678a59199525ae095896a8583012498f905d00320fac1f68157012e0a5c76182c100e1192e325809507ce394a325c0950c9638324e7c46d0b151e9e2c084748c970ecc1da87a7009209ec98f83eb012a4ccc6688e791ce20f2482e80190ade093c9d6864b1b190b0615f82c1139d1e9e2b3827b012a4ccc6688abf07ce0fac7388e5f00924c7c1e48e5320ba0ecc00c93ad0c0236343c09383244639a213dc3e104f50a0e01891c284f7025413d8033161e0a0a13dc3e107ce09ec664827b012a332c66883eb14b2333a2a9c7150f4d09ee13d85531b6f0f9c702455384f602541f683b5216a36dc0cb83eb0aa542d6703827b849e09ea6dbc1971b6d3dfe2538f2e94b33ef488c497f9f1601e213dc3e704f602544bf8cd107d6333c6648517076632ac92087810f0e1dfc3e68767221a15bc87a84850b2d25fe13d809507d625fc7bf8dcb0db239424bfc3eb14b1059e2b7897f02cd09ee1f38ccb1b9a02549998e4d07d6397408f827b1cbd40ae1f58e5c8aa7) (ReplayFast.packedGroup 6 0x228e45a88a3069e23ea85ac8b111420d0c45f4f8d82b6041a6f3cee5050e2f067c682b28c970b7c16e8de681d30b7c171864a81172f045da808b01d242b613191a689231244900502b84922c8a032c2872055018603280610045423e25f8892a0f32f240fb8b6aa0833dcc1fe503da3420aba815c28516852f060458b57071e0aac5e082ff05ea0ea45fb858111912f060458b5717820aac17f82f507520e3c43c4bc1978203a60748b1497830924045481f84e642ba074c0e901160aac18082ff103e2cdc14f828516ae0aac17f82f507520e3c445481f806601247ac40e995ea2f045b28bc101160bd418082ab044a07d45ab82f5060603a440f4fef83ea2d921abc35713492f0604582ab05fe0bd41d485f30bca0b7c7838b57071e22bc5fb867517823e2e19a8b4a9ef746741fb481f81b6207a799c0291db707f44534bf785be0b745a8c89f115e0d3c4664b47a3423f9257dc05b1db646d2523c3590692291a574c285248d18ae437853310d5161e1eb8468861f0d3c90740f58bee179417082dd04da00dc086850903a5022e5bc862b16ae03d4045417ba172169a045c08b166d043613680371e65022e187808b028604347c4878124221dfa045c30f0116010c2c38afb02f62d1c5744afb8b0e0c3c7c58afb00f604249854b4785be0b8c985810900f61b9c7628fee8b0f0c3c121904104ae2c04773858681170c3c0458b4720822ba25a3c30f261604247a586ed1f2241e409f92de82f7009c0bd408b861e022c3738afb2616042403b807b004a00bc1218bf71dce2daa57dcb5123fa2d1c77382431ef5022e7628ef9207a0c3c005902b027e022c57d8257230540ae187902b00020bfc181816926160424856807695f70b7c171810716a10c3e1878b15211e2bec0198bf7216a010c5c650b59d8a40f6046813f205741e45a54b4f84da3b9a57dd08f1d8a40ac18790b515f62d3c81e50b5a11e42d4866803b15e9433676282df05c63fba85ac30f15d2424601d88c6a11f1dfc8158f43173905960d1803102c940ae58a830f17822d2a6b5c03317ed2c36762877f1f110c3e17f830301da05a4187484b8062423a423c10b25bd03d65ab862b16f20bfc181902b161a03b40b480f516160c3e0a18335061d03d607a810d108e35ac5734847821a4174595802f27f90c3e16f884a81eb043417f830301da05a407a8243061d03d60a1810d1e961b9c7628ec10122023400480f50462211a83cc2df05c6041a586c62b16ae40ac5869079212142b63768f9125bd424659b8b151776422601682910ade094c3ea507985c60b7c083813f07ca2cdc58a8b8d20ae3d2a586c30105fe0bd41818197161941761378ee6a0af46643735041804e4a4a815c62b16ae40ac5bc4b4f827e2d3a815d21d166e2bd401d91e905be0b8c09f8143020e2d2a7f7d2f101192d3e16f82e3020e2d3a7decec50efe487a799c21927dd3b9e10b94248c5718ac5ab4d6b897235aa315c62b16f1379e1748db7866a2272315c09506060bd407083e715ea034c1f8862a9ad73cbc8224bf785c20b8c83c4bc1826e4c2a5dec03d118f231c7a14bb980524a4a500c41514012ec625c88c297433b047e94b59801a48aa2a3c1290a8d2b9613593de8eb71d6c04d83e7032e33224b5c7dd2055244e0078fee8eb7026c49e456d8f821e1c90f445b9dea11aa229c65907261a8a21ec02f23e90c3e7c5807a83e308b455183b1039d05862b391b0813702541878c37087a05842b6830f013636b4015803d076607c42b7824d08a6373c1c0c3eb16d237420f8c2711ba9061e09b91730032040408283812111026e1878095186e0584187856d087a026c0c381f11ba5061e2b6830f1b59026e6d6802b007a0ecc0c382510136114e042813708a5061e6d680950486061c04d43998f0e0fea04dc02b007a0ecc0d18b5516b2373c174812f0f76197c9b187b90f7a1efc77c86cb0e4a1d6c9a5809b0731061e121802b007a0ecc22d808108a60064082810106660e046ec87650e76061c23a445b848604dc071802b007a0ecc1da859105d21f2406c93f5122635aa229c7c91acd0c3e2b6843d012a0c3c4b5845315ca116a5b4d223260d2b961da8095079a31ac138872f849a21ea229c0d30e5d0c3e0b0843d061e25ac8f2809518ca048c5728c6b0b820fac2298c6695cb0254572496b82c215b4187809523ca25ac22d4b0f896646fa4b5cc650966094432f93c307e5116e04a8c44861f25ac21e856d02c2025422d830f010a2b961388c6a861f02546228137184a027418749f7849a27da4fcc24d10e9116e4b5845d0ada058404a8c4515ee2bcc22d496b81a602543974399836a0e641b447c983461f220b0c1610adb275c21ec96b087a332a239c32108e510f64b5809518c610f44b583b5012a37348b6856c887b25ac04a8c63225625ac21e90a11bd2095c01e80d91e6525ae4b589f9157f02545fd49f9a3ca25ac04a8bf713a700f449f496b832e02544b58c3693a300b49f4496b92d6009c9f48dd492d747ec21e90a11ba51eee7c187bb27b125367de92ce927f46ec80749138b96244c49f4941813a424249cc14725ae1154a11491385e2185c36b82f105d60c7c2af85e105f214ba275c4ab1e5e416222dc267076612e418783f300121e043bf8f2526f21d9c9b1915d0c8643f432e84eb08b5))))) (q (q (q (ReplayFast.packedGroup 6 0x62c07f839b272e08541d384050bc2033402681e703d63f7c137805101dd0cf67589099020b32bc41c40e18412508c19081691d6211cc84c819501c2025410b801d020a04044be88388623094c21c4051a1320b743138311042a01441688243067a39a4653811d08c103be0b485a7213203bc1298563272e014419e456397d62f745f38bd50f762f8a19ec33d18d103be0778ca682d308642b28563039205a41684ad791fa23ac244885292fb25f45f78ca692fb04640928d6892f314142b249778cb2195c735446192ee25f4230897892b333449dd825312b124066c6811d1cd108262988323041104161bd810484130c84984820883d718a40f593970a560e6c02792628623189c1be939684130c84073832105da177410482c925823c640d3939707360392104cad725820c4416882090392240256bcad706220b0c0b4886d03d314dc483416986f218a40f49396820b04140b44ad784123cfc30b890286234b040e282cb12020826960832115ae0824896839b0622466e2ee82eca25b2b5c960821722592b5e56b919a994704ac08a8ca2a84b0c8416e82ed01ce177476181a71e312b5e960839b09ce0c8456b82c905da17749cb81a71e32039a56bc18f03160e6c27392c128460c844ed8629272e07a40d381eb05a2071c011810313c30bb42f180a493b7276c4f08ad6867b497c6a1429786ee0cf2028c051052e025aa11c32106ee0bb42ef833ca83709849585391805210549c8541382123c523edc3f723661f6a54fc3b50a2e10a429680c3153d3c5e22a8f16a13f053424e8449213d4b9e0a6914325ce422aa00c14d21254ffe02191f89d8f3b1c89d46378c6e3c043048584a33b46741fc53fd826e09c42d78f4d2262162a9f6c2870026461a9f3c14d23114f967ff84baa78713bc73453518e1a1cd49f34ebda47e3af411c516f8ade45ba8a7c29125f942762518455028e4d4484e879f0012453a9ddc3351b192b5619a8d6c950f4eec6e94a5b94b60d0c54347058f263c9438249dd80564fb24edcad513b614cc4ee4ad58a7214dc56a53bb9baa13bc6d6437f8a260dfca004225860a0bdc11250ff804e454275fd10b1d7e27ea7ebd0ff20f92e8604e844f00523f5a37fcba10dfd45e60919178a77305dc8d983fca76f053484553af813a0454057539d88160412188c2dd063e0c429c6c043270d41ee1d9803d20f54e1e89d91c9248114f629e876e9dd300ac774534583ea07f47065053828e414a975c69525d54c4e1d9915aa62305d49a24df9896637e287ac3b321e92abe2608aaea2af09148ab4bd79e0e03d2206c26f26250316062840c96bf022c5af48358c962f5a0bcc12102f10d4601483508dc74c4428b88350edd1b5636a86e29faf10547eb915927213f5e2558fd6a4c300a425580d924c14e063bf8600961f2c3c77752a58fda124a915c3c12549452e7628751001a44ea829d2d7094e042c069914a82370ecc91541118236050c82986e723ce00040018110a6ff00043d453498a2e4d241fb50bd805642f29bcc71702a548ee0fa923aa6bb07d4932534d87ee46e482450d787ee435c3bf534b83ea229a8bcc029095603648bc53398ace41c48ae52298ace48a2998c2891ecd4c8e03b86ef0e7643e298ec043202143f687e9310a0071bcc8014fe79fce1be2840c25727750c9e0bb87710dfa45f20ccc199064e066a502c3c70b924ee2501c019210110e65018a0d0872281298ac1010ef23622985c2570fb94c1e098815c91cf10544735303805e01e297ec177209649c628b938ca49f10547164a9d9af238bc0a88d30952f493c6584a95952e2a5421d8a9c803b006400e806c8037007c00d806c95c7333c6648cd70ace125c22483b30caa10548ec48cfa4e201121c2c415199906761bc838503391ede46787b725fa1a5457152fd8d1e2a32571c69b15c54bae3478693150d4aa615f832526fd49de6648043192149c613482631bf549ae0228cbb04ba32c281ec285207a1ea2845c4a3211545060919140a12b054484a8ebf231d234620a841b11a11d7e904812d0ebd493601e92cf21fb1dc4372900e9e3b112424f922c9e2f00b478e8f17275d427687e909d2321485e3c18f2b24d548461c787e0a3fb127c1fa91b32085443e334910e815700a405551f584c60a149db51f3811e47b6000812300123f0a8b0c4b922c147a69808584a2f310548bc4b0f9d8a2c3a8ebc74905690a4e3738ec520d60a4a830c15b242d417e263905e8eaf12cc7a187810f263c948304327864e039a271c335047a1d5c1b141e583ca138c29551c38286463a382c7050af146fe1229386a13f10a484f87da8c63188426d8630a377097c1328dfaa36b49c47764cafa36a4c7465751b58246047c6764fdd8cd2492a38ac7150e7a3f728d8c08b17293f4e12b91aa94db0fdc3c08fff0c9612ee12b8fcc846329b411884ba81ef1c3407b485f813a068c367870f1fa5192e5da808b257a2c547c58b7910be2bd47d58f0702662d943258b4a9f1746c416f912304e204cc7c5887690bf015418082f505ba0aac7838b65044a07d4174885ea3633c1c1268b64a3430014772519987d22eea7c6c2df05c63e328aac26f043214140e6515383fa3db28a3d1c922f944be1fb91c920d544ae1248b84a1a704d498550cd87ee1e0439a824520c942e601480d91e79) (ReplayFast.packedGroup 6 0x3b1414487e91dda024415a84f306da2d64243863d0c8a1fca1a9c5670c3e3b1414487e91dda024415a84f30c820db45ac84870c7a1fca1a6c03526ad0d1e26d823b8f621eb427c416182de2e545bc823b02c23fbc57a41618c962eec18985b509ce0582189caf500523cb458a42b187220ad211dc16f05622dfc32585730ba614c411d85f30bca0d1c1ab834d170219d432f8312869b2dfc3258573011604e413c42b1847605bc2f985e505ba2e54045864b0ae6174c2988353056206b41ab827d027219d4230831308e61aec35f818f05d226ac4d4844112610c4e230834d062626e21abc2df05ba26444c78343069e264c1a6831285632eec084864b0116159c1ab8287162a15cc2f985e5027219d423082b10e863c949a0857516de139c2da43578c9601ec37787c10e9215dc1bd82b686a714c41a3c2df05ba0d1c3b186bb06260d5c1a7835312a10d5e16f82dd134a0d7c4a9434785be0b742db834706ad16de16f82dd12a20d0c4a9447f80860dbe1448822869b1aec35789b886271a3417f82f505be0b7435686b70d7e0ea44f389b1135a27944ec834d0626255c3ef81890fde0dbc4c1447385be0b744d3834f135d118616f82dd1f4a0dee16f82dd06920d644d2423b82de0c0417f82f50baa15cc3258bd916fe2f6c1508287075611820b7c5f70bca0c0417a847f047605bc1bd85730b5e16b42d5864b0d0e3c1c1158b7f0c722f4c3138b6d07ca14ac5e1904d0dba1c8c31589dc86f705bc23f85e506020bd41bd88350d0e16ec2db822b0c722fc45f08b8703fa18bc43744618722266221cc1fb09de2bea1bdc47f05ea17941bd85b90c7205bc11d85f70be60c045eb866f0452142c21c847309de11845ba865710e111ce16f82dd114a22dc1a7890488c30b7c16e8539117622ac1a7891088730b745f48e0d0cae21c445681b112090dee23f8bad02de2bd411d816f08fe2de417a8301045607f42fb85e506f600dc2da8f5909ce00e476b80291db10dee285923310d105be0b788d302de08ec23f88bd06f611840b788bd106a17dc23f8301047635ac29585e505ea2dfc5e985b9169e18e42858b6d09de10e2230c835011640642398b4f170215ac32f846088e720d45d683f7246646bc3c0443991fe21fc48182c70a6e21421bdc8bd106a35ac2fb85f30bca2df45e48bc30b722d3c0458bcf0a162dac80c84ef178a19b432c890482df08ec6b5847f08e6022421c883d0ae6192c5e98bc306f605bc0218822907b00cc142808905560c0417f829f10e61eec42182768f77208c01c8f58887316b42db85e5055617cc17f82f5075619bc21c8bbe88e70fb459b423b87da2cdc23983ed07be1eec5ca82850c9615ac8fa800500023bac11d47bb963a2c2c7bd864a88e70f7c41e87bb16fe11cc58847bb87be22f441a85b90f7623f65368b94907b0f7c45e8b790b7220f441a87bb8f762c7241ec3df106a15ac23f82f50bca16e431c83df106a29b45e98aa9107a2db247dd30316c923e601691f491e300d49a948e99dae1ee43e18ec51f2a4dfc93f48d38b762de245ec5730b5e22d63258b7e91671d0c435c73520fd216e3258b9482df15cc32582e105ba07bc0fb8b6d006a05bc0e5485190de21ac2998868908707bc9a9483d97b620d42f985e505be0b7477382c90cde195c3178a6114ea0d0c54847bb8ad62c9c25b83f30f023c9499f46878c962be42d68b008c4f4d1418082ff05ea0c0c57e81f715d916d601b935688ff11fc2da83ed16f22cdc2d485b31ef620d230bc0d9269915965c68bbf16962e941d9856b094a158e22a91c688ff16cc5ca4473a3562bc2230c3b30aee1ee496987511706113c7c68b48887f22b41a188bc88730e445fb437b850a2cf2079c7350346462c36680f3241d0cf647c88fb0d1e23f20f4c1e91215073e6e181cf1b810bb6125825719750b2e09f821485770df434340ff806a03fa108c37b06f20852082c2170209071e1bc920281ff082c07f4105806a3f7c036405195be0c8488d82bb038e508c45d832100a2041418283a9032a508c21f88b4838f08441a9832100a2041418283a9032a23ec0e382bba15223a4108942321520d4c459421191a601440828321060a0ea40c781952152084441e42158092025a108c2111075062e18d81d70409041608280512152062c1d78195031e20ec879925c842310fc421418b86420b740c583091eb603920e7c49d093236fa082c321020a073a104c49f1ea907ae24c919c83cf0a1499541cf8212062c1bd94230206042423992c12592328a0e3c43f122106f656b81bd10b611fc42841bd8902120c478418b8642466c9cb40a584a64eca033c37903ce4e5a031c32113c1014619080e703160c8417685e3014a185c02892c100ce018c072839b284a06f4011418b86420394a11818b031e040a0b4c1250232359a082c19501c903fe0d381ce80a3014479f40ef8ace4202028c0510c2e0b2c164832125823f7c76880e680a3014496040e184221592028cf3f0c1e082407081691d62426402881950209014679f85dd0c1e0b74190816901c2082419e839b042a014400e80e680a30b74a1182091e7e177430780e102d20cf40c5839b272e0854758909901fe014407782bb12022562077c1a705a2071c011405185ba508c79f85dd0c2e18543078eb1215208240708169067a)) (q (ReplayFast.packedGroup 6 0x19412185f70bca0b8416e850903a600dc0b7c257162903a603282431dce0b7c2b985af0c960db45ec8bd301d22f0c1e88bd906020bfc1f38b3d05524ae2074c56f076a145c1e6823080cb0194161864b01d202541b682b906260b5c0b785cd0b8e173c5f08bf10dc60fac5ef416f86260b5c0b783010bee14bc11480650586192c0748095057220d42e0826f17a60f34764422980ca0b0c32580e9012a0db415c816f0bee0c0417a83130a5e0b5c23f85cd0b8e0d7c5f0822916e207ec28b8461132e277c164847288ff0194161864b01d202541b682b9106a17042e28bd317b61b8c1f58bd086bf17cc2f285c70b9e19ba16bc2c30c9601945e185c717990b0e03282c30b9a172c074809505720c4c5c6809b172a0b5c9c583eb0ac90c4e1f380e885af0c4c5ca42c381d20f842b9816f01d2019416182bd07ce14a404a82b90bee17cc2f282ff0a122e541e6831307d609b4345818b15562a942ca8a2c858715cc03280e9012a05bc2f985e505be0b7416185d1172a0c4c0459083074e19d44f742c387c203a615c806502de17dc2f985e505fe0bd4074835f0b9a171c2e785290d0a18e416b8ee70a1601145df818b1422285450985950d2a27ac16189fe85af0d7c0b780650b9a14a41ed82f50bca173c31c82ff0be61a142e382b9057a0b2416b8b4117e22f845e685170522289c5208695147d0b5e15c82d705222cda16bc065058e0b2415e835f01d205bc2e6852905fe17cc2e786850b8e0b5c2fb85e50a16062c17a85e50c7226745128a3b147a28e434a853717d10d7e1af8b94888309fc3ec40e981d20ae457a8b1521b22cda074c35f00ca03a42e68b9481d301940b785f70be6179418082ff05ea14a45ca8af5175a171c2e789d70a122ed43428639177e08a45b28995138607ec16484030cde03a2216cf0716d90db657c85c716010d7e032835f06da2f5c21685cb15ea2cdc5d692cd16c910b65eb864b0ae617cc2f282dd0cde2efc5b286571f4d0d7e1af836d94da2c521afc06505722d3c1af85cb0c964fd45df435f9ad62eb4325923322ba1ee43b38b37069b05dc5c642d7806a191a15cc16f177503a64da8ff10d221a6c34e8ad080cb03a41f08064831748cc5d641619eba11aa032cb7906020bfc0b782a701d217cc2f282f506060d7c0c5853100ca058415c842d0b861a1431c847f17e50ae6074818b07b60b5c4308b8c82c305bc074816106be062c15c83db05ae0194298830105fe0a9c2b98441069a00cc1b687bb26a641e21b6c51711290d362b985310bee17942848b8d069a145c1b644418ae614c418082ff054e11041a684e709f223a459244f980664d4a220c5730a6217dc2f2850b16e607dc277899c85af03a41af82b907b6062c0b0830105fe05bc1538b3b00ca05bc5a18517133e27b40fb8b2b069a139c2bf8b4124e245a43e342b986be062c298816106020bfc0b782a701d217cc2f282f5088213e45a08ae70b8607f43428639168a0b5c4d182b91342100c349899a89f3062c0b0830105fe05bc15384f903fa0b5c42e44f988820d7c0c5853106020bfc0b782a701d217cc2f282f5160a2c0414485c30d0a18e4584847f8572100c44988990d26226a220c18b02de110459b8af503fa00ec1b78b2500ca3d4a220c18b0a6205bc2b9816106020bfc15385f70bca110428485b4888314c40b78627166e11042778b7324a60dba220c16f0ae614c42f285f70a16189c032899c86bf2cdc074816f060217dc29785290b7e150428a816106be35ac1a6836d17da0a14591905516e10db60b78bbb0512159c2cc87c71ffe23ec58a435f95ea0bfc0b780e90a5217242df816106020a9c1b6418b82c203a40b7830105fe0bd4181818b06be17242e18be5167e2bf45f0828920d600ec41186f50df6189c7ff8f250e920ad47bb8b1f0b6a139c2bd834920e50d7e0c5816f01d20d7c201844106020bfc15385e505ea0c0c2df8be5167e2bf431c8be905ae00ec2b7889311321a4c7f0444181d2062c0b0816f166e0c0417f82a715ea0db65dd803b05120dbc1b682b503ea41ac37a86fb1ffe3c943e68f7708822dd45b8839727b21fa45a98b6f0d2e132c44944418882159c3f4847f164e3f6c2da447f8d224d8a220c39117e10db601d87d70e810d7e0b782ff06020a9c16b888c831703a41ed818b06da0d7a1bdc5e505ea18ea1b6c16f05ae0bfc0748301054e0f1c446435f82de2f9459f8bc91c1a455c39d86fb1ddd062e074805502c205bc01a834d27de15fc9a981ad06020bfc15385f30bca0bd416f82dd0b9215341d5866f03160d7c50c8a1f069e28aa1afc2df05ba0d7c50e834314410d7e16f82dd06b20d2450b418b83160ab4230418b85fe17cc34282df05ba062c5278a93069e29a20c5c35f119a0b7c16e818b149a0d3c533418b8bfa062c34787310fce18721afc2df05ba269c4d7834f13710b5e0328b8905222cc215cca2f13d228c42bf8533145905860b780e907b607bc5bc8bbb166e11fc5c640e9972a05bc074864b0ae6174c2ad830105fe0a845bc8bbb050e2232074c16f16f22e5432585730baa1a340b08bbb01d2192c16b92511d8a1e7415c8d6b07ee1e043c38fff1e4a1d247e6936306a62c2a15ccb371dde2e32074c64b01160fac5d280e91696180422a877f02360ae21abc5670f721e7430f87c30e96) (ReplayFast.packedGroup 6 0xa1c698485187220e4c6dd484f85f23c12421ce29107b09246644835a376208e65d82591961206e28b8cd48fff39ec1488d428fdf087c70847e781ea46c23efc70d0e6a50a23ebc0271e791eee00781b48f63068c0fa907a8f5b07f420c47a1a216457c821479d894e1e161fc877f0bc73b141488090817f178c05f477d8836103a3b1c2e322711cc67c893708de7035ca0a46e380860534046913f1f6d1af625187a08a034acc77742e385c6028c28046bb8a0a334235bc0350a0a15f435b94090d3a00d428283d08d6f1a7401a850507fe0f42359c6290c4a505a357c6b305e91ab671a82851a8d1a762be88da8d2f112481f4687a59e3cd43b8436f84c60dbc14480011df51a167638f4a8ceb03d45ab4321825632aa10dc21b006a01c400d83210395150e2a18aa28c1b0ddc1d542c5864a0b141d543a9831e3e8a1b5c325058a0ea218ac60d05e9081e0f2802283af0dac0eb8315040d19b673593c31c11191e1c8824726f519161ee83db1ca1190604e91488c772b24565869b150518ae797911e8c4f4e942cb461f84c63cb230ec7c72051183e76285670ea2003477645fd833614942fccf3901cd17de1e385bf080917ce1428efe8bdb18bc25084448bcb2b44569869b151117462d7858a8b77044c0968d888b6f00b487545b5876a145c5518ada8b5b15ac12885748b2b22cc1594225844a401a0b3c24502cd164e0fa802b083115ee18282f7045515961278bb68ac30e4412c82b48ab719ec814859d07ae1454245842527a1154622491d88a9b00ac76e40f3806203ca2a0c4990892119229bc29104a2459a082c217020a006c9eb80708a53159c12b82910faa00140008eeb2305142e2b38aa88a13098c8ae87b90f863b147ca8eed000249fa037c04f078a01ba27cc1f50ffd11fe959918e81ef27ec0a88455013a03dc37a44738a2e059e143816688a3145c143845088c300d421ac21d1f5110b62de910488432f048ab4419807648e43798eec88130fdc1bdc78106db1cd48ab435785121ee43e187c106ae1e743a587870fd20ad434b83f886bf1bbc39d915681830304072434d8ad609547f94313807624fa181d0f90e6e1dac0bb43018f9a40a217fc249234243a217ac3290c710b8630790ee8193032492242df881210ba16ecf090b150b5e01982c984463ea2161c42907ae127c16187a30916164c30091b3076d0b0e3c2860082e7128440d40f5858605cc58a80f505920ba45b2417382e623f2164c2c921a62d2c16f82dd1b6d0b260b98b950586022c57a85e505ea17e418182df05ba2e7420c82c901ce17fc20a80d9162a24ec4a180f527160ba456a42c9811605cc5ca8b9d15ea498459b41bd874e417a0b9c5f305fe17e418182c90996434c1ef83e107ba10d43458173037a2e92164cb9d01162bd42f282f50bf20c0c21080e7082a036441342c385862c5412985730c962e541ee8ba501162bd41648b4b1d7e0f8459b42c985862c542b9864b172a0f745d290d30fba2e72161cf8b16f10ae62b7877c831709c42c441718ace1df207ac0f516f1022e045859116f20254032830105fe17b40b8818b25ee085c16183c7200a0aa4164418b83162c545bc8171012a2cdc045859100ca0c0417f85ed16ca0aa415c83c704460f6c80282c9880a0b4c35e837a857343e439b876b175a0f6c1a6418b82e22de404a8b370116164403285f70bca0c0417f82dd169e48746b5851116ca2ed429782a905d20a4450d818b078e088c2b0417196f201942f985e505ba46c45ca864b0ae623f458a8b4f00663de45b28b9d0cbe19d41748a5c811746640458171057223f458a42b996f248740198d6b1ef220d45ca8ba5171a2e741d98499089204bc32f856b1f0905c61ef8bba8117022c15c817117a20f6c5e3417182e246c2161cb7920ba085c478417185860ae41818b79012a0bfc0b88b37171a05341e1884e85870ae45af83db16b90ae65ab8ba5231a2de404a8b3685431c0c118c09d272108a601d901083a7145c0b3416f8cf624e2086c8130ee503ce04e8251034641dc07986cf0dea1cdc04680f1241d03a6121906480cb03a4032810d04522e1a086c0e9021a01945c285730b7e22d2032c065048a074c2b9864b02de043470685bf16d9074e032824b02de01941228b7082df01940b785731e0e192c0e985bf04922c720e9c10d01d201948958b1e82df01940b78075046105be150816f00ca090c17082dd0586154415c81d28587019412182e105ba072c15cc03704962c8a0b7c0e900ca090c18082f5045605ba150c065048600d49f7821d021a03a40328243225642bc58f410d80ca043412480e916f108c6131902a821b14c40868231057203a4032824306020bd41258b1105422d8215cc0e900ca090c18082f516e22c8c150c16f215e08aa118c10d046203a45888f0716c108c608682310b5a0a8459283db07c22c6c4308b0a854314c417a85e50b8618e417f85ad01d201941218301054242bc1158f0716e62dd431382870c5e2682118c5730c9610b458e410d849a0192074c10d01d2171c032822904a62c8a114c25500c905be2fb85e505ba14240e6410d93ae2d94086825100c9043607485c7008903a603280e9021a15cc325824d16d9043641a80e900ca099c5b240e980ca03a42e0810d02de20d2074c2290b5e14a40744229906a))) (q (q (ReplayFast.packedGroup 6 0x27a61f48e2e9323266c00a83ed1a7e46344c849b18f121c849b8499b802a266c00a8f430f0e1d244da89e50f021c04094924f1361279e17480b093cb3d0c3c4872109664dca4ecce750d7a36424dacdfb26d238424d8c2e901ae02c24d4c37b1f11266e1dc8f88932b4e1c1f48cea93230fa47334939977a3112480c37b07f10da612c82e90cb20da22a2c9011a8d0ee63c087351cda38b48ab8e08802b00546e54169819a111a0aec25d0766455c8df873b1df21e1c3dc83f908be4d8a00ac99502ba05a400a8c37012a345c49c8dd727ca010c37a87690f02463c1dc854507e924e604a85291a2d1ca6154830b00a24a52378cdf91be5005600a81691b7600b44c84169802a32aa0aec015132a05746558b5b186e375437887291bae094c49c90e10cfe198c3d581090ec605a249cc2531b9e04c403d8fff0f02266a394c0951a2e4ffc6e981a91b9e04c412990c322f91bc66dd85b7195518c63c082ff9ffe1cd417f45a5848e0a1c2b790ce86430e4446440ff842e025413785c10a0a474c16880ff1da5057600a8cab1b5a0c84378815c8a8b12042d2444b849a41921c0d2a31b710b668328f9f26c5074e14881d2802b112c00a8381132a372c4eb83b3186e460490e8d671baa345c02180f31b5900566e5844b135200544f291811ace0cd49558dba802b112c4d48fab021246046b3803307020b6468b80151ba9147691790dc802b010c1d9808304863c1c1f4851d034600c404e80150d9e1c4437b8f210fa2370a28ecdab1b6a13c614280fc85b3112c4d4803301060e043948d1505b237240218544889b059449c81b48897372c22689a9089627946e7803322e237545aa8591010609b46d681b9243d11364d4844b13ca372c0199171089a37544da8dd6889b26846f8444b8896279422689e71b7911366dd89d90897372c6dd851d13ca010c4d48033010615cc22582d90a8a3722225c38113d226c46e041b985d200c40d1825507661e043bf8723231606e43b381b5089a112c2788631244126d68be8f2706992686959917c91e31ad43e847f3894a41042b040fd866a11540a891130dea1c3439a89b501f9053e123856f0512233439d8ef90e6a1bec3a987410f8e4624776911308b20ad4279859b029e18f41c887f28e532ba41c08d210e5223c44d08d1e8e5334841fb87810e6a00cc46691571ace344c1398316836f004c1ea8729036d27664ec89e993be27924f3cf7b1bc11f4e4c987808a3b27946e583e90a3a1f4c1fd8f5507e927961c08d1693c31e043bf87351d8a3b940058eec93bf3ef43e849b1936237724ecc3811a3a3dec6f749b9872a113c950800f20d926d60078238936334742808df0870326541c08095186d26bea13920e935b15b41a649aba31648921c0c3ed070126a64ca8c36934b112424c8466933f4a849a34381933e26546e58dd7186e00cc1d9838122e63eac6b38109013a4d6456149a3849611421c0cdcf0ace0ecc1c042cb84fe0b2a4cfc995134a372c4d18fab021246046b383b31bae267c04e935907d6370a4cfc99f1199269e1568362934b372c4d28f071ba926966eb89a51b7615bc1d983f716d21e0439a915707d636d24d2cdc1081236ca4d1cc35188230fc78383f706f630ca4d0c2870ace0fdc91b87811e4a1cd47da9362933f1cec8d647b58b7a432238ac7950c531c0c05846218ade113c19a871505710b666e38f071b55016e015803d07661dfc16c877f00b61d9c31092808a3b47f46f544df8c524f321b8c24f235507e608a80f681770934100405b805600f41d987810efe1e0c76287671e563b348c79281240e016c0ee8371017607e43a787550e2e1ed428e84df0ee6488c2278152933b09340b2499b87f616961f48dd0847700f43bf878304763cac1f485a50c92016c0f782cf0d4e0aea4ccc0292345136e14890b8847700f47628767011e4dbc94040b9805202e20e0c4db047607024cbcfc11fb223324cac9d31b95264e792834c932343ac65546cb80563b6a2bcd2d11dd115161218200884346e41fd430f82624032145c65f1f0e15da0dcc56b03463c9439187350af20c3c0dc4201852245d205cc03b0efe1e0c7628f2b011e023491c9049051a0a2c05c820085b70a1c0fa824508410b6616c82db0d9507860f08545136d263e381933a9307134c47b497d94fa29e421d8a76816f10542a040b1816e000c0584959a3924f9a18fd0131f010a961c183e90e99071618f81c50549255e42792f492a70e1ca084951a82e3c0c5534943954e26dca0b493b8766112481649398a6a4882498c1f71889244604a8e28920b0494135807a92074c5c66649018d5a3b3247fd147243d0bee17d8fc48d471e9435148fd889246fa47dc3351af923c61308dd491d3094c1268cb891a70a1c1488d3484570bec185822a919f197c66648bb806222ea466c2471d7506f62dc81bc85730ecc15c48b3822e2e82455c68d116502f601688aa80c702f403146af8c121aba04fc251013d0a4e013829281531c9405447c9849a1f2245ec02d275922ee1328bb2916f00b49cd48b5a7e24012459c3f11d3522b60918fc28eb705d43ad48ab84d64f1a44dc02b1f61226682e9026912b05446b3487f82560454650487385da4ac4719464f919e49aa117c255045d140e327850290e34dd43c3486f866a361a356c6ad0522) (ReplayFast.packedGroup 6 0x72a50cc7d3002a3d0c3c086ab076615ac91187571c5e0fac69841c18f0215ac7928ed71f66092c32d877f0ece1e0439a81c125011f4e35587d313ae28567bd8e2c918f12e49b947d387da34fa355ca19252200543e98a15118e4a447a1877f1d8a3b3413f86ab043a09b49ee48c78086231c6354a15942a010c9c383e91d4928569488e6a8fa70fb46a192911a89032e0658a150fa60052530d1e518a91f4e3e98a6094f3010c4638c6c94c32984534c9a11cd929863e98d3e942b28440658a61002a29a46488a1519a929a600a8cf11426325a530ca6114d229e473c80151cf631a490e8d43161e38c253cc01509663c1c73f8c6b043a35140228b0f1c6609b416882d504fe0e2476687310df129de2598d3114eb0ff4536c7870e924da2534c0151e0e3ab45098d6294c3005401e88c71475032e00a8a6114220fac0658cd5199e11242598a6907f9298650883eb199a032e00a80cb0fa62982534d0f50f012986065801507e212cc78380451305032e51d801507e239a4736809b1cce129c92087810f0e1dfc3e6876714c2319402490970186032a530ce2d0766481c526c2872316121480f4a3b9e0e39aa059c005016528667838e78942300540ae8a110eb526c633c85a68eb70574658801502ba33543ad89a119211d6e25c83f50f021cd41f8875b22ae32ea0b7c3f119aa026c65d415d82ba00540b783e9132226c48c68f890a9a319c3bf8ec5238646046c549b1a31a3e243bf87831d8a3cac8e18d75026e3e747d58c4c93230fa400a8a1909720fd43bf878f147626c49d583ed132128ee2a683ed182128661f480151c1612e41fa877f0ece1e3c96793ab188a46046b649d985e225b24d8c3ed1a81212e63581a32302212c6c7486b90d61f424d4c137020126468c08d06929728ac622494993ca31aa4a2c70d0e6a03e249bcd7920a638ba412cd4120a6341a35fc3ed1a4905be0ae816f126e268449b894b002a15341f886bf09720fe43c0870101ae26a4412809d14a91afe2b9801507e230441e580e3013612e452680d7129231542ea86bf071e25124a5c0150ae647941f888ff26aa31120dcc1b91f1124de00a8e110a9a31b425c918107ea36443c080d7013a10aa412c033104a45cc6834825813646046bc475980564d2a0b7c15d02de010c1b184e39cfe02ec707442b8e0229521b1c15d02de00541b1842b09c6487407183f118d20f2c2e08a1889c7010c05d8dfb161a3bba215c01500aa038c215802b252510ae02a804307e228ec1e584b9231a036c4a484bf1c150d8e00a882506c6487463643639c2238d425c8259071e035c174812126e21c6c38c87010eb23b1452a83632386463c04c833325e236420dcd1c9238505be0b784e3037235141f8842b012a2642215c277085515561c789b107f9138e707816f802a05bc4a58669126e090c13881b9097229a40198a61230201241f58fab021227642718e311ce219346c644e38b7a1614271842911b623bc2aa80c300d1138e6c58e2f05d20e3c14384e294d331a400a85bd01c629361f883cb143128e6253864c926f42bc1f88937147224dc071801507e200ac8a88a691cea026c6a0493781c600545268c5518d216f412280d7126d293600a8a6d005645445268e7494db038c00a8a69897e0fc41e584b901b625224a5c01507e2252c13883af14c20fac527c4d7149d299e1c783931c6d298669889a91a8d293e5278e37097a0e4c4614a4f871e2ec24a5c82507e2252c90e8a399472026c6364a39a43a30424a5c825215e31b4323cc6f18aa068c323482580aa038c00a83f10796035c412416f802a38340b7894b14c209c46228a4f230228e2527c271097e0fac69782a31a4612e41438892929701542de801507e2038c1e580db129505be00a8a4f1a4a0fac622918102dd29868578c44949f00f400a8a3b9476384a526c2db1c5d2906108836a947f00c43e44a3da3c642f251dcff523723e0251cce111bf635b49868e0a82df28e47088d6d1c2605bc7054a39897a129c71348ff9c22026c692470584ce197c094870482bb23fc0ae4a25a7ee22d20aeca2502ba1f4c00a4a3187d238423e9c7d31e8528be50e8014945b02541f58e2e9457349404a8dfa90d70914142886b0de9289e14f85a6944b00540ae8e0f0e13048c174870893cb351404a8e3282bb00540ae8e6b1c12010c9c38e670a6e0fa4736415d82ba382469f80951c5a0fb42048e6c8373153400a415d802a27940ae9091188a31ac29b801515e612cc0dc83f494430ecc224919727f11c26259841501ae3d3c38480b0943b12cc8ce415d802a27945de815d1439287e133936482bb0fc46228c1107da31b404d815d18a9287600a89e514372ef46354a179dde0a245a349ef850e461a4cacc1d1323026c64548ff9322265450b8095243a005464889ef012a487464888ff19a9285e4c88995142e0fb400a83e9177a319c8c68c109433035c4a54a17802a28648f28a1718d928661f8809b18da15347084a17982228568a38f42932b264400a89e5243a025464b8043132a33c4509d1471f1127964c8801513ca0fa47048c652326399a4f2c01507e2266c69f8c650a9a136c711499587da265464b499b813639b24c8c99b13ca2642508c9ef13ff0fb464849efa31a27ae1f48cce93cb00544f289eb13db0fb469849eba31a)) (q (ReplayFast.packedGroup 6 0x6f439e842b021606e41d989310ad624dc9968255066a116422b800507ee1e043bf9351059608f20a0c27f0429001619a825502162ccc5978d3907ee1e043bf8f250e6a4d4411e936322ba08fc0a2814103b6197426e80050bb605e41738754926f05d41da86a8926306f439e842b03720fb42c88b33165e3e2414ac33504aa15ac08587810efe1cd49a8823d047e05140a081db000a0a54173817891ff3ee44234887837a1cf4215817500ea0ed40ae83f70f023c942b98277215e310c355c56b04a23ad20dcc1b90e7910ae39e893108561aac019809513ae020c12188871a5a0cd401882e9126d221e8e188258dea1c3439a89828d5710ac49888870e7a05d41f888250d5626548b68e7e8d571cf421583e90d552096085809d2386459428e86f7190e1dac0bb83e9191510ae04e893104e2487444385310e7a05d407983f1076a0f344cb8825134e275c04d887b135600f47fa80d30dba10ac47f49ab849a31424d3d21d04e2265c4d3916d1a8d269e90e8271132e3042412d21d07da0fa44128c10932f042c04e91c322ca147437b8ec50ed61dfc0bb8f8118da0fa47ee8c88926306f47198f070e7a06f44988dfb00620ba48578243066a24de0bc922492631cf444381bd18aa45b449b83e91c69221e39e888702ea0ed403a89d71421221e39e8175076a01d450881bd1e0e38ca39ec3b5002a0454079813920320fc41da83cb10710ae639e82b88aab07f494541bd876a06f42aa8014908314c415589308aab12e42aa47c987d24a44687938d1b451b4e28b85a4837b03cc80c81bd0da62b4a3d8d019184906f64e981bd01e604e480c83b307ee1e04792877f0ad63ecc8ad86511e6e319a0dec1bd1b1e1ec40798139224a06f45498d6c8f6303cc09c9125037a40646108409185e0fb43e441bd81e606f4369c0371ef106f604e80f3203206f47bc802518d61ec470746bf822a2102323ca911a8906f6079813920320aac0de83eb07da191c5498e111c162b5422a8115132d191e6368c45221e191a0dec09d01e640640de86bf1a4a00c43d88409183d1afe0de809d0766010c3e886f50e6a2b444668e10837b03cc09c81bd1a4a027480c80310f6230420dec3e913f21f447628e0b0efe443c9ed8e1281f71b4c1eb92a681e702dc1da8d8901e600541fb87810efe1c3476292d72386269a079c0b71b1202741d986bf01f615cc4d580951a7e010c08a851d1cce03cc4d0833504aa3824736826d10ee0d0444381bd143126ae05b8d890d7e03ec1d98e2d13563dec22a89a794c234fa07dc033013a39ac90e8f0701063eac7168e090486042417483350062068c4fc8d3f07d6399c22a80fb0e261c9c39d875d036a269c11c49f980620ecc021886b07ae1b3a35fc0b713a6319205bc0b7107e2bb2119c0310d9d02de05b823304e248741f883b5184a2ef400a8f071ada0ba435f83cd1b1a22840fd92a310c51afe6b685c1044207b44fc4233816e275c05b86bf07e248741da8531079a09c48b8887b004a027422783b3146200f489382331e8128c61268c448d7f02dc03a83b500ce02748b88025224604242278271243a0ecc578803d0d9e431451886bf1c2128c684a809d089e0ecc36790c51462382a578cc4518d209342e0822105d207b443a40b7816e20fc7838aed935a363a573c7811e4a16b205bc0b713bd2b6e1d989ab1c652b5e2598014816f02dc1fb87810e4620fc6b681f7006209649b640b7816e277e41f8d78816f20fc4ef85791f56042468383eb016e362a3acc75918212b4e61287591ad92b4601891d0827700cc09d80809587172c8e64aab9fbe4c6a367c115013a068c19a86cf0e1e3f02554c3cd10c51476021851c954f1f440d192ee9307050c19a810f01f11f266058c2f0fa2443c1f48ec5186230a43bf93da8af301d41da8067076615e49c58983007a2a9c5548dfb1af200a43e44aa98ade0fdc16d8781235235b2553c03d27160ecc5538dfb1af200a442f4aa795260fb47084a938052068c1228ee903ea1b74391936a93074e2c62a8c45184a113c1f691bf18d915e64c18c111a6215e4692498382ea2a9c4d08a93130638d2553cc55188a1f444358ec50ade1dfc63683fb13bb0fa463349c5982246f469249bf807a26fc77947d38fa627f24dfc6dd0e462772498c3cd044e218c0fe893093672a9c1da8015154a31141c781fd136627149bb89be954f37ec8268c54954b07dc4fe46cb9a4a34c43658c10938303ac4e04a938b222a4c1fd83e91c164b2c7174a938efe016c76287d11bf52a469658e0e95130fa46a04a7da52e0fea530c3eb1ccd28869a38d90943325dc7374621823a18824c1c03d1c22351c9628ee8819704841c780ca8fa73dcc7c446a993ae00541fb8a610f0e1d241c786a88d5731ac6c790531ce51aa69b091e518d913661c793611cfd032e3c4872109723f52033c7d3002a1aac50880cb00ce334490f89ff07e21dfc7628ecd04fe1d9c25992210a2a1aa44c184d911aa153c47b498387e216c42d3868113051aa64ff877f0ece488428a83f11d8a3b3413f821d0966106c35484d9070a2392354c5b10b4e157c35488f692e7299c4b947d3802a1aac7a18a11002a032c03387831e563fdc5fd46ab9422032c666806793ae1f4c00a86ab00ce15ac51084b3233a27a2033c9d71431007e00f804b00ce) (q (ReplayFast.packedGroup 6 0x44940688e2f00b204dc88793db1c6d034602183b30f021dfc7628767011a023c910813f04fe1454080810301321d342d385a915a2383205bc059000a460405b40cf8df60a148eb40b988fe04fc080801922e502de02c8005026e4b2405b8e330172140464583e923fa321a05cc0b91cfe164c70740b987d2493473940b780863dec49f8c5480cf4184260815b02060314952405ba0ea3ba202cc06700b228ec02d406780b6275c03340ab82664262033c05900ea0ed405b8067015638b469f824b08a20fb473640b781e64e2c02c8d3f0157285402cc05913ae016a02cc0b70156016402d83b50a3600547a1877f1d8a02e40678f0713c9033e1da851b002a3d0c3bf8ec501721e1c3a480cf1e0e0fb426c40cf9e861e2439087870e921e043c984b307662ce459a812314ee351c1c7824707d2061415a8d41019e035496c90a516d20a043028653082615c205cc08927f2010c04781bd0d5902ae02c83b502ca00542b980ab0eae34c456d8449145902ae1fb877f1d8a02249fc92470d5a3dec4f440a78496010c2b5903f233a1f4422f8f2880b3016c4eb805b076a016405380151e0e286a053c0a700b2016c05b938b026644946a240a780b602dc099912500b249846354059876a016400a8bbd0eae315202cc175016e02e4076938b00b234c47998c1080b30fdc3c18f2b0f020ecc02192010fb6188c7bd8c5516ee00a44cc8059014e02aa05cc05b016e4e2c05c8d31035a03441fb878102a73c949b340d187ee070460840b9835a3dec90f8c5516f62ddc05c40ab8052010c1d983f7248e47dc453934d0efe1e0c14681dd03fe03447628f2b0e9e023438b81530a822da411b80aa828b112424c81af07f5016e11e814500b600141f88d3f27160fb44cd423d800a016c0a28d3f27160fb41f583b5002a0ee49208e6682bb07dc141414580b60fc41da814502ba0a54298823d002a12cc7a187810f063cac82682cb012a026c173c3ed18d90b2e608921d08621c146a2423d828a016c11e4295828a016c03a83b500ce08f6002813322464e2c4d68d4482bb051402d8005076a057400a8d25012a24e20aed38b1a49051602d8005076a05140ae823d0a3600547a18781052a0b2c51683ed089243d471a42cb8f0e1d2455242959e861e1c3a48aa51a6108f6298800507e20ed41e682270d964e2c00a84b31e861e1c3c187491e5626ca0aec005076a057428d80151e861e1c3a48d2507da26d20aec005076a34949c58939002905160a2800500ea0ed428d8066828b05140028075076a019c9c5805b0eb234c20a2c00500ea0ed4033938b1a4a016e03a83b500b60054033814502ba39ac11e8295243a39b48b68c64852b38b44308e6c847b01d41da805b00ce051400a815d00860fa49c38e66847700a4a00415d808647e411d815d14f2487473f415d84763d0c3bf8767244214547628ecd04fe1e1c3d28043270e05742a6823d07d24874633423d8966011473985a70cf21a042298e8084773d0c3bf8ec5008647e404485451e861dfc7628043270e06f61f487d11c5d0576021938702b906e69c68014828b01d41da805b00ce0fdc3c08f25135a1aac704405b800a04cc0a2912300b606e40de92cd24c238820dcc3f70f023c940028133224614c44d68e090cda16b202dc1450372016c00281332246010c271405b837200140998145224639ac0dc800502660514891805b000a06f609991230ab1016e2c881751c1e016c1fd871e837305945348005026606e40de823b000a146c632423b8ad629f4002851b13b906f60de83e903b7493473341bd805616440ba80430766016c1fa8495204a1cd42b5825103462b448b1823e837338240b2c0050266106c20a812f107505761f48e0a828b05140ae8f33259a37ea0aec0050a362ba462a4145828a05940a2815d1c5905960ae92cb1c11057602a8578828b001428d857918c900160a289d3000905164eb8164800b051400280f300ea0ed43d8815d07ee1e0479286ab1ad905160b289d7037a05940a2800501e60ed40dc823b23c2076c11e8014847735dc01881fb209a1b7439181a305d209340da41db84e242c41f684e703b6340a0dcc165000a03cc03a83b5037228420dec145000a0ed40de801504760a541da81bd028a015435483b5037a00540a28005052a00a4069940101121f241f48da4852b0ed40de8015028a001403a815d047708ec11ed16d1b2108ee0028d8f037a0ed400a8165028a001407982710b5e0fa42e88fdd0052034c11d94011f0236a20edc24d137d06f60b2800501e606e68f08d8e82cb00140de8d78828b00140de80f307e205140b281b903b6487404a8d1083b7302c1f6809b185d06e60b289d702ca06e490e800501e635dc0de8145076a212c00a41b981e606f40028145076a01d40ae8165185a09c40dc93ff185d06e661081798b5e42c42e8861105e227da0b2c0f3037a00140a28d811e0e06f400283b5002a01d40ae81651a0a0fb46c183eb14b235fa0b2d38d1afe0fa46c181770ed626f20a2d0190272308c8918c2c800b1cf48f2800503721cf421581bd13ae05d403a83b502ba0fdc3c08f250e6a051401980950106090c2b58eb516522cb419a8295047e002c8fc414582ea0ed403a815d07ee1e0439183f1028a0fb404d8b03160e0a520a2cc0f04a213bc0b24005910e) (ReplayFast.packedGroup 6 0x2e609588c4808f27b471a4005817200145098046817302e42294005800a324405c804702ea001466a8f6b14ea05ba0d5c88d055a22fa05cc0b9035507562539372808f011c1f481d5000a333a0ead1fd03a9081613785af1132085c2ee85e7239a19c42c541ff8b5643220eac00513fe011a079c4992795029e2279384808f001466a8047014e268421540a7800a02541fb877f17f64df40ff4047814e011c1da8015000a0ec40ea83f1011203cc00283b5040a2fec1f5804908a2425c0618429093e23bc9c788ea840b001466983f70efe1d9c3c387cd0f0232ec1d9920707d6293466741d5800a10241fb87811e4a33349b38cba814f011c1da8015000a029c0ea8301014e075407983f1076a081401a821723f200e498d4205800a47e48fd804317e90756002809503aa081c60141d5812a0752053c005014e0c6c0538005040a0fdc8fc87810016010c39a89ef191d081666388611939029e1f885d3014e00141da820507d633cc1468429194e23bc0629382840f00141f583b8840b0fc42e980f3076a47ec102803500924b849cc85270a5a081c10a85f506160a6a102c00517f2268c60240a7800a029c102823d0603268464d423d840a001407983b30a2e47e41fb91fb0072010c3c3877f0f0608f464e8c970f9a1d9c9af878b0ace104c2cb910d191a411c20a8c990cf210940ad80cd0926111c2638c9e840b00141d9809503aa33b41fb877f262e0c020eac00523f630141f584131801029e00281d50112010c10291f919f6029c67641d583aa001464e82051346326a180c3eb19e5075600283eb03aa06f46768cef134633020eaccf519e6268c661404788a603cc1808505008e09bc9fd4047808e0c041db803d000a075421543b7800a03cc1db80ff17f50ede00283b18856010c0eac1d519750c060238005060247ec668430181e600141f883b506021aec6018035076209bc10b8aaa87630014180831b99361404662430181e600141f883b50a2e0c0413783c906364ffc5fa431b806a07c446c4301800a0c044308c90860300149ff8c8e847b00145fa93ff180508160028c8f27fe3312023c23d008d07fe002841683bb006492c4047811215cc1da801501e600140ee86bb06020fac02481ff043a425c06680c308a2001466a860101e606b43bf87830ece1e2c2149389093e110c222886511da0edc02386070636146427a872d04090d8e2b7933c83ff0c0404a83eb06c600141f883b519fa07fc679430186c600146038459000a03cc60190a117f20a1c35d849f05860ff43da8787060230221b1c089000a11440028363037a33521b1c00506c633c20eec3b5002a03cc00283f10a62077422f83eb07621a7c67b41dd88ae14c41da801501e600141f8847f012a01241d880df090a145c0ee85d71a0218fc81841dd88f20ed40ee4485802a0fc448385d7099a127c47a447f800a29646034457800a115c22f83eb012a33dc9a48cc288bf001422cc3eb1801115e002845714b233c222bc3fb0efe1d9c002881b20110ec602480df006a2a8c29383b1045a490a229c00519a9114620b8c90885700146484423848a1652209c3f70efe1d9c3c387cd0a2e159c8fc910d0b2e12145ac4409800a334a1dec0270c2d077624f842903b90ee64a68cf281e7274c0794363800a06f466642cba49a333a079c00501e64af465840f381e64af40028abf076a4af40028c9124ee0d8c05d82ca86c7001464891fd199d0b2e1f48cd4852b0064898428d8766127c16185628503027428e40f381e60a02141c5ff1c590a060028cbb1bf600bc41a8f2c8283055c0a0416d8cc21b02079c5b701e600140b6840919a908f60028237807a4e2420b41ff8852127c0ee8cff0bae19ec4778423121d0776266866911d60706906846e837b0b0c53e41b99e4a1e4c32f9341025e161a0b6c005196103ce1f6816d01e634c20b6c3ed037203cc692802f04b605b454441b981e606ae00289fe80c306ac0304165804e187a079c0b901e647f44f440f387d247f402c8e0a81db065c00a40d5826a443a05cc00523fa27aa046c131280d019e3b4879f077a122c28a89b080b3435488f400580b2019c00280370119001605c8059026e001205cc3b500ea035450880b900ce3eac1f889c507da026c63691bd1c2102e602c80b90009035602c8005016f3de400c908c811b09b418b800480cf01640029181011a0ed462a806723ca0052033c067011a00149c58d30811b0164002918100b2001409b92c9016e001403a83f1076a02349c588410eb502de02c8005026e4b2405b40d18f023c947d940b780b200148c0806700b200141da80b72716264205bc06707d202dc6a0408d80ce023205bd24d182102363ac8d2480cf0164002813700ea0ed402180b70ae64494574808d00ce40641b191f91c69019e0468059000a04dc05b91250ae601d41f883b500ce0054068836280cf0ed402c800515d20354717813700cd0356046808907e20ed423c83ee811b2ba41f48e2f00b20ed404690190371023602c8005026e02dc892807507e20ed404680151422034629883cd024220e2046c0b7000a01641f48137224a010c1f883b5221e03442988227079a0fdc3bf8ec50ece02340479221027e09fc28a810102063d343a685a70b0215fc23b92d51385034602c8005026e02dc88783e915d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53475c86e70dda44d47628f91007e02440eb93248603005402d8e4f087a3322157c05b1c99079e02d8e2882df05bc22c805b091a079c70a8d4b1c723a246ed838f03ee068c14282af0e861d043918ec526fe4daa0f3c05b02de116400a8301091637f469381e71add122e22c801502de016c26e805b02de0c0422c8015091638fc6cc838f021e0a148b0448b87d212e424581f707fa1e1c3a489fc891738f42458d7a891b09341238dfc86030c0422c816f091913766998d5109b307dc3e9448d87920fa426c8137002a12e4090848d0b5625ea26cc3c9002a134c98888d4891b0ebc26b8972860305bc02d8275090a0c02245c10f0fd64e02242c24d04a632ca0b7c05b243a1164242824d02dd12166598e15032e36ba0b7d21d08b2016c2428cb31c2a05bc6d7448587920e0492d44579a76115c714445987ca116223fce09107e35b2232c9df1c59116620b8fab0212406428d805b08ca38546ca8e8505d20274018841508b1119620b90190a36016c22fce4f107e361222bcd8509e23942229c79707d241f472e444d8ebe382a20bc3e5082d03ee174812b01f5105e02d8e4d00b63324702824f005e01e47ff878100b618041f48e508813180474943b7936e169a1d8c1f70be5007e10b8035003e4f8a171c2e3051903ce3c0879301e50da6224812f08c90c461c8836885fb0ba452842a585d2220445d898f0dd50a3609a908c82f744c42c240fb8f7602d2054c03103460cd412686cf013a03ea033c12f072219647d0921506d1016e0338f0707da001469e806700b60fa490e800502f602a4002806700b60fa490e912302660a341528e07089a361a152ce9703f23672146c0051892309c2268c7881530014021806700b60fa490e91e127fa02a437a86f70e1a3cac1468ff526310a366b38c3b03f23792033c005199600141d883e9000a019c146845f1b990a3602d826f0b5e0ed4152828d07923f74870867f0c6e141c3318485026a05543b184330bd6107c18842a5a142016a11cc13f020105ee6e68e0718c6464c72e40a9a31e08f400284091bc9019e17e83b701520fa4002805b02f616bc129806682f704c472d4067800a02e43738fff1d8a3b3413f80431cba396c22484970852019a054c2fd076e04ac00280a904ca381a054c04301520fa4002807b0dce3b1422b40a98152094c23f83ed000a34f40218135221e016c2d78ec50ece463c766813f04fe4e8c152817a815302a426c42339d8601ca05cc07d005e381a054c3e907da001405c80050766010c0548043000a0ecc08c82530466250470d42338a3a1fac00190ba817332541298c950cce3562054ccb519ca1154119405b80b63c1c1f480b9000a339405c8005197e0fb44788c9480b702a405c80050472105c1f483ed1a6a34a402d83ed192a04dc1f48d591a5234d41da84531a360ba41c7812108a225a417d84332559114617886190cd611da20bc239000a105c1f68d34882f08e4002841707da34a202dc005182a356401e805a882f001420b823907d20fb41d98c151a16356401e802b08aa1b3a20bc2390172001417e901907d20fb468d8d0b1ab20cce251864c847302e40028043047232fc1f48e430666493462b43339c8640646df814d22761be4090831b9f22422a11cc0b9000a105c1f4823911e2137211cc3e9000a397400282390666114418d8db088a300cc18b8243026e122a199c005231a32b211cc0050a3604d48878cb519d210a425081a3048a1f4443582850dea1be41eb87350f46123411c813f06664e8a20bc41707d2001422884dd98f64b2c70d445188a213660028d86882f02e400282fd2032136411e918f0df21e8c123841710d60a141eb80fd2322359a26cc00501720bf41f490191c36367c6f28259104a1022245c03100860ecc245918f0dea068c14286cd22c63af2245c043076604fc0808099154d105e2788d70847b053444a40b987da08f405c8416890b001472e84511b0d11fe3738fcc88a3010c228445f800a463472e40c9819210ca22bcdcd22763972054c0051cb6001471583b722060a3400283b70152390467192911c32115c9658c7888af001422b8d9d013a0fa474b81150a39115e002851b07d2378c74b831b8242128c37140a9876e001418d82fd1c560a3494883e908ae00c4021800507661ea496286f718c607d4054805686370edc146800505fa4a4418d8d871c5627e4703431b800a146c1f4812f1c56373418d8e5c88b31bfc05a4457800a31249268e1a88a70fb428d8c9488a31ad486e428d851a001472d444d8062010c1d9885e884b3f5c82144098086001489d91c31b3d0a361da828d079a10242d788da851b001472f842508120a340028451040a00b4905876904a601e437787271c0e0ba40d1844c88a3010c0028dcd0d0a10aa212c409076a10941e68005199609c4783872f1c0d10ae1f48e5c884b001490e8cca8813102420bc0051c55104e31788848813001472d80051cbe0a34204910305f910261468043000a3c1c70383e91cba42548c690431b0e37343b8851b0dca3bcc63143b98722033e06787a8876f00141d8c3ed1a790c6e24e86e286030f2443d41d183a207944ed42fd800a332a14dc2471c550a361f683df047b001469e416f805a25fa002c16f02560012103c26f042e00d444c931b05fa44520b7d0150009) (ReplayFast.packedGroup 6 0x16240518053037507460d3816f003e14142d483e52809072e0e4805b07ca007c0d385a91cb215c43a68649151622a20e4c05b07ca05bc00f81a70a0a16a493e85591cb21b043f68417037e50120d3c16f07ca007c282806d034e07fc88e90f305ee1d942a041a782de007c272857300b60f941a7862500da18242d483b70cc217ec0d382e10a81069e3b28341060e028c283406d896a007e1f2801f0b5601b200fc16f1e0e0fb41f483e50642007c0d383c902de0f942b9805b069e07242c090e110861abc2cf84091ca5069e1f2806d8792236a00fc57300b60f941a781c900da198c19082bb0afa0c1400f884f0749007e2b9805b07ca0d3c0e4806d0cc60c8415d857d02de1adc2c186af03c2069c103801e834f0f34729894305f2069a036c3e90ae6016c1f2834f03920c840e5806d03a207bc0f285811086396417a887d1c523c7c7278421106204c466c41e58b124aa4162837d09aa169a0e8c06d02de016c1f28573069e072419081cb03ca151401a86af109e394c4ed81d10a5617bc545406d80b60f942b9834f03920c840e5857d060a01b419283aa80db15cc02d83e5069e07242be8321060a072c5c8858302de01b40f2c6af0ae60d3c1e688dd06ee235c2ed8aa9064a08ac2bd8eb311b214cc1cf41cb82de16bc137857f040a162400fc16f042e00d413785af064215cc02d83e5069e072418291ff1dee072c0f285a71722007a0f0c1e1057e169a2bfc3e50b5e0ca20d3c1a72211135678885e10bde19c2204ca09141a14cc505439f9d1231d474a8e3f19be17941fe802721c90c860b78f07073e05bc870857300b60f941a781c90642016c1f2839f02de438420443218b0239641908e288813210c72c8e29072221e21dbc4d11d3623da0bcc4d502f223da1cfc3e507920e7a1d2c9b7144d0e7e02d83e50ae60d3c34e81c886ef0f3434e434f8c962f0a0e4c3e9039107a600a8dda839307a42d581c90b090c16182837d06f20eda0e4c16f07ca1024137857f0392070c2c3839f079201c446f88a11f460d3c1bb88b0873f07a40b784090afe070c2c383e5079216ac1f2805b073e1acc5e5439f874a0e7c0b7803507ca408498d458787ca10240b781c9079217422bfc16f081209bc0f485ab0afe3ff42c2457f82de0f94204826f00b60f342ed88628a0f10cc3be406d879201b2204d24b03d101b601a806d0436408219ece4f1e3a3942194c3cd11b507a60b78f0707da07a42c3805b07ca090c2048507075e177419e832907921cfc46f869911b90cf60ca83c90e7e01c446d8ed50a010ca647b833d13760ca430688a288133a2c6708e371aae0a1455b84088a0f161c02d83e51c520e441e488be867b168419e430b999204c472741e983d2163217ac8ab1c9907a62c383e502de016c283830b0afe070c72c8e531c520e44464886d05ea213c4db81e8861717ac2d0858a80a300d418582f904164a54028906e8bd7016c1f28f011cb2179e1e485008bbb179c2ee85850b42016c1f283cd1cb214044dd873f07ca0f342e845e79e0e05ba2eec16f0a0e0f941e6858700b60fb42ee85a111b517762ee89bb05ea17422f2ce8909623a3a2eec5011d16338463b8e951c6e3c2c6ab45db98c2394c0fe8e288ba3237c4508359117d161e33f816e803f05bc13783e5003d12d62d4816f093714142c2423d893e38ba0bcc1790b0e126c25a8de4828f051c6a08dd10286362a0a3c23d1a2e051c68345ad81ba014494a8ec28b2b1d7c73841cd937627540e6449b8952126c6f14587897a37e42528dea8af3396c24d8e5c839f073c2538e4882f305e473245719192242c34a890e8ab32434485869b119115162c091d484eb09d4732451d85f650621a2c3450a390d0e1a18a6514960d3c546450191be237434788e0869717949758acf0d222a120b6c16d21961b021a2c50106960d12280c89d06aa22ba21fc43f14b629c221fc43f06b20d3c531443f948a0d245244343948e29741a18a72882f2d4421f834906b22272157cacd15921a54541427599ae39dc78e8e6e82f33aa4378416f855e14040b783e500b631840bc841707ca016c1f6855907da0fa48f093fd04e200547ee82750a8a15c411e91c48ae3414c68444f1848e13c22b1c115106d13766a084dd1a9105e60bc850180b614022acce2903ea4b1c69d44f59f7e0ff20bcc3e509ea0fa40bc442187223dd20bcc3ed07ca016c0bc84210ac503ce07983fa8843016c69d8559084238a22b1ce3b259635322accd4f259638f20bcc41704e205e22a6c2e910e915166a791cb1b2d15061e590b48a5b28e46c242af87ca0aba293c12b21a1147643a8877068621e228cc6eb1e5648e2280c3e51c0913d602d816f18c1138e1f28c6089bb0e442528f74891b036492f448b81b249e2242d2af206d1086210923a88b3096c3ee443d887a32ea216c389277905be1f683e502dd0c060a68e0a82df05bc15741e78242422a0b7c05b1a76116400a816f243a016c1f481e71ca20a140a680910df23e4418041e782de48740f34301918e38a213ac4bd094e3a4a0b7c05b1c0a11640b7848504ea0c0400a842d07d20ebc527448580b611640b78d3b0556016c24280150a620154180848b024212e46648e59005e01dc1c987310dd9122e0ff84e707d2122c0928cc8891733245c78b8b1ca2068c25c802f00ee)) (q (ReplayFast.packedGroup 6 0x42419a8f412426501a0bdc01f1c6a3844783826f19aa094c44140f580ce007c71a8e11012a42841f3832880cf05ec72e817b01ea019c15b867b11a61a3400f8391038a3adc4ab8a8e838b290c7a88a2880cf07140bd80f50d1a007c5ec8e471aba014c70e80672032320401d81f50722096481e4067803e019c74c41df8ade077c8ab41c5841a19ec0bd868d0ae6216c6658d3d00a6071215bc0f502f638aa106c17b0363007c731417b81ea1a3400f85730c96014c0d8820d02f6406473a82bb07220afc6958c1904b207d491a82b6857f0a248978c4d0ac20db43a142bb9c0634dc05d8c5a82f7083434685730c96014c00f8e7505760afc6af817b1a550afe15d801f01ea083473a82890546225a15dc0f51c5e083610682bb094a0fe43c3874907224d8215dc0f51a6203d434685730c96014c1068dfb094a0fe4156c7810e6a112a106c68d0ae6192c02980f5003e38d470886ad0fe506c634685730c96014c07a801f0362083471782ad193232dc12289e11ef90ab607a868d0ae6192c02981b1003e083471782ad1a560abe1af911e855b0a247058293a23e1bbc3a48560841b392c7128cf7040f12dc31541b18d1a15cc325805301ea007c25281b1040e24041064275959a3d4454142358546259a106c0f51976081c00f80f50d1a15cc3258053036219ec1028d30840f007c07a868d0ae6192c02981b11bf632c425281bf8c620fe20d8ce11094a38d43158cd482f70dec7c1416d8ade2da207ac01f02da4784891921d026603d42bc8e5d1a7a398c631817b1b0d03d60b69171004a1a3400f827105ba448c099921d23c20aac07a8053036206fc6a08e750176319a0dfd2ff18da351c7368d910076112412692a10d9d06c60848e091c161124417416d837e007c0b6868d055603d402982350d1a333c66a867b0362083410382e914be0bc417586d70cd60c743db420d99aa32445fd80bb807602ea0d8cccf19aa19ec3468cd1041a18bc57086d713aa3c0452f89e303622b6211ac1bf0d1a0aac07a8053196106fe0df868d055603d40298d3d1cba007c731867b038b081470341bf803e1a3415580f500a609d400f868d055603d402984a5037e07140178234837f1294149867b037e00bc252829f84a63cc2149cc6d1c2200ac11a42759a8239d4705822b84ca49d4440420d8d063c248f441c59c2219ec0e241bf988a009c1fb926d1e621e1c1b0835b0d4505b60b68ccb02da06fc72e42058ade0a4487c81df8f9e166a0e2c1df121d06fe0b6868d055603d40298e5b038a381a0b6c16d003e06fc10242079ea23adc833420583be333c97f8cd4837f05b434682ab01ea014c00f81df040a22ac7338e0b025a06fa102d2ff0391077e3468f510d063c2475b90670bbe156419682d2839339b470881c591023bd404641c3834615bc148824d20d905ee4fd84f7243505b60b6868d055603d4029801f02f505b600f88ab07f21dfc762816d17f6324481d8cd482db007c34682ab01ea014c45583f90f023ffc3bf8ec5110205b20dfc02f24d905ee6658c631c0e34f486d8e6282db3844692903b1889014e7838053003e016e15181be80a705b4029826f0432455400f8adf059e5034982405384de16240b686b704de007c02d816d00a605ec0e1826f003e072473e81df038a0d120efc26f253a007c16783d10409070e137858902da070c137801f0d6e016e9df839b042e016ca0582d0838705b4137801f1e1207242b8417b8cc60d040bd876480b70e6c1d0805a80a709d40b681c3003e1abc7848052838705b400f8f0904de070c0e4c955281e3c320e1ce9b09a20aba0b6c49b02d906fe3568896832738ac0c4c0051c5105be43688c9055a225a0b6c3b702da04e4892416d82da0edc0c98315003e06240b78f510bcd06260b689f1003e3d441db873f0b16070c0df81888387013c01a81c300d2063c0ca84748387070c2c241bf87a214020c9c46f032611da0b6c16d13e206220d3c2931eed06267328e370b6e335a0b6c16d0ab105ee18482e280b7085c02d416f9cca001472c405389a2014a0b6cf010b0901b6344868305ee177c31c405b8b5a41ba00fc3ed003d014e47b890b0d26243a00fc3e9034e007c0b792910a0a16a4029806d07ca016c421939f031215cc1a7816d0cca139433085fb08ae028c08381bf02f506260368053273e069c00f816f252214142d483e500b6210c1d781c9043a115c56f81dd020e06240bd41c980a601b4103801f0b5207240ef85a70a96236a103c37d23fd07261f2801f02de16a40e483cb12f102de09980b6840b14c44a841ff84a20b620f2c24508e5073678081cc83c3012484b41d78b222a7a0e8c5910b69072e15681d6820b00d408241c980a63f2403641bf83123faa0d3c05302de007c2068adf22a905b6186816c80a705bc00f85052522016c1f28053034e06a40ff88431c9a38a472c8d3b19920a1455b8f7c8377064403841a780b60f940b7801f2522069c4218e4d19920c2c3d541a780a605bc00f826f0b524a72029c3e902de007c02d83e50a0a16a40d3805303fe39642b8816f003e0f9428285a90796168c2ae405380a607440b783e5037606fc2a041bb82de007c28290aa82db0c2414f84de80a707240e581a702de007c02d83e509ca14142d48573069e074410687650fda0d04183830902da) (ReplayFast.packedGroup 6 0x9e67158279099a08f447b4279997609e4167430f882a0da213cc2791c590b3e65f82571c82112424b830e84f3095c2248499061d017e15b834100be09e47308f991baa0b3c51c8d8e859f09e409b8dd5230231ac09080e31f7509e666988731cc2001472a9269050a2adc300422da6ba381202fc33304f2017c1168341056e0e2c24d84bd094e49043c48721071e0b3a25ec0f50715126e002840987ce3182199c2b7068208b402f82791b9a10241998d86881337341c781371b9a318c0698121124e3f2c4ba438b8812115a1afc1151b090bde7028d3b09f2395a13cc3411f32017a13bd2c904ee420a02fc22d04f2017c6558ffb17f5017e2db805e84f3017c116941b04f231bc8d58cd684f30d04266805f06be0ada0abcd85269e395a092c7490f9a3b1417b405f845a0adc1a08e6502ae37346318ccb04c60e3c0928279106221e402f927a82af055c6c3845518c6332c1318f770dce3b04377873b023221bc9464157899a0e2c09a81572642332c131812b04f21fb44a7895d0906257a116c22d0682126c80c82b7000a12f48c083e70a5a005225ec22d0682126c80c82b7093e0fe43c4872126e6467468b4215826a055c990821521ce4bea25ad19d192112a669d84371b09126ea0d8f9a88e700540878d8488af05ac0a38856845b0d0415b8e6508ae34f41168dcd08e646041f68d87261a398a239c2b70682399422b8d3d045a11ca23ecf97020511ce66582631b9a0494231c07b0dda3e44231422d809240642668ccb04c611cc1f383ed1c9a398c1d98567045a425c0618429025622f44c081351b0d08b61f38e4d07662e641f68e630092037c01a8b951cbe4c6c28b820b045a3d1c5638215131609fc23e905a88e7133412dd0191996381c017825b01f2361a12dce072032332c09a815704b64e0a22bc45704c2033c6e6446389464dca22bc34120320e4a21bd2730dce3e4a216c31b0df1096e12d827d025624544ad4409a2e600dc204442181ae2072204c13704ee0212037c21d00dd0d0615b83411cc210246a28005213510260028e551cd612641f28e7f07fa1dfc7628eed001a4c5a1a9c0011dd90d0615b834106a6102215cce6d0572233220bc3e71c9d10260028e4f093e46741f38d3e87ab197c1a687bf0f2e04bc4d243b7a33a34ea1a9c2b708920d4c1a043ab87ce0f946a343a98dea001c3b94341856e396c22483411a7a0f9c1f68e4d1cc60ecc8f74341889209841a0801307aa4d043dc8ef923090e9620a82a314690e7e0028cc882e305c4777435387f60d4c3c0436f86de183a1c9c8f919950e2e66588f91a790df63af8e5a86f7097c7e7437787664d1a1b7c7e9090e46221b0c49f0c550d7e24f824b04f2283a1a9c80123150d3e328842c868b4dcc01690d10e350d062b5907106990afe0fe82be861f04c494f830e842308441d4432d8892125c32f8462865300ec34b43258242246a152c12b05490c86024806a863f39c42778e0a819f0e3c2b58285019e3f9400593c50e850c5691a8554856f38bc73982b71cba0c367bd8d4086170014728430987161d1c9b94305943a3a9a15bc2b71cb90be637787cd0e921b9c5d18d4106a639d215bc005056d0bde1318567051214241b78eed0fd23bbc8c484f30b320764828803f06ea42da053c0a7086e11a217ac0b522b211a215fc2b321661d120b8c6fd02e109d633d84a10d1a2b347a88f0900da18ea0bcc2751cba0afc0bc868d00ce0b1625e82c485c70a1c12482ff1f1d05e613a806702f20b8413882e31bca0e4c8f88de50242487463d80d3003e3a7c6cf82f502fa37940a18d5901360f9c74342f58e361c0444d89d71c350b8e170817904e209d415f91f1243a0e4c09084bd000a3e043c48721030a060c0698c2918e6050c1f38c1885c309d472e8275057e333c092802d063d05e6033868d02f10afe0338dd104eb1a3403384d7057e0b8434684a9003e398c33d839304e90b8615f80671b990b1626b82c485b31e1c3bf87cd0f1e156a15fc0670d1a135c15f42cf81a64cd2162c3af14ce2a0a15fc4a511ed0aee002825987ce38a207ac3e70029019e07a8e5d01ea019c15d938b199e019c12c82bb210e03d42db8e2e8577096407a801f05760afc1c882c510e20fda162ccf7058a369a15fc0f504b20aec15f8cc31afe0b1609c86be857f007c07a825905760afc033809523c232941f382c5214232dca0f853a858b3374652833519e60f3428b8aad14de08b41bf42bf9c96478467b42bb81ea019c2db82ba81f304641298335014a01f413f86ef0dce085439d8ec1027e03e215dcd8b1c5e046415d42b787ce394212cc0f51cba019c15b80f52716333c733812d057e38bc12c9100857f4e2c66782bb812a405c63342b781ea397400f80f51cea22ac7338d8b0cb2113c08e846720721e4212ccfff0f023e0c733420d9c0e0a1c0ef41c9a61e11546ce40f580ce1a3400f80f51ea23c240af83e7240a0f2c5588ab30d3629ea07ad2ff01e905ee2b7828705fe18720afc6891d6e057c10a40f5803e398c07a8067003e12940bd862b19aa0e449c58d91066a22e44e588c882f712940bd41c584220eaa0bdce111e0e335412f91a507f103d600f8e6300ce007c252817b01ea06b471a809523c223a46368cd500563cc20bdc01f02f606b47368e35039233549c591231b22))) (q (q (ReplayFast.packedGroup 6 0x4cc23e428b825e197c01882e905164d049b383d71cc611a42d887991cca1d74188428b8f7a1efc3818797016a02c483e846b013a033472e849523ba361a0e0c0670ba6396c730812f069a114c3df417b8f820d32035c06b1cb6332c14583eb1cba070400f817b1cc50706730826303810a2e6658d3d072a34f466588f91cc104962ec801f0bad01ae0338e651cb6332c03585bd0b623984731826312d6332c1318b97172634f482c80d18dde0494373406b9996396c72f80d100920fac72e828b003e398c215803507ce39341e4806b263510ae1f58e5d08b2381a145c06707da174a068cccb1a7a0e546658e5b00ce174c3af842a812f0ec4703406b80d6082c0eb40678516034404b83e300cd0a2e1458189051638aa1d2c25f1fa10a2e068801f012e019c14583a520320fac002849b192635541c882e28937001480c848306a633221d2c09701a2019c145839120320fac00f83a5192a0b8c6ae43a5812e03441c881b11c9a3bbc176d3750df50a2e068801f012e019c1f5828b000a0a8c44b8285050e3552145c0d1012e019c00f83eb1a7a398c144841b074a396a103c28925f9057e1f6815e8393273487989d51e021caa0d7c28b07ae06bc1f940d181a238cc06881c9040e40644d68e2c81a3025c0e480d1040e406424d8d4507d60bb224dc089000a39541f2805a886b001472a42ed8d1a10d2068c1c9012e081c17690190d1a03441f584359d36134434689770ce62b2a068d0191a7e12c432a80d087270b0470440d181a20fca176c4b72339081e1038e33040e0bb40e4436587ce34c2176ccbb05da469a103c1c9012e0e4c1038035000a395421a80051caa1a3473c862f1efa126c934836519a5126e12181cd1215081e1c981c9012e334c1038e0e8727072404b8393096e0e7c8ce848187ce32421c9d0ad03930724715438d825a195482c88b70dda0f5c9ea41c99cc2072480c80971cb6106c20a868d0ce6195c55e41c99cc20e4c69e83e70726025c69e83eb1cba1a34726842907da398c0af82870cf62b14521917b0865070625688b707ae48b204bc09707c607041c68481012e0f8c0e0800503923322241c0051cad12060e0809706870f8c0c4433f9ef632420e4c5b7038338ac0e4833f0a36007c80c81c082db05b4731433f812e072480c8e5b07d6146c09784151cc234f46c3865f089e11a42408798839338ac0e48cca86471b14364833f06460d0a0e4c09703920fac69e8395803e0d3e1a98e628393072471540a78cbe0ecc22791a90ea21da43c880a68393332c732809709060d3c75183eb03910dee777837b0de90d3e04b8395012e120c0958263098e01ec37787c10e921f34731828924521fa41a782b4891f131c0ad9061026a4bec062819b0d4e124a241c3e9012d120639d886f0fed0e561f58d3c86bb0a2412f86f50df63c943a4922906ba0ad20e4c3531ab505c61d98170812f060c00f80970a3640640e483950902120c232935b1cd9120e20d88e689030f9c151447f8ade0a1c4dc430f89560c3a1cac1c9012e0e3680c837d8a36001422f42ef88be0ecc310847f11fa362a0e4c183012e3eac08490191e0e146c00f837d1c8e390c6ff8d7d11f60724177437d8306007c04b9019059f146c0e0ce631cb605b66c380d5813a0e5205cd1190ede1f343684097812e32ec04b8183003e02e406a8cd719aa333c88784cd0cd2127c0848135194202740b683e7199210a40e08ac082db48c464840d5812e060c00f80b919aa333c20d8385102205b466640c7893e32441fe8289236a1dfc0068ec52226328406a89028173332c04bc183003e025c06383e7059e38dc7178e351c520b0c1d98a7d1c5a133433492fb1af202e445e42cf8306007c04b80c707ce001472b8e510c62180212cce311c5e38d452c8258818f060c06382cf1c6e133433492fb1c5e2a7478b8d78859f031c0c1801f06fa0b3c1a98d40859f025c0c182cf018d0df674184cd0cd24bec12f8340859f15cc325849f0c0218ac3c08fff059e504c88742cf80a6384a063c0c7059e38ba063c183003e031c6a083531ce9031e04b8183003e127c0df875f1cd9025e04b8e2a8173090c2c540978306025c1be8e65221e13343348109026a361c063809d04be00b470382e908de104405a86770dda02e2063c5050f69025e72e8183071a06c4024801f0902399426683e71cbe0f2472685170852025c0638aa08903060c1c681b11cbe396c0968415222224f21c6c1831cca0e347154353851215bc12482ff0faa1bd41a9438d86fa34f472e84cd0cd24bec2788d8686fb0df472e43419a8e39d43bc8d90867b027408a9230856f001419e4097812e09fc9cc8ac71316120c240859d2096443213cd05700f5060e0c1805f1c65060e02f819307ce017c15b82791c5636ec6988149829a49043c4872102424b7a020c49d08924a1c02087910ace452a020c14d08924a1c09487910f363b143c7914b0e4244ec0a48091091e15a40c180410cfa0dcc1c6427980be09e4715834109363e6471644d598aa34c490b83f48937315424d84bda71622cc6bc449b98aa0e2e9308d3086830adc02f8279068238aa1b4ce2d0892126471483b30ad64b7449d8e35008627b21a0d0191c5a406432f924f01e50cce4699174859f1d7c716427980be38dc15b8e2b04f232ec6dd8f7f1209) (ReplayFast.packedGroup 6 0x1022089cc3718220a447a187810efe1c0476291f2817703f4034811302ba02ea0b0c44f0ade14ec126873b25421d4a0aec56f11664e2c1f58d8b16d20ecc1f38d84817705840558133224605746a280bb1c1d05760978567026602ac3fd8b6902ba05ee0ad9219020105766a0815d1c15044e089917901e9057e6a291251a49057601d8251040103f61f880fd18da007c63583e907aa319a0a7c17b0f3103f607e815d07e203f400f814f00d2064c07e926107d2057c2b58d4108921264099865f08ba106c20a812f100a476204bc0971bad064e07e811282c349840afc8b31a0d05769308d46829f49846a24119800a381208bd2230f01044e93091791a2d03de08b80f681fb001447140f984a2267a063c255133d025e9498d4680d300142ff8bfb19920f9c9308c9080930124520821100d101fe9b382890f861d2c7f240678d1a16c40c1406386ba01ea01fc0d109fd008e0118e2b00c60fac01f801f1c6a38bc033823d012e0f9c2de8e291c6e0ecc16183fd238e1e1c22a87cd00fe35e204bc0231c56018c1f5803f003e096201fc06307d6008c7198e2f1c56025c01f8cbb20320da204bc3e700c7008c71580632032146c23240638046019c03180970b7a38dc00f8e2b1a6232ec25b83f90f021dfc7ff8ec50d5a094c7d64097804638ac7198063012e0f9471a80c7203211847168dfb249e197c2558a1f025e0582063c0231c66025c1f28e351a6214a465d40978046064a032c151013a486c2a9914c80c7008c0318cbb203238b40198d3100ca007c28d8f071c6a020c6bc8dfb0486113c95081c280cb008c715806319764064716856d069a38ca031c0231c56019c092803f003e0a0c26686690d5a4bec12980c71af100fe0118e2b13a238ca011c0232032018c1f380f900c60f9c0119019007e001442191a6807f00fc03183ed1cc615bc1f38e4d07d639740248065085209241d981e10186037c011809702be39940e283910cf62a0204bc3eb1cba133410a88bd1b0d01962db803f00c60f9c02480352636082c03383eb1cba393472f83ed1cc60f240eb814e80c700fc011901900ce0194031800508c205746644065804640640338125099a018c00280651992324404b8cd50ba60a2433492fb048e328407e8310812f019c00f82d880cb018c0118067024a133403285d30cd21ab497d8249012e341c063c119274e418a04bc249092101ae0e08d3a80cb018c033801f215a0112031c0232032332c69e834f1a7a008c80c81b9199501669e882df08e100fe011901900b2018c4118cb107ce40645898b17076a324414283e519aa15bc8ab816703be2edc10084230e6e07641ba803f03e61c9417987b320a22672031c05907ce01641f280631a4a0abc6a3406380ce01641f286ad00c601942de83531c220a4c741406586a638447b38e7a80c7019c02c80232032018c1f280450c9e01942ea406380b2019c0ba82491c0e2e4c5cb80971a7a0f942f982851cc607cc2b790f900c608142b290c70e6a0ccc2de83750f8e00fc31e8e65022640a49bc40598046406407c806700b20fac03580051c0a0d84728406b80ce01641f580c71cba01ac00f85bd1cc6399433d820c80d7019c02c806b07da175202cc059000a057669d88f906a6011400f8e5680b334f472680591c0d050633d81de818f008c80c80c701f30e7c66540c78046019c09284cd018e05040028e05042a00bc07c8d848283019c0928e4d1cbe01ac70381e50361031e04b80051a7638141d88e52812f34f404b8e5e80ff0504814406b804613341f5825b1cb901963469019266601e479883e30dce3b1437787cd0f82019430793630fd2462424382f880cb127c73a4063808a034488f406180e2007497c4023818e01841f5938b00463624733845507ce0fb415c8e4e8047031c030938b009200cc035806700ca057478383e701be0114125821307da174c2ea92b52752087422f80dd00fe153c2ab83b31442018c01181c712a606847d581910d861944994936280c7018c0ee4213933e2d320aec0c700c24e2c1f5803300d6057400f808307ce090c177848282bb031c030938b07d601ac033804507da0f9c130845f07660bbc510414f80924ad41e4832080c3031c0198061003e146c0418243029e34fc6a3847f1a0d053e20d82a30d5a223c3fe8415173e2e6c736814f1b110186167806b00ce0df40228d3f00c211842e983d51511018603380c7059e013c019815d078a01820aec37d1a4a019c022815d1a8501867d492b50426152406e93d107c610bc48a85f500c10df6033806b05b33dec02242cf818e0df403542b7800a393a145c005082d031e06383e700d60e7c03580c707d60ada063c0c7199a34fc14583531cd90a2e0638d3f199a06e6033801f11f20112063c06b000a019c0dc8c9119920a2c66a8289059e031c2de83c519ae12c47c182d90621031e033806b0372324414582cf19aa0a2409280c70956333c263841b070a0a8c51942cf99aa00146648cd3059e0c461f18cce859f0fec224860f0efd0a2e03581b91922007c7bd8cd283830d4c72b41b98bfe01aa0b6c26301a201e2035c06b03724e2c72d83ed02d906e603581b9003e0b3a0dcc06b00ce396c69e81c1082a396c730826103721bd41458e0708c239341d980430ad60d34142934701261ee46c3813f1df2)) (q (ReplayFast.packedGroup 6 0x3182145d3690e8e4dc20efc00500be3954002805f07e2007c72b828b1e0e077a145c05f0006001416d8e0483bf017c0018005199220f48d5405f80be077c635425983ee09620efc28b1e0e077c02f83f1003e000c6088c6d219a3112145c1df00be0a2a141c28300050a2e00183f1003e0a0e6088bfb06a631b20efc05f03be31aa12cc1a3048a379a0efc25900be0a0c78383f1003e31b4001828707d6319c6229157048a077c39d8ef90cf219ec3c3874118de19a400182b3056a0ff40fb8389092a31a42de86c48507017c12c8f0718ca0fac633800307e2007c6368c4522ae1cec1cc425980be096212dd0410565096600185b717f508fe0fe823e833f14940cd85f9033d08de25584f480bf000c15583f1046e09641f38f07008a351414287cb0df61d2412d805f048e0ac212dc23704b23c1c80d83e7046e09647838003008a0aac2c8805a84b3000c15583e704b2334c4398d45050a1f6212cc3f100060aac1f3801f05461ab43fe825900b615bc1f1825b1922333c01d8fe10cf6335c2de83d11119096e17f835321ee1e043e38d4107f211ec1b1425985561ab46a38cd5048300ec876808e846f000c1f386470482000c1f8801f046d0906001824103ea0fc400f92c71a8d090616d8002847f00a420c42379a4a44bc708421586ae4d8a005c3350286251437a913d00160024a13823e84271f8c8c1420d826e45cc14a8474833b0f2c468415d87a2106c54c4069833a0aa2001c00318aa000c15d800302ba0fa4034415d800606241f3815c83e70e8c6bc415d800634c435690b880d308f426a400380d20fc40018c6503e6083417389d7188a0fac63383a3184a02dc0ae420f87a244da106c003041a0014271420d800601a463281f318da083c608820d186e319c0a6879c841f000c00283e318c108368f0813918d6420c4eb80b7048631146128115013a41940ff87390ca21c4479b8f2118cd07ce00181f30403001463041f380060f941f38bfb182242246364103826a13040ad810327423cda078c215041d01b60a1806c8137050c423406d91fe0fda029c2910ace0fdc90087810efe002c39a8ec516b209040788090800701a4029800300da0adc002809b07da34ea04dc03b1772005404d89d70231026e09c80b706be36143fd80a8802f005c6c6406d87ca000a00bc10f028644f43ef86f48007014c034800300da005c4eb82b7013600540028e051caa093406982e904e21eba04dd1e1271639547078e7f1b1e0ecc01e8a3e802f026c4eb8017002a001472b8e0501a6048417481f31b0a04dc3bb401787d64e2c7bc8017263e144c09c82011b0a25346c54201866a158a04dc3f11cda393c1d9809b271636241008e0921320424947845514c108061f8809b2716362401e811280db0f9c001c05300d201b400181d7800a34ea001c2b7000a395c0018e5523c2075c00a41dd8a763622036c05300d2000c03682011a8e351413891e101b2038c68b81dd006e0c5c683905307c635020eed1e11a2e34940ee81371a4a114419241dda3c2345c683809d03ba2952100c2010052083406d90931e7a04fc0a182911b2239fc09b810104e23d32106c20d1bad08068f08f791cfe0094106406d9a7e136c736400384020c4c6a3802901b2084c68b83f7000612e43c087891e4a1c043908a551a4a426408480ad00da0612109c0b713ae341c6928115013a0ba4974853a84030c4c69f41f391360776383873b0a75075e06d81f281db07ec0e2406d86b20d549b1405380da0fb4029406d80a601b407683f1003e351401390231ffe1e043008a8881db014c03683f1003e1ba41f481dd1ce501b60368097800a25ba036c3131921014e0348053012e0a2c0eb83e7000a0fdc3c08fff208a04241f883cd1fa639540768e531cae0fac8878e511cb218bc33d806d11b9075e04b828b03ae0f9c07641d7800a0fac1f883e71ca23f4c72a85c12142127c1708e590cd2075a04bc3e7046e3322029c20100a6025c0cb8d16812f435c01380968417436c6d6405380a60fc4034820b0402009c1e88213077a350c1fb8f2d0f02090c7ff90450212443c6a4862f06e234940e688dc8427009c1178f2c80a70fc43f380690402014c6a3821184a61232029c20b040208442e0802707e2437c1098d2504de08648aa840d0a0a0b94328866921e20d9c02990611a0d084e01382131a9219a4266910f25f604246839045042b3b3c29d4213896e0a7a108c201004e08449f48d448423437c100420d81b24a6a105cd3f21ae39b2102cf6b07f9080664884db19a907ce014929a80db01b447041e182b64e8a0eec49f09150766316856722ba15dc29986510c4d075e1d384cd0d8a1b2478786d7087d071e1488eaa838b027408a82e906a101a60348c5500d207140e384bd22f236ea001c00300123fb20e3c0690bfe32ea0e2c0690715070e20a8446828b245408040418252051402041c18012023a0dcc567052209440d1906d001a42120d8c3fb0efe3b1414888cb262d06861a4880883270ba408b4161a2f200520a2c6550289045e314873682270ecc05440fd89320fec40581168177048c38a854680d301a407e80bb0226064c9c58c2513ae05820c9c06901fa02ec0898193184a031c6358f0702c305846224193982202ac0998c45224631ac32f81fe8227044c1f8815d8136) (q (ReplayFast.packedGroup 6 0x33a036c3f100060aac0118015000a39440368757056d01b61f880030556008c00a92410f121c842538005268646046c2404780a6011c036800300660fc41558023020a0c3407992410f121c840ea4105a15e3eac1f680490ba6060c42888c881e7000c1f882ab059d01b604b83f10006011c15580231ed612d2023c05300060fc4023806d01e6041401181cf1c5e36ec71683f90f021e4c943410581e6000c0278095020a08240a49099208e042406683f50f121c841628d3f1cce45146e7414987e2134c0018209012a03ac479866d150e10c418f83f90f021dfc3808ec523da44ea082c003012a03cc0829099015604241fb877f029212ac0d741499a7e399c3f58d88820b041473883d51cd1041608283f30f02264c1c941058956127c73340f380060fc480c80f31c5e36ec11e83f90f121c840b285d307da079c69840f38006406401983f1012a275c8c0808301d605ac0a38855150e12e442984d708ae0af416385b90d72212442287ff0a722162036c053199e01b466688cf070a03ca036ccbb008e04140368003012a32440298ccf029232aa036c06d19a104160298ccf19a2127c159406d8006013c82380cd042e014c66786010f023c9404a8c91163208bc2b585770cae335c1d384cd00da335414985b9053901b630087830f161dfc76287870f9a1e0439a8f25093e07641488445203e460c24487e2808f014c160804700da0014728830f1c9d03061368104808f086c7178e2914b247f4023406d8006406400a803307e20f2404a80c11f5646040418109048601b2160c0031976332466782a5812a47f46484053854a014c16083eb09560d0c1f18005076d0b3e0118f7b1a2d0b0600283e31c9d086e0028e52818309b410b8033043601c400d80c0854b0a944eb82c0835f197c0d742c1935a000c152803305820b2402982b68583014c4d682c0858b3dc43c984ab0587105430d42c18cda382457383f685670b0465841af84aa06ba036c00500d908de0028d3b00163612029c3e9046e014c15982a485730ae49b442bb9fca0ae68cf874085670fac15982b91a2e12e41fe87870e921ab47f242b987d63dec159cdbb1a6212e41fc877f0f121c8404d82430d5a0a7a04dc00300660c5c04d8d78856304dc23a42a587c60e7a029c3e300a50a7e7628ef92725014e0018095073e460424180051a76014c6c242999cae010c6a3429585d2349211bc3e3046d0a4e02782ab011600d410b80df05324302141c307121108de0019019073d08b62e58cd68403070445641e7829a079a05dc41505d2035c05d406d80da08046cd8d53042b026c0a18335128a1c6a100c4b904020b046a8420189720fe43c087891e4a1c8404d86ab1b3101b6693806d1add02d644086eb0e061b9c3b386ef0e4e04ac1748265005e0a9407d80b50a6a0eea0f4c669099a11ba0f0c5c521910316247906102b607841c180c5092506fe97d832282cb0fc4001802302c90696151935a82cb060c34682c482c302bc0669068810f021c2254157897206fa043d2db1339017e3808ec523da3bb2006c22b1c19000e006820107ca000a00bc1570c01000e0068c6d02c2005c24a83e702ca0a0c006800300be04e423a8651034a090c12e8087006e31120d2c00d1822000c579821500bd05960068017097230da00bc00d076a005c6364161801a3194255800d076a005c1f28c6c802f0fe43c087871e4a1cd43a487cd002d055e3c3877f0f9a0466762836e802f017c001824b050e4a0c8ab9327056614d40d2400d80be000c0028165001a000c002805f05560fc400b8e53079a07f40ab80370232393c7bc831503d10466002801700be08b469d81192716031c6c241579ca615cc7028227138104660b08017845a055c00b813907ce0464006800300be350c0fe824b07d2137426683f70f023c948ef8fb2802f055c006800300be08dc01b9173052600ec0149153002e374a149c00307ce00346a181fd057108de00182ab07ce003402f8573044e4d14075802910d23db4218415782ae08b60018f7b00bd055e1f38d3f001a350c00181fd046d04661f8805f0ae6003400182ab0ba64efa006c295056214c4001800500be0aac2b983f1001a055c728811900ce396425283b682af0f940ab800d056214c402f8003045a3dec0d68003000a017c6a382b50c0108b60018d41225e39d20abc00d05620aec116800303ea055a116c00303ea00ac7b68d40801b0fb400641579f7e1802006c2b1000a0a4c1f38e511cae003401b829f1ef20052006c05f00060014300877f093e38141168a3d002a00349c58156852714c400282c307ce395c1498e4e85870ac4001800500be0f9c7288e571c0a393c24f8601089228f45ac877e85630f8c15842bb8006017c7bd8d248573499468b42b58f021e1c79287350f9a0692158c3eb07d214c408cc003000a017c69d8e5705620bdc12e81188563000c83586fb0f9a1bd439a8f25000a017c0d681a4853f000c002838f00be0aac92b8287246d069676b8fb30c0627bc0d293268527000c00282ab00be06b4149938b1b0a495c4cf429395ae487c3c087871e4a1cd43e6800500be000c94182871f66461c993865b034b0694149429580be000c0028165852a059466442958006017c1f3833f00be05940014293868e147a0efc0d10a41017e00281df00be) (ReplayFast.packedGroup 6 0x26c0b3808907e2005c00f80cf024a016a04dc167002a12e41fe87890e424dcc04d40cf82ce00540ba808902923dac06741af82ce00540ba8053002e090c1398cbb13c208120c1cf89002905a63c0877f1ffe3b147a2807682cf059c0cb801482cf000c00b921d012300541cf829102ea08143bf8ec501220534188410586a63712074c26f220d005695e801481670fc4001802300a6005c00f80ff04de085c07981cd0166013c06f801700a60fc4001802304de085c03a803522120084146887f1e2902ce00283f1079202ca00ac3f10006041400b800307e2007c02980ff04de085c783801508ba32ac66880f3070a487c0748cd70f06013c3c58169208d00561f88003002a04160118053002e3c1c655401582ce005c0298003002a013c90e8cab199a335c06f83e3096e04146674167800600540278118802b005c029826f0006487410b800507e2005466d80f3035207346708e53079206ca08cc00300a6411c00b826f042e02241f8801f0b8a0b4416a839d0e51041600b805304de000c10b8035221200841468ca110fe0192079c5c5239903a666b8cc9096e4ee2067c3f1002e007c25f82a30d5a224a065c3811111014e02980cf019603a4044801707e2007c70886ad09720c22074c01707e2007c71a40cb819603a40678053219a38b41568f4281d3033c0298e091bf629b47a140cb81e6033c029817501120fc400b801f0196041407483e309720a8c3568119075e299c26b8a2282330fc400b801f0b7a016a074c119097205241fe87810e6a03a40ba808923e2051c3bf87891d8a1c848c4809a829305d465d820512b2333a08cc4b901120fc400b801f05461ab40ba83f1211e04941d78a67145104160028e2909720a2418440cb819e014c6fd8f890196014a067c01700a60fc400f80cf1c220fc400b801f000648742f48cd4819f033c079c19700a5033e00b8053000648746588003002e48740ba82ad040903061158dac80a7014c06083f1002e007c3f740c1a112014a059c8dd1ca618bc72c406d802e0fc40018023003e0e9c9f084cd0cd218cc36283870d1617c420f81e880a7014c059806d07e2005c00f8dd71b9e06c46e8406d802e033c00180530166005406080f3078a013c1f8801f1bae36b46e88dbb048e01b428a84f1176e0efc6b3813f122a26a2079c3f1002e007c6eb8dad1ba637446dd849f03ee0a24123825a819f014c0598caa8183014c0598003002e487465540b38006005c1f88023243a007c66a8003002e0fc4011921d199e32c4156860080df3abc225405387c6014a036c3f1002e007c0018dd71b5a32ac90e81671b75016612c8dba80a70054001801707e2008c90e839e802f005c0298cd3045e469a029c017000a3954934801707e2000c02982ab004637540028e5507ca109c73f40538006005c0228e3300a637540028e55009e12e402c806d1e8642641368217208e1e2408482d5019a1c849d8406d802e383c0298dd50e12016600b800300aa25240298dd5006639ac7d580832302042412182151b1d014e00b8003006638cc02982c90869014e00180171c660114029804f00b242641369047031e4a7202cc017000640640298e330066013c8178e0f1cd6011420d841505d60ba452b4053802e38cc00b8003203239ac1f883c90182383c1c0841b082a0bf2023c003122234ea020c0031b76025468b401793a2000c1f880530082008c00b804700b20f9c6a08d17248229b41d5405980da011e00b804106ca014c0208e2f06d2005c082805300820fc4001802300b200cc02380cf01e60ed41f2806f07ce03340598d651a42129c920838f0f121c8499a40b3800600cc03780cd07ce0ed410e81ad0a62052405982b5248102ce2b3936904c21f143a18d0d1e4a1c0439a85750ef627bc2738411016503ce067806d80b2014c03640cf80b2010400b811900a638bc2b580f2802f000c1f880410046014c0c180cf002e073c0dc81cf035e0f9418241cf802a0f946f881eb1bed005e00b9311233906be0028a2f1d19033e0c18053008201640d780ce8373129c8ce40cf819e0fc40018023002a0f946fb824b09e20a148ce829f1ace12543dc9395056106be0c180cf0306014c020801787e2000c01180171ba1060e0c1800500a601047178e29029a49041f2877f0bc638d20c1c04101b9059600a814987ce345a08cc3f10006008c00a83e71a29041602c804126aa000a079c0031a620f9c8c08e29258635e206ec00307e2008c6dd40619d8a1ab4048404180820164023800300660b2404a81d6808301644eb8059008e014c00180330592018406e80051c0a2e2c5c7856b04a203cc0208e4e81e700140ba8003012a4604239823681bb001400180330592005480c83d51c9d0186001803305920c2a02cc04700a6333c02c8cab00c232ec92080050f0e1dfc66487cd07ca335408c848080c3016465584a700060254648839f029a0f943c28cd480b3000c1f88023012a32448fe805908c2332202cccb100b23334224800307e2008c04a8c9123fa33241f28cd5070a106c2b38f6f03460a440ff906d0caa08b4408405980060fc4011806119924f4c02c406180060fc4152802280b332c400183f1004602546488b1516320f9466a8059194211540a881b880b30f1403980dd044604d4030805902b2148c11940cf84c2))))) (q (q (q (ReplayFast.packedGroup 6 0x393c28b85a5002e38b2036c3db13ae48740368d4d1c2e040c7484053999a005e076801707b6014c0438ddf187a49341ee8df4810f014c65580dd010e275c6d68dcb051e30da06ecd1902ca3032043c087187208fc6de408790c2059461a40539ba632ac1ed80531b76372c4308d1680a7275c90e8025950e021a00bc0ed002e04e49649019004a38340298d43012f164c634405380a638c2012c053004a04e496490192106090c2c880970d5a0afa04bc25918890096029908304863de401281392592406426583db012e0f3c08c840480a747841ed8052802f3344076801719220f6c66488611975005e00b80dd1921059601e90fc81bb136c5fd407997f632c466b8045266600ec06c80dc802f324466880ed002e00d410b83db0556132c2c8816507ba09bc03c80f3199e07c428b8cd7094223d20b2c0ed07b6055e664914f19a5005e66880ed07b60aac00b8079196201be0378176802f03b41ed8cc9002e334a076c12501da052e0018dcc81db03b407841498006315c12c8c4880bb0734819404793ae382469f8c651cde00c40fd80d9007618bc02e80470dba39ac39a912302660772092c0031cb5021e68b80871b5904666988e3118aa37ec022803b0871040e277808681db000c0768d3c81fb000c71540ed816e03b407ac0031cbd03b67bc8037019e00ec06c80031c0e03b46c340f18006332a06ec62f008d033e001901918c502d66698207192102ce2e3818b04e2162c30893c10ce1026e02882a8812f4064841813909960f3c3d384048123171c4e7840480f3332471491e11b95014e80c83cf00a501b628d83b313ae34fc6c48e09008628fa029c13909964f04198404783f613bc02e86d50a7d010606c81c4802f002480c8d17229e374a004cc91229e3342002ce4d00070014001800907e2005c00f83ab1cad000e02383e700a601040028003008e02540ab8e2880830fc40018047012a008c02980090b6e0102023c00300a601b40238079012e118404884a7001234c43158d2480f30fc4001806d0046002468b406d8006011c004805307e2024423c80170b8205e46a4806d1a7e15bc03c80051a760f1426980fc80f3002402383f1002e007c00193e101fe094c13f8d25026242fa036c003008e005c0d483f1012211e42e0817900a600246a48d250ade00bc0d1824f00da345c03c86ef0dda1c9c39d8f9120fe047c00484a71a4a2cd459c80470a62000c02a80d725be06140a581cb052a06d2036c047002e1704036409780a60014023800907e2005c00f8d3305c606941cb85bd1aad024600480b51a81016e20d924f11c9014e02d83f10006014c04a802301ea026c04b8033215e3eac1f383eb00920adc26980f11c5206f4717405b8166000c0298095012e02441f3918100b60014067405b8006002402d8a2a812f025c02940b380a6000c04a83f1004603d2029c009192202cc02940b5800a0f8c69d40b38012000c00b83f1243a008c68b84b9071e0a2a023c3f1002e007c0238e7b07e2000c05a8095004602cc0238017003e065c6eb40b5808e00241f88017003e351a059c04700120fc400b801f0006351c66a80950122008c71a8e1109b2375a035c7c51add014e0048017000634c490e8c90808f014c2db804680a7037405a80470556014c04d83f10006008c035803301660fac8578fab09a60124078c38f118502d605a80dd81220014004896f192102d602382ab00a60014001806b016a46041f380cf850e005205ac047016700246a184d91a4901ae0238cb104b23342029c3f10006008c0048164808f014c02380090006015425c806b1c5a487c3c0877f0f261cd405a80b3129502d671684b902ea10f471680091a620fc4001803307d642bc7d58e2f09a6090c0248109134a4c5c0d08dd880d7014c02384b900d602ce04891291975024600b881f000501ae00480031456016c10f8cba80b70024698800307d646040f98e2e80a7000c00b921d012a011c00481971921011e06e8003012a002400b8d431a2e011c02780531a7e487c3c1878b00b6085c137904701e603340e18d4880b7000c04a80091a7e005c90e805b1921014e0018047009e02540048d43002e0fc400f80531a4a085c13783e3208e03cc6a080cd139a352424f86010c5e19ec3c387830f4a1e2c35086a5088e19441c48411059a3adc1a5819108ed014e0018017243a02540048c9100a609ec6a040538012040c0788d06808f000c04a80091a86005c90e8c9107e20f240238a591a82014c69f921f0efe1d9c82780391da2016e515824f09d5014e0018017243a02540048c910982014c01a821704de3ebc88b40538012005c0018a2b07020a5405a826513e6294c208858108dd002602983f10006016c15580230012005c00f8dd680b7016c029c19700a5016e001805b009e0fc400b801f0012014c6eb8e3502323a0c2ff8f7d1cda1e047ff80b280b70fc400b801f0012120a029c053002e3c1c1f88017003e3354004c00300a6002404483f100b6118400b8005003e01ac00180530012059c230818880b7005c0298f07012100569958d848013005c0448167002a0fc4004801f0d5a060c08f81688013016c00a800901360ff2004c08902ce0fc400b801f0d5a005404d877f1d8a023c00080090f121c843c08701115a4dcc716409b82ea12cc7b4405b835e) (ReplayFast.packedGroup 6 0x7740b385370009005600d80151a8600544eb81d51e0e0f6c69880530da6354a029c9a31a75005600a89d700a631a4718906b071e0bb2029c01513ae01ac09b91250b220a8c356809700a60aec635409782ea038c62a80db02422462035c9d700d64494084810300a630940a1838f01ae025a035c9d702060a240298c2500d631aa081cc5522ca35e2042c1c322ca07aa00ac9d7010a460478383db002a38c415c8e78802b040c14488610029040e1488e3325fa38a2042cf070109025e7f39188810b275c07e85910ba60a242c88121010a04dc11a408583ba0e3c144826102061f82035c2610286484200dc0850036350c0ea83db00d634c40f28d3a80d7348c3698d2680370214035801b1c1a025c718401b82ea089c2c8801b02ae0a240fb80e30546035c497415798aa036c015828f280238a41f18e2e803737ec14488610036311c0ab838f048e1f820abc14d07c6313200dc0db268a006c835406b810a055c8c083db00d63834718836d0dea3bbc8c481431b3101ae035825900df01bc714406b9bf62184035415781ea03f412c81668153053421693e6810b02a490e8157010a07520abd21d02ae021694c808482af4874138816703d600ac0ab81371e9a1bcc0804157805645dc081c143038502a6054843101d60a5408192c11149040e06b88288153055c0c3817501c606ac0818e790ace074c121818f0076036c3fc80a91b19040e0818c6b01b600ac0e841d398d2036c133882083a34afc84941ab830e31148b28d6c831f002c61541578066020c121917301360f6c14881571c1a394c29b8e7882af15bc0ab800b1b1d055e97e81031c09026e07a816702060772047c5cd043200d497b8ee1078e3b7c9798405009a130c45a860b0c6a4b8a045cccd002e03c4045808e80bb0b7402e408b81163242049ccbb19a6333c1458cd68117022c04d803b256e024a04dc08b17f5024e36d8ff517f5022e64883db01160f746648293199d022e0c780350b22085c97b819f02ae171c13783dd05aa0b440f891070e7e3d4413f808b0126324c64c8add193d022e13782170b8e0b4416a83790556022c590809a8127276c0498cdd20663382049c04302ee1dc437e8093029a33e431781d082af32442c88157033f4bdc10b8035078e173476f92f3009a045a0abd2f702ae3342005c10f001501e62e78078831f0f74661918d1979023e0478c90822f22d419792e4812309440e9408f81e2005c047804319620f74667824d034605348b7408f87b63322040c12105d2045c2254053a0d6036c801401b8dbe1bda00bc0191b9e005c00c8053024a020469f8591011e0a8c0cf8037259228141ed83c7043a3ebc97983dd003606ec0c780c30c16106c4e48a950356493a047c091011e31942c98e2c833f38b44a38c64811f0f7428d808f0123380404889471895024628d83dd1c02387c19e8d728103005c00c805301020492047ce6707463622040c08118ca0f6c1ee81db1c9d02062e68fab078e088c0dd840480a7333400cc0170032014c1ed814a80a732ac0298d170102052c1ee8fab230204246b38dcb1b7619046e840819b76251c61b40539956052c1ee85910102012c029408584e20244042404b8b9a00cc111804b1dbd02061ee83c700a7372c6e8924d186d012e0388047809a012c5124019802e164402380530272023c265808125920f6c1ee9083003209dc2df91e1221e0a3423893cf0c26160c791841f0bea067c427852f1de2157a13bc13907ba039c13b42819c5e35e492a82811c51039e2658139016e039c19840e1a0ca0462047c1d5019e00ec07091e1201e1b6c762823f011d038606789470cea038409c92c9016e058e0ec81670746070a073c139074e17f4a0e40e182722abc79b89c70c2603f420f85f10bea04e49648aaf1e6e184c28884c10cde0f8c1d385cb283a0f2c0cd852501ce058c19780e080a7005c142805285271ad47774285808e0f745fd83db05090a2e144856715fd0a161658cc884f7027408a93af22423c82001c0031fc5096e001829a847f000c469423d800621ba11bc003247908ce0018ea2845f000c673422d80062ff210fc00318fd086e0018de8842b000c72242098006391a103c0031c8108160018ce283ff000c74b41fb80063a820f9c00318f507ae0018c6283d3000c5c941e780062e5a0eec0031cc107660018e5c83af000c73241d5800634f20e7c0031cc5072e0018c80838f000c74c41c58006390a0e1c0031b0d06f60018da08373000c6b841b5800636720d9c003184d06c60018d94835f000c6be41a5800631f20d0c0031d39065e0018cd88313000c7424183800638e20bcc00318f105a60018c5682cf000c7034119800637fa076c003189103760018e188193000c65a408780063872036c003197d014e0018c95002e011c26d8bfc808f011c1e384cb080a16fc2e683dd07b6281480c8053043a00d49798faf003603243058331031e25f466b83911975014e265840507ba09f466b8ccf0c9e1284503404780064064665401781da005c0238d1d1bda0c9c1ed8ddc808f005c076859100a601b40238d6119060364014803b20921b6c76281c7011d011e1ed8047010e31c46a6823f1c75021e043886102ca305a043c16518b1011e1e793c1008d01b664b84db17fd014e00b8e6901da014c1ed801700da)) (q (ReplayFast.packedGroup 6 0x19e007809b00e607ac01d808902ea01d400b841502a6070c0ad81330202448c89280991e9a019c12187070e7603820a9c1eb046219dc370900f03d5019e0978066813f078c154407387ba01cc0448175013601d400b800f03d6077483581530de901ce1ee800f03d603f404d800d80e607740b3802b0ace07a40f3803b011205d403a8017082a04bc06c82e9001a02c41e9809e82830ba41d9809f01610476262815b026605540cc40a788ba0774075816701ea13bc20a815c80e702240ba8075002e02ac0e181dd089e159c20a802900e5026e0a08161001f02240ba800f01360f744eb802281370f740448175001e01d400b8033004648740ee856701360b2428d80050386010c08e80a6813705d4044800f0046487404d40fb84ca03ea033c029239d007e00f8066831b00d40e44173820613f207dc02d01f505861ee80c5a1be07aa007c173001d02962b9805b10c22ebc01681f0811f39a44308e4e80b72e3c5c5803e801f0504004818d014a11742c8800f098a023c5028e37095a016a007c0230b2203fc0ee93d3000a00b420a812d0522095c80e86ef0dce1bac3e0873b1d8a1c0c9ec9183247e075c007813f098e0582052c3dd0b22008c09293d30982031414880a4831b0f741f1818c814b00b405281c2831b03d4193800482e70aac0b6c3dd004505061ee80f08187159c1358ff281831054039c0d9001b197c09784690f221e543a88703002202ba004c007018232ac003c0a1001a00240c680c306a6001c6588173140a0a24667814119ad001e039800702da06449988594832311340b6ce6926623822003c08b196233446678449092e001c66983db19a20a242c88cc902da145c26785c3158e4e6451b418d87ba02820b9c59317f505b66688cc919ae07dc0bb851702d9030e004800d00e732ec6fd871d1c59001e0fb825d09de4ce400381b680130284006800903b60f7412782ab0cea16440c883db00e6030c11a90db07b63184021856f1275030e7058c451c0a112424b802702e64a243438e13027e0334267906880e70f6c2e683c71e2628141118073003a106c20281bb27e206540c686b10186419c0808583081e3adc1bf85028323094420d875f18ce4c74096841501b2394441d8827032248aa128c5cd078e3c4c502822300e600740168405048606ec0c681010b7601f437787c10fba0cdc739424f87ba076c7338e0907b6393c214824f07b638242e683c7044601cc0958381080a06ec06182e912d9093e86d8c64847f17341e3822300e6007420281bb031a4c5211ad0db18cd082e94c93c083b70f740ed871d0899076e1ed8e091cd20c0c72741ab84d20e320b6c62f0a7901e61ee8cce8013028400483dd0b8e003404583850836333c24b8ab507fe2a6a004c00d0142022c004807919a217340b683c124564f049e48cd3092a106c1c28567199e335c32a88110aa105b6669856717f60f746648203199d05261d9814880f30e1420d8cd10b9a0f1c54d4009996200241c2841b19a614c407584ef00f22ae2004c531070a106c0048cc907864f043f2853101d6334c54b8abb19ad0026298800919a5052632a8550820b0ecc3ba81768143003407881670e3a0492001c00313cd006662a8af315ee05b4635400d88ba0064006810521b60282082c45d003205240068105188a31540d581bf87b63182006c105001a117400c8149031e117400c820b186d063e265922b07ba063c01d900f0dba3ffc4408e05249a382a0c7cc6718c231143d0842902560ba4612813502aa4bec8f584330c2627620a4c45d003208ac0b3410588ba006400681050292063c6d68dbb07b6372c0d5ceef21f61bd20c7c3c7099610142df818f049e09f41c0854c831f0f1c26584050b7e00b45b38b631bf605b470741498046052a037c22300dd04160d58104822f07740ec926f0975041600682230b22059c037c3c70b9a0f6c0388405022e132c7a4400d88ba0064006818f00de383486d82af18b901be22e801921be117400c800d031e01bc082822b188630cc14484cb074a0e241c88c530cd2170c0df4105a1be00b4082850b04b2317a082cc43189e2bbc575816c80df052406c823f0fad016626585c72811003622e8019031e076c0068059020900360e8806f0019089e77785270de907c65d5816d1cf101be017824f00de0a240fb8efc83b738340ed81d11b59076e6fd88611c0907461ed8022831f063c0d5c45d045600620acc1350996171c9e791eb02b219ac0e8841e817f04d426593cf23d6184c20f840b273a02fc8308f0f074e173ca0e850d0d8d01960ec81d700ca070a0c7c45d003236b40c781aa83a7453c702418f9c1a04d40b384cb07b64f3c8f58159031e184c707841f0b8e07462fa939d0a1e500a0d5c16707b60f746b68e050f42382a0c7ce0502af12ec9f5817682070f7c00f40db826e040c192401b802e022c0c3801a8143251c6fd401b803602840ba80e302ea0f740b5815701b6051c40e415781ae20740a6814318510286042817501c604dc0b380a102070bc430a8619266d002e00581c28143035c192401b802a05d42c8801b07b60f1c857918100960f74121828100d70a240ba81472421006e00a801b00d5025e09b817501ae048448c888b01425062035c16701fa15bc1228bb710d600140a6805387c6076200dd21d05ae) (ReplayFast.packedGroup 6 0x3c202ec00d001e05d404480a1224604cc0b1404fa43a171c0c59299260202ca010c021001a022402e89d7009e2fea02ec00d001e05d40448009243a448c6338c4502660e8c6124021801a03c490e81ea8033008400c81750112005c03a8007001a003c033805d0112164435683db00d209041bd8c6080d331549268e2880bb164413785c7214201941058e6900ba39ba033c021003205d4044801700ea001c006800f1cce319c03289471c5d01968508058804300640ba8089018a005a00cc00d02ea022400b8075000e008400c8051940a0f1c2df8505043a3ebc4bc8ee30b0900662c88089001e00340ba801700ea001c00c8021009e0a8c1ed8051051209240328067005a089a033ce4f025604d44194065851201d443f92491b0a21846c6405187b602247168e29099610a40958281026a47ac15186ad241a2592027c591007309bc2e38217253a0b441d0839b0063085c1378035013e4422010c01902ea022400b8075000e00340078591024a008c137821701e6075c2508031009e037c011821704de03cc01a9109025600841468064806302241f7401982ea022400b8075000e00340078591175207647338ba507b6132c72880191c5e21842fb8e708033132c13785c7042e0b54168839b0b5a0144034400d801e05d40448039003201d400b800d18d639cc20a80d901ee363c81a80371c1e112c0978192801b02240ba801900ea005c22e800d0072164420d803100c70a8c356926680630f6c4eb808902ea01d400b8567001e00c4014806308920302031c03b13ae02240ba8075002e003c5d38ba31c16394420a80d9025e0502018c56718ce311432f803080b71efc3cb82c2803300640078e730072003463583db249a395200cc01900b600e4039401980b600642b38175011200e4006800f002e333c5fd8cbb0892125c01d906b01261bd426785c90219016e00c8039001a016c0318067004e0c62033c00f18ce0234267928524563182031c05b001a05d40448007003208642e685310ace06b401c800f014a02d401380bd00c628641358f6480c7132c1ed806301121da403392cf026a12a205ec3a715860b4c1218440816b003c0ba8089000e06b429880a507b6318482193e50ed102965d38c67174609ac0d3405b801a05d404480190b9a159c01c800f002e333c5fd845d0406197c66483c1278219cc48640198ace00e4007801900b60294039c073013102966678bfb19763344224906b07521eb204cc35318a9016e02d809900310236637808d1eba2b9204cc5671ec5016e00c8cd1001e333c24b844908ba159c00688cf00b6335c339867b0c5e1a843fa8773102a2034201881680b711242b384cf074e173c5418813232a1ee43c8857706b6119a026c59104e9006601c81750112005c0268257091a00b400c404d801a0f6c02d804c80cf009c81240639e4a3ffc1358ae51eee31ba02dc00d00720f3c9e0808902ea005c02d80bd1cb1016e006808902ea005c2b380390b220ecc82187690ee6115406880bf18ca0594734404d811205d400b8039001e01cc6334039809a00e4006851b011205d403a8017001e0f6c7398d8f212a3952026c08902ea00e403a8017001a146c00783db0ace42bc1218fab0212013422484970cbe3d7c233404d9ca218846c54039801e00e40268cd30ebe39ca026c04d007205d40448007001a003c2b38063140a118457180670892125c04c817100b502662b3845d1c52493c0a48e3680cf38bc73b8263116d018e00683db00720134044800f00ce018c22480a50131019e6648cd1016a32ea026c03902ea0224003800d001e164497b804d00ce39cc72a8e790892026e2b78104809b085c97b8035140a0f1c0264067801a00e403381750112001c97b800f2616394473881771e36030a033c56702ea022400392f7001e333c66492771275013676f8ee10b9a3ebc026860b116900e60068067007239ac0228e3303a2132c9da88668073019c01c800c80c723e4717403982ea0224003801707b6003c12b8063013628141e38ecb0072159c070828900b605c47668fe106ba121c13c40e1817a38da068c0bd1b25026e0528e3102ae38a204cce31238238a2031c257174e38bc5d181d10512034472880631d99019e0448175002e001c006800f0b224bdc0338e731cd639540cf80bf0f42363a033c00d00ce02240ba8017000e4bdc2c8826b01c2026c00681750112005c03384370131026e148809a81c3067c11f409b801a164405f8e4f25fa39a204cc1750112001c97b85911b1236140cf914f1b19019e0ba8089000e4bdc00785911cce39440cf914f1ce10036044817500ce01d400b800f013200340ec81dd03d60ca407e400d8132019c00681ea813302240ba806700ea005c007802303b207742b3809902ce42640558109038641f411b90a6813302240ba8075002e197c2b3800f03b200c624b8449082a04bc01882e90aa2004417a406780ce0aac01181dd01e2079c0f481df03d5019e03380fc80e7009c077406783ba03c400781d900ce4c2c092406781e2003c0ec81dd04d61de405e84bb0386075c37786e7026a0e9c266873b1d8a066c09f82910425003e1ee8067128e019c144809b00e6022400782ab02ea01d400b845d0b22105409780d50366056c0998101224a0a8c05180ed12c60ba420e861912c1))) (q (q (ReplayFast.packedGroup 6 0x35c04e86d88043006c004c009003b001c66a401b801e006c1ef801d0066275c7d591810106042412181dd02ce070c11e81a3028602744d7401d87be003c00d80e3010a035c09b909901b6059a00dc00907be03c200cc0091975003e0078125000e0f7c736400f800e003c8ed81dc801f12bc00c400d87be01ba004c00907be0024003803500170f7473a4009823e3d2c3768f91276e076400383e9039d001e0058089000e422400b400788ba106c2c8800901120a8c02e80090016001c6dd400b811200bc03a800d00161174783801a8017002c00783dd0061003e006802f00ea136c0048c55215e035c1398dfb001e493c040400d805e002c0448021001a0074857918104860f74035401d89b6002c0108c6b142e06fa006c021051200bc00584db0012001c2c8808901ae00c401f83db215e090c00e808f1c9e0f1c0068989072e39ba01fc0d70b220074632403181ae0a2401784db0012001c2c8808900623eac084801d0152399a018cc650002319a010c02f0016136c00485910112315471983db1f5638a40848021230235e41ee809d0d5a138471740218012002c01784db18aa0f6c71483b31f56042485782430ace16440448e2d0836493c257916b1c5e0b0c3cc87c105461ab49ef8021146500be044800b005e022c018811f0152047c46286448063002c004803107ba38ba018c089005e022c004811f0b2205349db80610e3100be00480070b220224017828901ae0072017c0090b22022465d9209005a1b9c3758ec50e0622b435681c08017002404480fd005e07740188075007e049400d9125026e15bc123800a807f002407e84af26e61c6c02f87188063002407e84db03d603c408f803101ea218400280a900a500c608f80fd00622314002403188c2018a00ec45d082a106c447801d104d00be0178125001203f40f481e7007e03c42b382890b220224151824b071e025c005402f801201fc07e4001882a048c06b91410002035c9734021898638da00ecf49054e0c1c3f8400f8112117400d400d8b924fca004c00f001200840258327037d0026010804b001e0034004802f003a0f04630917d005a047c899402f8096003c634401d80620074006858f0a5200ba01ac11f1e96053418d86ec8043003c0048007004214c410740318096003c632800f000e0024071841b140100be025800f18d50086025801d001e0694850802e803b003400e90010011003e02a801d000e02242c8802125ee00c40238035001e39e2023c21704de171c168802505a900d61938e54804300840068009052200b490486e70dd63b1438182008043049401081a9005f00c40ee402181ea0494006803103ba09bc12980e9039a104c0eb401d801a011c039806900f200340048007011216440288127095e00d42e68223078e01c4066801d005e479c3768f91030a0e24010401d80a200340048035078e088c03880cd0b9a10142578127003a383c1ed83dd02e6090c27d86ed1f220c040bf401d878e088c03880cd003a003400480070ace04440464051801a002470483dd00a2399a046c4af024e01d401691e70dda3e440bf813f284235b2039c00d00121644034808d00de01ca046c047006b003400480351c1901e61158c44808f011c1ed806880e700d46224069801a0024031c03502cd011e02383271c0901460a68564806b00bc01a4047801a00b40048035823e4c8a004c00d21be011c02885c7001a01d4044800904de001c2c88c37055619d401a821705a20b54a06828306f22d6c072906e80a3001c0a54047801a437c006807501120024003859100a2011c61b800f1ba50146006807501120024003814b186e4bdc1938dca8097437c0064047800e086c018c529001b136c006402586f25034018400fa5ee085c01a8046801b0034007802513ae012c5fd4047878e173476f804725e5012e00389d719564bdc0254025801a275c0784019829e0b0a007c08913ae022a006c007001e117400c800d01c6106c5008c36801b001c044859100a248741ed800d004a018c257806901763952034c067064e39e2033c4af0175018e70781d31c1900361ed800c80a3022400483db0097332484f807880430b4ca06828301c9006600781eb000e03c40a58167243a12bc05d81dc801f001c044808b003604946328591243a0f6c7278e091cd60244734800d878e012a003c0630112008400c85910d5a1214003802100c60262003c019001e11240ba8089004201d4031804f000e00341ed805106a6018c718809b1c51003e0ba8089004201d4031804f000e00340078c671c5e0f6c0288e5110c239c2031c063004208a400c40638b22003c006802102ea022403a800704de018c2e380392142082c16e8c6700420064637856f082a04b433d881922d5018e00c8591001e00340ba8089004201d4003845d0836018c24b826f03d6085c2b78415025a03cc8b584d1101d018e137845d03e6085c07f841501e606840c684d11d36428c0fd405d8512499a010c5910042022400c845d0836018a027c02303d50086006800f0b22008402a805d0b8e013c4eb826f2142082c0e682dd199e33448198cd6809f003402e85c70042006422e800f02ea0224004912304e2013c09983db044207b422e841b0076019c20a80f71ada0ba412689f480cf394470581131b150176006805d1e0e) (ReplayFast.packedGroup 6 0x1c6c0f581cf04b600a420a80048013076498681c2800b15bc143800a8007000c0928005039e002410a82570fba0fac0e240098262008c1248009043e159c32f8f6080133ddc37787c126ce0772002c125039e03c407e81dd27164d9c0e187b9089e046c1f380048007000c783800901e1002e380873522fe02ba004c125039e013c07e825f0011000e0118003039608240e38087001608bc9c581bd013a1bfc118400b83ea4c1c37786eb0e4e1c0c20a80fa8007002c00783e70046000c102820702f206249c581f5007a01040da400387ce008c001822d02d24e2c06a81b2800700ac001938b002606c40d7803d01b207d479d9156800701b40cb81f501b210547fc8fc70005004e29d82a10e6d003e06e80c902324e2c06a81b88017008c00583e7001e081c0bc818903ea455c399900a801f4c1c377873b22ae008487181828017094c01180dd023203b4004c131004e01ec37786eb0e761c0c77280d91225001e9b3932f26d1000600782110026117400480070112106c025801b000e0024009845d0062000466a804b001e0364005802907ba448c73a813304f63642009c0190026002400380890d5a38d4018800f004e0024003825f025601f437383db1d8a3b3472b4019801e004c02a8031001600240008007003239b40c78058803300c4000800b001e0154004800700ca39b2009c00f0062002400080071cda3354265820d07ba36440fc8e74801f0024003800f18da117420d8009000e0224009804b0035004e018800b00120f6c90e801d00620f740048007025a395c2128e74801f00240038e6d001e00240038c6d00620f6c0098001203200d2009c009000e04ac72b88c51c69003e018800b001200040038089001e39b4004800718da00c4000800b23c200340ac803500620f6c1ee8009000e39d472b87a11b21003e00780391909003e13785c700ca4a7410b802505a1002e0048001000e02240058e7f001e0064736841b0096004c00dc2a30d5a223a009c1cf18da03644eb8e110cbe04bc17480b10e061e5400984691cea113c08e8d9080330024003800b0002073c73f800f18da036404481392592384400c801b1c6900661ee80e6801f00240038001039e40641ed851b1cda395c1bb8d90801700d400780070012002c0218c6c801f001c004800b1cda00d4096800f1cae109473a83dd039d003e0058007001239b473f81cf006a00643288001003e38d4007826300761254017401f839e012c1e18e7f1cda4bdc9e08e1103563a0a005c0350012001c005821118d9002e01880350032002400383db1cfe395c0058e350002132c00f84ff23d604d43738613083e3b140518239231d002e01883db000e002472b8035001a002c004800700021e8405f8d90803f098c004800701120f741a0400f808a00240038e3504c639b4000804b0ebe0e3473a8e830b9239ec007816d18d90066004801f0062011c01a80071cfe395c0288e6d01120a6400c800a80a3001c000800925f63644004800707ba1e8473a404787b600c2021c2291cd900ee1e18404806b002400e401f8062000426580070012007c66a8e6d0ebe39d2018c0070012073a00fc4c5039d002608183df03ba0f7c1f48008802710541964009806a00240188013003e00ec07e81d704c20ee201fd24d0009004e01f81d90026070a01fc001016e02ac0ec8167024a11242b5802b018100d6021803f0069010e01f803100aa00240008043007603f4092869703b1010e05580a7024900fe0188009000202dc01f81d901fa13c40e1403f800204e484c80eb01ea00fc0ec805507a2070c0a88335130e0cec535403f89de059a01ac03f024900c601a8031007e07fc00981b4807f031c0e14035801200040998fab03d500c600480cf000100be096841508b64162010c02302d1004e19a845504aa027408a8f21251e1c4c00992ec80130f7c00440198ad624ea004c0f107ca001402183e9022d000600380010012375a007c0270a4207f428c400987be052c000c00f00620f740078001006204241ed80188003001c0078009000200c47d580d701c602241ee80468013003c01883dd0002003c044816b000e00fc01a882c8003003c003800101c6035c028818700110006007800123020022000c03107ba001c73680011ce90066003808901ae39d414c914280130024007c103001e0e3c01080190556001c06b841b0096014428e88c08043003c00c805700420e3c00380d7005e10046c8402f800e322c6178143021e00ba010c02107ba015c0298021001e0aac04480d701c60e3c0908137123a0ebc7f584c9028a0ac449289231f9210ec494405780420f74007801900a646041c782ab000e02240b5803f109a1474210405380420f7400c800700a6128c73a4053801e015c124805280af006400e4053823e0d12028c41b104e012e20a8e6c808f05ac40e803f828605346d34035823e042c654402f82fa1f7c38d4021800e00640e7401b807600a40fa92c500ad00661ef83e907ca07648c68004801f006c00780071c69003e1f4801b001e035c62a823b1c5d003e1f4801b001e006401083db23020a02010c01b01f9006600c801b801e001c00d8021005e061c63691651b2100c600381ce805f001c044803313ae46040418243005e0f6c72b82991c22044c6c8402f8466021c0de83350346)) (q (ReplayFast.packedGroup 5 0x42bc020859105463c1c010800b215e1ab4024824503ea03644c6832b1265002e010800b02ea01d400b800b04e6001c00880130266015a008c01100060f6c8ab87371e56010477480388023000c2c882a304e600441e382870002032a008c00b0a3609cc008801381aa013a008c00307b600cc0f28038801709cc121800300160f6c010802500220f1c1c7801300621b4c7064013850e455c77c87411fd200ca008c00304e60f74024800b04e60e04008813b00423eac00a838f0025005617d8feb1d62280c038810706d60ce414b401385d2227a008c003001601d400885bf078e17dc26480268023117403a8014801709cc02480210b220a8c001800b03de07dc0fa80350b7e0f6c143804b02de0bec1ee803d086610a4448400b850e1644151827310ba0894445838f0049001e0018005800a002c00e80070082034c00883dd0075004694387910f2a00443818a54800f001c02489d70041001e002800700390016012805b003a159c81a8133000a00dc01d80010892197c0978013082a0f6202dc05b0042275c024805101f2007202dc01d26ce1ee481c8050803b006c03a8017030e0f6c02d400b80560f7402e801d00563eac08483db0ace002c01c803b004a41f428d879126260142005c05d003a42bc033804904da12bc005802080bb00ac7d583db00ea117409b801700b70f7401c803b0d7a014201fc3db00710046008870a801f105400d4003800607ac015800f00560f9c01f405987d600aa001c02b07da000a000c0010529015e000815e80ab00046a2405380022ce2028c0011a0d013e0008d0280970004609404980023492023c001192101160008d48808700046a340418002304201ec001183100ee0008d408073000469d40358002306a019c0011a8500c60008d268047000459a400984be118a001c02b012a03f4001802b012a008c0a581cf071e0b8a001c0f10056025407e8023029600cc01881cf000645cc1f5800880070004001403187da00aa017c4bb0dce1d9c37787cd0f8200b4095826b0ace49c428b8ae50236457488c910d1eae165c321840709d213b41b98760805700040ea402788ba009c04592bb07ba46041d7816b14ce051c4c2402788ba005a012c0011a2d00860008d30803f17349da401d80360f8400085910005006e0008d3e802b005400b4019a5460bac18e82d48027201c1d68802800b04cc0bd400383aa049400183e7012a0672001c12500060012007c3eb03b1002e02d9366800b03f40a584af071e001400590af00660fac7d5804909a6106c20a8a7e80170e3c094813d082a035c20d89210a3a25c2002c14b0252035c1c784af030a) (q (ReplayFast.packedGroup 4 0x360218021005a00ac265800d140a0114008867b0f8e1ab480f400d8086159c131802d0056132c00585211eca1bbc328873b25f601449f688bc800300ac000803100a9002600e80550002011c0098009004e002a004c055007600ac1ef80d709460024019802b00860f6c01c842922321db43c684430bda104402284c9236d00260158001008e047c006800900410076009803b005600740198029001a008401a8047023e002201ac02b006300141ef80428053035c009803b0946007401981750056002c0718029004e011c00280430b6604840188137124d009e01d802b21fe00fa00ec01d008e004c01d81750946035c013800b01c60484014802b006204dc48f8925080620aa018c03b02ea01440b58147013a4b5c48b892b0e1e3b0423687030e3224b405683590301009e01591811f560f6c0288109213a00e200ec0130032010c016811f007600ac03b86e70ece446401f401987be00aa00bc3dd0055005601d80390b8e139c2a18015220e0b7456e8044802b09bc4ce8048800f001c000805480270f7402c401184c63ffc792807d245204248ef400b83d60f8402040018206010c001800b2246275c00083dd0266012402883a300750006005921d0082002c00185c713ae09c400c921d0002012401280d3049a038c49a400b8016) (ReplayFast.packedGroup 3 0xc1f080170002006c000800f0032010c01d84970892001c9138046800300040048013005600ec00683db004a00149268038800b015401583df0086001402384cb0046014c00583db003e00e40178032801b00ac0008009004a0f7c02184cb002600ec2e392bb07b600e4006800b003e10a4019910d0ed21c8c00a81e1009a0112006c02b07b600e4009924d007500060048013005600ec01284cb0002015400683db007217dc926800a801b000402a802b0042004c01d803307b6040c01c80b900850006004801300760004023802500420064021800d006600b401584cb07b600e488c80110ed1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31863 : (runProg 6 (evenMask 217) (s31863,get4 s31863 0) p31863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h30 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1011,Z5462,Z1011,Z1011⟩,⟨(R u103 Z2043 103),Z6726,(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨(R u57 Z2950 57),Z7506,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4808 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1149 21),Z5731,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2389,Z6861,Z2389,Z2389⟩,⟨Z3245,(R (R Z7767 u34 34) u98 98),Z3245,Z3245⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z4890 u8 8) u56 56) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),Z6018,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2574,Z7036,Z2574,Z2574⟩,Z3413⟩,⟨⟨Z800,(R Z5168 u56 56),Z800,Z800⟩,⟨(R u91 Z1591 91),Z6470,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2794,Z7340,Z2794,Z2794⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4736 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1033,Z5530,Z1033,Z1033⟩,⟨(R (R Z2168 u74 74) u98 98),Z6765,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7554,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1196 u85 85),(R (R Z5764 u36 36) u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2441 44),(R (R Z6922 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3285 u56 56),Z7811,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u30 (R u10 Z683 10) 30),Z4912,(R u30 (R u10 Z683 10) 30),(R u30 (R u10 Z683 10) 30)⟩,⟨(R u91 Z1423 91),Z6088,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2621,Z7080,Z2621,Z2621⟩,Z3475⟩,⟨⟨Z830,Z5337,Z830,Z830⟩,⟨Z1649,(R (R Z6548 u34 34) u98 98),Z1649,Z1649⟩,⟨(R u103 Z2840 103),Z7375,(R u103 Z2840 103),(R u103 Z2840 103)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5580,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2242 44),Z6791,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3106 57),Z7661,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4850 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1234,(R Z5819 u56 56),Z1234,Z1234⟩,⟨Z2465,Z6976,Z2465,Z2465⟩,Z3312⟩,⟨⟨Z725,(R Z4992 u36 36),Z725,Z725⟩,⟨(R (R Z1498 u85 85) u94 94),Z6158,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2674,(R (R Z7132 u34 34) u98 98),Z2674,Z2674⟩,Z3545⟩,⟨⟨Z921,(R Z5376 u36 36),Z921,Z921⟩,⟨Z1850,(R (R Z6568 u34 34) u98 98),Z1850,Z1850⟩,⟨Z2898,Z7428,Z2898,Z2898⟩,Z3816⟩⟩,⟨⟨⟨Z175,(R (R Z4788 u8 8) u72 72),Z175,Z175⟩,⟨(R u30 Z1110 30),Z5650,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2341,(R (R Z6839 u34 34) u98 98),Z2341,Z2341⟩,⟨Z3186,(R (R Z7745 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨(R Z612 u74 74),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5870 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2516 121),Z7008,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3355⟩,⟨⟨Z759,Z5102,Z759,Z759⟩,⟨(R u30 Z1520 30),Z6354,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2696,Z7159,Z2696,Z2696⟩,Z3613⟩,⟨⟨(R u91 Z971 91),(R Z5412 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6690,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2932 121),Z7458,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4527,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,(R Z5467 u36 36),Z1016,Z1016⟩,⟨(R u121 Z2093 121),Z6730,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),(R (R Z7525 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z300,(R (R Z4813 u8 8) u72 72),Z300,Z300⟩,⟨Z1158,Z5737,Z1158,Z1158⟩,⟨Z2401,Z6877,Z2401,Z2401⟩,⟨Z3262,Z7772,Z3262,Z3262⟩⟩,⟨⟨Z671,(R (R Z4895 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1389 91),Z6026,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2588 u98 98),Z7059,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3420⟩,⟨⟨Z806,(R (R Z5273 u36 36) u56 56),Z806,Z806⟩,⟨Z1606,Z6486,Z1606,Z1606⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z7356 u34 34) u98 98),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4745 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1039,(R Z5538 u56 56),Z1039,Z1039⟩,⟨(R u44 Z2175 44),Z6774,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7643 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z462 10),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R Z1200 u85 85),(R Z5776 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2445,Z6930,Z2445,Z2445⟩,⟨Z3296,Z7836,Z3296,Z3296⟩⟩,⟨⟨(R u30 Z687 30),Z4918,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1427 91),Z6113,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2642,Z7087,Z2642,Z2642⟩,Z3496⟩,⟨⟨(R u65 Z866 65),Z5345,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1653 u94 94),(R (R Z6552 u34 34) u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2886,Z7391,Z2886,Z2886⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4770 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1098 21),Z5601,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z2278 37),Z6798,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),Z7673,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1242,(R Z5847 u56 56),Z1242,Z1242⟩,⟨Z2475,(R (R Z6992 u34 34) u98 98),Z2475,Z2475⟩,Z3316⟩,⟨⟨Z729,(R Z5014 u36 36),Z729,Z729⟩,⟨(R u30 Z1504 30),Z6246,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2680,(R (R Z7136 u34 34) u98 98),Z2680,Z2680⟩,Z3550⟩,⟨⟨Z927,Z5382,Z927,Z927⟩,⟨(R (R Z1865 u98 98) u108 108),Z6586,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2902,Z7432,Z2902,Z2902⟩,Z3821⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4793 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1114,Z5662,Z1114,Z1114⟩,⟨(R Z2354 u38 38),(R (R Z6844 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3198,(R (R Z7755 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4874 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u30 (R u10 Z1324 10) 30),Z5966,(R u30 (R u10 Z1324 10) 30),(R u30 (R u10 Z1324 10) 30)⟩,⟨Z2542,Z7015,Z2542,Z2542⟩,Z3373⟩,⟨⟨Z771,Z5116,Z771,Z771⟩,⟨(R u30 Z1526 30),(R (R Z6364 u34 34) u98 98),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u37 Z2708 37),Z7303,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3644⟩,⟨⟨(R u91 Z980 91),(R Z5421 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6698,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2936 121),Z7465,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4607 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1022,Z5494,Z1022,Z1022⟩,⟨Z2117,(R (R Z6738 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u121 Z2977 121),(R (R Z7529 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4818 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1164 21),Z5750,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2407 u39 39),(R (R Z6891 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3268,Z7784,Z3268,Z3268⟩⟩,⟨⟨Z675,(R (R Z4901 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1393 91),Z6054,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2592 u98 98),Z7065,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3446⟩,⟨⟨Z816,Z5315,Z816,Z816⟩,⟨(R u30 Z1621 30),(R (R Z6536 u34 34) u98 98),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2806,(R (R Z7360 u34 34) u98 98),Z2806,Z2806⟩,Z3742⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4753 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1044 21),(R Z5548 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2220 u108 108),Z6778,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3074,(R (R Z7648 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u10 Z482 10),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1223 u56 56),(R (R Z5783 u36 36) u56 56),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2449,(R (R Z6949 u34 34) u98 98),Z2449,Z2449⟩,Z3302⟩,⟨⟨(R u30 Z691 30),Z4939,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1446,Z6122,Z1446,Z1446⟩,⟨Z2647,(R (R Z7108 u34 34) u98 98),Z2647,Z2647⟩,Z3515⟩,⟨⟨Z898,Z5361,Z898,Z898⟩,⟨(R Z1658 u94 94),(R (R Z6556 u34 34) u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2890,Z7403,Z2890,Z2890⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4776 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1102 21),(R Z5608 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z2287 37),Z6804,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3158,(R (R Z7736 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z567 10),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1250 u72 72),Z5851,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2482 u108 108),(R (R Z6997 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3323⟩,⟨⟨Z739,Z5075,Z739,Z739⟩,⟨(R u30 Z1509 30),Z6282,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2686,Z7141,Z2686,Z2686⟩,Z3575⟩,⟨⟨Z933,Z5391,Z933,Z933⟩,⟨(R (R Z1870 u98 98) u108 108),Z6610,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2906,(R (R Z7448 u34 34) u98 98),Z2906,Z2906⟩,Z3830⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4797 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1137,Z5691,Z1137,Z1137⟩,⟨(R (R Z2377 u102 102) u109 109),Z6850,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨(R Z3207 u94 94),(R (R Z7759 u34 34) u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z634,(R (R Z4882 u8 8) u72 72),Z634,Z634⟩,⟨(R (R Z1358 u74 74) u94 94),Z5982,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2559,Z7025,Z2559,Z2559⟩,Z3380⟩,⟨⟨Z775,Z5139,Z775,Z775⟩,⟨(R u27 Z1570 27),Z6390,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7312,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3651⟩,⟨⟨Z992,Z5432,Z992,Z992⟩,⟨Z2011,Z6706,Z2011,Z2011⟩,⟨(R u121 Z2940 121),Z7477,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4719 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,Z5510,Z1028,Z1028⟩,⟨(R (R Z2164 u98 98) u108 108),Z6743,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),Z7540,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z406,(R (R Z4823 u8 8) u72 72),Z406,Z406⟩,⟨Z1181,(R Z5755 u36 36),Z1181,Z1181⟩,⟨Z2437,Z6896,Z2437,Z2437⟩,⟨Z3276,Z7806,Z3276,Z3276⟩⟩,⟨⟨(R u30 Z679 30),Z4907,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1402 27),(R (R Z6064 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2606,Z7073,Z2606,Z2606⟩,Z3469⟩,⟨⟨(R Z825 u72 72),Z5329,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1631,(R (R Z6540 u34 34) u98 98),Z1631,Z1631⟩,⟨(R (R Z2829 u39 39) u56 56),Z7366,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,Z3747⟩⟩,⟨⟨⟨Z88,(R (R (R Z4758 u8 8) u36 36) u72 72),Z88,Z88⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5572,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2226 44),Z6784,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3100,Z7652,Z3100,Z3100⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1228,(R Z5803 u56 56),Z1228,Z1228⟩,⟨(R u44 Z2453 44),Z6957,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3307⟩,⟨⟨Z712,(R Z4981 u36 36),Z712,Z712⟩,⟨Z1489,(R (R Z6131 u34 34) u98 98),Z1489,Z1489⟩,⟨Z2662,Z7116,Z2662,Z2662⟩,Z3522⟩,⟨⟨Z908,Z5371,Z908,Z908⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z6560 u34 34) u98 98),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2894,Z7409,Z2894,Z2894⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4781 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u30 Z1106 30),Z5625,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z2296 37),Z6823,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u30 Z3174 30),(R (R Z7740 u34 34) u98 98),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5859 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2487 u108 108),Z7001,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3341⟩,⟨⟨Z753,Z5090,Z753,Z753⟩,⟨(R u30 Z1513 30),(R (R Z6311 u34 34) u98 98),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2691,Z7147,Z2691,Z2691⟩,Z3599⟩,⟨⟨(R u27 Z945 27),Z5401,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6622,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2911,(R (R Z7452 u34 34) u98 98),Z2911,Z2911⟩,Z3840⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4802 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z5710 u36 36),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2382,Z6857,Z2382,Z2382⟩,⟨Z3211,(R (R Z7763 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4886 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1380 91),Z5998,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2565 u34 34),Z7030,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3386⟩,⟨⟨Z783,(R Z5150 u36 36),Z783,Z783⟩,⟨(R u91 Z1584 91),(R (R Z6454 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2778 u38 38),(R (R Z7333 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3666⟩,⟨⟨Z1003,Z5441,Z1003,Z1003⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z6719,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2944 121),Z7482,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z3975 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4139,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1012,(R Z5464 u36 36),Z1012,Z1012⟩,⟨Z2054,Z6727,Z2054,Z2054⟩,⟨(R u57 Z2951 57),Z7507,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z4809 u8 8) u56 56) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1150 21),(R Z5734 u56 56),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2392,Z6870,Z2392,Z2392⟩,⟨Z3258,(R (R Z7768 u34 34) u98 98),Z3258,Z3258⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4891 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),Z6021,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2578,Z7054,Z2578,Z2578⟩,Z3415⟩,⟨⟨(R Z801 u8 8),Z5206,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z6474,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2797,Z7341,Z2797,Z2797⟩,Z3691⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4740 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1034,Z5535,Z1034,Z1034⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6767,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7555,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4831 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1197 u85 85),(R Z5771 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2442 44),Z6926,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3288 u56 56),Z7815,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u10 Z684 10),Z4913,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1424 91),Z6090,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2630,Z7083,Z2630,Z2630⟩,Z3489⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5339,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1650,(R (R Z6549 u34 34) u98 98),Z1650,Z1650⟩,⟨(R u103 Z2849 103),Z7388,(R u103 Z2849 103),(R u103 Z2849 103)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4765 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R Z5583 u56 56),Z1095,Z1095⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6794,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z3111 57),Z7662,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4852 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1236,Z5822,Z1236,Z1236⟩,⟨Z2469,Z6977,Z2469,Z2469⟩,Z3313⟩,⟨⟨Z726,Z4993,Z726,Z726⟩,⟨(R u30 Z1501 30),Z6162,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2676,(R (R Z7133 u34 34) u98 98),Z2676,Z2676⟩,Z3546⟩,⟨⟨Z922,(R Z5377 u36 36),Z922,Z922⟩,⟨Z1851,Z6570,Z1851,Z1851⟩,⟨Z2899,Z7429,Z2899,Z2899⟩,Z3817⟩⟩,⟨⟨⟨Z176,(R (R (R Z4789 u8 8) u36 36) u72 72),Z176,Z176⟩,⟨Z1111,Z5656,Z1111,Z1111⟩,⟨(R Z2350 u38 38),(R (R Z6840 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3192,(R (R Z7746 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4868 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5871 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2529 121),Z7010,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3357⟩,⟨⟨Z760,Z5106,Z760,Z760⟩,⟨(R u30 Z1521 30),(R (R Z6361 u34 34) u98 98),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2698,Z7160,Z2698,Z2698⟩,Z3614⟩,⟨⟨(R u91 Z973 91),(R Z5414 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6692,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2933 121),Z7462,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4563 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1018,(R Z5468 u36 36),Z1018,Z1018⟩,⟨(R u121 Z2100 121),Z6732,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2974 121),(R (R Z7526 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z317,(R (R Z4815 u8 8) u72 72),Z317,Z317⟩,⟨(R u21 Z1160 21),(R Z5747 u56 56),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2403 u39 39),Z6881,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3263,Z7775,Z3263,Z3263⟩⟩,⟨⟨(R u10 Z672 10),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1390 91),Z6030,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2589,Z7060,Z2589,Z2589⟩,Z3441⟩,⟨⟨Z809,(R Z5303 u56 56),Z809,Z809⟩,⟨Z1614,(R (R Z6533 u34 34) u98 98),Z1614,Z1614⟩,⟨(R (R Z2803 u102 102) u117 117),(R (R Z7357 u34 34) u98 98),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1040,Z5540,Z1040,Z1040⟩,⟨(R u44 Z2179 44),Z6775,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7644 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z463 10),(R (R Z4835 u8 8) u72 72),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1201,(R Z5778 u36 36),Z1201,Z1201⟩,⟨(R u44 Z2446 44),(R (R Z6936 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3298,Z7838,Z3298,Z3298⟩⟩,⟨⟨(R u30 (R u10 Z688 10) 30),Z4930,(R u30 (R u10 Z688 10) 30),(R u30 (R u10 Z688 10) 30)⟩,⟨(R u91 Z1428 91),Z6114,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2644,Z7090,Z2644,Z2644⟩,Z3508⟩,⟨⟨(R Z878 u85 85),Z5349,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1654 u94 94),(R (R Z6553 u34 34) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2887,Z7399,Z2887,Z2887⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4772 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1099 21),(R Z5604 u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z2281 37),Z6800,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3138 121),Z7680,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z560,(R (R Z4856 u8 8) u72 72),Z560,Z560⟩,⟨Z1245,(R Z5848 u56 56),Z1245,Z1245⟩,⟨Z2476,(R (R Z6993 u34 34) u98 98),Z2476,Z2476⟩,Z3317⟩,⟨⟨Z731,(R (R Z5017 u36 36) u56 56),Z731,Z731⟩,⟨(R u30 Z1505 30),(R (R Z6254 u34 34) u98 98),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2683,Z7137,Z2683,Z2683⟩,Z3551⟩,⟨⟨Z930,Z5383,Z930,Z930⟩,⟨(R (R Z1866 u98 98) u108 108),Z6588,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2903,(R (R Z7444 u34 34) u98 98),Z2903,Z2903⟩,Z3823⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4794 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u30 Z1115 30),(R Z5666 u36 36),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2355 u38 38),(R (R Z6845 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3201,(R (R Z7756 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4876 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1354 u74 74) u94 94),Z5973,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2548,Z7022,Z2548,Z2548⟩,Z3375⟩,⟨⟨Z772,(R Z5117 u36 36),Z772,Z772⟩,⟨(R u27 Z1558 27),Z6366,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7306,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3645⟩,⟨⟨(R u91 Z982 91),Z5425,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6700,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2937 121),Z7474,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4659 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1025,Z5496,Z1025,Z1025⟩,⟨(R u10 Z2124 10),Z6739,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2978 121),(R (R Z7530 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4819 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1167,Z5752,Z1167,Z1167⟩,⟨(R Z2431 u109 109),Z6892,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3270,Z7790,Z3270,Z3270⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4902 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1398 27),(R (R Z6061 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2593 u98 98),Z7068,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3447⟩,⟨⟨Z819,Z5316,Z819,Z819⟩,⟨(R u30 Z1622 30),(R (R Z6537 u34 34) u98 98),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2817,(R (R Z7361 u34 34) u98 98),Z2817,Z2817⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4754 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1047 21),Z5552,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R Z2221 u108 108),Z6779,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3089,(R (R Z7649 u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z4840 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5784 u36 36) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2450,Z6950,Z2450,Z2450⟩,Z3303⟩,⟨⟨Z699,Z4952,Z699,Z699⟩,⟨Z1447,Z6123,Z1447,Z1447⟩,⟨Z2649,Z7109,Z2649,Z2649⟩,Z3517⟩,⟨⟨Z901,(R Z5363 u36 36),Z901,Z901⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6557 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2891,Z7405,Z2891,Z2891⟩,Z3789⟩⟩,⟨⟨⟨Z139,(R (R Z4777 u8 8) u72 72),Z139,Z139⟩,⟨(R u30 (R u21 Z1103 21) 30),(R (R Z5613 u36 36) u56 56),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u37 Z2290 37),Z6805,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u30 Z3168 30),(R (R Z7737 u34 34) u98 98),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨(R u10 Z576 10),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1252 u72 72),Z5852,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2483 u108 108),(R (R Z6998 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3325⟩,⟨⟨Z747,Z5076,Z747,Z747⟩,⟨(R u30 Z1510 30),Z6294,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2687,Z7142,Z2687,Z2687⟩,Z3577⟩,⟨⟨Z934,(R Z5393 u56 56),Z934,Z934⟩,⟨(R u37 Z1882 37),Z6614,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2908,(R (R Z7449 u34 34) u98 98),Z2908,Z2908⟩,Z3835⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4799 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1140,(R Z5703 u56 56),Z1140,Z1140⟩,⟨(R Z2378 u109 109),Z6851,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨(R Z3208 u94 94),(R (R Z7760 u34 34) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z637,(R (R Z4883 u8 8) u72 72),Z637,Z637⟩,⟨(R u27 Z1377 27),(R (R Z5989 u34 34) u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2562 u34 34),Z7027,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3382⟩,⟨⟨Z776,Z5141,Z776,Z776⟩,⟨(R u27 Z1571 27),Z6394,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2753,Z7314,Z2753,Z2753⟩,Z3661⟩,⟨⟨Z1000,(R Z5433 u36 36),Z1000,Z1000⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z6710,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2941 121),Z7478,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4733 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,Z5515,Z1029,Z1029⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6744,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2999,Z7541,Z2999,Z2999⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4825 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1182,(R (R Z5757 u36 36) u56 56),Z1182,Z1182⟩,⟨Z2438,Z6897,Z2438,Z2438⟩,⟨Z3277,Z7807,Z3277,Z3277⟩⟩,⟨⟨Z680,Z4908,Z680,Z680⟩,⟨(R u27 Z1403 27),Z6066,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2613,Z7074,Z2613,Z2613⟩,Z3470⟩,⟨⟨(R Z827 u72 72),Z5333,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1640,(R (R Z6545 u34 34) u98 98),Z1640,Z1640⟩,⟨(R (R Z2830 u39 39) u56 56),Z7367,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4759 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5574,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2229 44),Z6785,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3101 u108 108),Z7654,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4846 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1229,Z5804,Z1229,Z1229⟩,⟨(R u44 Z2454 44),(R (R Z6972 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3308⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4982,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6134,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7128 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3524⟩,⟨⟨Z910,Z5372,Z910,Z910⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z6562 u34 34) u98 98),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2895,(R (R Z7424 u34 34) u98 98),Z2895,Z2895⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4783 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1107,Z5636,Z1107,Z1107⟩,⟨Z2299,Z6824,Z2299,Z2299⟩,⟨Z3175,(R (R Z7742 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5863 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2490 57),Z7003,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3351⟩,⟨⟨Z754,Z5094,Z754,Z754⟩,⟨(R u30 Z1514 30),(R (R Z6312 u34 34) u98 98),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2692,Z7149,Z2692,Z2692⟩,Z3602⟩,⟨⟨(R u27 Z947 27),(R Z5404 u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6626,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u57 Z2929 57),Z7453,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3841⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R Z5713 u36 36) u56 56),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2385,Z6858,Z2385,Z2385⟩,⟨Z3219,(R (R Z7764 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4887 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1381 91),Z6006,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2567 u34 34),Z7031,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3388⟩,⟨⟨Z784,(R (R Z5153 u36 36) u56 56),Z784,Z784⟩,⟨(R u91 Z1585 91),(R (R Z6455 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7334,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3668⟩,⟨⟨Z1005,Z5443,Z1005,Z1005⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R Z6721 u34 34) u98 98),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56)⟩,⟨(R u121 Z2945 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z3979 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4155,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1013,(R Z5465 u36 36),Z1013,Z1013⟩,⟨(R (R Z2063 u72 72) u102 102),Z6728,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u57 Z2952 57),(R (R Z7522 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4810 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1151 21),Z5735,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2394,Z6872,Z2394,Z2394⟩,⟨Z3259,Z7770,Z3259,Z3259⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4892 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1387 91),Z6022,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2580,Z7056,Z2580,Z2580⟩,Z3417⟩,⟨⟨(R Z803 u8 8),(R Z5264 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),Z6478,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7353 u34 34) u98 98),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3692⟩⟩,⟨⟨⟨Z35,(R (R (R Z4741 u8 8) u36 36) u72 72),Z35,Z35⟩,⟨Z1036,Z5536,Z1036,Z1036⟩,⟨Z2170,(R (R Z6769 u34 34) u98 98),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7559,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4832 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1198 u85 85),(R Z5774 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2443,Z6927,Z2443,Z2443⟩,⟨(R Z3289 u56 56),Z7833,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u30 Z685 30),Z4914,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1425 91),Z6094,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2639,(R (R Z7085 u34 34) u98 98),Z2639,Z2639⟩,Z3491⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5340,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1651,(R (R Z6550 u34 34) u98 98),Z1651,Z1651⟩,⟨(R u103 Z2852 103),Z7389,(R u103 Z2852 103),(R u103 Z2852 103)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4768 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1096 21),Z5591,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6796 u34 34) u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z3117 57),Z7664,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4853 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,(R Z5834 u56 56),Z1238,Z1238⟩,⟨Z2470,Z6978,Z2470,Z2470⟩,Z3314⟩,⟨⟨Z727,(R Z5002 u36 36),Z727,Z727⟩,⟨(R u30 Z1502 30),Z6166,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2677,(R (R Z7134 u34 34) u98 98),Z2677,Z2677⟩,Z3547⟩,⟨⟨Z924,(R (R Z5378 u36 36) u56 56),Z924,Z924⟩,⟨Z1854,Z6578,Z1854,Z1854⟩,⟨Z2900,Z7430,Z2900,Z2900⟩,Z3818⟩⟩,⟨⟨⟨Z181,(R (R Z4791 u8 8) u72 72),Z181,Z181⟩,⟨(R u30 Z1112 30),(R Z5659 u56 56),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2351 u38 38),(R (R Z6842 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3195,(R (R Z7747 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4869 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1307,(R (R Z5914 u34 34) u98 98),Z1307,Z1307⟩,⟨(R (R Z2537 u97 97) u117 117),Z7011,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3359⟩,⟨⟨Z761,Z5107,Z761,Z761⟩,⟨(R u30 Z1524 30),(R (R Z6362 u34 34) u98 98),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2699,Z7165,Z2699,Z2699⟩,Z3620⟩,⟨⟨(R u91 Z977 91),Z5415,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6694,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2934 121),Z7463,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4583 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1019,(R Z5470 u36 36),Z1019,Z1019⟩,⟨(R u121 Z2106 121),Z6733,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R (R Z7527 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1162 21),(R Z5748 u56 56),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2404 u39 39),Z6885,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3264,Z7782,Z3264,Z3264⟩⟩,⟨⟨Z673,(R (R (R Z4899 u8 8) u56 56) u72 72),Z673,Z673⟩,⟨(R u91 Z1391 91),Z6038,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2590 u98 98),Z7063,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3443⟩,⟨⟨Z810,Z5313,Z810,Z810⟩,⟨(R u30 Z1618 30),(R (R Z6534 u34 34) u98 98),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z7358 u34 34) u98 98),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4751 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1041,(R Z5545 u36 36),Z1041,Z1041⟩,⟨(R Z2217 u108 108),Z6776,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3052,(R (R Z7646 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4836 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1206,(R (R Z5779 u36 36) u56 56),Z1206,Z1206⟩,⟨(R u44 Z2447 44),Z6938,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3299,Z7840,Z3299,Z3299⟩⟩,⟨⟨(R u10 Z689 10),Z4935,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1429 91),Z6115,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2645,Z7092,Z2645,Z2645⟩,Z3509⟩,⟨⟨Z883,Z5350,Z883,Z883⟩,⟨(R Z1655 u94 94),(R (R Z6554 u34 34) u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2888,(R (R Z7401 u34 34) u98 98),Z2888,Z2888⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4773 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5605,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z2284 37),Z6801,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3144 121),(R (R Z7733 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z565,(R (R Z4857 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1248 u72 72),(R Z5849 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2477,(R (R Z6995 u34 34) u98 98),Z2477,Z2477⟩,Z3319⟩,⟨⟨Z733,(R Z5019 u36 36),Z733,Z733⟩,⟨(R u30 Z1506 30),(R (R Z6256 u34 34) u98 98),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2684,Z7139,Z2684,Z2684⟩,Z3572⟩,⟨⟨Z931,Z5387,Z931,Z931⟩,⟨(R Z1867 u98 98),Z6590,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2904,(R (R Z7445 u34 34) u98 98),Z2904,Z2904⟩,Z3824⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4795 u8 8) u56 56) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1133,(R Z5667 u36 36),Z1133,Z1133⟩,⟨Z2371,(R (R Z6846 u34 34) u98 98),Z2371,Z2371⟩,⟨Z3205,(R (R Z7757 u34 34) u98 98),Z3205,Z3205⟩⟩,⟨⟨Z618,(R (R Z4877 u8 8) u72 72),Z618,Z618⟩,⟨(R (R Z1356 u74 74) u94 94),Z5974,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2552,Z7023,Z2552,Z2552⟩,Z3376⟩,⟨⟨Z773,Z5119,Z773,Z773⟩,⟨(R u27 Z1560 27),Z6370,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2714 37),(R (R Z7310 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3647⟩,⟨⟨Z985,Z5426,Z985,Z985⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6702,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z2938 121),Z7475,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4667,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1026,Z5498,Z1026,Z1026⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6740,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2979 121),Z7531,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4821 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1173,(R Z5753 u36 36),Z1173,Z1173⟩,⟨Z2435,Z6893,Z2435,Z2435⟩,⟨Z3271,Z7793,Z3271,Z3271⟩⟩,⟨⟨(R u30 (R u10 Z677 10) 30),(R (R Z4903 u8 8) u72 72),(R u30 (R u10 Z677 10) 30),(R u30 (R u10 Z677 10) 30)⟩,⟨(R u27 Z1399 27),(R (R Z6062 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2594,Z7070,Z2594,Z2594⟩,Z3449⟩,⟨⟨Z822,Z5321,Z822,Z822⟩,⟨Z1623,(R (R Z6538 u34 34) u98 98),Z1623,Z1623⟩,⟨Z2824,Z7362,Z2824,Z2824⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4755 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1051 21),(R Z5555 u56 56),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2222,Z6781,Z2222,Z2222⟩,⟨Z3093,(R (R Z7650 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4842 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5798 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2451,Z6951,Z2451,Z2451⟩,Z3304⟩,⟨⟨Z701,Z4953,Z701,Z701⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R Z6129 u34 34) u98 98),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2651,Z7110,Z2651,Z2651⟩,Z3519⟩,⟨⟨Z904,Z5366,Z904,Z904⟩,⟨Z1765,(R (R Z6558 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2892,Z7406,Z2892,Z2892⟩,Z3792⟩⟩,⟨⟨⟨Z141,(R (R Z4778 u8 8) u72 72),Z141,Z141⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5618,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z2291 37),(R (R Z6819 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3172,(R (R Z7738 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R u10 Z577 10),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R Z1253 u72 72),(R Z5853 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2485,(R (R Z6999 u34 34) u98 98),Z2485,Z2485⟩,Z3326⟩,⟨⟨Z751,Z5077,Z751,Z751⟩,⟨(R u30 Z1511 30),(R (R Z6309 u34 34) u98 98),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2689,Z7143,Z2689,Z2689⟩,Z3579⟩,⟨⟨Z935,Z5394,Z935,Z935⟩,⟨(R u37 Z1883 37),Z6616,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2909,(R (R Z7450 u34 34) u98 98),Z2909,Z2909⟩,Z3837⟩⟩,⟨⟨⟨Z247,(R (R Z4800 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1142 u85 85) u94 94),Z5705,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R (R Z2379 u102 102) u109 109),Z6852,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨(R Z3209 u94 94),(R (R Z7761 u34 34) u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4884 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1378 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2563,Z7028,Z2563,Z2563⟩,Z3384⟩,⟨⟨Z777,(R Z5144 u56 56),Z777,Z777⟩,⟨(R u27 Z1572 27),Z6398,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7315,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3663⟩,⟨⟨Z1001,Z5434,Z1001,Z1001⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6713,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2942 121),Z7479,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4734 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z5519,Z1031,Z1031⟩,⟨(R (R Z2166 u74 74) u108 108),Z6745,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7544,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4826 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1183,(R Z5758 u36 36),Z1183,Z1183⟩,⟨Z2439,Z6898,Z2439,Z2439⟩,⟨Z3280,Z7808,Z3280,Z3280⟩⟩,⟨⟨(R u30 Z681 30),Z4910,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1421 91),Z6070,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2616,Z7076,Z2616,Z2616⟩,Z3472⟩,⟨⟨(R Z828 u72 72),Z5334,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1641,(R (R Z6546 u34 34) u98 98),Z1641,Z1641⟩,⟨(R (R Z2831 u39 39) u56 56),Z7371,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4761 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5576,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2230 44),Z6789,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3102 u108 108),Z7655,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4847 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1231,(R Z5812 u56 56),Z1231,Z1231⟩,⟨Z2455,Z6973,Z2455,Z2455⟩,Z3309⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4983,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6138,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7129 u34 34) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3525⟩,⟨⟨Z914,(R Z5373 u36 36),Z914,Z914⟩,⟨(R Z1791 u39 39),(R (R Z6564 u34 34) u98 98),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2896,Z7425,Z2896,Z2896⟩,Z3813⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4785 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1108,(R Z5648 u56 56),Z1108,Z1108⟩,⟨Z2329,Z6825,Z2329,Z2329⟩,⟨(R u30 Z3176 30),(R (R Z7743 u34 34) u98 98),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z596,(R (R (R Z4865 u8 8) u36 36) u72 72),Z596,Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5865 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2497 57),Z7004,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3352⟩,⟨⟨Z755,Z5095,Z755,Z755⟩,⟨(R u30 Z1516 30),Z6314,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2694,Z7150,Z2694,Z2694⟩,Z3603⟩,⟨⟨(R u27 Z954 27),(R Z5408 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6660,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2930 121),Z7455,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4806 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1147 u94 94),(R Z5714 u36 36),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2386,Z6859,Z2386,Z2386⟩,⟨Z3233,(R (R Z7765 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4888 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1382 91),Z6014,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2568,Z7032,Z2568,Z2568⟩,Z3390⟩,⟨⟨(R Z798 u8 8),(R Z5155 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1586 91),Z6458,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2790,Z7335,Z2790,Z2790⟩,Z3670⟩,⟨⟨Z1008,Z5452,Z1008,Z1008⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6723,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z7503,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3995 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4183,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1014,(R Z5466 u36 36),Z1014,Z1014⟩,⟨(R u57 Z2076 57),Z6729,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2954 57),(R (R Z7523 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4811 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u21 Z1152 21),Z5736,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2398,Z6875,Z2398,Z2398⟩,⟨Z3260,Z7771,Z3260,Z3260⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1388 91),Z6023,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2585,(R (R Z7058 u34 34) u98 98),Z2585,Z2585⟩,Z3418⟩,⟨⟨Z804,(R Z5271 u36 36),Z804,Z804⟩,⟨(R u91 Z1597 91),Z6482,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2801 u117 117),(R (R Z7354 u34 34) u98 98),(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4742 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z5537,Z1038,Z1038⟩,⟨(R u44 Z2172 44),Z6771,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7560,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z4833 u8 8) u72 72),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1199,(R (R Z5775 u36 36) u56 56),Z1199,Z1199⟩,⟨Z2444,Z6928,Z2444,Z2444⟩,⟨Z3294,Z7835,Z3294,Z3294⟩⟩,⟨⟨Z686,(R Z4917 u56 56),Z686,Z686⟩,⟨(R u91 Z1426 91),Z6098,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2641,Z7086,Z2641,Z2641⟩,Z3495⟩,⟨⟨(R u65 Z859 65),Z5341,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1652,(R (R Z6551 u34 34) u98 98),Z1652,Z1652⟩,⟨(R Z2854 u117 117),Z7390,(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4769 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R Z5594 u56 56),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6797,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z3118 57),Z7665,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4854 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1240,(R Z5843 u56 56),Z1240,Z1240⟩,⟨Z2471,Z6979,Z2471,Z2471⟩,Z3315⟩,⟨⟨Z728,(R Z5012 u36 36),Z728,Z728⟩,⟨(R u30 Z1503 30),Z6238,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2679,(R (R Z7135 u34 34) u98 98),Z2679,Z2679⟩,Z3548⟩,⟨⟨Z926,(R Z5379 u36 36),Z926,Z926⟩,⟨Z1863,Z6582,Z1863,Z1863⟩,⟨Z2901,Z7431,Z2901,Z2901⟩,Z3820⟩⟩,⟨⟨⟨Z182,(R (R Z4792 u8 8) u72 72),Z182,Z182⟩,⟨(R u30 Z1113 30),Z5660,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2353 u38 38),(R (R Z6843 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3196,(R (R Z7754 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z4872 u8 8) u56 56) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u30 (R u10 Z1319 10) 30),Z5958,(R u30 (R u10 Z1319 10) 30),(R u30 (R u10 Z1319 10) 30)⟩,⟨Z2541,Z7014,Z2541,Z2541⟩,Z3372⟩,⟨⟨Z764,(R Z5111 u56 56),Z764,Z764⟩,⟨(R u30 Z1525 30),(R (R Z6363 u34 34) u98 98),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u37 Z2703 37),(R (R Z7297 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3642⟩,⟨⟨(R u91 Z979 91),Z5417,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6696,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2935 121),Z7464,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4595,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1021,(R Z5490 u56 56),Z1021,Z1021⟩,⟨(R (R Z2112 u97 97) u109 109),Z6734,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2976 121),(R (R Z7528 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4817 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1163 21),(R Z5749 u56 56),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2406 u39 39),Z6889,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3265,Z7783,Z3265,Z3265⟩⟩,⟨⟨(R u30 Z674 30),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1392 91),Z6040,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2591 u98 98),Z7064,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3445⟩,⟨⟨Z815,Z5314,Z815,Z815⟩,⟨(R u30 Z1620 30),(R (R Z6535 u34 34) u98 98),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2805 u102 102),(R (R Z7359 u34 34) u98 98),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4752 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1043 21),(R Z5546 u36 36),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z2219 u108 108),Z6777,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u44 Z3069 44),(R (R Z7647 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4838 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1222 u8 8),(R Z5780 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2448 44),Z6942,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3301⟩,⟨⟨(R u30 (R u10 Z690 10) 30),Z4938,(R u30 (R u10 Z690 10) 30),(R u30 (R u10 Z690 10) 30)⟩,⟨(R u91 Z1430 91),Z6121,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2646,Z7093,Z2646,Z2646⟩,Z3512⟩,⟨⟨Z896,Z5352,Z896,Z896⟩,⟨(R Z1656 u94 94),(R (R Z6555 u34 34) u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2889,Z7402,Z2889,Z2889⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1101 21),Z5607,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z2285 37),Z6803,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R Z7735 u34 34) u98 98),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u10 Z566 10),(R (R Z4858 u8 8) u72 72),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1249,Z5850,Z1249,Z1249⟩,⟨Z2481,(R (R Z6996 u34 34) u98 98),Z2481,Z2481⟩,Z3321⟩,⟨⟨Z738,Z5058,Z738,Z738⟩,⟨(R u30 Z1507 30),Z6270,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2685,Z7140,Z2685,Z2685⟩,Z3574⟩,⟨⟨Z932,Z5390,Z932,Z932⟩,⟨(R (R Z1868 u98 98) u108 108),Z6598,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2905,(R (R Z7447 u34 34) u98 98),Z2905,Z2905⟩,Z3825⟩⟩,⟨⟨⟨Z191,(R (R Z4796 u8 8) u72 72),Z191,Z191⟩,⟨Z1134,(R (R Z5668 u36 36) u56 56),Z1134,Z1134⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z6847 u34 34) u98 98),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨(R Z3206 u94 94),(R (R Z7758 u34 34) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z621,(R (R (R Z4879 u8 8) u56 56) u72 72),Z621,Z621⟩,⟨(R Z1357 u74 74),Z5975,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2554,Z7024,Z2554,Z2554⟩,Z3378⟩,⟨⟨Z774,(R Z5123 u56 56),Z774,Z774⟩,⟨(R u27 Z1566 27),Z6378,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7311,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3649⟩,⟨⟨Z989,Z5431,Z989,Z989⟩,⟨(R u103 Z2009 103),Z6704,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2939 121),Z7476,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4715 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z5509,Z1027,Z1027⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6742,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u121 Z2981 121),Z7533,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R (R Z4822 u8 8) u56 56) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1180,(R Z5754 u36 36),Z1180,Z1180⟩,⟨(R u44 Z2436 44),Z6895,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3274,Z7803,Z3274,Z3274⟩⟩,⟨⟨(R u10 Z678 10),Z4904,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1401 27),(R (R Z6063 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2600,(R (R Z7072 u34 34) u98 98),Z2600,Z2600⟩,Z3463⟩,⟨⟨(R Z824 u72 72),Z5322,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1626,(R (R Z6539 u34 34) u98 98),Z1626,Z1626⟩,⟨(R (R Z2827 u39 39) u56 56),Z7365,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4756 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1055 21),(R Z5568 u56 56),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u44 Z2224 44),(R (R Z6783 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z3099 u108 108),(R (R Z7651 u34 34) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4843 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5799,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2452 44),Z6954,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3305⟩,⟨⟨Z706,(R Z4962 u56 56),Z706,Z706⟩,⟨(R u30 (R u21 Z1456 21) 30),(R (R Z6130 u34 34) u98 98),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2656,Z7113,Z2656,Z2656⟩,Z3521⟩,⟨⟨Z906,Z5370,Z906,Z906⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z6559 u34 34) u98 98),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2893,Z7407,Z2893,Z2893⟩,Z3799⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4780 u8 8) u56 56) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1105 21),(R Z5621 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z2294 37),Z6821,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u30 Z3173 30),(R (R Z7739 u34 34) u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1254,(R Z5857 u56 56),Z1254,Z1254⟩,⟨(R Z2486 u108 108),(R (R Z7000 u34 34) u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3327⟩,⟨⟨Z752,Z5086,Z752,Z752⟩,⟨(R u30 Z1512 30),(R (R Z6310 u34 34) u98 98),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2690,Z7144,Z2690,Z2690⟩,Z3598⟩,⟨⟨(R u27 Z941 27),Z5400,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z6618,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2910,(R (R Z7451 u34 34) u98 98),Z2910,Z2910⟩,Z3839⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4801 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z5709 u36 36),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R Z2380 u102 102) u109 109),Z6855,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨(R Z3210 u94 94),(R (R Z7762 u34 34) u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4885 u8 8) u56 56) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1379 91),(R (R Z5991 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2564 u34 34),Z7029,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3385⟩,⟨⟨Z778,(R Z5148 u36 36),Z778,Z778⟩,⟨(R u91 Z1580 91),(R (R Z6453 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7317,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3665⟩,⟨⟨Z1002,(R Z5439 u56 56),Z1002,Z1002⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z6716,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2943 121),Z7481,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4735 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z5521,Z1032,Z1032⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6746,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7552,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4827 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1195 u85 85),(R Z5763 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2440 44),Z6900,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3283,Z7810,Z3283,Z3283⟩⟩,⟨⟨(R u10 Z682 10),(R Z4911 u36 36),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1422 91),Z6086,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2618,Z7079,Z2618,Z2618⟩,Z3473⟩,⟨⟨(R Z829 u72 72),Z5335,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1642,(R (R Z6547 u34 34) u98 98),Z1642,Z1642⟩,⟨(R u103 Z2838 103),Z7372,(R u103 Z2838 103),(R u103 Z2838 103)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4762 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5578,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2235 44),Z6790,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3103 u108 108),Z7656,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1232,Z5817,Z1232,Z1232⟩,⟨Z2464,Z6974,Z2464,Z2464⟩,Z3310⟩,⟨⟨Z724,(R Z4987 u56 56),Z724,Z724⟩,⟨(R Z1496 u94 94),Z6154,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7131 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3539⟩,⟨⟨Z920,(R Z5375 u36 36),Z920,Z920⟩,⟨(R Z1815 u97 97),(R (R Z6566 u34 34) u98 98),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2897,Z7426,Z2897,Z2897⟩,Z3814⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4786 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u30 Z1109 30),(R Z5649 u56 56),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2332,Z6826,Z2332,Z2332⟩,⟨(R u30 Z3178 30),(R (R Z7744 u34 34) u98 98),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z608,(R (R (R Z4866 u8 8) u36 36) u72 72),Z608,Z608⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5869 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2499 57),Z7005,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3353⟩,⟨⟨Z758,Z5101,Z758,Z758⟩,⟨(R u30 Z1519 30),Z6318,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2695,Z7158,Z2695,Z2695⟩,Z3604⟩,⟨⟨(R u91 Z967 91),Z5410,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6678,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2931 121),Z7457,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4807 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1148,Z5718,Z1148,Z1148⟩,⟨Z2388,Z6860,Z2388,Z2388⟩,⟨Z3234,(R (R Z7766 u34 34) u98 98),Z3234,Z3234⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4889 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),Z6016,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2571,Z7033,Z2571,Z2571⟩,Z3412⟩,⟨⟨(R Z799 u8 8),Z5162,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1590 91),Z6462,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2792,Z7338,Z2792,Z2792⟩,Z3689⟩,⟨⟨Z1009,Z5458,Z1009,Z1009⟩,⟨(R u103 Z2042 103),Z6725,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u57 Z2949 57),Z7504,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R (R Z4011 u8 8) u36 36) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31863 ok31863)
