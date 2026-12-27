import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s34074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 10625756967207314882584) (lf 1008911879311720512) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 4228341807) (lf 98416626204698) (lf 4228341807) (lf 4228341807)) (node (lf 128108608430249) (lf 1044916484390289428) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261243017) (lf 3359079) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450157) (lf 8264925057125391384604) (lf 1450157) (lf 1450157)) (node (lf 963880284776317062) (lf 16577822828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2007251) (lf 103360267583548) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 878304192388087836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7084346957107568115856) (lf 116560715481146) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104422856248672278) (lf 129751499767816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 1071986461069115484) (lf 16980599019) (lf 16980599019))) (node (node (lf 981886983818403986) (lf 1144024269602144328) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 1153057303420731400) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 9445732841830971326476) (lf 8657838173) (lf 8657838173)) (lf 141304358969569))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 15436218470) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 135802303053884) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 9445795896623801139220) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293082253) (lf 3359091) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992653) (lf 9298023790048298139676) (lf 12684992653) (lf 12684992653)) (node (lf 745551) (lf 1153043562411065438) (lf 745551) (lf 745551)) (node (lf 8121131061) (lf 108857825738820) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309060) (lf 1008913529518686238) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363716797751741530132) (lf 9372062987713613070400) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6376087635) (lf 9445372553860781031436) (lf 6376087635) (lf 6376087635)) (lf 68727329366109)) (node (node (lf 6241624093) (lf 1035953271707844708) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 1112516660705427468) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418583777378) (lf 693632412504244238) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 3457353) (lf 4764803079) (lf 4764803079)) (node (lf 10920724719606218145800) (lf 7822194189957278826520) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 869299194305118384) (lf 6174572595) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1639378441399468076) (lf 122056126218266) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 95668115996815) (lf 3391869) (lf 95668115996815) (lf 95668115996815)) (node (lf 97318524477583) (lf 136349911810076) (lf 97318524477583) (lf 97318524477583)) (node (lf 1835208) (lf 639585920051429384) (lf 1835208) (lf 1835208)) (node (lf 16443416757) (lf 13288308806) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 13087637548) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 126459138850916) (lf 1564851) (lf 1564851)) (node (lf 12839366271999406669852) (lf 9445426597056309575692) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153060609204256956)) (node (node (lf 6375596059) (lf 864774701003046936) (lf 6375596059) (lf 6375596059)) (node (lf 95509714830349899919622172) (lf 98415820898318) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 108203214782563847118798886) (lf 8191246159524894654478) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260687))) (node (node (node (lf 40133852209159) (lf 3178845) (lf 40133852209159) (lf 40133852209159)) (node (lf 128104984289417) (lf 139648178307096) (lf 128104984289417) (lf 128104984289417)) (node (lf 11953868501719538221060) (lf 135802974339142) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503584176538449985582) (lf 891809489417191472) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5570224147) (lf 138551552508028) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622121) (lf 116559507521576) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 8781442887394336833544) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283625) (lf 15972810844) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85231410240267290920763402) (lf 13087752250) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543129) (lf 98415418048520) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 8191246158425383026700) (lf 140202833862871) (lf 140202833862871)) (lf 2105473)) (node (node (lf 999886538786652302) (lf 1116978479159509020) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557073053) (lf 98416223551508) (lf 106115557073053) (lf 106115557073053)) (node (lf 57731273498697) (lf 9445795893325266255886) (lf 57731273498697) (lf 57731273498697)) (lf 3211553)))) (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 12148121769) (lf 1144019868133081152) (lf 12148121769) (lf 12148121769)) (node (lf 8523341871) (lf 1153019921233346586) (lf 8523341871) (lf 8523341871)) (node (lf 136904835670185) (lf 9445624759837960749076) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379454317793297612932) (lf 3309929) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1548461) (lf 8264952078723155656732) (lf 1548461) (lf 1548461)) (node (lf 57729259987013) (lf 17180917879) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 12617220156) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 963877533110681628) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446778294416) (lf 9371900858127027437632) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 118211661586583) (lf 1062924286098636808) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114816731) (lf 8781695136252470034526) (lf 17114816731) (lf 17114816731))) (node (node (lf 1946378253) (lf 1117009268907638868) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 1112492471449255948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181475939) (lf 5682263785514463297550) (lf 7181475939) (lf 7181475939)) (lf 141304224751809))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 6912598055) (lf 1144050654458658936) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567473) (lf 12617441340) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040943843) (lf 8560081968405024210970) (lf 16040943843) (lf 16040943843))) (node (node (lf 94568470151309) (lf 3506547) (lf 94568470151309) (lf 94568470151309)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 12175328519692063621130) (lf 1153049059969204328) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7852564565) (lf 15838576708) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838725143) (lf 1144021518340046878) (lf 5838725143) (lf 5838725143)) (node (lf 16443187381) (lf 136352864600136) (lf 16443187381) (lf 16443187381)) (node (lf 16846151899) (lf 81373255860236) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 51131384569869) (lf 1144039662764933220) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 1153019920293822476) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307766132963) (lf 96766553096206) (lf 130307766132963) (lf 130307766132963)) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 11879653543) (lf 7822284261949826400280) (lf 11879653543) (lf 11879653543)) (node (lf 1153027620231119024) (lf 135804584968260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 138554371817700) (lf 140747824168986) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 97316511015049) (lf 3408255) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221903) (lf 9372062967922403770396) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034024080) (lf 7305577260705321746440) (lf 15034024080) (lf 15034024080)) (node (lf 974951) (lf 130855172161606) (lf 974951) (lf 974951))) (node (node (lf 3825410069) (lf 13087653934) (lf 3825410069) (lf 3825410069)) (node (lf 1564823) (lf 138555109113976) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 846753700323491852) (lf 1826911) (lf 1826911)) (lf 69826438225983)) (node (node (lf 6375596047) (lf 1035911486843437080) (lf 6375596047) (lf 6375596047)) (node (lf 106115557187757) (lf 693635709898276884) (lf 106115557187757) (lf 106115557187757)) (node (lf 131407277777095) (lf 122055320911886) (lf 131407277777095) (lf 131407277777095)) (lf 3178773))) (node (node (node (lf 9740205143286557491204) (lf 3293533) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772016813) (lf 8264852999531353325596) (lf 15772016813) (lf 15772016813)) (node (lf 47834058006599) (lf 1153057307581481030) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203773452463) (lf 127555160834096) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403094675) (lf 878300893584719896) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430828) (lf 136350717116456) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327672045589) (lf 9127362568) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445854497302812360888) (lf 130856782774366) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85232590957989897410068490) (lf 963877535526600768) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639513) (lf 12013600776) (lf 8120639513) (lf 8120639513)) (node (lf 122610245099679) (lf 122055186694156) (lf 122610245099679) (lf 122610245099679)) (lf 70927023808609)) (node (node (lf 2080612377) (lf 11275468840) (lf 2080612377) (lf 2080612377)) (node (lf 139100905971885) (lf 1062947928283119636) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273269289) (lf 693635712649740308) (lf 57731273269289) (lf 57731273269289)) (lf 3457315)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 12148121733) (lf 14228258900) (lf 12148121733) (lf 12148121733)) (node (lf 12953575583) (lf 891809487940640816) (lf 12953575583) (lf 12953575583)) (node (lf 1117020816129196200) (lf 129752305074196) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 122891) (lf 3260781) (lf 122891) (lf 122891)) (node (lf 15906349229) (lf 102265050841116) (lf 15906349229) (lf 15906349229)) (node (lf 1477237857281687620) (lf 127555362160732) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1859795) (lf 130854501072956) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 13087506460) (lf 99516071190661) (lf 99516071190661)) (node (lf 417827) (lf 9371954901322555981888) (lf 417827) (lf 417827)) (node (lf 1108003719927611542) (lf 9445732839631948070920) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9372081034554964132026)) (node (node (lf 51129237069845) (lf 1026938375871692886) (lf 51129237069845) (lf 51129237069845)) (node (lf 16845873339) (lf 1112497969007476748) (lf 16845873339) (lf 16845873339)) (node (lf 15772475619) (lf 7305577264003856629774) (lf 15772475619) (lf 15772475619)) (lf 1157564759124410560))) (node (node (node (lf 1122437) (lf 3293509) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 7379400274593406222360) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 1044938479656304700) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2056427) (lf 8560136011600552755226) (lf 2056427) (lf 2056427))) (node (node (lf 9961593097067773902854) (lf 3408249) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61027123601455) (lf 8412724189696705167388) (lf 61027123601455) (lf 61027123601455)) (node (lf 15705260226) (lf 630578719186059272) (lf 15705260226) (lf 15705260226)) (node (lf 16712114405) (lf 127550328897604) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 954870334661230632) (lf 10268893319) (lf 10268893319)) (node (lf 9002857885867424759956) (lf 126458065109076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967331868826) (lf 8707529812508821061644) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304224719037)) (node (node (lf 103914386137229) (lf 16644595832) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 846754799298174990) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 846754801445732366) (lf 15906709733) (lf 15906709733)) (lf 3195149))) (node (node (node (lf 10134610055) (lf 3342675) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 9150485864056349065240) (lf 128104447402121) (lf 128104447402121)) (node (lf 581699) (lf 140749501890628) (lf 581699) (lf 581699)) (node (lf 138554371768492) (lf 1153006175592874010) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 9731940489) (lf 3309953) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 94569274638376) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 8781316786604770230280) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 1153030364848685126) (lf 2023655) (lf 2023655))) (node (node (lf 828746454143238280) (lf 1035935128759353396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2023575) (lf 1466487) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 9395798028) (lf 69825364418591) (lf 69825364418591)) (lf 141304358985951)) (node (node (lf 86441664369572064459407374) (lf 774704907478728732) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916399665309) (lf 135799618699284) (lf 103916399665309) (lf 103916399665309)) (node (lf 131407143297191) (lf 140747018862606) (lf 131407143297191) (lf 131407143297191)) (lf 3326229))) (node (node (node (lf 84122371432583) (lf 3277151) (lf 84122371432583) (lf 84122371432583)) (node (lf 128655344124076) (lf 8264898035527627112476) (lf 128655344124076) (lf 128655344124076)) (node (lf 98531217785703672605851654) (lf 2023516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139654017630382) (lf 999895880608481328) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526737) (lf 7084360466799689891884) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295908500) (lf 891787499184635912) (lf 14295908500) (lf 14295908500)) (node (lf 2056315) (lf 140753058660456) (lf 2056315) (lf 2056315))) (node (node (lf 102814874558611) (lf 1135012667535679552) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 98415418245128) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708973726) (lf 140746884644876) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889590849)) (node (node (lf 6509813785) (lf 1035922481959714860) (lf 6509813785) (lf 6509813785)) (node (lf 9298023808194401697964) (lf 1153002877058211860) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66527500509225) (lf 792714904452071444) (lf 66527500509225) (lf 66527500509225)) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (node (lf 125356406571176) (lf 1117015862554853472) (lf 125356406571176) (lf 125356406571176)) (node (lf 17114325179) (lf 16577331248) (lf 17114325179) (lf 17114325179)) (node (lf 7315742819) (lf 1153002877057990676) (lf 7315742819) (lf 7315742819))) (node (node (lf 1206988890263601156) (lf 3285391) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906250925) (lf 8265006121918684200988) (lf 15906250925) (lf 15906250925)) (node (lf 13490512009) (lf 140749501890652) (lf 13490512009) (lf 13490512009)) (node (lf 2007157) (lf 1062952873400959036) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 878300893987373086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466515) (lf 136352327729216) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 9445795890026731372552) (lf 6376104027) (lf 6376104027)) (lf 68727732019293)) (node (node (lf 4093878293) (lf 1026943873429831776) (lf 4093878293) (lf 4093878293)) (node (lf 1548349) (lf 16577036300) (lf 1548349) (lf 1548349)) (node (lf 59930162520133) (lf 8781316789903305113614) (lf 59930162520133) (lf 59930162520133)) (lf 1157563659344150720))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 85772107743256) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557171377) (lf 557107) (lf 106115557171377) (lf 106115557171377)) (node (lf 1639378441399517284) (lf 891797394789285914) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 96216999387271) (lf 3539321) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702695) (lf 9298167905236374257692) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 5460875831733246869512) (lf 7449862223) (lf 7449862223)) (node (lf 16980549845) (lf 1062977062656868420) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546503) (lf 878300894926897196) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 139653010145376) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 7305604284502109274124) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345131196)) (node (node (lf 103364630364300) (lf 1144050657881211000) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723839311901) (lf 135799216046094) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 999877188910612494) (lf 1892455) (lf 1892455)) (lf 3326221))) (node (node (node (lf 13356032135) (lf 3408215) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 9298113859841822457880) (lf 12416524425) (lf 12416524425)) (node (lf 1728707) (lf 13288529990) (lf 1728707) (lf 1728707)) (node (lf 61029808201775) (lf 11811717168) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1204243) (lf 109964250185800) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 102265856147496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 9445426594857286320136) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 9445804931310846591046) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101165338640520) (lf 1144021519816441908) (lf 101165338640520) (lf 101165338640520)) (node (lf 3825639465) (lf 1112470480947937288) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 1062926485121695756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881521099734106334)) (node (node (lf 122608365592731) (lf 864776900026302492) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021021) (lf 12013699092) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 1071934784022478862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277083))) (node (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350157) (lf 6862963500321660567580) (lf 33538393350157) (lf 33538393350157)) (node (lf 118210990497927) (lf 15570722920) (lf 118210990497927) (lf 118210990497927)) (node (lf 111830139851395718072385586) (lf 8781650074967428808752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46731190542357) (lf 878294296783290396) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 109962840309806) (lf 106114751766697) (lf 106114751766697)) (node (lf 16376307860) (lf 9445624753240890982408) (lf 16376307860) (lf 16376307860)) (node (lf 8389615675) (lf 1044957166320730204) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073901723) (lf 1035937878545055816) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 1112516660436992008) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 1071933684510851084) (lf 1843297) (lf 1843297)) (lf 14167680481138641207360)) (node (node (lf 6510092317) (lf 1144008873016803372) (lf 6510092317) (lf 6510092317)) (node (lf 4362592315) (lf 12013748250) (lf 4362592315) (lf 4362592315)) (node (lf 128108608659657) (lf 8560136008302017871892) (lf 128108608659657) (lf 128108608659657)) (lf 3211569))))) (node (node (node (node (node (lf 90117) (lf 3473717) (lf 90117) (lf 90117)) (node (lf 1297089473536049180) (lf 12886081600) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4228341791) (lf 135800021549082) (lf 4228341791) (lf 4228341791)) (node (lf 136904835899593) (lf 1062930883168206868) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 6198790635083801870468) (lf 3408231) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12685025453) (lf 95667980976156) (lf 12685025453) (lf 12685025453)) (node (lf 1035937878814244998) (lf 15972810803) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007219) (lf 1071960072789721148) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371656237074) (lf 878307490923020316) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864788446912544936) (lf 109964048269376) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12618104419007622332438) (lf 130851011411976) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599003) (lf 1153051255569743964) (lf 16980599003) (lf 16980599003))) (node (node (lf 981886983952621714) (lf 1008922877850550356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638710399003) (lf 1112467182681440268) (lf 34638710399003) (lf 34638710399003)) (node (lf 17248821471) (lf 9445777877827245113356) (lf 17248821471) (lf 17248821471)) (lf 141304358969537))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 2751782947) (lf 16644178040) (lf 2751782947) (lf 2751782947)) (node (lf 4362592305) (lf 1112497972228702268) (lf 4362592305) (lf 4362592305)) (node (lf 15906726115) (lf 9445804903823055896596) (lf 15906726115) (lf 15906726115))) (node (node (lf 774704907479523460) (lf 3391859) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906349229) (lf 9371810766343270563868) (lf 15906349229) (lf 15906349229)) (node (lf 876623) (lf 1153057309192093790) (lf 876623) (lf 876623)) (node (lf 8389566565) (lf 753732) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080579607) (lf 1026927928028200990) (lf 2080579607) (lf 2080579607)) (node (lf 12685090997) (lf 9372081002112122585152) (lf 12685090997) (lf 12685090997)) (node (lf 8255168603) (lf 6936642381429482881036) (lf 8255168603) (lf 8255168603)) (lf 68726792364093)) (node (node (lf 33537050976269) (lf 15302418532) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 1062947927746248716) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134568226422340206660) (lf 84671925010446) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 3162443) (lf 1543626759) (lf 1543626759)) (node (lf 10920940896786848227366) (lf 94568200896536) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 9445602264933595545776) (lf 12013240388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127639781) (lf 127553684439066) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 95668115988614) (lf 3416479) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221927) (lf 138548935098396) (lf 131403519221927) (lf 131403519221927)) (node (lf 15034024080) (lf 8559928836122088685576) (lf 15034024080) (lf 15034024080)) (node (lf 2023543) (lf 122059079008326) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 1116999921515298860) (lf 1677910037) (lf 1677910037)) (node (lf 1466535) (lf 136354743648356) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 792710504794947596) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2089087)) (node (node (lf 2080563215) (lf 900803498022076440) (lf 2080563215) (lf 2080563215)) (node (lf 95509714816837451367415836) (lf 135799216242702) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 108203214755541699262988326) (lf 8560181040999756775438) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293455))) (node (node (node (lf 40134925950983) (lf 3195229) (lf 40134925950983) (lf 40134925950983)) (node (lf 128105521160329) (lf 7084261378811794538524) (lf 128105521160329) (lf 128105521160329)) (node (lf 11953940559313576148996) (lf 1044943977214443590) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503584176538181550126) (lf 8191246178216592326704) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5570256915) (lf 878287699444989976) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605737) (lf 123156577386536) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995624981) (lf 103363220307976) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641238713) (lf 17180917852) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85232590831888008332066826) (lf 1116999922454822970) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 891811141637423112) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 8560181039900245147660) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841401)) (node (node (lf 999903581552459926) (lf 1134992877669023772) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472877) (lf 81371847163924) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731273498665) (lf 693635711039127572) (lf 57731273498665) (lf 57731273498665)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 15369347241) (lf 1008916277358231624) (lf 15369347241) (lf 15369347241)) (node (lf 8523341855) (lf 1153057304628690970) (lf 8523341855) (lf 8523341855)) (node (lf 1117020816129425608) (lf 9932865556) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7379454317793767399558) (lf 3178861) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417357) (lf 98966515908636) (lf 1417357) (lf 1417357)) (node (lf 40136939708425) (lf 17181892736) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 122058407919676) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626131) (lf 1008913529384468508) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1071931485487595528) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816699) (lf 8781713156148537688168) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878299) (lf 1135023667417153620) (lf 4093878299) (lf 4093878299)) (node (lf 11585104751532957909018) (lf 98415686483980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806307) (lf 6493920524759159963662) (lf 6778806307) (lf 6778806307)) (lf 141304224555201))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 11745435815) (lf 1144052853481914492) (lf 11745435815) (lf 11745435815)) (node (lf 8657575997) (lf 16577429564) (lf 8657575997) (lf 8657575997)) (node (lf 16846282987) (lf 846761396904886298) (lf 16846282987) (lf 16846282987))) (node (node (lf 94568470126724) (lf 3539315) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941189316623) (lf 9371900838335818137628) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794243) (lf 1153057309863182440) (lf 1794243) (lf 1794243)) (node (lf 7852564533) (lf 15972810820) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 878300894658461736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058197) (lf 138551887888456) (lf 12685058197) (lf 12685058197)) (node (lf 14967070875) (lf 666609716838957068) (lf 14967070875) (lf 14967070875)) (lf 141304224768189)) (node (node (lf 86322065875085) (lf 15436636262) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 1153057303689166860) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241507) (lf 792711605917188110) (lf 15638241507) (lf 15638241507)) (lf 3227913))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 11342766217) (lf 8265006119719660945432) (lf 11342766217) (lf 11342766217)) (node (lf 1153027620096901296) (lf 127555362160708) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130307833233580) (lf 1044919782925369370) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731956873) (lf 3441023) (lf 9731956873) (lf 9731956873)) (node (lf 11745419407) (lf 8265006123018195828766) (lf 11745419407) (lf 11745419407)) (node (lf 5839167571) (lf 81372987424776) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 140750776959046) (lf 974935) (lf 974935))) (node (node (lf 3825410057) (lf 878304193998700596) (lf 3825410057) (lf 3825410057)) (node (lf 2023615) (lf 139654620758136) (lf 2023615) (lf 2023615)) (node (lf 69825498701911) (lf 103363488743436) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634747966)) (node (node (lf 6375858207) (lf 1116976280136253464) (lf 6375858207) (lf 6375858207)) (node (lf 106115557187741) (lf 792714901700608020) (lf 106115557187741) (lf 106115557187741)) (node (lf 131407277777063) (lf 127552879132686) (lf 131407277777063) (lf 131407277777063)) (lf 3195157))) (node (node (node (lf 9740205152082650513412) (lf 3342685) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772115119) (lf 86871887822876) (lf 15772115119) (lf 15772115119)) (node (lf 56630687899719) (lf 753715) (lf 56630687899719) (lf 56630687899719)) (node (lf 139654017663206) (lf 129754184122416) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161191059) (lf 954870333587488792) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430824) (lf 138549740404776) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308438262509879316) (lf 74772965261320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284664) (lf 140752387571806) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87421711769747) (lf 1008913531800387648) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 9127780360) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 127552744914956) (lf 140202699612319) (lf 140202699612319)) (lf 70927023808577)) (node (node (lf 4362330141) (lf 837764098355052588) (lf 4362330141) (lf 4362330141)) (node (lf 139100905971869) (lf 1112518860265586708) (lf 139100905971869) (lf 139100905971869)) (node (lf 66527500738633) (lf 8559982885914686996500) (lf 66527500738633) (lf 66527500738633)) (lf 3522851)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 15369412781) (lf 1135023663994601556) (lf 15369412781) (lf 15369412781)) (node (lf 17114341567) (lf 11811577904) (lf 17114341567) (lf 17114341567)) (node (lf 1117020815994978472) (lf 130851816718356) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 221195) (lf 3309933) (lf 221195) (lf 221195)) (node (lf 15906218125) (lf 9297996768450533867548) (lf 15906218125) (lf 15906218125)) (node (lf 1477237857281687560) (lf 135805256138844) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1859763) (lf 140750105870396) (lf 1859763) (lf 1859763))) (node (node (lf 117110136316053) (lf 1116999920441557020) (lf 117110136316053) (lf 117110136316053)) (node (lf 417811) (lf 125357211287616) (lf 417811) (lf 417811)) (node (lf 1108007568553853078) (lf 8707908112678497615880) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701)) (node (node (lf 51129237069837) (lf 14362894422) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325083) (lf 9395658764) (lf 12819325083) (lf 12819325083)) (node (lf 1053968771944571074) (lf 81373390077966) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 9482770506747171569856))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 7822122132363240767512) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 108863664209988) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941613) (lf 10335322138) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863866925062) (lf 3424633) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61026184060943) (lf 8486511165991677591580) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 76974940848136) (lf 6375989319) (lf 6375989319)) (node (lf 16712114389) (lf 129749620588612) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429659287) (lf 1026927928699289640) (lf 14429659287) (lf 14429659287)) (node (lf 516135) (lf 138552693194836) (lf 516135) (lf 516135)) (node (lf 68725987057755) (lf 9445399575458545303564) (lf 68725987057755) (lf 68725987057755)) (lf 141304224653501)) (node (node (lf 846763051944411276) (lf 16913031292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311925) (lf 846754803257671694) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 8560136005003482988558) (lf 16443580645) (lf 16443580645)) (lf 3244301))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 12416589993) (lf 9371846792941266337816) (lf 12416589993) (lf 12416589993)) (node (lf 680003) (lf 140754065293380) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 9445777885523826507802) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 1597451) (lf 11879456909) (lf 11879456909)) (node (lf 16040452239) (lf 95668786282536) (lf 16040452239) (lf 16040452239)) (node (lf 14698586323) (lf 9445399573259522048008) (lf 14698586323) (lf 14698586323)) (node (lf 2023639) (lf 8560289158177139441734) (lf 2023639) (lf 2023639))) (node (node (lf 84122707067016) (lf 13087703092) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653869361316282518) (lf 806221308240166920) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 76971988516876) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358887647)) (node (node (lf 87421577519247) (lf 783712106733486108) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021045) (lf 891811142442729492) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394310) (lf 999877188910809102) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227927))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 15704998060) (lf 8486258964412544385052) (lf 15704998060) (lf 15704998060)) (node (lf 98531217821732469624815622) (lf 14899634270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144045712696983726) (lf 1044931877553274928) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 1116999920173121560) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 7084387488397454164012) (lf 106114751783081) (lf 106114751783081)) (node (lf 134154714497172) (lf 8191246156226359771144) (lf 134154714497172) (lf 134154714497172)) (node (lf 8523849851) (lf 130857722298476) (lf 8523849851) (lf 8523849851))) (node (node (lf 120409073885339) (lf 1135014321366990912) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526441) (lf 135798813589512) (lf 12953526441) (lf 12953526441)) (node (lf 1144037465621479582) (lf 999876089399181324) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926889394241)) (node (node (lf 6510092319) (lf 11543904300) (lf 6510092319) (lf 6510092319)) (node (lf 9298023808194401697948) (lf 135800021352474) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13282128667113555558440) (lf 846758098370002964) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 125355869667460) (lf 1135030261064368224) (lf 125355869667460) (lf 125355869667460)) (node (lf 12819226783) (lf 96763197677616) (lf 12819226783) (lf 12819226783)) (node (lf 8255283307) (lf 8560289130689348747284) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206988891270258698) (lf 3309935) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511117) (lf 8412580074508629049372) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 140746079264860) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389599349) (lf 1071960072789917756) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230220957885309074) (lf 878307491057238046) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 138551351017536) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 639588117464072204) (lf 6241869907) (lf 6241869907)) (lf 70926889492573)) (node (node (lf 6241361941) (lf 15033983072) (lf 6241361941) (lf 6241361941)) (node (lf 35738222026805) (lf 135799082024972) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930430971973) (lf 9445399576558056931342) (lf 59930430971973) (lf 59930430971973)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 7084261376612771282968) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728441) (lf 1466436) (lf 141300197728441) (lf 141300197728441)) (node (lf 1639370194860933164) (lf 8781541976481743814682) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819243183) (lf 9371954881531346681884) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 6493893499862860808200) (lf 6375989263) (lf 6375989263)) (node (lf 16980549813) (lf 1153049056546455620) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 878304193461829676) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 9298276029010826690656) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 84671790792716) (lf 68725987057693) (lf 68725987057693)) (lf 1153060609606975676)) (node (node (lf 103364630315148) (lf 1144052856904466556) (lf 103364630315148) (lf 103364630315148)) (node (lf 33538661785629) (lf 9529876494) (lf 33538661785629) (lf 33538661785629)) (node (lf 61029942616135) (lf 1044913185855406094) (lf 61029942616135) (lf 61029942616135)) (lf 3162383))) (node (node (node (lf 7305658333200028598407) (lf 3473751) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637881001) (lf 125354526933016) (lf 15637881001) (lf 15637881001)) (node (lf 1859779) (lf 16577511494) (lf 1859779) (lf 1859779)) (node (lf 13503584176538450182222) (lf 96763197816880) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1543675923) (lf 123154966773827) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8265006128515753967656) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7305703361494888349704) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515448) (lf 14898937948) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101165338624136) (lf 878307492936286266) (lf 101165338624136) (lf 101165338624136)) (node (lf 3825639449) (lf 693629112828510216) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195735) (lf 1152998479011282956) (lf 123710025195735) (lf 123710025195735)) (lf 9445881521099734106302)) (node (node (lf 122606218043535) (lf 954848892573876252) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 9933086740) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870067985174806694) (lf 1152999578523107342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326235))) (node (node (node (lf 92919001391241) (lf 3391845) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477755949) (lf 7084324429206577840156) (lf 59927477755949) (lf 59927477755949)) (node (lf 127007083520135) (lf 15570231400) (lf 127007083520135) (lf 127007083520135)) (node (lf 2023669) (lf 8781695110963702595632) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 878296495806578716) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390276241) (lf 123156980039726) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 9127559176) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 1071978764487606364) (lf 8523833403) (lf 8523833403))) (node (node (lf 837756402579759250) (lf 13423370312) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 1152996279987888136) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329693) (lf 1152998479011479564) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002361)) (node (node (lf 6510092313) (lf 954862086713409588) (lf 6510092313) (lf 6510092313)) (node (lf 4362592303) (lf 10335739930) (lf 4362592303) (lf 4362592303)) (node (lf 128108608659625) (lf 891794094777991188) (lf 128108608659625) (lf 128108608659625)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 1297089473536032792) (lf 1116998270368809024) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8523341883) (lf 1044919782925033498) (lf 8523341883) (lf 8523341883)) (node (lf 136904835899561) (lf 108861583835156) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379382255801213173892) (lf 3457383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686285) (lf 6862999529118679597084) (lf 11879686285) (lf 11879686285)) (node (lf 1035945575395639430) (lf 15972884590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056439) (lf 1153024867290349628) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371454885892) (lf 900827138327379996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 797232803100295312) (lf 9371846814931498893376) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104422856248573974) (lf 140746616209416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 1153052355081388124) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1026937276360065108) (lf 1286173) (lf 1286173)) (node (lf 67624193450011) (lf 1112470481216372748) (lf 67624193450011) (lf 67624193450011)) (node (lf 17181712606) (lf 9445795892225754628108) (lf 17181712606) (lf 17181712606)) (lf 141304358772929))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 3154452519) (lf 16912613500) (lf 3154452519) (lf 3154452519)) (node (lf 4362575929) (lf 12616958003) (lf 4362575929) (lf 4362575929)) (node (lf 16846266603) (lf 7305703371390492999706) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771571798148) (lf 3424627) (lf 85771571798148) (lf 85771571798148)) (node (lf 15906218125) (lf 109961632350236) (lf 15906218125) (lf 15906218125)) (node (lf 647179) (lf 1062977062656868403) (lf 647179) (lf 647179)) (node (lf 8389566549) (lf 14898937924) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838675991) (lf 13087522846) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447573) (lf 125357748158536) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 666609715228344332) (lf 6376087579) (lf 6376087579)) (lf 114852675792889672658419772)) (node (node (lf 51129237020685) (lf 1117018065000661092) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 1112518859728715788) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604255219359170628) (lf 693632414114856974) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 3195211) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786378440712) (lf 7822203197156533583896) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1153027620231151800) (lf 7986708548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104127639725) (lf 129752707727386) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97316511015053) (lf 3359103) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155279) (lf 139648446742556) (lf 105015240155279) (lf 105015240155279)) (node (lf 1638544) (lf 8707502788712033533960) (lf 1638544) (lf 1638544)) (node (lf 991351) (lf 127556637229126) (lf 991351) (lf 991351))) (node (node (lf 1677910025) (lf 1135014320024813612) (lf 1677910025) (lf 1677910025)) (node (lf 1466519) (lf 136354877866086) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 96766418878476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023726687)) (node (node (lf 6375596055) (lf 954846693550620696) (lf 6375596055) (lf 6375596055)) (node (lf 95509714830349899516968988) (lf 1112518859862933518) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407277777123) (lf 9445624756539425865742) (lf 131407277777123) (lf 131407277777123)) (lf 3326223))) (node (node (node (lf 40134926082057) (lf 3244381) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 7822131141761518780444) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11953940565910645915652) (lf 1112516664597741638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407411994799) (lf 11811913776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 82814444134824463330082835) (lf 878294296514854936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11215908654132681343016) (lf 125355600674856) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327672045637) (lf 846751502910849032) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956185273) (lf 127558247841886) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897477251082) (lf 1144021520219095098) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 891787500996575240) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 8707754992490189996044) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841377)) (node (node (lf 999903581552459918) (lf 1144000076923781148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472861) (lf 135799618895892) (lf 139101174472861) (lf 139101174472861)) (node (lf 66527500755017) (lf 7305604288900155785236) (lf 66527500755017) (lf 66527500755017)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 15369412777) (lf 13422952520) (lf 15369412777) (lf 15369412777)) (node (lf 12953575611) (lf 846773490995847216) (lf 12953575611) (lf 12953575611)) (node (lf 1117020816129425576) (lf 122055723565076) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7379454317793767399556) (lf 3195245) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1941677) (lf 9297969746852769595420) (lf 1941677) (lf 1941677)) (node (lf 57729259986953) (lf 135804584968284) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056403) (lf 127555966140476) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 1026927927893983260) (lf 99516339658901) (lf 99516339658901)) (node (lf 434227) (lf 9150593972437638709312) (lf 434227) (lf 434227)) (node (lf 1108007568553951430) (lf 1152996279988224008) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 9445795942803289505896) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241361947) (lf 1144030866671910996) (lf 6241361947) (lf 6241361947)) (node (lf 12819341499) (lf 135799081828364) (lf 12819341499) (lf 12819341499)) (node (lf 15504023779) (lf 6936642382528994508814) (lf 15504023779) (lf 15504023779)) (lf 141303956119745))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 15503532199) (lf 5829873772398985314328) (lf 15503532199) (lf 15503532199)) (node (lf 4362543153) (lf 103360267518003) (lf 4362543153) (lf 4362543153)) (node (lf 1958123) (lf 103364428267546) (lf 1958123) (lf 1958123))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 8265105201110486532124) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925315) (lf 1153052355081461870) (lf 1925315) (lf 1925315)) (node (lf 7852433461) (lf 17180917828) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893331) (lf 878304193193394216) (lf 10268893331) (lf 10268893331)) (node (lf 16443220149) (lf 139651399532616) (lf 16443220149) (lf 16443220149)) (node (lf 14698569883) (lf 8191020978444014092300) (lf 14698569883) (lf 14698569883)) (lf 139105067180221)) (node (node (lf 103914386186389) (lf 1117019164512288870) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860061) (lf 806225706689396750) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676963) (lf 846754799835119630) (lf 15906676963) (lf 15906676963)) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 15637749927) (lf 105563317338136) (lf 15637749927) (lf 15637749927)) (node (lf 1597507) (lf 135805256138820) (lf 1597507) (lf 1597507)) (node (lf 138554371817644) (lf 1062934181703286810) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 16040452263) (lf 109961766567966) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 666607517815701512) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 1062958370959097926) (lf 2040055) (lf 2040055))) (node (node (lf 84122774184073) (lf 878307492533633076) (lf 84122774184073) (lf 84122774184073)) (node (lf 1368215) (lf 139654889193596) (lf 1368215) (lf 1368215)) (node (lf 53332690001951) (lf 846753701934104588) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634616894)) (node (node (lf 52228882915351) (lf 711654512695427100) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472891) (lf 81368424275988) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108608413863) (lf 129751902421006) (lf 128108608413863) (lf 128108608413863)) (lf 3227925))) (node (node (node (lf 9740205152083657170950) (lf 3162463) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12483674284) (lf 9297870667660967264284) (lf 12483674284) (lf 12483674284)) (node (lf 98531217821735768226848834) (lf 1466460) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131407344877742) (lf 130853695766576) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10403111059) (lf 1008913529116033048) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381414440) (lf 139649252048936) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12544308434414017740820) (lf 999873890375729160) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1121531563521933496) (lf 129757942218856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102815008792731) (lf 13087801408) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 16577003528) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 129751768203276) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969)) (node (node (lf 6509813789) (lf 864785696119324716) (lf 6509813789) (lf 6509813789)) (node (lf 139100905906333) (lf 1112519959777230868) (lf 139100905906333) (lf 139100905906333)) (node (lf 66527500738601) (lf 9445426601454356086804) (lf 66527500738601) (lf 66527500738601)) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 15369412741) (lf 1144030863249358932) (lf 15369412741) (lf 15369412741)) (node (lf 12819325103) (lf 12013928496) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 140747421515796) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 12685025453) (lf 7379562406379015110684) (lf 12685025453) (lf 12685025453)) (node (lf 1477237857281671176) (lf 135805524607068) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1728691) (lf 999902477678247996) (lf 1728691) (lf 1728691))) (node (node (lf 117110136348821) (lf 1135014318951071772) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 9371972915721065496640) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 8781695088973470040072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889607277)) (node (node (lf 51131384569883) (lf 1135024766928781398) (lf 51131384569883) (lf 51131384569883)) (node (lf 16845856923) (lf 12013633548) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 666610816350584846) (lf 1876069) (lf 1876069)) (lf 1157564759124213952))) (node (node (node (lf 1155205) (lf 3162439) (lf 1155205) (lf 1155205)) (node (lf 1035923583082487942) (lf 8264843990133075312664) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 141300197744829) (lf 108859637678148) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792478821) (lf 84668569911322) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026049777679) (lf 123155772080156) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 630578720796672008) (lf 7449731143) (lf 7449731143)) (node (lf 16712114357) (lf 130849266434116) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546515) (lf 13087604776) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 136354475212896) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605909) (lf 6936669403027247153164) (lf 68725718605909) (lf 68725718605909)) (lf 139104664527037)) (node (node (lf 86321998758028) (lf 17047249022) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738221912093) (lf 1112492471583473678) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 9530015758) (lf 16443613413) (lf 16443613413)) (lf 3260685))) (node (node (node (lf 13355835527) (lf 3490133) (lf 13355835527) (lf 13355835527)) (node (lf 11879653513) (lf 8265096191712208519192) (lf 11879653513) (lf 11879653513)) (node (lf 811075) (lf 13288128563) (lf 811075) (lf 811075)) (node (lf 69826438324271) (lf 9445795899922336022554) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879456905) (lf 107212853870620) (lf 11879456905) (lf 11879456905)) (node (lf 131403384938639) (lf 7084360464600666636328) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 84671522357256) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 9445777909713082318918) (lf 2039929) (lf 2039929))) (node (node (lf 101165338640532) (lf 1116999922052169780) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515577) (lf 806222407751811080) (lf 1515577) (lf 1515577)) (node (lf 105784551419033653416149022) (lf 999876089398984716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358887615)) (node (node (lf 105014032031887) (lf 810733704497758236) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399599773) (lf 1112497969544347668) (lf 103916399599773) (lf 103916399599773)) (node (lf 9076870068535266394278) (lf 1044913185855602702) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162395))) (node (node (node (lf 92919001325703) (lf 3342687) (lf 92919001325703) (lf 92919001325703)) (node (lf 15704998062) (lf 92369446043676) (lf 15704998062) (lf 15704998062)) (node (lf 98531217821735768159698950) (lf 16577708126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958563) (lf 1071953475720151088) (lf 958563) (lf 958563))) (node (node (lf 46730922074131) (lf 1135014318682636312) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318524493969) (lf 109962706092076) (lf 97318524493969) (lf 97318524493969)) (node (lf 134154714497172) (lf 8560181037701221892104) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389615723) (lf 140753327095916) (lf 8389615723) (lf 8389615723))) (node (node (lf 102815008776339) (lf 1144021520621748288) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526425) (lf 999897532694511624) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621446814) (lf 1044912086343974924) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926620958785)) (node (node (lf 4362313753) (lf 1116987275252531244) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808193998979228) (lf 891797393312735258) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13282196222757367775272) (lf 103364025614356) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3440943)))) (node (node (node (node (lf 106662426886276) (lf 3309885) (lf 106662426886276) (lf 106662426886276)) (node (lf 125356406538372) (lf 1144037460319125600) (lf 125356406538372) (lf 125356406538372)) (node (lf 17114325167) (lf 1044931877552939056) (lf 17114325167) (lf 17114325167)) (node (lf 7449960547) (lf 8781650059574266019860) (lf 7449960547) (lf 7449960547))) (node (node (lf 9887652997285959254020) (lf 3342703) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812916909) (lf 105563585773596) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012041) (lf 140754065293404) (lf 15638012041) (lf 15638012041)) (node (lf 8121131109) (lf 8781695117560772362300) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230218758660702340) (lf 954870333990141982) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716799950966136882) (lf 139650862661696) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8255152219) (lf 78074720927756) (lf 8255152219) (lf 8255152219)) (lf 70926889492541)) (node (node (lf 4093878285) (lf 1135030264486920288) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026797) (lf 1112511163147206668) (lf 35738222026797) (lf 35738222026797)) (node (lf 64328745918533) (lf 6493947546356924235790) (lf 64328745918533) (lf 64328745918533)) (lf 3227907))) (node (node (node (lf 1543577607) (lf 3375433) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061833) (lf 7822131139562495524888) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728433) (lf 974916) (lf 141300197728433) (lf 141300197728433)) (node (lf 1639378441399517228) (lf 9445624763136495632410) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 86871083442310) (lf 3219847) (lf 86871083442310) (lf 86871083442310)) (node (lf 11879702671) (lf 125354795368476) (lf 11879702671) (lf 11879702671)) (node (lf 7449731087) (lf 639585918440816648) (lf 7449731087) (lf 7449731087)) (node (lf 16443547861) (lf 1153051255569743940) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642887) (lf 878307491996762156) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 9372063005305799114848) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 693631314603229196) (lf 68725718556701) (lf 68725718556701)) (lf 1153060609606910140)) (node (node (lf 1302559) (lf 702645114417414168) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 12013649934) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029808365639) (lf 108861181181966) (lf 61029808365639) (lf 61029808365639)) (lf 3211535))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 15637749897) (lf 136349643374616) (lf 15637749897) (lf 15637749897)) (node (lf 55531042054213) (lf 108857825738803) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503584176538450182190) (lf 1062946276330995760) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1812111379) (lf 1179715) (lf 1812111379) (lf 1812111379)) (node (lf 26941189365801) (lf 105564391079976) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 96766150443016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872496543863466164280) (lf 15570108508) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 954870335869190202) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 806229004821676040) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862875) (lf 108861046964236) (lf 140202833862875) (lf 140202833862875)) (lf 9445881521099733975230)) (node (node (lf 122608365592719) (lf 1008892088102420508) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 16577101844) (lf 106115557138589) (lf 106115557138589)) (node (lf 1908841) (lf 8560289127390813863950) (lf 1908841) (lf 1908841)) (lf 3440927))) (node (node (node (lf 110511187435657) (lf 3457381) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 94568469331996) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023044231) (lf 16577790056) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056437) (lf 891816085010546748) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 7084387492795500675124) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 122054918258696) (lf 52232641470535) (lf 52232641470535)) (node (lf 8255135803) (lf 1062977062656868444) (lf 8255135803) (lf 8255135803))) (node (node (lf 981871590655615122) (lf 1117002671837872200) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 1153019920025387016) (lf 16711622809) (lf 16711622809)) (node (lf 6510338141) (lf 8560289126291302236172) (lf 6510338141) (lf 6510338141)) (lf 141304359002337)) (node (node (lf 1297071879068287000) (lf 954865385248292922) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362592287) (lf 16577151002) (lf 4362592287) (lf 4362592287)) (node (lf 136904835915977) (lf 9932668948) (lf 136904835915977) (lf 136904835915977)) (lf 3326257))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 1306097771362959395) (lf 1135012668878323776) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 4228243487) (lf 1044933530176258074) (lf 4228243487) (lf 4228243487)) (node (lf 128108474212521) (lf 8707754996888236507156) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454313395251101828) (lf 3539303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906250925) (lf 7084360458003596869660) (lf 15906250925) (lf 15906250925)) (node (lf 1646665) (lf 16577839214) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 108864268189756) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371656237060) (lf 954870333855924252) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 864788446912512144) (lf 116561118134336) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 122609976631495) (lf 1044909887320719368) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816747) (lf 8707908159957497610334) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946378261) (lf 14228676692) (lf 1946378261) (lf 1946378261)) (node (lf 11585104751533025091634) (lf 1112473779751305228) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6913040483) (lf 9445804899425009385484) (lf 6913040483) (lf 6913040483)) (lf 141304224751841))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 6912548903) (lf 17046831230) (lf 6912548903) (lf 6912548903)) (node (lf 4362575921) (lf 12617932860) (lf 4362575921) (lf 4362575921)) (node (lf 1941739) (lf 96767358402586) (lf 1941739) (lf 1941739))) (node (node (lf 94567664820356) (lf 3473779) (lf 94567664820356) (lf 94567664820356)) (node (lf 130304812884109) (lf 8265096193911231774748) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 1062977063395098728) (lf 876635) (lf 876635)) (node (lf 8389566517) (lf 15570108484) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080563219) (lf 1135014319085289502) (lf 2080563219) (lf 2080563219)) (node (lf 12416622741) (lf 126457259802696) (lf 12416622741) (lf 12416622741)) (node (lf 14967070931) (lf 7305577262904345001996) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658288700)) (node (node (lf 51131384569877) (lf 1135032463510175844) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 1071955127001006092) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604257418583777348) (lf 792711604306575374) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 89464347826477860678582280) (lf 7379562404179991855128) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1153027620231151792) (lf 16576643140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139104127590573) (lf 130852219371546) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956877) (lf 3383707) (lf 9731956877) (lf 9731956877)) (node (lf 131404458762415) (lf 9298275991627431346204) (lf 131404458762415) (lf 131404458762415)) (node (lf 1835152) (lf 9445372551661757775880) (lf 1835152) (lf 1835152)) (node (lf 1040503) (lf 129755660517446) (lf 1040503) (lf 1040503))) (node (node (lf 1677893641) (lf 1144021519279570988) (lf 1677893641) (lf 1677893641)) (node (lf 1564839) (lf 139653412798566) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 792710506405560332) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 69827243663455)) (node (node (lf 4228112399) (lf 1026904287588679704) (lf 4228112399) (lf 4228112399)) (node (lf 106115557187765) (lf 1153057303823384590) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608643271) (lf 9530212366) (lf 128108608643271) (lf 128108608643271)) (lf 3490067))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550791341) (lf 7895918118056491204636) (lf 12550791341) (lf 12550791341)) (node (lf 1630279) (lf 1112518863621029958) (lf 1630279) (lf 1630279)) (node (lf 140203773485231) (lf 122057602613296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 878296495538143256) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879528) (lf 126455112319016) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 51132995510293) (lf 8560136001704948105224) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315284712) (lf 129757271130206) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85232590957988797898440714) (lf 954870336271843392) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 9127223304) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 9395994636) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841345)) (node (node (lf 999903581552427150) (lf 10604380190) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103915996946589) (lf 1044933529773604884) (lf 103915996946589) (lf 103915996946589)) (node (lf 66527500754985) (lf 84672327663636) (lf 66527500754985) (lf 66527500754985)) (lf 3391779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369314437) (lf 1008922874427998292) (lf 15369314437) (lf 15369314437)) (node (lf 12953575599) (lf 96761587064880) (lf 12953575599) (lf 12953575599)) (node (lf 1049465172316979368) (lf 127553281785876) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 106507) (lf 3244397) (lf 106507) (lf 106507)) (node (lf 12684992653) (lf 7084387479601361141788) (lf 12684992653) (lf 12684992653)) (node (lf 57729259970569) (lf 127550328897587) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056371) (lf 129754989428796) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 1035935127148740636) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 9298167925027583557696) (lf 483379) (lf 483379)) (node (lf 1108007568553951382) (lf 8560289124092278980616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 9445804952201567518828) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 1008923977362178134) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107355) (lf 891811141905858572) (lf 12685107355) (lf 12685107355)) (node (lf 15772459235) (lf 666610814739972110) (lf 15772459235) (lf 15772459235)) (lf 1157564759124410592))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 7084252369413516525592) (lf 11745419399) (lf 11745419399)) (node (lf 8657575985) (lf 135802303250492) (lf 8657575985) (lf 8657575985)) (node (lf 1925347) (lf 846761398515499034) (lf 1925347) (lf 1925347))) (node (node (lf 9961448981879698046982) (lf 3375481) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 34637904994319) (lf 9371909845535072895004) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925339) (lf 1153057310265835630) (lf 1925339) (lf 1925339)) (node (lf 16980582645) (lf 122052099670084) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671562903) (lf 878307491728326696) (lf 10671562903) (lf 10671562903)) (node (lf 16443154581) (lf 123159530176596) (lf 16443154581) (lf 16443154581)) (node (lf 16846119067) (lf 8559955859918876213260) (lf 16846119067) (lf 16846119067)) (lf 141304224719085)) (node (node (lf 103914386186381) (lf 1135033563021803622) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 693632411363393550) (lf 35738221977645) (lf 35738221977645)) (node (lf 134706081112293) (lf 103363622961166) (lf 134706081112293) (lf 134706081112293)) (lf 3178765))) (node (node (node (lf 13355786375) (lf 3277139) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 109961363914776) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 135805658841156) (lf 565315) (lf 565315)) (node (lf 1135037413930598572) (lf 1071941381092245530) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 97316510998665) (lf 3539327) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819226767) (lf 123155906297886) (lf 12819226767) (lf 12819226767)) (node (lf 102157552558725185994768402) (lf 8559955857719852957704) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2089207) (lf 1071965570348056646) (lf 2089207) (lf 2089207))) (node (node (lf 101715094446217) (lf 954870335466537012) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023591) (lf 9372081032898448162936) (lf 2023591) (lf 2023591)) (node (lf 69825498701855) (lf 891789696731480076) (lf 69825498701855) (lf 69825498701855)) (lf 141304358985967)) (node (node (lf 52228882915343) (lf 756690508969213980) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 98416223354900) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407143526599) (lf 130851414065166) (lf 131407143526599) (lf 131407143526599)) (lf 3277077))) (node (node (node (lf 9740205152083657170948) (lf 3211615) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15704899756) (lf 9371657643955939688476) (lf 15704899756) (lf 15704899756)) (node (lf 98530627489893313900199942) (lf 974940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139654017663150) (lf 140749300564016) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14161240211) (lf 10201096216) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 6862999537914772619308) (lf 106114751783085) (lf 106114751783085)) (node (lf 16376307922) (lf 108860778528776) (lf 16376307922) (lf 16376307922)) (node (lf 1153058410315186360) (lf 130857453863016) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407194837147) (lf 1116999922857476160) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 74772965122056) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621479638) (lf 130851279847436) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889590881)) (node (node (lf 4362330137) (lf 1008900884195442732) (lf 4362330137) (lf 4362330137)) (node (lf 7084401006900703232156) (lf 1153002877057654804) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 57731139051561) (lf 96766955749396) (lf 57731139051561) (lf 57731139051561)) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 98967590600836) (lf 15033565280) (lf 98967590600836) (lf 98967590600836)) (node (lf 12819325087) (lf 11812134960) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 1044916484390486036) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206980094170578948) (lf 3211631) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879686285) (lf 7822284264148849655836) (lf 11879686285) (lf 11879686285)) (node (lf 15638012103) (lf 140746079043635) (lf 15638012103) (lf 15638012103)) (node (lf 9224480056518695862450) (lf 1044938474623041596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6641530511650192507012) (lf 1144021518205829148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1532083) (lf 126456722931776) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 9445777875628221857800) (lf 1794139) (lf 1794139)) (lf 70926889607261)) (node (node (lf 1946329101) (lf 1144031966183538774) (lf 1946329101) (lf 1946329101)) (node (lf 9224227824150620029082) (lf 9396215820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430972003) (lf 8559955861018387841038) (lf 59930430972003) (lf 59930430972003)) (lf 1157564758855778496))) (node (node (node (lf 1220741) (lf 3211591) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 8412417942723020161048) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 135802974158916) (lf 141300197744817) (lf 141300197744817)) (node (lf 68726792429613) (lf 108861986488346) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567594819598) (lf 9150593952646429409308) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302181903) (lf 9445363544462503018504) (lf 5302181903) (lf 5302181903)) (node (lf 16980549861) (lf 1044957166320730180) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1116999921246863400) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 138553498501216) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 693631312992616460) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609606975724)) (node (node (lf 103364630364308) (lf 1135043458626453624) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723839311917) (lf 98415820701710) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008067021611234) (lf 78071500144654) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3293453))) (node (node (node (lf 13355901063) (lf 3359063) (lf 13355901063) (lf 13355901063)) (node (lf 15637815465) (lf 116558433779736) (lf 15637815465) (lf 15637815465)) (node (lf 1630403) (lf 13289021510) (lf 1630403) (lf 1630403)) (node (lf 69826438291503) (lf 103365904662576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 792713258540826760) (lf 107213927612460) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131404458745999) (lf 98967321215016) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 8559982879317617229832) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515496) (lf 9445795924111591833670) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 828746454143238280) (lf 1135014320561684532) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543157) (lf 806225706286743560) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664186910) (lf 1044912086343778316) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 141304358756543)) (node (node (lf 122606218076303) (lf 837755302262030364) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021037) (lf 9932529684) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076843046387410583718) (lf 1062927584633520142) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195163))) (node (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 15570108467) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007715) (lf 8560289146082511536176) (lf 1007715) (lf 1007715))) (node (node (lf 29139004497941) (lf 878288799225069596) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783057) (lf 116559775957036) (lf 106114751783057) (lf 106114751783057)) (node (lf 134154714497172) (lf 8707754990291166740488) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389615707) (lf 140753461313646) (lf 8389615707) (lf 8389615707))) (node (node (lf 120407194820755) (lf 1026930679290298440) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 1044933528968298504) (lf 16711688377) (lf 16711688377)) (node (lf 1144036915530088606) (lf 1062926485121892364) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 14167680482238421270592)) (node (node (lf 6509797401) (lf 1135001673762045996) (lf 6509797401) (lf 6509797401)) (node (lf 1564735) (lf 10335182874) (lf 1564735) (lf 1564735)) (node (lf 136904835916005) (lf 846758099980615700) (lf 136904835916005) (lf 136904835916005)) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 125356406571140) (lf 15302000740) (lf 125356406571140) (lf 125356406571140)) (node (lf 17114325151) (lf 103366106054716) (lf 17114325151) (lf 17114325151)) (node (lf 8255299691) (lf 8781695095570539806740) (lf 8255299691) (lf 8255299691))) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 127556839325832) (lf 1112518865231642718) (lf 127556839325832) (lf 127556839325832)) (node (lf 8121131093) (lf 13288128580) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230220957683957892) (lf 963877533244899358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 9298276011418640646208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869851) (lf 639588119074684940) (lf 6241869851) (lf 6241869851)) (lf 70926889361469)) (node (node (lf 6241361933) (lf 1144037463741677664) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026781) (lf 1044933529236733964) (lf 35738222026781) (lf 35738222026781)) (node (lf 107598678076773038304280644) (lf 6936669404126758780942) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3408201) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 8264852997332330070040) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695665) (lf 2023492) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788191944845590572) (lf 10335518746) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95667176464518) (lf 3375485) (lf 95667176464518) (lf 95667176464518)) (node (lf 16040468655) (lf 126454307012636) (lf 16040468655) (lf 16040468655)) (node (lf 15101141137) (lf 78074452492296) (lf 15101141137) (lf 15101141137)) (node (lf 16443547829) (lf 1153052355081388100) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 954870334929666092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 9372081019704308629600) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 8559982881516640485388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1139548161054703804)) (node (node (lf 2080595983) (lf 774702708455473176) (lf 2080595983) (lf 2080595983)) (node (lf 95507501207548606221221916) (lf 16577052686) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 61029808136231) (lf 891790797719519246) (lf 61029808136231) (lf 61029808136231)) (lf 3244303))) (node (node (node (lf 22541666164743) (lf 3539287) (lf 22541666164743) (lf 22541666164743)) (node (lf 128105521225897) (lf 138548666662936) (lf 128105521225897) (lf 128105521225897)) (node (lf 11953940565910847266882) (lf 108863664390214) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13503516619794991923246) (lf 108863462883376) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570207763) (lf 1597584) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 109962437656616) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 8191147077034557440008) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259417144) (lf 15838576732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 32437673631771) (lf 1035935129162006586) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 792708304630841352) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195679) (lf 891789698207891468) (lf 123710025195679) (lf 123710025195679)) (lf 9445881518900173848766)) (node (node (lf 855771350710796430) (lf 10470162460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472885) (lf 81370034888724) (lf 139101174472885) (lf 139101174472885)) (node (lf 66527500755045) (lf 8707908115977032499214) (lf 66527500755045) (lf 66527500755045)) (lf 3178785))) (node (node (node (lf 110512261177481) (lf 3539301) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723149) (lf 9297933718055750565916) (lf 59927477723149) (lf 59927477723149)) (node (lf 1035945575462789314) (lf 15839158380) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2007267) (lf 12617023548) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 878300893853155356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751733905) (lf 123157382692916) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232641372183) (lf 127552476479496) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114833147) (lf 1071984262045827164) (lf 17114833147) (lf 17114833147))) (node (node (lf 981886983952629915) (lf 1135017070347386952) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9150449853405299277976) (lf 1152996279988445192) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838175) (lf 8707863078881247084556) (lf 8657838175) (lf 8657838175)) (lf 141304359002305)) (node (node (lf 1297089471254331416) (lf 954868683783176256) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8523358271) (lf 84668569772058) (lf 8523358271) (lf 8523358271)) (node (lf 136904835915945) (lf 81370035027988) (lf 136904835915945) (lf 136904835915945)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p34074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c0d08d3ca16b0b4c06150b38e3e3b7a858c41b082e40e2857c68b0c56175c3394a05941228043b48a04a15b128438f90ab8b02150a854c317072d429e19e8440a14b1c743918dda8a231b4c28850a38fc607f23eac7d5020222ec3e450a1884e0ba284fc6310d2d427621483c0a1370a2c13947fd903e1ff284cc011042d425e2688696a12b09640a78082a12708fc7a948a3914619e2848c0330356423e074811ea11b030c00b8182a11700a42cd879ea11304bc8025037940612fc58147cb83ae40da037c8bd0f9501b6037800100d9421e78f8375210b0d242205083825e3c7a840c7b50fc6081283fc1050f9b22b43e6507d8faa22ec414507b8092032c05e507988b6007283bc1fd20eb1f5445d87dea0e70b4c82147e5903e1f92838c62b0c521a5a837c427040541b61b58440a0d708741938352a0d300d4052506782820462832c52b02fd418e3828274a0c31d4c337505f8d5e1cfa823c035208d417622d8696a0b70a2c137505986ea110282bc57b0a853fb6193811c894b12942508feca0ab004c0c05053818e3e4e1458f92a07f00d481f5051818e3e4a827c52b030541362c184c6a097012406580be9037226440d47b9903e1ee2824c2d32071411e14580aa8fc722643f15045917a218a821c62d0cdd410631684b0a07f0a2c10b503d85a640ee316826ea07318b413a503781d240d6295817ca067008404c50318da61b3c2bb502f83ba1074061502d8b9219b2815c259011122264448462a0530b2405f502786360872812c02100d5408e08c83dd023940860c4900701ba3f9a3ecc8990fb1407e39587310d2d4076144821aa0370afc137501984fa405e8078098a02b1c8c13f81a90c7a3cac04d50138c7a224c434501186320072807cf2b0c79403621d83529ef3008411f8f78a0170b4c05f47fb90e61fea7f1c0291fc54026131814f0111401e0478027032e025a802c087010a0de40aa5003844e3c42449c873112540061bc81589fff12bc2b84ffd826e143a1acc6cf08320d623aec6cf0eb93fee18a810d06de0cc23ddc7bb11761e9a426c84d09513fe6209844289f31b3427c48c58f6601ac3d5c8ad0f551bbe36686ee916722cc462488d917a22327a8c6cd1ea10e261be8f5082bf0c3c0af83889fef0c3c1c44ff5867a0ce40ef48219042231e46388c49fe71b341bd86e89fe314940e781629fdf0d242244fed81ba058a7f5cfe101313fa63de882b917a20aa7f3c1631fcb3cbc3d74fe39fc6025a27cc60909f13f8e2308fe18f72207c4194fdf907222b43df4fdd81f60c7a409c8c71025378e0c98de29fb708b42eb4fd98b521a5a7ebc1e5063d3f5636686050dd13eb63668fac9fa710442244fbf8d8a0d747df4fd1883a19b27e7c6c50d3e3ca436e88579166215a7a0c243066a3d043f64fcd835237e2402c3db04351e8e3d18804863f0c3418f4fcb8d9e1bfc3ac48539186214a7e4c31507be0dac35d83309167231c457424786ce1b1412347f1913e1fc2411c823116a22ca7e3c6b70e75091e12386dd1f8b1fc444f88b69f870c541b583309f830d9c362830d0d423efe36e831d03cb200445841e183c20d240f24fbd83fe3eee3d88fb9917a1f827dbc68b0e6d3ed635d873a904b1e8c4124fb38b1a16da42dc85b110b227c4424fb18d9a1ac47d7833b0dd1228636686b506e21ba23d2c7a5114219e27d7c58d0bad2006461880086b31c2c3ae423b86b20c3411d8f430641201e3d288070669220646388809f5b1abc3744fab8d1e0d4a7d4c189031a34aa7d3c1911a6d3e9618b86cf0e161a5a72ece5d0e36396a200c401070f1be418783869f471bfc3ad4fa18c4e09ba7bec1010f9f20bc3a0c8990f9d1cf63a0867d0e792b561b1835d15a913ce36686b11f05112e3668f7c82b719f434684f282a7056c19e8152888f112c19c84469f3f2c645a4876716953e76074817c9f371af42db4f9986f209927cbc033014910fe21f843706a5222641885f30f431e844444f95854a3e4e01a80a69f23223c416c8ad10593e3e1a384428a0b1b2c2824f8d86ee1bba241c45709053e2e36684f986f61bba278c4f10d0213e27c4c67d0d1a13ba7c3c3791f0b04cc0ac4f8386f61bb27c0c11309e93dfe1be86ee9efb0df43764f7b8d621b9a7bcc0991eef0b9c7bac7b1117a1fe27b9c0bd017e021c042813b08360de47924f53891a3d4a7b8c2bf0cd93dbe227859b004a118a3cfc0990f661e7c41684629edb166c31d4f6b8f6a3da644c88669ecf189c2584f658c4212c27b1c2930c953d8629386969ebf18843254f5d808a3d6e15980b29eb314ac2584f578e4618fa04cc08f01313d560698f4e9ea701040354f518d5e1baa059c09101653d3e14280a69e9b0af405f4f4b84c2021a7a4c37508913d1e280867910b23d1646188a2906b22ec41a4f43866a1ffc7a0c8c7100d3cfe2458eca9e7b09540434f3b828e07fa79cc04501653cde12e80869e4f107c37f8f269e6b1ebc799c8bb0f753cc62ad85849e5f22ec3ea4f2d8fae22f43de4f2b912621cc3db4f2989961402793c6cf0aca1df43ae4f258da208b41a94f2388321c2c1cb4f21841e007278fc37502b13c7636786691e3708c42ed4f19968a178c5744f178bc22ca278ac22d0ba93c4e05081ba84bf04cc287424f84be093c1a94f118b0e170236bc6c50dad) (ReplayFast.packedGroup 6 0x46b62f18470a05b188481651ab86e21baa8d4d0ff066104862388fdf1e71046e09080130235469e146821aa34b0aa48d1c627050e09ba8d0c6430961467e2968696a33b0b4c888519b9106213c2d051998532095c87f5197a1b2025a8cac62123270a643255191834a139c455518f851a192a8c6c4e70201462e79a8f38a3131cbc34b518789ce11828c2c7bd0f62026a8c1c4d70ace143a8c0c7130c913f662d78fd8a2ff16342ea517d8b4221cc421517b910a1fa28bcc4d10a1d44c625e91308fb31f6425451778b2a192a8bac23f091e01ac8858460a2e70af488851718a3e059a8b7c5190a8145b6285813ea2d720cc8b4c7b9012d459e41a8828a2cb16c43255163855244428b0c4152151457e41b87b1012d457635c873aa2b720d43d35149a292455a899c035226545663a9856ea2af03740c88162a2ab1c3c1cb515386a6454609a81390039453e79980b0a29b1f643e080b0a29708dc1834f738b323dca8a4d07d2231451e142901aa28b172423f51439052147c3f55141855202ca89fc04f003944f638d863ca277122c230513990c2150289bd0f90105028e14580a2a26b16cc1985133850a028a898c03b1eb544be257866aa25b21b4441512b8b7244a627d8474a24f0af406051258a322132891c0550552030a890c51f02c9447e0d280270139447631e911b894e150a88cc4e708c9445e2dc8474a22b226c32f51139e5e147c0b1800d0fd542be2dd8470a15b00c412a8082a117008404b5021849e0c1a804c24f057a0c1a801c03b01613fc613e90329fcf16ac2e285929fc700ec0594fbf80aa402a7c0c05501853dce10387e89e830acc79c4f29839e21f478bc0090161198630b82b30cc13c462e4848291a3015405e48c380761ebc79980b29183013c22b9102917b081c42148bb80423d02444c44f111122d60248f72915b1a1485748ab811e3f8a454c09320411e7e014879e914f009c7f348a5889e422a451c6a11f7d227e0d090ac913300bc804487d81263fc243dc6c9200521de3608f80908b1b2478845c38d92170a2e0c6c90b811186227846088cb113c232445f889e117a231c44f08c50e2e187838a8a031b2c28046db8d963ca2362c6c50db51b7e36286de8db31b1436c46dd8d8a1b72281c6cb0a051d36363874c8e971b1c3a5447588a211d20b4c09302d10586049816082cf024c0b3416581260592236c45108d911ce228847288e3114423848278bbe3c5a0b1c09302c502d604880b4863b0c3418e4321861a0c82057c091015d02c604880b088df11442374097811e025a04dc08f01350276047809c8f8f209c3e347f3904e1fca40fc8b510891f9e45a87e68fb7207c3ed47d1903e1f423e2c81f0f89202e45e880a81cb21dc072485d90ee217242ac87710a9081e44f820690e7227c43e4841913e2102436c8c311451e76461879c90a3230c460484f918621ea40ac8c31029212e43988d0903b21cc40e480f9132203a095c8ad0255003e456800e907322b441c47eb91761faa3cdc8bb0f35212645d886c8cf322ac33c4847915219e2422c8a50cf1210e4538678899f2144267480f909e133a254c8490951203642384a8901721142544809909612a23f5c84309510cd640783348fd3203419a47e790160cd23e9c8090669081e3f482068f8f1fac103479d8fce081a095c7d3025503963e380e4801f1e74007479b8f36003a79cc4b701223ce21c4c6cd07113f6e3688fda9ffb13647fe4fa38d9e3e8a7eac37b1fa93ec62fb8fb09f5f1b447d74ad586ce2b527bfc6cd1efd3dee3668f7a9f1b1b347c64f838d9a3e0a7b7c48f1edd121622b848488ff115c23f47598d9e1d623adc6cf0eb5137622c84dc8ddb1b3437646e98d9a1ba2373c6cd0dcd1d7e367875e81e30c6407846eb8d9a1baa198c3150661175e36885d69e371b4478d45db8da2176a2e9c6d10ba53c563688f148bab1b442ea45d98da21762240c4570901164e22d859284bf1b4c12f450d8da6143228ac6d30a29143e369850e8a271b4c2895111851a3e82279c60509e5443e02a8f4c90e322644384fe7811e063c06e8fe701394436140826ea21720ac3d451098502086a883c2170d7e3f0a882c2370b2a086a881c03100390b061608352913721cc44d51018502086287fc037043543f63828272a1f3012c87c50fb8062095410d50f9809a0d4a87bc6170cc13d06812806906ca3d0287acf910c751eb601680a4811b207c3d6408b81160044046501b8c5a406a879c7230a8543c602090249e8b0cd433c8f45101143be12d835285ab014c16a80bea1db1adc39f50eb89a614c2874c1d306a541c6838866a84c7098c1a94811866a209c408505f8f2a417c3cb50e7a0923c8c83947d7917a1f5a872c28b2079438e31782749f730814431cfb910c5438630986110b1a176a86fc0bb0cdd43763d987ab21a9433629581d7219934d67178d35031a3532717c189033e38ba86dc23f00d943663d487b1917a1ec286bc42f140543560109092a1a710bc7494e859d021c6c74250d18cde09d4791c3171e45219e4338899105d433e01b811ca19b05f4865c01701794326384875ca18f1c8c31e50c5804208fc04c90c39eea0bb2860cf7505d142fe1678352a17b01240178082a1771d5416b866ea14f104485381e6a17342140a84397862e105c1cb50b7833a)) (q (ReplayFast.packedGroup 6 0x75c0c15349840a3eec803534780fa054a9a2c041091601a29a1c03f100d4d0611b8af2a67f090c7e2cfc50db94cf601b821ea677121c8f2533980f60872275c4cb09d54cde22b84b0953706249184a9780aa120254aca95152e117454d533586ea1112999c1330a214cc61a4833902b14cbe42788b0a65b004410e532b83ca0c8257ec2fd088d2bce01b821c95e326f44ea80fb13b529ee0e79002825b04b40784a798d3e1b121ddc565076b107c3af43a9876a0eec1d48afc94ef29e41d28a77073629ea1d2ca79073e0e945784aef80764a240354a7994f22bbc1d88af2a6533aa4763848b1a014c9e144826ea64b04c4096801ca64743e400e532180520262166c2cd05a20d4a98fc28d0b6d440e25591029e533cbc79984bb1e514c761468272a637442c7a951e58052479298cc13700394c5e018821ca60700ec0575301a6064c0298ac07f0439494e3509252957f179c55f531380523fac2305311895e4c3e36886cf0cd54c3601d806aa61712bc139530980ae120a983c037022d45d601291748f3f113c3cf51cda39a21f6796887ca4d700dc08d8119062a49aa982c48709814c0e9818ae90bde2d0a981c5f10bd62b92980cadf164a17b459452ff8f5e02628a7c03b229e1eba97ec1d720f54bee13e863ca5f306f42b852f78552418297acf1702c54bce0d292c725e33dac2a052ef9056461a976c04508e14bae17487f90fee1ec47998099000202ba917c187245d4ba60c4827d013504e609c812f01094b9e014928aa5cb3da42a3523f805a48fa971c7450ab14b863dc889ca01f403c04e52df808a11ba96ec7230a89455e28f9156a5b70a4c96cc62704e54b5e4338544a5ab1f6c43552d388c24b464338540a59f008401d8fe301624094034840702460b7411288baa59b053c1928116a5971edc3e18099000202c2964c38f04e54b1e01381a5012d4b16020846ea587064c918c029012d1f260a3818701ba04043e48f331e5e48c2960c0e9257f0e3c0c052bd8ebe1d6419c867d0dd54aee3048f82a57308c42ea424780ca17c412347018e021c0c25852b786fa056295ac0bb03cd1026204874aa567004410f52b18936013c78852af8f2e1e543578f82a55b18b488652ab8d421b72954c6fb1fed4a9e20690a8a54b015405f52a38de61d2a950c3eb1ff54a7e310864ca53b1bfc3ae40a981a602a282bc51920ad4a6e0008096a4ff114493f45f38b7617ca41dc7530ce117ce2f987a1107544b689685c0a5331854389864ca52f1fac445863c9e9f00d47a752958fe2200a921d2431f391fbe12187ef0b414a4e257864a8fdf213c3f7529180a210fa8f1c02323c54a3e29581ab1f394a36010928b833e025a944d14f0f4d4a1e2548f690a7d46662d89198a50b1b343065283801e1eca940c1bf016149fe8578617101949f602091978042465a93dc51f101549e60138098a4034804280527783d60ba293acf330fed40ae0a7902aa4e712ec0e480b4a4e33ccc92e526f8a56079a813c595204d033e0679132a4db18843374fe9804a12dc24590031fd2118a935c0e706a5202688a880890df21bc2aa52698e0a42a2933c14102394996046806aa4c7076c05e52618012019a92fc58d0d2d48ce2949232a4bb011425b80b0901b20e44065067804a118403484df20cd496e2aa84fb0901496615980b4916b013c24188b509013d6e25e8f5aa4af139c8c3886722dd495638d85810a8d494e1ae86d8a4a320bc4198741011a493e9278100a48f00ac020848b248d493e0048068a49b0374907524b8e1610643ad5249807600ac923d1e32216461a922c1e72487105c0c051878056461a920c8510e4948fe067923d853e029a91dc1c90afa47f291ccf69095148de3de888d04c548d68b791f30f8a21aa919c631096148c601d84a4a45f008c01d91e30f521e9c3eb8f33094942268448084a45b06fc801522b8f720272131c6170c75032602480c884a3094413152298f62401a913c7b9200d489625c87ea858302f416080bea4470dbc1985221a38602723e8c7d110d5487e0b68274a43b036410e831b01fd3d1627f8f44a17f0b2c85f521b83b607741a942c188360b0290cc4d90a2145be2be916e819303247a652178f521ec4845521581d6141c26e52138ffe0c72908c33903c5483e0e0852502c548362108302a32f065c8cb91e2a41701440298352a15f12d485750e983aa43a242ac855108d4826265850109d6214c42c52078a3e06fc0b1907503fd481628f81bf229a058a901c14f21f14806408885ea3ff115c7b251fda3e607fc8fdc7e30f8147e602c8352a3e712ec8f951f782a626f2252c1bf094a02c28fac0dd020147ce0e480b0a3e312248f351ef808a12dc0df818923db02c479a80969eb318847ac51eb86de05628f4c03b00d1479e014859b23cb470c04b51e3828e01a28f0c62d1eb1477e13782730456477620a82d8a3b7172430751d9854a00d405551d7852602aa8eacfe12231474e3a087b4a3571ad48d551d1a3823ce28e7c2b904dd473625d81cf0169472e074801ca393045c3608118a38f03a446051c58132470e7f08462a3831ef48dfc7b1013146f631286230d2d46ee32684b10e26145c2a251b981ba063c43e51b7842e086c2da8330a36b11c415485b90cd946ce2ca846290df202c43751b189763f8a8d7c23700d5) (ReplayFast.packedGroup 6 0x508a9d3c18d274d4dc601093708f93008c3e452cd805e4b3295ac41b256945b602b916ca8bb0a648b25191889e4642072c31301c91f1e18887c6840f0c44103479d86221e72267c453099d203e229880ea23300ac88c48a3861a228aa09c29128b950261ae9412a72f00c49cb52ed87fe502237dc4b725d9101620286fa8b87178c2e1538b8d424e2a964c28925914dd60689374a5570d7495552b782664ada954c405255121ee2f1887aa1eb43d4231531d8c4e4c72950c62f0b253f9e35d92a08c5318a47f34ffd8da63ff27eac6b11fa9525613c80990f6e2074a3051a9a3520862a2ac28d28a9524e24490aea923013c24c8f3ca91f125c262548d81aa522e24e84c4a91304bc0f3548789321312a42c5950c9d520e3da923097ef2fdc635548181aa1312a3fc42f05d151ee313864ca8f30974045543d8c2e197a5fbcfe517ee0244227819f2506011462a947b01d20244227819f250600e4a3c802f287951f622b8f668cab19542ac547ba0fe2f5aa38d2c1071e0a0c98552e38af64b8a9d9c19328e13d2e06a8f4a8a1304cc28493b2a8f3113c0488b670076067c9414f3d80623cf2a30c27928c151de35f85b6a8eb1884a39c2a30c953f960c992c31fca51c29c1c2bf270551c6189830f22e14a0e189831100524a0c9184c0f983a12246074fd19fa219aaa36c58d28d951be189830d004e0694082546d8bf63c5283fc02906260c3496384e720fd475601491d5258d41fe0d2907f0f6551ae22788aaa8d30c4c1869467828e03faa32c30f061a06a439183c2a8c30c3c186819d28c1518e3c38388a8c3109c1df52578336495aa2fc283071a0aec136545d8c4e0e34138545b854e029aa2cc57d0a324bca79ec0d51e793f7e24491e49ebb011425b8fdf1eb9515e0188f3ca8ab00c412e94538b62086a894c5b9225215c2a28cfe1223d513e33f86b10bb6183aa26c37d0dd5512e2dd8888a6c70344016804f09324d8aa24c1330901511e14993a48f5b03443d6544582120072a21c6270c95510601d91f2a87f46ac309543d88ae0072a1dc5190a8550e614c862722c950de29087278f4a22fc393543584fa229282ec45920b950ce247823f24ca3dba926c187249947d60c391f4a86346d43d34f718c5a3dc2a17c02121aa43649b6542d88a2146425987ea8c5719b4338841f0c5615943ae527f891a49faa15c4bb24b545560bc9154850b0a1405452df89164b7a2aac1c9097615f428c8554a85300cc0555265a4ca20caa13c4d10a19489628c9224a84b123485751fd839247f2456c8ad2151508ea0981e524a55086074817aa83f115c02c801ca83b199c25852ad857e4ab2a0dc6f90e4d42de355831e9a6b42dc69a52238d82044c91154198d3a17b4a0bc3670db150564098386a8271a8418e54118f120ddc7a8540f821a06ca9a7c6a1269d503635786e6a81710743af54098ece501e379874ca29f453c845539f831a4e7aa02c8010639500e2fe866aa803214445853ff8656352a9cac51f272a3f9404d46fb8df61d329fec1c91c81485e010803b242e01aa9fdc59523c94fe624b8f10a7eb1ad49fa53f786e20cc29fac3710dd946d625b91b4a7e7206c3da53f18312067c71f53ef8312065c6f353ed837e07046e453eb832234ea9f4c45708b24cca85cc77b1ea13fe61bb87831ff142261ba90b88273106c0428087027242240a7822b06a54e9606893a4a7cf00140b153e585da3dd404d53a984620b627efcfdf215d15569d48554a7c70de41a953e189f23dfc04153df87c2111a9eec0b524ea0ba29edc19f01354f660df8189016a1ef43d887d7012e00140b053d780620c8c12c8216a7ab0b9c1af82e8a7a701940fe53d186a642fc1c6826ca58306b49605343807a4d0a9e7c32b006e085a9e6c03d00cd4f2e191825b042d29ee25d8a7aa79349d417353c7806a4f0a9e2c03526e54f0e15080aaa743051c21382049e77066c79d442988524e82339c62d0ce540ae018902aa783013c04353bf872609b29dec3a104054eee1c0909aa77312b400e53b785924a92062c285018909063f487f104814ed602181c301614a269448068a76747242778118a763004410d53af896a11c29d6c03122114eae24c804f09054ea643a87c501614e9e28f81bf02c94e9601680a6a2b701042468f5322b642ba9d1cf7701354e8638f83c0a73f06fc10187e10fbe1f5c79980b5015e12840048162a73b0684837539b80aa3c429ccc1ad0f954e5e1258216a72b064c0b153939ed6026a9c8c2a3271f189c964538d8b6a16b434b538b86ba0c829c4c7230c2e403a2e1c2270b0e170a9c3c3e30e792bbe0e48aeea70b071c8015383871e09c29c0c497098215848a2537f8b620a947af51b5808a3ccc41a91b50165031606282bd014e004405f537d81960124844907aa6f7034c7a753798a3e06340b15377834215f428c90f2a6eb00b49b9c28f014d4dc60ce809ca6df00a4230525b8a322124799857d23e6072401c925a88e30104238536d84fa02629b5c4610a7f219c29f53699062224c31c53678276143a9b2c5b10ca14d8e0428481026640129b0c19f22d3150c8b4886aa6bf14ac28380ef81de13729aec58309814d6e7f28096a6b31ccc32853578872094c1845355833e4d4e978809aa6a304a436d534f86ba1b128fcc05723f14d3679487aea697))) (q (q (ReplayFast.packedGroup 6 0x184498480590dca0d4c203c2c70eaa19c2091c123080e0ad445d555f85020c0a7b8c5c91ee116ae2d985ab0d2d53360cf90aaa4cf06240e094cca1571c6c855520fa41e0704933465b8d8e1b2432d555d9c2649f47644cd199a2139c68554c18656530209cc0490196412c09c907a98c33174630509f84ea438c84f555b8b2a2bcaaacc5c325da1972aabc25d0062126c4608109011155560cf943b8afa50eaaa9c0e7023d5546231954f8b2a5382aa6c2372a970c6c10c55498c2e3db2a25c59b2895526e014859b2935512e014848928954b76273851925b922f618888bcaa8f122c87840f581ea01a2aa2c23f22b5550e217820486d30da436e5541862a047230fc61f0a461faaa9fc5ed157954f611885d8a41f0624907553b83de0ba2a9cc6df11661d2a7bbcf7726d954de318826eaa6b0dac1a955338b2a1e7a79bc0311e6d452628f9148aa1b09eca86553181d613baa97c617230e3e44863531b804a3dbc11f931aa5ab54b496a9156aa5b147c27381910a8154ae193811aaa531b4c3678574aa4f09ec3918640832b1c8c0ca8542aa4b049436d5523881e110aa90c0e70039547e30b92249f7315f49bb81a11f7141de0e090772499547635e84eea77718549dd551b8c2e12d43f54f4789ca13847a35251804a051c8c384e7033649423e7d1870f9e4632a8cc27b0e464a5aa8bc23729d11d7e209875eaa2b4d0403547798b021de2972d18709ce066c972882eaa2707042928558aa2317442424779885e1c6c3bc54b5837a07bca5a550fa17e09ba7c2cffd023e04641b78f84aa1b165487a54b5a96a3e02a85c5b909051dde21787450eed21561c083c089d7132c42a84eaaa13185c31e5507806a0a2c10d511d84f61c8c0d0911c81eb03d43cd519b8b0e466c2e05505864e2bcaa81c1450fa5540612d83232796086400f91b290f721b4441887aa9ff0a24191821ea4cf07fc06c9266a9fb1cfc3c846738d9e1b441698672a22b12d488a54ed829e53b288ac5bb0b36185c23190f5111220c416e9114a9f7224c32054f988220f8422054f78d2216daa7ac3b3284553ce076801ca9e30c5410e54df800a4de227fc3150d061a4c2db821c82c300bc0a680e70231050e06e8160825709641258352808f036c023814309fe04aa85ec1ad0301425605d94df212a42f2a77c12f06a553b61939306a14309ec85054eb803a039c85f54b9829a039c09f4135826a52e2a74c289279d539e0e094dca9cb0a2481e54e388761e4285ed0bd03c5537e018804903b602eca6f50958062012405d909521d1531e0188259298d448e17481bd2245538614494aea9bf42541a954dd831641baa6dc2d71f0153663a99072a31b0634012814701ba4632863c27b218d432e0eb90cb0305535e7fe801ca9ab455413a54d18a3e5342a69c20510c6151a94bc617252d53460c68540a99f0b5c0ee80c2a99b10bc2bf8202a99721849bb51398a3215f40cd84e7227143be12690eea9930e3c144826ca98f0c9c10b47d5828e49340c380dd0fa94c2ea6382eca0274ddc3919012a0ab0a3c1c781af2616415405554c7911a1fe2a62c147148145be0cd916ea9871d1458e54c181d206b4983516f89ce45ba437c5190afa21baa53c52b294d52fe2d98696a97b3ff446054bb88221102a5cc41702ea078aa5bc42f05d952b60d0857d26ee218c837549f833a080aa4ec5810856080aa30c04900624042a28c04900aa127a9adc21500394b46009821aa58b0c5410f51af807246bc9d852639e36125c2ea51938376529c0dc507f80a2498a83ec51f0326150a7f2c4af0c993a5602982c09c5f0b140604c5d8da21b4c616c055090930760c2819d032e38bc74a87cb1bed304627392d1230d134626884ee981f461c83e9156981b31b42738bd8980b51448c34bff8c4e464a5fbc6d109092fd60cf916e97bf12d49624bcb828e478c00480fe97931ecc3d587af106a12cc87885e308e12eee12994a896df14940e0816496bf0c6418b818096b718548c048b5a0ba0072185c28d17ee0c2c5dd43bf813a4fcc1df430b96b60c2ca4f8029012e1edc40e946118490c2ea568b5b185a0c2c6068bcb035200dc313864b0b62165460e91e5090e303c2478c11116a2d7a5adcbc90b2a0c2c9c8949d180a47942478489090e2dbc7f28b5b17fe2fd25b7c30b16de2ffc62e4bc9a7222f7c7f2907f17912ffe01888b5819622d25efc029293a025c3d987cd17fe4d6c0de907b16de51a4a578bdea96b0aa417554b381d206b401b832b023d467e065948a991f14bc8cf4c05980a3f946474c058b62301260ec5b118394586139916104dd306e255801c97972f2c83f8c1aa963189c3275495895e193a616c029185a525460d4bc9979252be01b832b043d52b65fb9173177552ae00a8216a6b70c4c187802903124d6c0b054a986460862a53c0e9030552960cf819717bd528e369813b06a552861f8816d07e94a163689284a93f06740cf8c2ca93b067c0c48bfea937122423150bd829a42f2647c5b1191d52660978154a92f16543898650a72b0cac10c4509826e14229c4c27f271112960c384a4a40b06349025149805645228e5c0372395481e0c69206a227024c8894aef83264e521d4c4bb15dd0e961d483a4a02b023c80a4f4b893a3d2aa34c02328d1519613f9464a5bf12dc96f542386ba) (ReplayFast.packedGroup 6 0xb0c5b94cd186325502096c123025a333ea9993ac999b06b47ce4cc98da21b343084cc386a20cfc0aa4cb9862a085a5bbc1d7017910ce15d8433060122ae24c93c0825b09dc091863301aa22ac5bb825500624eb4a2f93d7042e0c5419685b70d0e1a4422d858f226e43e400e92c902592dde12a803101aa12747a593570116012c0aa4b73858e0d4a455c12302870954a7441238246050c2ee80cd221e3a72091c143024622ac5bb91e68287048c5b9814297971654abf4b73819a0af414080c1017e09b40298051082e2dcc12982572b052dce15e95749157050c09188ab14fa479a455c0290286166c23188330f72048c95694e9046e4b9c5b98b711a1647a4a258cf08287048c67f814311552dde0cf8197199929f60ce819f19c922ae12b81230052025414088ab013a1ebc3d98f33105a118c2ca821922122f2c01b8cc905520c0c13683c7037629f2455c257024606748354143824600a413b827f115632e45bb8b791986339c13694c90702335c0c491ef037e025c67a87af23d23cbc0a18cce997309dc12b830304fe048c04a826d20d647942ca863721fe08641e38fc9177706ec56148ab8552048c95682b9057622ac6618d151776067c6834bbb8c2e12f413f812319ce2de45bb8029012e47943db87af0b2a226c7998bbb0cbe3ce405a95830b7233d40e495811a1d22ae95682a904fe048c12b906b04ae09fc13b81230052113c04b91e511561edc3d785950c6e226c79990ff04324ec46688cb90052025c3d78f332322339466495b6a0d7067c0cb8ccd29d23392664c497197e3ce46774cb999723ce425e8cc9287a125ca8541238c6600a409185dd1ede20cc046906b019a229413b82bd018202fc008803900a601448d79025046e0c0410b84110cb61afc45d51e9a8be53a41248457006e53a4129835323f25482835cf6f106602343dc88291e6600a48f388a504ee09fc835928d200e0624a52803b23d240940f48237200612f4adc92ad1c2552966d894a529923622835cf6f105220cc3dc808d23ce229413b827f1e6600a4154928d200e06248358db11b2a52969e7823700da0504a608da2a59f0e3c136506b807647a40f480ae9d3b127c2624db3806e53c4028906a97c310fc183412397c20334014812301321ecc3d5879f0b2a36cc06680391e9936ce81282372b5d2f865f08db31b9600ec8cb8e0e9c3f0c6ca8a4db382462f8401480990f661eac3cf85952afe1ebc79987b7103a0b6c7468dcb18f631dc0ce803b2ad647cca8a8eef1dca0c6c9fa95a91de21d4c2c187970f1e108438983c497c708dc8844be18246095c3cf8595255a0a048848219006e0c6c5e58be1019a56ba5f0c02901321ecc3d584972aba1f3416d95ad1b262f6c5eb956a97970a0457a465b862a54d2091c27f04ee18cc014865b0246033415e80bf0072465c5e5809723ca1ecc2ca87ab235d2f2e15e8189033e2f2c6fc94c91bd52f2e15e826d062e443431795531d2d048e32d92ad04fe09dc16d802917c2025c8f287b30b2a1eac3e68bcb17c6485c09182371c3e53a474e4be39b6652bc6cb4be18cb609fc13b819f032e375470b803b033e00a4adc823700d61ea441584630b2a52bc74b465b84ee095c32d80cd2b41196e12b92ad04ee0b6c014865b012e47943d985950f561f3410d8219006e0c6cad68d930246384a32dc25704fe09dc0cf81970cb656e46fb827704fe095cadc8197255a384ca2f827704fe095cadc8197033e061425e93ef294a2f845f18be529924b241c792cf057212bc0c0882b01da54041a955b9833e4ab40148037279e44242ca8463105220cc799808d23d207a480184bd1d35196e6ca8257279e36c2091c617007600a4047844f2506025c3db889b024612f432d55b7954a0fac59555b5857a53225e5c1471795553611b8218a0870afc8214bcb80da55345e55553806e538419594e90b2a3e6c2db824904a6479433d93d1030a554aad9d1af018556c65ef901b906a1eba1cbc397203556be14082bd276202fa880c31b220156b60cb8bcaab5700dca748217064e1112ad4c71d08560f1276ac743140a1dac3b68a189a2f3b5468b848919f13b562478ed4a9fb19ec34286cf29f90e5e164903920e60a0c3858396ab4f0c5c13a4bbb852a2eeaad2c5952ad14cfe1b3933eab4733f42458ec2ab430af4182559f99f6122c760559d868e176a76ac48b1da93cfe79f8d049fc3447c7f09118ab373b742448ec0ab33123c76e5597ab2e56642448ceeab3333fcacbc48f09163b12acac5c9228a4c243358fd10a1e1a343ae559389761faaa84c71b2a1156467788d0525623b2aa7dd4fb0f6d12a62548f690a89563e15494c8ab1b1a3439b558b87a609caac4c25729d14eb612a93acab0f1c6c7445143a286461aac2c123012d560e5bc8b7706a556068fc850b090955fe14a94aeaafb185c31c4fcd9f9a385a944c03b251155ee1928352a59f1ea43de92ceaaf30c5418b83eeaaef068c0d48e18aaeb0a0418251db892e476aab9c4971d9155c66658c0519f555be19391f8aadb1654884556b824640caab4c295272947162ca91c4aacf1edc30b88931ed9559636686cf0f2d22ee34385b6824712f401d87af0f663ccc3d580b10166048c03444078b9222ec9848407049d558ea748ccaa71306a49c455618a6a1faa45dc5c91e22)) (q (ReplayFast.packedGroup 6 0x581606984c4898723442618563152d580e2af84c6a2fb162431a86f522f958061488650a9eb008404e511b837e497231fc09b0f6e1ed44498f69223618faa76c3770d621e343754fc38ee253d245ac35b01f60c8243dc6c90b0e21ea089c4f101d253b45478a771f1200c487c88b502260534095821d003a1af482e48b589e203a45478a771f12472445a4a8f8cf63f0a53bc6950d0613ba1d2ca77074a2a3c542839d150d2a3e1d783a3151d57fe0978131017957f676a8a1c8b27188c2c955fba55a3a42afcc4891eb957de05f841b017957ceaf98d752beb065c70b55f38336067c69755f185c610c2af7c55d096157b60c98096abd700ec0df9205000a4a22aa1c5812a8557a626c813701e1579e35986eaabcb0154241409f86860cdcaf0809f0b62099204fc3151f2a0a948ec809f043d578e18a8af2abc30c5401a82a5042d5766aec8c7eabbf1a541a28c570a1e2a5aaeec3172091576e15183f0abb30c5c98e55d78522575618b92d8aba709742db55d1884e24f2525c28b145f0d0c1a0831704da09cc31682d883d328bc0f881e9153128be52581ed145d49d693a90a0a5b70c5c96d55cf850209b2ae6c2f704d949c6ae58c14a4df0d041a28317063205ec9378b5ea09f49c43d74b75a09e2dd2ae5c317050e4b62a1cc28104aa50e2ae4c14717b146fe18c91bea27f115c18c802f227d432e29590caa09f06f482755c795420e9c54755c581ba4812ae1c11906de047aae0c33b068e1112a6bc05508ae535c54b55bf8f5e4b9aaded01f0ead56ee91287ae8eaf1e643ca86e50eae0d4aadcc5910ba956de4208842ab5f1afc34b55ad8336354a194c3290b660862ad4c0e9037156960c48e34a2cf459ca1255a183ae030a9dfd3bf0f65489e38d85810a8e489c43545718a56075c2b855858e26151aa12c04128494b3e14192ceaaff0e040c1527d891649f2abac4fb17bd55ae29581d702f955760eb94a6a17b03a485e55538a3e0634855527f808212d493f522ba4562252901c71d2405550638d957c8fb31f648ab5535871e06ea7fbc3670485205e40b8ff689ff32e414c84fea227444c43051178266144a29ad1170c1d117e29a845eaa4335742448d6aa87300c465c53bf905a11924f8c5bb13e139360cf8e4ca71f135c28749d1836a274260ec19f18394d262b1850ea2e30a0c1374fab8d0a3eaa678c37502a9333e0cf819d1b612f8e5948b270bce2b7a343c687199e33c43438be3024645c25f1c1231a0200dc01480990f6620b423185950f562f8c98651e38076478a901c42b078146669378180a20f0f9c08e4df984aa00c488393ac9797139c76f4687979646646fc8686a3332f2c0918cf122e346646804df982462fa60cb8e108493094c12483529797050c2ee8bcb04ee2fa40964bcb806e33c40918bcb1bf2340278bc2bb277d3a660df8f1726f137e68f285951bf12f2e13b8cf11796048c684c19d033e3a625e5cd0917964792684c32b006e048c0148d0924061ea441584630b2a087a684c19f1a1137e65f19216994b0e048b84be984aa4f3a0a1d34917d2050c0148ca504ee2ffc2ca91e5032e06740c48df9271e37aa9fdc04f093212029a4cbe92a4147161a6833b02a93cf600e822f06a52fa6a1c8143024647141308cf101aa2fa424e802901321ebc3d98835105a118c2ca860f0b721beca478ec697d3098406a8277060a0c24207849d01160dd421084c90af20504664812317d2065c9a44be997d243e479e51c5824634040a18cf1233300ec8cb81231c213c2e28e85428fdf43f48b04143828600a48e28bff0fdd3bf699b849e9bbf1abc39d4ce5850e1932653c71f20ad329604c87b3105a54d23f7c1230fde523477647ef8286048c01482db19ca32946538ddf1a2655ac9568f0a8447088c2c587ee99cb095c01b8ce502873bf40a1819d27f53bf60a18399024600a416d9199194a329c6ef92ad025a3c2c689958503523bf28ccc143033a4662a85c71f0a8d1a1e34391e4a783165401b82572211466601b82572ada47920a1c143278246649fd819f1d2d46668cc93c0a897176c30653c18286512a991c4bb2511050e0a193232a824f049fd8277005206140c4819f006e542c419808d2406341aa85d50b1c954f06aa0932327824feaaa0d3230246344c6ef9553046e550490b5553aaa656948f25553824655060cf8efc9c9b0624726553588c654ce2ca8bfeaa43048c77653fba7f62ffaa8ac1bf26f1542e074846308c2165426f92930ca206041e9811eaa030aeca0954a58a564b02a25c1231d1d44de0a69136a783067c6ea532384ee095c9e7520380524f3c11b930c9f871a242774cf1824637325b9c7450aa5048e0918cf08d0f16549d6412d85021a1a091c277024604b45b98255006203549d682170d7e3f0c1844b73824604b45b982770c661a1e12a803119724eb410b94c70d7e16dc343845b0d16163c8b0826f01d20aec99151e9805e021c901808aa37f115c89f4b73825a048c130803116e6035424e8f4b01163324026804b21fe09dc8d795330c2546be1be8154a1ff32e41828309081e10fc99a506ba3561bac358821c9d3b0a0415d830499eb104c3374cf1999e048a673c029237d2dce5b9812300620984672d56d0f3d2dce091803104c209dc65c80d5093a3d2c18283091992531c20790f88587) (q (ReplayFast.packedGroup 6 0x2c9e38f871d1d6510de21b8b26968b4a84718818d1d2d2c9e5939335081e0a145a28e9c964f4cd42078285164d10de1b7843704aa056221bc05b086e332463e443786de0c5421b8331050a47ac5f191e8a54306840c58e4aa33344cc8cc405b8bba4fd402d51999a6a3a540bd405b850a016c5f1c2f7168b0bf41364ae7968a2f8c2f285f115cd43ee2e88621170619ba7fdc41103bd3eae03b81589e3f1374388869697071b3c209865a80b73c7c5c1830500b6084c50f4f9d821241e47ff84570bad3c7e5118b831e3227a42f38a209e33103c36882310cb532364d8935a968b2f8c5a285e915d1077e0bd81de985f1044a108d34974b04340a84b8384aa47aa02dc28500b60bcc593c2f904d9209e4138ba5164d016e617805b08f701f478f405b985e165464682ef13061b445c48c9f1ffe2e0c03b847b0cb6016c20880c097132e244d84c9f86de0552646d56d006e43ea617c59526012f16198868101e1068e0d18dfe96872c945a085e516852e962f58b4482f746640bd4b9d895a09d25c4c5ed1269260eb388f19168514ee29e853b13052e0e1198ffe94ff014c05f4a6f94de2b9c2f08ade94df178c2f78b26850b0dbc206844105020a147d582b92a6d0a16206828506de1104537828121f60cbc53f820d02b2033c5578b8300ee24447ff4b838d9a1b443088c7d157f29d455f8ac0850b0dbc2068441050243ec1978a6f050a0c5482e8fff21f2420a53fc441050246a49d6900094df0dbc7fd810d0d7e29b69d68150850b0a141b7840d08820a0415c90fb2a6e29bc953428586de103422093350282196c7d5867b254e0cc47fd8f9d0502044425584af0a5609bc7ff828505ee0af417980392212165455784c70af21e2c7f28b9d14fe2e6c5c48b83174a07243918a6c94ff29fc8fe8bc294ff47f45e28bb504fe1c8c53f4b9d955e3a2c5ce8c8d193e18fe13f87230c7d2abe5578b9b03422e22557c19f033a30ba537c34f065e0c547ce84ab0e1e14b45378fff0d2e084c11992a094df12ac2578fff045e09ba533ca6714de2ab42a88aba94df153c2a68aae94cf29a4533854b14dd511623b8510a1f70dbc19881510d7e43ea7ffc1112889199e25785771ffe199c20e85830eb55876b0e886aa46b066c91a568f9eb23a2a2aac03b0aa94be60488f330fd602c428b92f8ad1b1f14a20532383924c8ab45cf3523e5470601491c123e52f265e491e4ad13189c146931d0c9619342da85ad0fde1c1482e86970a5a12c28e1c025238640ca090c045096e0482b43c6e71ef61abc3245685819a131a840d28d033e4202b41c1c924b15a063838758acff139c979567d84560b62915c029245655229fec48f02454fb69f693fd1b4549063509253248222c28b0c70f22c159ee0198f54acf3115c24f56778d221a2c29856758b0215fc76d56738d2219fc2775671ace22b942ef8ae6ace317b42f38b408a2717fc7ed447d9ffa007423e813d0a2550a60d89428a8670094a19566f8356411a8afc02122be1beab36c66f0cd608c42eb525b8976067c92d4f2983123ca43d78a9aa9971464a8d94caacd746e47968a7aacd3139ca2c56678c4e458216bc2d70185135626a84d3030150a61539428a69b57b40c9934c85bb089416e8242ab0f0c541b68352870f100c1c350b3a166561c74750b38e3a42ca1cac395213d58ae3508fd724a53e7e3b58ae8961f2c3c7cf962b163958b619d834d02b137de0cf81971bed2c3e3a1962c88671dac5874283850610ca023c1c5008d1f5601187d4a6af0a549ab52638462498a330c4bd0cc14a462d69290a48703a492148b58d5a22d2194c25b065148562939214a973012ca5c53838c5a4e0a95ac6b309a1486609792b4826f04dc90c524f8046493a90ec0132439599638384b0a5371224343519b89ca466a089c0e92486044a92dd25b0aaa1ebc94d56638e9e19aab30c0450ea60486337866b055216e4090565f8ea644bc8ac565d9e6a4a32b2dc4970991596625d80911e661fac00591f2acaf2ddc0db56558b063a2ab29c6170972197aa8dc4512a3559460ec8393294d593e23188670a854a462e7859285ab40a416a9290a9170344a45564d8cd63f448645431891650c2b25c28b27494bee30b92faac93122c8da5647905220d4a49564587024c72b21c4970981496625e9258a147428c3e050db891e436a8bcc47f261245e29c1c2832705117e2cd8617089e2234415880b08be55f2b20c71b0e463a4ab1fc28904e5447e27381a525e2447ab1ec7430aa558ee7cd86bd0d2213bab1cc3e12c6f0f2c13956359b7a12246e55633883a1d6ab18c41504e558b67cf962b2c5958be348825eac571dacb15562d8ec62c6ab15c77116992c3e3b18769161d58a67718ead09ce3852b13ce591cca139c6f75625868a1a5428753bf80524efc04e516b805245ac23253c9a79202cab11c19b247548a691487bcac43199411895b8ac3f2fd40cf923510d60004b0ec7b925154b760d392dc81eb008c07a561b828e47f2832d19320c95866243935cac2f14ac99b51d78066475ab0acf331eb5584e014844f011e147c3f587af2bd9584613380c0a18f185c863560f83ae15ca92fc5270a5212bc3a9929f0c9619ac397925eac1b0a9cb05c733253d5826016945aa27b09f49ed87b70f6a224c7b4913d094e5332b03cf2b27b5) (ReplayFast.packedGroup 6 0x552938c14100e949a633785910bad488e2448122a40f0974a7451eb8e5a1a5a7a1c0912b2529b601b94ea87fb0c341fe8f43222d215e34f8a6d10ae1b128e9c3770dd146661bb878d2bcd454e20d9152a267106ca7751178d4e0ecc18e50fb86e24a82867c6b328993fee294856e9fd700bc04248cd8aa2102c536940710ba23327e2c6b527ed3ece0b680bb03c104f609e93189f570f649344f9dad023f2c3264f618232047419581b8968f177432987610e8a3f2c5968b470bca17a45a58ff315d93c6606584c696eb12642604b6382f630ea5aec71322d105ee0bd927118fd299624581428d2b122c23844c381ba481a0bdcc1526f630540bd8123172905ee78f8c15090e130c34a8f6116c6327c0148341068a0c5c18c8b5523de01145ae817b030a48c43d78f3323e62dd492e469596a6122c5c744c3972a121c60a8fb30d2a299406684c294cb3034532818524de055a532c0291f563e7460a831524621ecc41684650b2a3c9234ac6830d2a121c7d984f5068a3c7c1a083170632589454b81e7181a29940c281b52462060c3d787b50a2e3ccc7b484c11e3215e42a08b7094cb0d141a081e724de055c9f68a649f671a0c34a84ef068a3c7c19b8159062a0c648674fab972a31e460a81231e3e123c5b44f9d850230527cbc617097a21327b0c48b18ad3d3e0ab89de9e4b095c10c4f1fa872305278ccc7328822ef274ec317063214ac9a54e958ea6417a64fc0cd09892f1616c8274974b008480b48c3918640ca5cec48f0d0d2e0e299951a968b0084aa24ac38a2215d250cc02114320262548d0331e56098a525c2b3097a4f2250cd0d92a8d2776022961493af1654af1490f818e292a486c5e5134923f650c8a1b0ec62872459cac114ea17c455245d580523fac23244dd88b213da03bcab500ee2b0223dc2150d7e0c549ad93b9183610de388905c880b103c17b84488807500405143f7ab4a354a198c4130eb90bbe05580d6850b104c3c18448846b08d4ad68d2482af4fbc0ab424b8e123d820e6c031039908d60cf81971bfd01d6013807482bf184c792860a80b70dbc0af805a839b092c10d4191869e3a520bfc17f03260644699417f9af6063c70c415f865605520abcd2927d6359a03ac1a5258e474c083405b86de016c03a8111868e1102084c40302bd028e1d6941a80f3240448389171216244c34f840480eb07342ee93f5039a05fc051940f046a23f402d81090bba3e6403c80750102083408881570bd6244c00e4157921a0072088c905003904260e6817f0146503c47e82ef02121afc1fb410991fa05fc051940f039a4c0455f85dd06de0424198867f0bae11ec0ab803111550426088843706962e0c142922306de3eac084411185de23f40bf80a3281e073435d8fc900b60fdc26e81110bba3e6403a80811f3a209a26ec2ef11fa05fc051940f039a1aec1fb930108f6277a1fbc5dd041a2afc7d7858d0baa43ec7d941cd82fe028ca0788fd00b60dbc0e686bb121e13741fb92231166276c34f89e089bb1e2437543f780b60734487817f0146503c47e843708222e0c14284dd07ee22ce1b7815900fa13021fbc9dd11660fdc4eb490f8f16111a26ec8fd02fe028ca078ac087ef10144f241cd850a2e0c177843702fe073411a91eb193e488c1a58109009e0cbc911834b062a0fdc13a909f095e13721fbc4112666445c26b8572839b243c0bf80a3281e23f421b841105de2e0c02d8285088e1d843c68a8304262af41fb8ac30d462b045488a6b158a07341048a74839b1be418781cc968701740ac44058ed21012563c07b02b127364f189e50ec62782487c2ef1d390e2e34f86a5158d028e0bf890f193e04444e680a2839b08943638367282e22bc40988c7100e0e2c0e69406939b05fc8f5828505de08d403d8071173a4d6ca83490f821a06da0bfc43708220a141b7890f095e05fc0868154916727744e6854f13c9101636b88b30809243e177828504e9209e4138b4291fb061421b8411050a327ca108d35030a327c145811101550426197810902220c547ff9079095612b49f48f1e886f016c1b7844085df016c1b7840f088108d61b78109178906ce02c9510819f2b0c3b18ac480ef1dbc561405b80ee2d1408481110366033c21b805b05b6488c1b788fd041a0bbc47c8907046a1a7c78c933f044e243a47ecb45022210dc1b78fab2212095c04096791ffd0bbe7d5801c846b23f447c8fc5120d01de5a2832f022210dc1b78315174a1b349fa86030c121bac2fe843f02b2086c03b82ef04692e960d980cf174a10da617d28518f92e961b7815900fa27825a2c36f02ae0dbc19886bf275906ce5a28437021a2e940d9807d1e9d2e961b78ba4968b0a141b78c9f02120434a108ffb01920562067cc9f019e0614142810928423fec0668c2e819f033c02d8b44819f3e5c0c2836f02b2033c5574f9784ae0dbc89986bf066246641428f972b99367e0c68d9ea33304247cb8185050a0dbc18a8305081e466432d51339f2e0dbc899860d25431ad48d451339f2e10dc78c847b06093e5e17e8185226630be1b78155030a0a141b7831502123e5c6178aaf2542196a899d1331a693f161128ff706ce1a7c7e252a1a8423a547fd4e9d850a09b2718c1a51be529b62a89350886f10dc35f836f065e29b25f1c5b10c252c9e5938e851d1d))))) (q (q (q (ReplayFast.packedGroup 6 0x1612573cc47034a2f4229fc2310062005400885b10c86191caea8cb50962127c2ad84848463083c29f84c10c8e2d043c38ae72baa08c20cccdf7033a06840cc8d2a968314fc10785b10c86191caea82312d0e2b9a118c2312221092eb488faf0cd508c62d685b1257208c41258fae8a7f130401b8035002a007c2d886430e2614fc70d8eb7173e2e845a04eb78af212c4af9851722d1386e2d88edc8a7f130401b8035003e16c432187130b2a3b742bc853f1c363adc7008519034a45a270dc57923aa386c28c91691bd7064c7e692c91bd514fe6ba8d2f1aae35f428c84e70a7e4462954c6d10d9a2b9a125c643266e4c44125516785be190c65a866a8497190c12593370e064e327d4d16708c5351e96b91189a8715ec8b44cb58da2324600a8643168312c4380852727192c96294938c95cb47946b54ae19ef62b9a56cce9304f239ba56bc23f07510b7e32395d505bd2b4e2c0916885bf1bfc36780150c86191c9c68ac905be0d6496c4ad1806e00c401a85b11ab6355c65882151a851b9e01b8031006a16c46bd8cb51aea08546a342df8d9e1cccb44424b8022120426b91fe842b1cb43218647041e08fc5688215006a16b42d886b72baa2b8456b83e515ba0b7c3738ad3083a092a56bc39915ae005453a8ae515ba0f348e98ad915d250243ff8813164a2bb4209824b84964a72592cfa92551092e00a86cf049612c2572cad108420b7c1f78ad3082a1b9c3ad941d253a149c7d246e795da1b9c7cf4ae1847e083c323821515ae13c457080fd14ea0f6496c4aa399222f9c5cf9191189529be36987031545282e0fd8a0a8bd329bc5928ae50bd22d027bbc2d32415292e13e8a4b056600047bb568bad16401ab50c07b2001595e1bc965690471bfc357877b0e7110c64118430ad3f103c17b9058a7af0a249eb568f8e0a1cfa6fbcdf72d1e3532a79c04b29e5583e295960e89a7134c27752958822103c06042f3881e0bcc22446a78d4e0c7494a82dca69304ec9a4569d8152395a876c64721d905b60b684171f550be61b982f9088110c61fd8430ad370dac1ed8440958f04bc5634de9a3f21212282c6cb066a21742824d418af637b40cb8d409a7b37a40cb8d3ca417482c06148e981fa03e44745699818e055aa0ad3ef1aa14aaea0a87fe9faf1a8407b8fd725555a5e1b583db08855a56368823106a55a4e7fa94baad2319ac118866ead1f066c0d08d22a0f341e42eb550b8c4219aa9f2c5812a1519d639486488b4f109c0ce93e48b47168c33a85a6ace30afc8b848ad8c5a40e48b88f231159595e1159132ac9f0a44326561b80524db27c2cf11228a00447c243258656586a160c325058158ae59a8b370ee22c2ab0dc29107e940ee144903aac2b122c343510b8da61b4423f4b3fa216436a59ed36d1e6a3d6a588cb3d167e1dc458855fb867a0ce40f355f181fa0c7a883d1070231573639995ad85224a7aad5c1b1278d5696296938cab2758dc055556d86d60dcc10e5511895a541e20694ef881e09d2a75c4ad054e52c6a00864ca8f30f441395439854652baa19c35d2c5543f687e8696a82f1ae4277540f84ce1c42a03c7290e5e4172a00c72d0e6a41729fbc82f1ed220c444981a70e4615142538638a7d30b2c7d053ad85a63e829b3c3470672099294cc64d0c961c4c2ca964e8ad315a49b351ad8822079a8bbc22505c2090a87fc3d5296119e635186f50b1219e27a1c4e7089e150443088650fd620b430a917722313cde822880b2532150a5ddc5191e8502a673f80a91d1e3cdc06980cd01aa352c6d7868719c64ff42458e8d1d0e2eec9d64f379cfe02a4747937b1a960a7e0918487098904c60918487193d02a679b81311a96034c91e8011053e02a491f8ce32cf637d473f84c52cae3a2424392491b5d3cde74581311a9648fc6718f371b5e00ec14f80a9030a59ec6fa8e890afa586a79bc1311a9659ec6fa8e7f193e121c92b8e88826304c48b98dae82633cdc2438e7f015a050c0988ce3093246b2098cf37090e39fc05681430bba00a402e967902620a647488f5f0b2a118c8f288291e660624a20968f1c593cdeafd8c9f1b5e2eee73f8131a6f6352c6158bbb19c64fa406a803104aa127479b94790262013414090fe977712f49bd8d4b17761ef43d892e71d112eee140937b1a9602b47f182a92222573c747868727fa121c7468257288213041818e8b081a160c744873d1d2656ac0cf90b317754fae13e82631116225479987b91eb600049b653e99d1a52448d6ce8727d239fc9f58e890912011425b92e7033e1ebc8f28835235a27a29f4c0d527d239fa9f5d3eb04ba3a329f5c25527d312246158c271cae50d49e4d6891d1d4ee62ac82a90e8619ba24dc04f093602229d6cf711d211fbe3f7864ca3af06ac8eb535b86be57c29a8c7830eb5042637c8108951702ec06b4a7b95522a2c07d8a3890fb21f453d51eba9d2039c09546318c620e44b1f51038092440a564c52709612ade2d791eb0c992a8e26b938c953f141c2c24a99956e2a7c551876915312ade9a88ac90eda2ada9a8c76b0eea2aea9a5c48f23214cfe351917ca66b189c98e911123b216c420a8fab0c9d4bfe01492fea63357dc0f14483807650ca02cc0590ba2120a97fd1b525fd4c06a18930c8f7700ec98687bb1eb545e62e49178a54303442625285a64a) (ReplayFast.packedGroup 6 0x3ab413b8015021e0c7c14f93130196137c6048cd8853f043c5c38cb51d5a090413b8015063e4c4c46c84df1812336414f849d1cde394ca1a82a31ca930260878b8704ee3ab499087b30f5600a41208015003649f49a28ded07cf0504883431f98163024243848b02723362087ccb504ee3ab499087b3105a006422b8189063e137c9b7848707ce3cfc06588d5021e3faa1f3cead170e09dc99087b3105a0c7c26f936f0916062465a87b51ed21f343d78f2f00520f741f38ceb036a33e466943e7831233b218fc189063e0f9a67cc0cb11a933b65c38cb51d5a0f740da8e1911aa49f40658d0c87cf0f740da9629120d0c7e0c482771d5a09041cc80f319da175448383ed07ce0f841ea898b129e259c4ae86a306ae0c7c1fc92aa99db005400d8241220e3b8c756802904ee4c843d987ab170e05049a28189196a1ed43f1824119da14dc67c80cb11aa0fb44704cf99d5a09dc9908b8700521ecc3d58141268a3412676c189028200640ff81bd017a032c6824cebaa5a47d40f89156998f075c5334cb588ae3b2c6e882771d5a4c843d78f33005209048f7925d037a3924533c4ab14cd0a7e120829d1d5a032414f8d189743147ca8d4b7f808a47025bdd37121b243c2086c10d043909065c383dd174239bc65788df15fa0bec17880d512da24d44a48ead0482348465b84b7004a122c4bd84bf133607cc0fd928884832e1c13b93210f5e3ccc11283fb06be39bc65a8b7f16f6331c25b93b5048132d624582990d0d32be06688de971b08b42ed480b9ae20f76b25880b171a25b465780d307b932be00a80a7014a48f49ef4b8d90160a4c5c64c6987b209ca623c2e312f62f1e3038934971b0054623880b014e034c73780c72c963ab422b809f171a345c22b94eb18d22d046558f5d178d311e00a80a701a639bc2138e92927b51e410b480bac96311c1ee8e6f1dea202c6578e9304f60a2c49e4cafac96311c1ee880b2b5632ba1eec4ad0956005422393c705420f741e583e52956087c1b9844906960d0420993670e2216cc82e47bb804a115c76b84ad26021eec787480bac963ab422b937b1cde202c2138e93054256ac8288cb490174dec737964b1d5a115c6758e93278e0a8482a95ab030a41444058cf919b234346638cd301ba12dc02292049017113422b880b1c1237147688e3d17df139c3e4480b8916010498d8ced1b362fbc5f88ded1c32024425b911b037e147caf592050f7a3fa40fd80e3208a202c2ce917d0a8533b69288e51245e376a675d37b084e39ba65acd19196a3c0c6f092491c4132d676b848b1a3132c64a683a712b532be278962912cd324608784f0988f00547aa4bed814209ca4a2c8f703de238a1d5c3ab073a0e844a243ab927a0eac4b943a397da24f41d1894c97db0e741cd893897cb12b41394bd5802a4f0a5d0c2db1d26111c213896c971b12b42d88f62968312b45a04b8788ae3b2a5acc4ad053a52c25a0d30f195d2b9e11f87ba95a744c413e8f3520652b4634f86d6957f005400c93e095271adc2db421184220072537c33d1fdd22b6ae3839b07662a4a20cc419083a09d215fc2bf1159299e00d817d07aa060a43ec29104e502c62598045039202c4381d1fb20dd1b9e08d9531022d190e2d88d6a846316b42da85b1263e51ea0d3c50f2c2e14420bfc2310c8e190caea817f0e66004499b8a6f034d08c62d882310062127a29fc4e705bf00ec8ba41a7890a1b44b44417f8462121c01b8035003e16c4389817f05be2e7c6ba8ba11a5e355c6c184e7034e32446be42df82fe08c400a801f0b62190c389859505be14fc99d8ebb0962145c569453f890e479475842df806e16c432195f5034a37aa10ac045292505fe00a82310b2a191c321848702fe575425882df23ca00dc01a821502ae34ac0cb8be4842b08c42438595033e47920bfc17f05be00dc00a801f0c861c4c25882150a2e311c5738ad2842b0054321864709620854aea8d2a842b190c00a84b10a2e05fc16f86e7006e00c400f8713168208546758d4319d9085601b82df16821adc00a87010e76190c25885170a7e05fc373801f0e2608545698eaf1bfe38d472d966b2d0a36da373c037041e00d400a86430c8e12c429586e716821c0caea8c908e071b4436681b5157d1b9e3218015096208c424380370062007c00886470b2a575423191e5196a459c6488a6f1052065c242883516b22f54a128bec85bf14fc01b8035002a190c32385952baa0b7c64884b12a522e6c5c28b8d0a5606f48a48b8685bf00d416f8b9b1a5a2e3216fc6470c86575401b8035002a0b7c6928d551aa612c43738d2b1f4d1b9e0188035196200dc69286b70c8e190caea853f002a12c43808d2b0e7634dc56880dd2d0a21f468d42df8d6e191caea853f05be00dc01a8d411b021c0c537873b1a5a35cc373968502ae06d40f08a669a5b05fc1188487006e00d400a801f0c86191c389859508c620bc7b48d3d20ae46ec2738d2c9b0300548d04d418c8e190caea80151a5612c269ec037006a066c69441a78a3215ec9b5417f8462121c01b8035003e190c38985951a7a2ea46ad8bab1a6635ec2738c911b0214646a3936b02fe069c6a092c91d2534f61188037006a190c2ca8ead090e47940bf95771d26378c9648d3c9bc747549648dec9a571c0cad24b41832e378c6ff453f8a7e)) (q (ReplayFast.packedGroup 6 0x26d43b6899a994746ac10e4c99864225b24cac609043924f6488805b0272265459382891279302e23589aa8dd3116422b86e8927b016c09c8b27095a005449e805b02722c9c256801518163f54a3c821e9817016c38983210ee126562568995122204e439e8b8987da31a24cacb8906421dc402d497f86f6116422b86ef266613e42ff899512fe328c4d74c098d6613ba5c4c9b3122204e4256873d0d5e1cdc38283ed04e5181622d85b70c0a52aa479c6af0dfe1cda3ddc9b1136a1d8c4d943db8ed226c2190c4ad07b609bc19082f711bd0f6e3dd8320879712b42078cf4864312ac00a801b088e0c849ef83db079206041e5844906ea244408b88f2879712b4a774321895a0c84224840f04dd0c86223801506d60dd42569593095a005400d827307960e3c1904b8186d652aa5bec56506b12d6600a821e92ef268c31b89b2925b2e244d1432d88b600542db832d042d23ce147941490fb0f3413946d585ee4432184c4ad2c7104e6184892d02722d642234309a63a1b541848c4b189a24b409c8c0904ce31423d1c4ad10f9168e1e382728b3f0b641374309895a0c241aac5b10c910c8608b941512210c26184823716fa24b409c84ad07c60c841bb8b80864304e449683e312ee0c2411b86470daa18cc22d84570c1a167c2ed926d081e548cb4b835506ea254c4d184590d56168c43f884f0f4622c419080f311e632bc4c348f381f61b74479459f861208dc496813908265a5c2cf4b7d802a514a496c96d027224b472c49318ee2180c4bd492d885e016a472c3e92b15167e00a85b104390c2665083090d5e1b34605801508b2006c7a891ab07120cdc1bd88e5280224ac64c84ef125a24c408e839b01f637ca184cc0b194244445be86d50c66016c256845b08b2115c65483091e3a1074325860d0c164a7413382090a92167c1b1877513363c9c2b08925132604a47e789a5a82e261a2cfc459134a26b44b189550b0e0d5c1cd86ab0b3e21fc3d190b701e632ac4c48caf8d7213da655c0f301f623cc04081528613016c1848c0a9953302c02d83091942191c5be85af095a116c22c8fa504e5328e2358e9e9817302c4b64ca1a2223144133931c99331c146ef4c0b827212b449a83731702302c629c29118a312b43264c0b926a0dcc09c84ad2a22110c1e683e304e53026a00844697530ddc1424b87926a0dcc4b64b81aa4626842214b7d8daa3a9a5acc4ad052209ba4d0c40d04e925de19d8f8e926717bc2f889a491b3116c22b89a11fb624ca374c5610a191b562ee88d90272116c22b89ab1fb6175c19d83470dd22e2436a844912d923665ac8b7d12ee177446c8b5916fa179c4d18b8718762e025c3c4ad0416193246cc4ad11b12e06a0096888bcf179c4d84b7d8bba1ba41bb896c96b31774256968716b1178e2f1893496b31b544bbc5df13611b564d8842100b6116436a876b0ee2268c4da86cf0dfe30ec9c6490d8d9e1bfc82e48d586ae445a2f0c5e1121a25da2f0c5e111a92d1600a821a94cf14dc485497d88ae30dc2dd8c4e91af115c73e85bb1d0523562ef897c82730b6c5b1813914ce235c46a968891af115c22d85d3186e313446b8c4e968322847ea82168bcf179c49a4a6791aa04e42568457232a299c12546e9895a3eb437486b10c912b6619b86830dd1299e67286ff1f8d235609c84ad11aa236662688d9120b4c3c62748d988ae30dc36888d78b7626aa46ad5d716b1202e4da89b10ed625b23ddc2fd11bd1dc64d989b10ee225b21f3c99b07bb26cc3b789b0861326d43b589b0827312b4a2e410f936a1d9c4d9405b80b604e475e8c5318a25a24087813900b63af46298c5116b1043e1ee805b1ab604e475e8c5318a2043c256830880b704e477a805b095a043c8b2405b80b60f741f38cb7004a360c09c8d8517562ea422b8d17170e043c25684590c9619342ca938d0dfe092c7d48d8687cf0f9c09c810f095a1eec6548cab1e1a0c26a5883088f77016c1f38e6f0052115c68b8b87021e12b43dd864b0c9a165423188330f720234990909315b22e045be94008f77016c1f38e6f08ae345c09c8b87021e346411f8b450f763c3c81e8de087cf115c02d8d1707ce32bc0a143e788ae016c68b83e7195e1a1a1f3cb8705b605ec40580410052115c02d8d17021e12b4325859508c620a441a90af16820f9a405c13900b62e0468c83e796b25a2209ccead101604e402d84571e7e048a1e7c1c923d904e64058e6f04fa043c4a0405b88ae3b2c08780150032202c09c8f4b1d5a016c2448ef0827312b40878273062e39bc40580151d5a322c1848029071e39240c491ef1ba2032c09c88d711aa121c13e83d923ca521477a430995b239bc0878e93088e574202dc0d50032005406484ad08b21a1c3268255215a0c2410b887700b63f247f38160853f0dcc17942419216241425f88d4821f0f746b88241021e0a7c26f9629063f12ac00a801b217a06b41e7811e853f0a7c1208cb5021e331c13b8ead26421ed47b487b3105a00549b78487063e2fd46508ca302710c7e64c8c9d02710a7e75684571e7e090465a810f198e0a7c6888a67037a09dc75693210f6a1f8c3d9882d002a006c98984df1a1a067c8c3857d19a60f9c0ff429f84822e1c13b8ead26421ecc3d58029002a006c245927d268a4c4c0a084df220e3852087cb87196a) (q (ReplayFast.packedGroup 6 0x1e1426044dd8d7a137246ad34f1162200446a4e1b8d6e2432704c6b70d76087a179c8df05ee0bcc46f4df982f60b6c2244df788b254726f6c3372171180622d84570c0137ae18a86bb0d2d0ebe1d7893a9bc7152c4c94de1ad1e09ca6efd5d9280d371613389608c0b181410f495592aa0ebc4a1496592ca0e744a34db387fe0fe44b24cab995625b26cdc6bb002a006c35c87310376047435b86830cf612ac10e82672cae464a6a4c45b08b236146c38697066e35226c3c33f069611026c2c4ab00361c140c08d3487b70f6c4cd49a588b226926c0c6b909b935ce35c890c9ab7116c22b8d250ba5355e4da86571355077e208812f03bd35561a78343280d35261a084409a874fd410e46c188b21b042774d41895a1924109864c9a7b089c7fb4d3780524882350c6a11a1934be1f0832d895a193419643b39366254c1d9896c9a4b12b400a80190036115cb4890790cd529e6123876108b6115c4a989b1284617747ed8d2483cb254c4d8898706ba50240f28a789963116c22c83152b5d2b265648cb09a5b1b3436787909a5726c4692c9ab0bbe268a65bc9ab12da26c44d18cb712a534860cc81bb1221346e22d84571719180611686010bad34669e281b69a2f0cf41a682649a2312ac22c84570a1a144409d85729a1b0d74995934e99db12ac00d94bb0305336602e849e996f177c7e14ca98a6e3b6a4ddc415263925e62f088d912f217ac4d644098cae10221ddc247077626ea64cc0812cf12df64bb8940964f19f43ad43bd936612b43268941196a254c1de9422932f15344cb4ac987660e844a54ac7802a08749fa892c957f179c4d54873868a21ca21bc413086d18163588604951700949a246758c4a19d24d4c6ad2be1265622c8ac8931b0a2c99a498186be45da4b9c2f7151524f61658a7e926300a423143ad86f22b1a084c3ad021115a626b8568848f1c4c12348f58312483a3abd5650ead238625b966090ef014c6d94873867a560242ec44f2505200e66490e08f77008ca334715850237e236ec6cd29f9187e25c861e8d4f013caab43dd830e41da142c1a12939043e123810f12e60a1417b88e0850b016c123899d021e25cc1ee84ad002a115c3368fb10a260a1417e821a8a27116c22b8512850b2384123c05b050a091c1f344458302055a123c247080312fc46f42f3895a0bca123c285048e26c2179c2fd04dd091e1dc83bb136a104c087869b12f61c5416d8247088a0e64179893506ce17c436e88af102610044a484050989100646f82fd12821a9c20089530b422582179c3b9077626d4209810f0d3625ec38a82db048e111425682f322e1091e22d845706ea2e1c4788247044a089c4a48f1d13551c561dc83bb136a104c087844708920e641b58b8712a617c47e04321802a55b2142c3b906ee0eec1428445082626d2142c3b906ee0eec25686eb0cfa26d420982852ce24d4208ac459022a0c821ddc05b0e860eec3dd46e98ac6078a2d0c36b081a0f1c222447b878e11ea21bc4ad09560d2c206843687e7116443b43bba356016c1dd88eb077204e400a94ed0e7225ec27c821c877726cc3b2899a877325b4087c10f13650cd600a821c821f016c68883bb077223ac19a805b0272116c22b810f130e268c39c86e91e3a1a944bd8993135613e436584cb0bc6161c8d58953061a23543ff88030f4a21cc38a85a0866b016c210845b08b2115c7ea86b11f6251340878987126a23c44d586e91f4a1a941af86c9044e264c4b084cb024a0c3c1fc83a1100e0cd43ff885d1fba140c4a9846b126222821ddc3b900b623d449e88eb021e04e4256845707760fcc4bf8fb10cd90fce1f985fd0c5525fe39c897a92b326044d4845d131924f6688805a91eb016c68883b900b6043c4a4892511d61ba44c389930d9604a447a89a30d6251340f788f091eb04e422e897b09f224d48d5835f044a0ff44a948eb88b23022474c60313291ce64d184f788ba261a1f9d679097e2afa1dcc05b08421dc2190c6c109ed0a6e474894f01ee23aa09cc05b027224f414d8d0d07721ce4754832113761c6c6ff84f112b10c8602d8739193224f40c283b91a1a0c843b38957076225fc47a80f71be60fcc1c78cec92ff336439c801506fa25fc83548f3995225b21dccd0d19b224f40c2801500360ee214dcd0d19b224f40c2801500360a6c1dcc11f219e045a14dc32107720a6c4a6897319b224f40c2813900b6116c22c8b2707e63e9435989670a7a32da1dcccd9027223ca14dccd9127a061409c8015003634341dc90cf023e0a6c49e8185002a343400d8cd90772433c08f895713160ec407e8df31bfe14e44ce8b7d19d90ee668b893d030a343400a801b022e04e414dcea900b624f41dc8d0d030a0c8409c8e8507ea08d414d842f1cb9345e49e81f511e934464d98773133534368d58cd98642016c39c877099a709d4663c28f1e452df6255801b03022df40be473999b204e439c893d003606142558181095a331c0c2904719a606740c58d3699a7334c7154cd999b224f40c280150036047c67cc6b919eb11642774cd982721cf449e8185002a336409c873d127a0614255801b257d33b60c2801519b34f0ca0a4919923203f448e4959931a03f44ac47398d761c141e9873899a706246a44cc787d209ca65bc0fd1bfd32d622d94769957266c3ba89b09953) (ReplayFast.packedGroup 6 0x6c7a58c9f02b2079c08e9193080606644a2440392de259c4b489750b42246a133c115064217840af82a10d6e116c32385b70416184466481df03c21d8446f84ad0956005422c801908ae100c04485510cde099c14585830a1a37dc90c90ed2326361448189171226241c47c88f712120d7c42b4551895a116c22c84570aa1168656a88568807057c15086b708b6191c2db820b0c223324256845908ae100c2a8cf1b0bb60d0c831869688070454256866f04ce412446f828b01ad0c86150836303c10a860ef81e1022a12b43c882a12a0e0be2150c8df03be04540f087910f1e0bf408882a102be25ec25680150032006c22b861106420224401866f07965a6c201811d0aa216842ea90730b06567c9f6891d11ee14f449345d581765a4a2d0c4ab0036099c0c045519e26237a201c8df05fa110419b8d87095a12ac22d84590d7a503c34b411186760442190c8df095a116c22b969f20b219bcace42a1822a07840ef815f12f6248410588df0f220bf4256801500320224b4f89a120b1077e0f0815f12f60a840ef820b07321d8419083bd8b660ef41d589b0877b1d84196c3bd13610c86256864d08b616dc10685dd12a6508c4d841df83c20454150879102be25ec00a832d064232e418a876109560f845af8a7708060eac0ef869b0d3e262a196c45b0cf633242db82a306590c860f0811505421e4421e84350ec2057c4bd84ad0956116c22c801b06420f84b4d83c903021c4434b86990d7a100c1d581de8807005400d811f12262f540ab41df87920f84084894f12ae252c47f8ad10a7a100a084c3e1002a006c08f84ab079206041cc88df2866494c1ae88af1162204c40088510aa226a414d969912ba262c0ef8109123115464808907122a139ca0d432183c2045415087910642057a07ec93f128624e447d80fd286511ee72f848b19b90c8600c801b08f652aa150c1e102be1adc22d87330b6e165400a845919f215441908cc9203e32e46688277054230342ea8b948aa333e42a886b708b61ccc2db872b11be005422c801b2d42332480f8cb1066e32e40aa83ed023d154622d8459068a0d4480f432183c225ec0af86b708b61ccc2db811506c6178422b825d2b3e160cad18519095a0834105857918d233e400a871308b611640559579203e0c841f9c02926c10c8600a801b023a2e14177c29b14f507860af811511be116c00a801900b60eec35b880b0642078417f829f06e61124223834b08220f941f194010186574c17741e1822a016c405815f07761adc22d81e10b6e191ca5585a12639078602d88df10160eec256845703c2111c17b866f2b82200a190c337068237e20f0c3e307be52aa0afc11512fe236446f86d901a2032c06a897b0aa225fc08a801508b2006400d84570982160c67c8a7709e213bca13879107e6184c190889900f60f2c0af91c9088252e40d681e087e712b467c86490d8213c42bc84df0036115c692959b2a423bb449b851912ee4d4c0c283f3260d24de7698f091e0e39dc6ee8d7d04fa24ce159892980524742490c4572b2d247e632848b16f11b664bf811511b21b644bf811512f6116422b876119f2565c27884ef0d821e44309832101e61a641b983cb08820e6453c88a28db325fc08a88d919f21b643c848d999f20eea1edc3db136923564b7895b129a0e8ca1945e199561e5c02d455188b6115c2ee89330bc225e446c8fdb0bd624da1f9c8df002a01ec1f9821c8a9f153c4cf89971251153e2a789210a96247a2a7c54f0aa2263a36cc4ad0c92237c17f82fd125a184c5be8eec883312ac688856e86c71e2c26043218c26346c305411592f60d8c39c84c10db20d8c08a83b908260c8446a844886430c841dc4115895a235420c811491ab0d8c25686d90c9225ec46f845711aa565c30982fb16fa4ca246ac0d511bd11a61288612822b0d8c4bd811508ae11a4acb825b0c2511a608a8015003209640448c9108d1045608a84698f0a1d841b184ad0db219244bd88df0956116c00a84590032006c22b86c109de13c434c80f3239211a4309860b00f60eb478e959f043e05f406180d72b56331c4518ac90ee23a3a451c9b71a1a255a3b8c72314f111a61b1897b11be005422b93392b2d04563c2897b06c629dc2bc84df11be116c00a801908ae061408a8c910b06509c234959b2b2e034404495211fb648c43da8f69196e151a234c18506c61d0c4bd88df08b6005400c801b08ae182c0af8f1d027e06f43b8959f2b46087c28c827701424d4c2a088611092155c2ac84691ab91dc625688df0196487c0f046d98db20d8c4bf46d994ee35ca2f8c45b08b237aa2f2c8df095a2bf4325873c86c71b3c4bd83630dfe386c6588337068205ec16d89b10756254c1ae85e512da1dfc2218f4907ca0e644788fd7122117961b18e1b062e258436786ff1962254c4bd89b107560e6c45143ab88b6115c2ee85f10bca1b6449a436389820eac4b6836309820eac4d9877111aa26c236ccfdb13550ede17a826e87571e1412389b286c726cc1238e2113661b3c1db894d19621c2c4ad82131c560eac1b143b79366254c10986cf19621c2c7158363076e0e8449d443186760db44014363848e1b3c658874f0ec2116c22b8f1d0ba6346c2ee896d1362252449a82e10d360d8c21886d89c571afc256845b0c9a16dc10686109c43)))) (q (q (ReplayFast.packedGroup 6 0x5408e822111ee0d8c0f888e282db099c46f811100f21ae418187310d76121c00a801b08ae05b408e82fb01a2127c2ee818b0142088412089131212238c47f81e1120d0cce6808321828e384217dc01b00f21aec35c801502da047418187311a410786092835b01f63f3c2be8e0a82db099c46f811100f21ae418186bb0d6e121c0f084ad08b6115c0a0807d093e05b40c5962d064203341ce82fb1aba32cc68e860d151650c42ed43218d72005400d86bb02a6047c35b88df0032087406b8d9b075a030a0c5c0151c1201e20b6c8df095a005400d81532662424408f8fab17d901e646f8267022212fc03c85e1121a099c08881e111be05b40bd82db090e005419085950c0e32e413b879f03150c86133811111be07840bd816d093a2da422b8c5705b60054a7892c5046e09dc50c818b921e2e520b6c4570686005400c801b054241e46958c7880f30c0c46f8267022212fc0f084ad0956116c22c84570efe34442b780791ab6349477e82a11a56032c03f80d101aa24dc617854f18f2407c853407991be099c08884bf06061dfc688848703c212b422d8457093a01e40c283e5031605b41ce91e50b2a0c842a78973297619bc19d837328950c8646f8029012e1ecc3d587b7103a099c088848723ca16540f0839d097e12ac181877f1a2215bc210871308ae33f47738ec31d16399c93e804104fa0f1470f8e0c831712ac688856f11be031c06980a1214e153c7738e8b1cce09ec4a0416d84ce237c08884bf06061dfc6888079093a12ac2b784ad1ad2153c0b6897304e901e61338111093a177446f84bf06061dfc243832100f2237c1338111097e12ac181877f1a2215bc0c5854f21060c0c3bf88df04ce044425f848708b6005422c801b19f20ccc08c8fc905362f7480f82208317237c255845b08b2006c6398d6918ea031c069901f214e3a2c0be818a80f312ac688856f122e0904484854b18e631d482e870519f201e2190c2670222237c24381e1073a244404a83211a910e760668686864312ac00d83cd03024fc2181c2670222237c25f805b19560784256873d270e21f2150c45b1525099e133839f095a58fa133c2670f0e078441184ab1a2215bc150830306423a2a181c4ab00360e7c0c08911031706840c58e3e85431abc133878709824aec25581e1104634442b783a30e26237c2568185066a43ec9fa8277014217f433582a11ada3b7c77380290a3215f48b442a1895634442b783030542185c77483219336378c4da4303889a359c6b78d690a3212e44699296854300a4807426783c21cf20f3c29b1bce062c6fa41e191be12b40f084bf02220e7c475897f0c8e09ca0f0c3030dfe07846f6832083c3078402d83030d9e32ac20981e71c3650042f241e7862e0cdc0bd82db0f46110a0f0c3030dfe1b3c2f8845b08b21dfc3bd872f0e663554a0384c11f4a05ec1ce8cf905420a5c3238267076e30340f081e712cd0ede1a288df002a5a846684267895a116c22b826685431ccc150439d890e237c00a80190036115c83c839d00fa01fc0688cf919a20ef21cec0150036006422b907905b60cdc1328abf18620a5c32394f086070e74394872f06060c8419b86ed073a1ca418183210982121c24e8333895634442b78cf9066e0d1400a815919a231b4639925717b10c0e1ce87330606237c25585e11a2215bc199940706a20edc63a43bd957e2a8a1dbc54f1b0e03348d643b180fe0bfc132439d80b60f6c1ce805a875f18cc6ef43a388b6180c2db439f862e1c14190439da82223ca1b1c90b11da07d44b54333866e05ec16d844086431b34357905c852f0e8c4ad83af1295099e3068f1d2b4d088614d8df50342382a0f3c1e711fe0e7c4a541e787620e6c48041e191be0fb478941df89561d442b7415f8b6219d208accb5295504460f0811508b6115c0ef81e70442099c14b861102be1e4408885db07962e04220415f83ce12b413382971992057c35b845b08b2005465c90fc86070d2c1a094068543309c6159406852f099c2ee822103ce077c0f0876102be04544bd84570b6616c412e820d04b60a5c1b18df72b3e5a3c18182a113610c0e4b384e711a90a864a9942307360eba14bc79108820d0421b426783ce07840af897b095a116c133864d077a16da133c1e703c2057c22d86b70b6e099caea940684cf099c9548c7c84cf057c0f381df03c225ec106836318fa115c24483ab184625544b7422183c20b6c0bd81e7095a0884326940711be0edc4bd88df08ae4aa466480d5123d088616d817b03ce07843b0815f022a116c22c8457052e0a8413386bf196a177466486110d2e1bc4110879106061c1478d8653073a0d9c19088250fe63fdc28a833312ea251c4b2935a8a2b0d9c7fb83332a710e764dc896f1286258c6d9839d0e9620849ad422182be0a8413382db08b604540f08297196a18442ee876111be12b400c801b08ae0bdc33785db044232341b38ff708071fcc190c8b90dbd0a8608a815f03c224d414bc8df08b60bfc3c886b704ae16da133c1e7002a08dc10b41e782be116c22c82a10d6e191c2db820b1992099c16d817b0d2e3e240f0815f05421adc22d86470b6e045419085e104ce115c1058611095a237c178866f0bb60d1c19d834d1992116416d817b0d2e1c1414b821303be1d842c1845708b2145425580150032) (ReplayFast.packedGroup 6 0x2b4426588b71162210442984ed028e1252086c45700b6130409c84590b06143207ecd571291028e605899280f3016c256845919f237dc27784f10d8219243598ea9066a03cc34c805b00f21dc4751407980b604e43b088a280b7237c22c80fd00b601fc0888c0901fa237c02d807f12f6028c39c405b814601e402d83b908b204344bd811112421b8417c410d880203f403c805b0772237c22b84c10f32042603f8609093d03f60b6810d00f2016c1dc81090dc21e5407e84ad014619246968c7f20ba1d447738edf0afa266a086c10d014610044bf415b9dce07246e640fd82da01e402d83b902121b9446f8221021a03f4123898708ba25ec03e815881fb0884086845702da01e402d83b90212116499986e11a5a028c3b08345025e417407e89a71322248c4c2815b08021e04466895882b7028c4c2899100f2269c02d83b91332077c2a68ca8821b05b403c805b077204243708cf481fb056c110812f014600544c3845d12f610040a980fd021a24420adc07900b60ee40b681090dc234b41a2905d044204bc22b84592666237c03e94b912f6056c27b422180f205b402d83b902121b84696845908ae08842868511068a41743a885830f290886051807916fa05b402d83b902121b8422c88f1126a25b44c986cb024a08840f6822505e60a6c11389ab0bfa25ec17cc4ef0e710bce22d845907fe0fe44da8fa512c10a6e09286cb00b625b41b2816d0bba237c3f487f1048a01944bd84bf03f6266a112c30f1b89088602d896d06ca028c03c8b7d02da17741108949044a0fec4c087ed100e557c609422180b625b41b2816d0212177446f82f1182608842fe89ab044e090c3f6880707f23712123c0a31345088600a801908ae25ec044847a83db0b844a441e79346178c4d5416d814600546a18108814737dc03c89b3014604242fb807900b60ee430184c10f02160c4bd876102da116422b850d095a19ac46f8987136a264c4d5846b119a3b2476089251aae14f44a48fb3122105b625680a3021217dc03c805b0772180c26087810cd61b843728d2d11be12ac00a801b0e2232c482e834506820d0c0bd82db130e303408e815901962f12084c07900b60ee446f8111097e1e6207cc9351a7a26aa051c0150032115c051897b0222565c358844b1f060222051c07900b60ee446f84bf0f321ac411883a280b7028c260805b11be005400d86c101f213c408b807d2106244407ec99b03da249207cc07900b6042435e80a30d8203e412380fd0f1e104c5ac801507c20be410e410999ea016a07ec8eb00b503e603c89b28147016c46f91990605016e210807903ce104c02d85dd02da0bcc05187850892111c123836b170e0e644db8fc112ad028e179816d00b617740f3841300f20f9c1d6810f01fa0dac07c898b1312241c34d86d711622144051895d078e110207cc1e705e601e41ce841304820eb40878e0b122203e447840fd875a079c20982f3073a090407e83991c160884483829b11c603ec47f40fd80b605b4179807907ce0e741d680fd03ce104c12085dd1c163a2414d890712260e2c08488fe81fb177403c84ad002a193405580fd1ace3b7c13e8e64875b079c20982f3073a090446f84ad061258dc17988df03ce104c1ce8241061211041b5837329550e7617981e7082612b400a801b20b20e741d683b70b46047a1dbc2f3095a079c2099059073a58dc1d6c01500365a6c1f0811e873b05b40888363a68e237a184c3e11e2505b60f388df095a1b545d4405b91be12b436a805b03ce104c46f80150032006c22b8ff9088e4164220876104820cec1b5837320f22afca558f13061257cc483891311c605b447f430983ce016c209844106d60dcc14594aa83cb01f424f405b80b612b400a801b03ca58e408f41e58656016e0f3805b0f0a3e3418188de80b70c2402d410f83ca262c48a85391339016e0f3836300b61e0c3b083991222043c0f08bd52be5079629d8a67120d043e65a81e480b7104c03c805b07ce2ea48e9810f164d0d8e03c836305fb237c25682fd0c990d8e0f3841300f212b41ce8363052619321cec4ad06e61934151844086c7079c5d48111090e104c03c84ad002a006c324864d2d360d6c1b1811d023e34bc82c43638b2a57cc572435bad3612ac22d80150036115c55f85d70676110469783c9023e111448841e780f2237c1dd81e70f1a0c0e25f81108483005400d811d048241b217fcbcb1c210bee256835483cf079c2604267867a42120f3c1e700f20eec46f878f09560ddc256801504ce4fd43768efd0d624c52133c0150c06182440283348483005400d902283cf01e425584870776237c3c784ad08b2006422b81e700fa4ccc998969f2106127c2b7854f20b2030c2ee860305fa034c0a1864f16fa35fa0f3c079090e0eec46f878f06ee079c12081bb036e034c676840d088109061bb88df002a006c668811d0d6a35041d1843708820bfc17e91a883cf01e41dd878f06ee237c2568015003604647e281e70822110417e864d0c09079e00d8015023212ac0be82411f8a079a120c8f711c607c412041e188b6115c6958fdb1259062e150833482db03ec3504079803601e435d86b9002a115c22c816d2666047446f8267022212fc68883030a1a1d4c288813b069a0d243bf8731095a062c0dd80c701a602842cf418b8036)) (q (ReplayFast.packedGroup 6 0x237c22d80150032006c22b86010ba641e43a7834d06860cec82e8245021a043c1098dff05de01f40a840a381f612b403f805b027219246a080f90c9a104c3c286cf05fa01e422d84571896028c30085d30e9e41741228eb1021e04366979059048103e603f863301f201e402d81390ec2116c22c85dd0b5e17e47d289ad135e25444af86f9074e490207dc07900b604e41ae88de80ff03e403c807f0c0226aa03fc0fb01f201e403f85f9135501fe03f8b4481f701fc02d813908b6115c0b68115125a03ec0518c4d29562df42e98d5b0e9e17c2051c0f9135501fe03c805b0272237c22d84bf014601fc24e80d101aa043408882a11f361e3c209835b1d4d044646f80a300f2127403f805b125a3a9a086c8df014601e424e807f097e016c09c811103161e62051c0a300b6396446f827701f2034c0668079090e016c22b8e9f19d235446da903320361bea051c0f9135601e411085f90c020b6c46f84bf08b6005422b80a31e363c742f083cb063d028e02d8139021a12b422d845702be077c05183470bb61d5433741df91be0284063805b027212b4255845b0036115c19d85db20c219bcafd817d19a5028e46f8079097e0b6c110860103be24440f081ed1336028c0fc892e83db0f8c22041e180f217e402d81390c02237c25f8015063e1e620efc05b021a237c0508d50821b016c22b8e9f04ee043402d8ce8821b01e446f84bf01f2121c02d81390956010481987af106a11c49d78473096613ec08691591d55044618a805b02720cb43cc40fb80b6078475c40f981f2328407d83150b72016c09c80f903da501c62685b103be082430640fb81f203ec12185b900b604e446f84ad0e5e1ccc1819407121a4c3c627956501fa0bdc6c340fb91be044407c80fb00f212b422d80150036192417d822100fa047435e931e8443115c24f807883cb008446294f48223314407c40fb81f207b402d8139095a03ec5e782471c0103ee07c81e500b604e446f84ad01f6193412183090f3103ee0f28d8101f2016c09c8733022201e446f81bb014224e449f80fb268e239a07cc05b01f23aa20f2c0f900b6084c0f28ea903db08840f6820b0bcd084e02d80150036047c7548459048a13ba0f2c0f900b607941098e0300b612b409c8bcf048f2f44a038354842703e402d8ea908b2084c17784f5048b12b435c86bd0c91084e1b1807883cb01e446f845703ca03e402d8eb9189604e46269407095a0cd432440f98b7218cc12389b102222504109820b0bce24d4113824512a6016c09c876124a622dc3f888af118e22042ca85b3284603e41c587130c8222543fe839112da028c1cd8dc4872316e402d81390ec210843bf82e9136a355c20486770b810e2e4a9807900b604e446f845b08b226cc1d389611f4a0d7625f878e848b254c02d81390ec2494c4588801116e1fc449a835d08b60a847cd8987284603e4122938b116a0e641d982db00ba03cc84488f086cf01fc24f424191be0904184433580f2237c25f805b002a006c08b84dd021e3a8a18fd69b0439091e110811100b604e43b089b1134625042c3869d063e24d41239418865b1aec48685e0863f1a7402d81390ec208244a9824724a505b603c88df095a12ac0b6430380b630ea17cc05b095a241216ec07900b604e446f84bf2ac9090e2008078822309dc08881df048625dc14dc05b1d51090e088827703be09dc2568015043e1aec1218de0848f4cbc2d242218b7234aa0efc4ad0c95044613b84ad022219340888221046e09dc02d8139002a116439485e7197216c4626938c8223088411b8277295626c40ef8243022209dc02d8139095a168c696424384ee12b4ac541df84ee088411b94ab03be089c02d81390ec20d9c2018277046e045403c848704860b7416d8c47129225b4207906c8443091c14d822104ee01e402d81390ec224d4303832c853701e45e382a0848f088413b807900b604e4256864d126a181c6258c4d280d089602d81390e66307c6109406844309dc0ef81ed8bba016c09c84ad08b611642f3864d0d6e1ccc10681ed261e3494a03877f1f4a0a5c60f41ed80b604e43998d550bba01e446f897d11ae501c18b833707620a5a0efc5dd04ee01e446f84ad095604540b6c07f1df9057e02d8d50822318c4658410d80b63a92051c1ed12d901e6260897b00b604e408887810f0e3a8c03c80a319d102ae0cf83ce814712b4255805b187630fc09c84571d3e123475386e120ba1c444d980a31d521c8c1c88e7e8147016c22b8e9f091a3a9c61d8c3f02721b840af905c80f301e402d8111021a115c74f897b002a00640448513014501e6260811112f601e4055805b028204e42c1805b1d4a016c0b68ea28157016c46f837d028204e43c3878108ae3a7c61d8c3f0af212b42558ce902a605642c1848d008204bc7518ea51d4e02ac37091fd20ba36d438880cd018e0e0472c8d51251a42043d784271e5e39fc5b78ccd1c65044622b805b1d3e13042bc80790272237c08881410b063a8c752816d19d2054c02080ab23fa36d406680c71cb2354494690810f5e1ed42138f2f0fc639fc02d8015065652cc47a8e328157016c00a8185033e06840c68d511cfe38cc18f80aa82db115c02d8e9f11be032c0688db51aa201140cf923a822325ec03c810d00b604e43b089871362264c47883ab0d3e) (q (ReplayFast.packedGroup 6 0x1b4c5fb4715806e469a22dc45b23121e422f5cb190bd62c4a03cc07913d11c4658c85df162d1c2e20f841b0cdd1c16146821e8e03323c0be46ff8a0e4e3237dcb39166a1dac58546f994ea54fc560411381d200dc089811e8de3051c6fd46d9828e00ecb1146d78c421724b2646d58e3e0a1421581bd2afe0f02360c23700cd1afe01d80aa8d6b4c6405e46b3831a06fc25d857d29ce1f843ef87d71e664bd231ec63d06a51a7e2c081bf25a91a76213949e8bcb139c2f291d48d37446443381ea8cef139c6a346698d621bb232dd0f90719193e15194a88c8f1dac56246418a3a21ea31ec02f226d18360ce8fde8bcb525c2a3409f896e01142f24073806a3e54af0809f00e60b521eec42f07b918162c087170a8518062ca918084a309448f445f1835210a22f3c42f0b02080a2f2c1bf03cd178e2449190821710bc2c08b0a802b042c00a45e186360f122eac57d0161172e07580e90a6117060628d6c8b7f0bfc75443fb806e0474ad483fa8b7b136c07845b39ace35442738d288b5f15f494c41e9835607a22d1c3370686099465c45a1804a4994231459f868e3ebc7e8456f84fe09f472b4551866a482a2a7d39119a908c614082308a9b462c803454ba03a4c5c7e2861280ff01fc2ed453d8e3a427229dd3911d0114e6018838d81d2007209fc32b006e18b4144963f27ae4c9c9cb838d059a0d5487c91eb065a04f409f4515a99234ea289c2a326b113f62e5883a832b147c0ca41cd851a444498e81cd23b913de009821c89eb4bbc41b43e78c4a0f9a276c2771e6d11ee23d8dc689bb165449844b1883e0b5a256ce43259e3a32255c6cb08e9125696781ba88fb44a4336447b819233ea236ce4327223a32235c0e90239116e394879088b356143244457aa6a060a226c1a9194d112e3109060888718b4830417182e2007221bc7a71515106614d8e9483d30bbc31681e88813516c0db440387b243fa200c29303bd0ffe28b824687f754ac93543e78a52091a17bc2f70f2d0f6e1519394879f18b4964412d84aa53a409643cb828e34a21e3c1471b2508a611486db10b617021dec39d1cde10ac72b43bb86760cd21dcc767144d0ede253863c876710bc39343b18d921b2c23643af828e4c8a1d6cf41056649d21d5c1471c150e8e7ec9180873f06849f2439d884e434a1cbc2670cb50e468fd8284871706846cf4367812649ea1b1c2a10a6108462af856b0f2d005600a821086bf0054a79435d802a46821adc01522a10d5600a9152866b005479e413d802a04f2198c01525090cb600a9324863f00547ff4313802a3d92188c01508f90c0e00a8f5885fb0054af742fb802a29b217cc01528c10bce00a941c85df005482042dd802a478216ac01520210a8600a8700853700549194297802a472a139c0151ecd09c600a8f20848f0054258401d802a0072122d01717061eba121c1bb13bd09061c682cf04e108ce14893ac84631c541804225a36a20a2110c2a326c9084e073950e83db18b447041eb89ce15020f4d16104e5079e8a6912083c30b240609029216218b413a8051049e410c1cb83070e16075c16a833083bf189c3f7418b835243ca0b6c2572761057e18883130f35054620e86691f4504e667480c91b6904560e784bb032647b2088ce652cf6359a087c1e903e607bc0f58a34821b1af484b41098a3e22a2083c7610b09040e27e880e81fb041c002810281f7011425b9205000a47ba07cc015249647841ac40a388ba048a03fc0150466007203ec015219259943ae4079943e17b4511405b8312461488d401b871e09d200cc56b2191005600a869900fa01e400c8633074603ec4d1401980fa01e402d8139095a006407e877b2806349200cc05b08b6115c00d80fd00fe028c2e9801901f103f600d84ad0c920a6a00dc079002a1a6403e83a3046201f402d81390f12006a07dc0150d461aa44d289b2803301f403c88df08ae042200ac01500fa016c09c896d0f1a1e0c4cd84191a2226d46f18ea4802b01e400a835f06c20d5c07e801901f601f207ec07d00f2182449a40fba7ea24aa00ccc9911e1005600c807d084201fc051801b0d5e00549fa8f830439028e13b805b027201f43c3877b0e261b3403c88df095a11342fe8c3b0832344433594071d4a3aac75484b90a9e03f475180bb0a3236d4048929680ff01f41cf8be4803701f4357839f0d9a01e402d813907461ca411286470be20a5a00cc019062a01f436686b520ba01e402d8139095a12ac22b807f0c0617f43248e9f187230f4754801b16fa3aac0518ea50ea2503c07e40a388b2115c2a4850d062a01f436686b520ba1bc44d582f3132616fc2de84fd1e8901fe9fa807c8033028c03e807900321ac41d18c5300fd006603c88df08ae0d9c00c805b01f3079c75340a380fa01e400a88e880ff108402d83b31cfd006e02d8139095a598a00cc07d0d9a01e402d813908b6005400c801b08ae18046ad90790ba60d0c3a7905d0d622b1c753407d80fe01f402d813904861e6203fc07d00fe016c09c86332bb20b74a03407d80fe016c09c807d01461b441d740a380b604e403e877f00fe237c05182f701fa0c0c17c94068147016c09c807d00fe1ccc6c383ae80fb01fc256864d0c92028c03e820b157d01f607d84ad00fe016c09c86491a8203e432684130f0a1b3c17e863300f2) (ReplayFast.packedGroup 6 0x954018804a8cb7595474942b984aa00dc14094e905723c5ca63865a944b06340df911329a1288e1b387bd25010a0e14191e88097127402548e58062189c146911111ce214410b88e50c99239e313828d263a44448ef841511cd22ae02296468603126402793fb275622ac1808084943f16c4313918e940b189c14d897313ed27e6313828d2baa5a244ca883a936b572c4da4997806e265a3e8c48922291dde28f87d08aff15fc3bb49f7851a599a347c4af2c990786aee81e0872b1a3c1ca419186760642077c52d01dd260e2ca89828dab068436a483b9076192a20dc2f90835084e18c8212904b139c4124801900250324fad4e12d11094e12982169373538449a49b7849244224bcc62717fe0a1c4bc4127824e1e6a4dacbff0c4e0a6c4ca8fd893673f6432549b184fe02724d7c025091e2b9a4d6d0a324b126ae47b806693534fec18893aa934f14ac13949a582f62e2a439c87306a513ce9fa84f3042d268e19681588c7b085ca3b821a860358bc78a42bb8a723c5c87c42b98502531c18082bb057218f2180c2810601268624b960480973d2c045804d009646bc401499f996635442458d5c933b4dec732499b9aa2123c659499998ba2e42429c85329d1265e18f821693270f44428821693231654aa5498f850e17924c5c59529c20bfa4c4c1bf23d9261e159925903e60ba24c2ce1d23aa3bea4bfc03105964f5c1aa494789ce251a4bec25500620a04353821684630954118497ba95e51b49e74979a39e45fa4bbc1dd059e3e0249ec93d051253fc9e849758552110a4b9c52b048d25be3a990610ce212bc23b915892db172448548e791ce46da4b5c5c9228a4c24287492b953606fc49549698e6608824b3d12303f9259669484e71acd258e115920a8e0b0a3498e9111234e1c149f484152b0d198e36386c90cc50afe85882be92c30e04ae74301aa6e573c953830092bf141c2e49070864f00dc8888705064e0bea4aec23722011f2e0c2818d0f9634e2194c63105120ca49e8495b888e0ef452647518ea21e524acc2372abd19fe33f8fb692af3ff4287852d02f925563d887d729be4a2a393c1bf02111c3e3138ce48e1b1c3438743a5874a191439342438332090a4a9cf33234a3f8a4a8d1731ad9238e13f88e2929f06f479d494d8a3259624a5c6272c2d0ca6194869692934b2425792c08e1f1c3c123494781ba00ac28f818d0d3644648a481f11ef9251686382b3112b22543fe90a08e0706842be8702928714ac832470383921c0cb41401b8c5a006a4a0d015094e238a49fc04311e524ee46083932bd124e6018812b010524de28f819325e24b0a49ac27904fa3a3a497d0a51b6124b613e8043013124ae79a9258924f3e44a934925a392134c08c41b383663ff4a0f40438f6e010c3d749238f460d72490c2792182026a276c4ed0f79247e8d59316923b4a7437d491b859a40ea48cd3692231245e8c48648922b44444dd93a892275594ade491185122bda487c44f2586147c3dc880a8e731ce4240449b8062126a486c4770cd5242e316866a9213166c69b48b58b3622d2483c2771e85068e48381a31d01241e0d48e30920b214c8d349039eea0b92480d04f013523fe83a8f3a91f7337447cc1471bdd23de0a38dfc80871fec44d8f33008523ce13e9278826b04d484f449b84ba126a478d2dd10ce461a0c3c187239922de22788b72d0523b63de80b491d712ec35fc0210d7d23a60da8f4e91cf0cec16c48e383524e4c0c548e1839252b246fc6172b75236628c819f0afa4d4a3c1c7830375235e2138fb891ab182c5c6861291a700849b048cd8c5a43422fdc1bf29b9102e2fd849a808709f430b82b3097a4fac5258f5b0cc23d0492c93d50cbe089c2e18043081645ea462d259116f1f1440548b5805209f4a7d936c915b12f491647d1831a07ac3e8918c8bcb067c9738f6b0bc91d669338fbb15351c26b4087590e12091a42dc71310b5228e2ca8f6291430aa4906489981d64e323f9c71f0fe521f656e8f9f15d91bee37d887d0eea1db45a5487d8df62c743b48b1890bb2c0c594876b1659191e56086471539216e313828d0c99215e5948b2d0ec62caa429d11110a326ecb3e46058a3a18122f8c2790be114f613d853c813f063404f46b38a3e1aca218c28d03bd078633981e086e30dc421843958d1a0e52409c09310251fbe18b87ee8f1b3dec3c646d38b6251d2086c6d30219203eaee880e83230d0c0c84841811e21722c9c5ad0b2520ee2d48ab68837106c84a4825805633aa275c6cb09d5208e01b8f60904315245a345a78d963d1a201c2790b4d0ff620190a886af0d5c1fe43958d0a0e52409c44f2285203e3398f76901702447cb4191869a0642402c6810a2120068d58f5104b608623f9c1a922d11a2e33f868b0e750d3e19f834f04c91e160ab87848fe327d44fb876313f11fbe38784db0d2d1d5659a8755166d1e8e2938b248f230dcc327478d91423e2c10c4789879a4c723c3ca051daa57f43ba8a288f0b2ad4560877515391e0e96481b48eff288c513876314491dee59c8b370ece2c2a1dcca03077228923b8c013042d1d563b18b388e9f00c412c836f01051d2e5018a230ed6289a39cd5e900391cc638594da8e532a7453a82e115051c9e4568a85151a0e84543471d883e01f2219cb1108662cec3b38b0c8e2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a2c67e405980360164677801b1996171400d8cfb008a12dcae282dd19a9171600d805919de006c6658045003603be67d8cfd09ce48d200dc01b1d524ab402c801b01de3a7c6fe8e59008a401cb4587af1d4a3ccc3168f391d460aa489e90611d590896745903902b7109c42a40ef9d3e37f472c8d51096e01143d68ea32b8a38cc0d78e7f11c20b74752401b80b2089400d80ef02b638121cfc4bb039215f428c93b924e5056e6f78e1104fa2dfc4948e0d055218b48308e0b227a3852077c0ad0d0e121ca40401b80b20894956801b1d8e401c3da8f691cbe3b048c8916f227a121c761935d1d95006e11290070f6a3da43d78f33255a00a405691ef1e72497415480ef02b6391400d862d1d1e418476f8bcb073e3bd2077d0070f5e3ccc79c82a9032e47c407785c51cd218b48308edd227a3bc22e2c02923de12742e2869b23a9171616e8e3e81df065c8f890070f5e3ccc79c82a9008a5a2c92e84b7106a02b477293ed1cce1274316866f0cda13c476d85b90b8a475489e84750b2a3bac27d80ef04ba40e47d286e10c251f6627392548a6b165429a422580b2592c6948d671aba35b44b287d912ca00aca908461105e3da46ae8d670336089492a81ed1ae11f66022819b246a35a43ec9119105220bc7998f691e72495415484431ae11f6624e869b8b2a0974309935d123d0896112869b0afa3582112c4e7008a48d46be859b091218b4112911888fb011425b8f33106a497479c81bd055211f234dcd5f1ac2358c0cd85190b361a6a2f7c579098d0f3e13d82d1884e1c8c1e041a38122147c0df87d880b34ab449d81a319d2340466e8b6d19962da41688cfd0c5a33ec8ea91910b2a166c2438cff00b217248ed8fd104b621ca168d61b0f6a3da43d78f2f237233541e78cfb25ba338a0d1c93b255a17bc027871727f61264018809518763964a5e850b05a22c5c0958e7f034606ec044842719e22a722f7c93b009e1c5c9fd92b1255a251c7768e6b18fe38440cb8bcb1dbe51acb0f916b1dce17bc2858403162e3a3a4a3c04f0e2e4fec24c92b112764ab423389471676586c3db8893297a142c5a28bd91c1e166ca938b171be92d168ea859b227a4d74ac84b3b9bde39a4b1381970b3645aa4a3ce651c1600c424c804f27f6249428580590e2e02540cb82d1237e04ac1a98b1701120dd474481bb084e2a7249dc93b167633a46808cb3199618b484d82ef208e2c940b98cff19aa166c4a34b3b99f624ee49d8b3b14d2354259dcb3b14d235b259dc04f0e2e4fec9588a6900622e546b58d2912ca166c015846527ee352c09e8b16927729a46b3486790ce49523a8d42b22710b4631682d1127609d2395c72b0ea1134e35e84d28d731ae4269430d861a21ea59bc6812b19062e391827f1362403c3da84a71ed2062a48dc2892796246a594c713164f0a7494f4b258b92125c23f866b2612460a0f4d5ab03d12c5e9eb891a96232b2c20c4407892e101cb2182c70b092c3651a835c95fb1c6c31c4ad5961a4792561c93104ee2c42531c0b50f5d243631383fe8acf159c48645f98bf206e2516c55b23fd1e5e31086918abe091a334cafd098117e63108f5f07da1922125c621049656b227fc62116ea161423bc7332c9d0bde0878a2d15aa298a178c62108964d742c1904d0ea619ac178889d0bfa0bdc06b42f1a6ba160c3a9859f0e661cbc310866b209a112c98785f901ae127c17a82f108ee3d7c8ac817f09fe1e8a2fcc753209a160c5ba80d52cda2b2c34887970dda0cf47fa8ac28b3f188433586490f2a1e3c2fc83770cd10d8e1b182468497092c2cf929c962316547af4b0d8b2a465205ac4bb1e66212405a855905521d0c9364afdab9a1612573d25d1d9d2156391885495cb1f348fa405b9af22b94727805b1d9d2b1e0cf8ac695cb3c0413e8d7895ab05040fd896c9597111c13396930ea6160c9ae85750ae6135ca22912e94d30344a4344198b06106251fc1b91a6a27623efc1c928561f7c9ce41e9851607a48234925a97a4fea431c62d2c7e0c5c09f45fb835a0e3c2fd94208ba30634aa988630bcd053624c805922164fec07481ad24de4b340a685d106a6076481a470b905655422fdc1ad01d218b4960870b1249174601793ab27f61b442e885090a1e0d4c296924289a3279c25f8ace82c3065443185fa829b00bc0a68161239213424b6ca3f159607d4534495f885e1c6ca6946e3892e3e1424b9178866b4e044b642c79e22004400b91450a161724262938112be19c416382f5066a1b8c3084ad184ae476a564c0d910452b1e7de809a958b436454d4abf9ed64f6a55bd1d9054a264e98e91111326239a204c02d0f5a03442044aa38522189c9d58fa12c624ea21ddca8527f50d36074965105b20d341dd48f384f6290245bc519116d0c06068948b0601227624e84c081ff065c01382b3097a09f44798b3d113a1ecc00486630f9a03fc186893e951b471416c834906720552543c42f273d2a162ad947c913b225c44e889b0f621ff4965927701352a0e1458a3494f75974898477186461dc21fbc095033e0fda53cc52b14cd125624a903494db323c99b4a6797fe0d743874a4b81b240d2492d4891249289e8f29105242d04b612a80d5144e04b251ac52d0a5e4e349494a29806e0a0410b838d1e2e55ba513c49d19920ae2025c0d52922) (ReplayFast.packedGroup 6 0x130a114d3912d11028604f8ea51bfa0284058c01b01620c0c04f8e331bfa06fc11481091d4508a604f8ce9003602c418184091aa102c604f8ce9013e08a46a88ea51bfa006c0e480b11d4508a604f8ea50036034491f96090f5a4d8c7518e591cfe06142ea8e9e8163146411492c6813f027c22c80950856006c05883031bce009405693ef05e206fc54d8e15229e1ed4705858109421f8c8b487f30bce1c4c6fa8b271bdd1166215801b01622f64310930f1a52116412344dd8f5e20a4561903288b31e8c7b1442b8036027c05883030c42091c215922f24a238fa215c621090e123c24584c10af210ac5928e430eee3b72215cec10eee38da058c09f016210ac70684bb0d7e382a21bc2772c1510ae058809f004a006c3108e0d1a5212ec1238517288207243df87c1107221c4705857d0ab21d0c33585b90d2a38145928e0f26f6123c56b8dee87ff4cfca1d40b1813e02c400d43af853228d2058c621048e18840a380b107fe2c941d78edb10aa3b921d7c0250db256641d743ff9d861b6476040b18c4210da04fc09f003602c418183ff1bce332c0148095015a0bc49f781bf23de2a6c70a8e050f6a382ca4887e30bce37ba1ffc01b0606332c2048d2881eb4bfc8da8277105213747af40b1813e006c0588e0d01ea382a114c57d14c503d62be81c90a32298c97340b1813e006c66594471a51027e00d809f060602c404a81b501e9073e2bc930481eb0c0c80387af0f661ed479787cd1ed203d467d882519a903d607a90070f6a3da43d987cd0f5e3cbc18181970c42073c8c88825090e38dc12384c10ab64fea0e7c3031d8238fc9fd8b75037e158c53540f5a00e1ebc7998621236a3ce424382a9098202d617e926c8163006c04f83030162102467d8cd50d3e06fc60796191a0902c618180ad1ace0bc469d869f1ae1027e00d80b1013e073c3109007032e1ebc3da8f69016a3b6c76184e723aa2dd42ca857908b102d64248f330c4203d41cf8b751d81027e3108cfd19f607242be819b0a3202d404f41cfa88e35a46b38d5d09321d42077cec31e5238da058c01b008a02c42e280450c425a2c8038edb0f5e178c8ea8f331dca165479c889d0c920aa42c2877d24d902c602280ef008a18840e780d1247e58243d692a1048e131c0c284870a2e15e46088edb1cca02c474441cf9ad2259491a8d6681eb15e431081c907fe02d204fc4e71052218488c86010a8d006e04f8ea9013e37f400d81cf01ea027c01d88f7232e401c24387af1e663cbc75184a526ba38cc756913d0b023964840842b270639fa0e7c01b004603d404f803b00ba073c0a98e5911ee3a8c0cd82291d4e08fc03387a90f4e1f5c79984a505ba38ca114ce5904523ab438d8335885e293451c8a5f07ca256a114c58326ba590c24381ed1d3d073e04f91471aa103d604f8dfd0036027c75280a18db23a8a04fc09f1c22027c00d805d0666054c2788bcb14ad027e05081cf0036027c69480f51c1e120c9fe8dee81eb34a402e80ad01ea035c6f7948f1c16381489e848b03da385207acd29015a1a1c2458f711c09027e04f8e0f09064dec6f7409f813e0cd4702409f8c5a426c16e83811bce027c70540d390ce1182050c01b014203d40e7803b10e600ec8cb8197200e121c3da8f691dba4d7427392551de1028607a801b00ba054c11484e709e202842479248814335ac0a3819b0f9228cc4e28e430142034c0d78a411cd209ec746422981ea006c76e8f6f091e20cc04691e281eb073c00d805d015a08a404a80f50cde4b1c8ea91910f6a16542438f6926ba19b42e4910b291e476c305837b0dd61a0c163c2c701ad19b60d284e724aa3b2a07ac0ad091603d48c886871cc908a633685dd039e152400d866f04520cd4273805d1cbe051c924819b090e23cc9ae8f3e8cdf006c0e785dd0cde0cd4760466f8a9208a632982288cdb073c00d866d26f60b6c0bd805d1732492424382c7133d19b60e7801b0bba15243298d6713423b04114c48b096e00940a391e325121ea43d381c310563ccc41a846308c23ce496f86950b3208a20e7c1cf1c1a073c00d8025007612ec336866f0156385c9fe84831be119be3378def0906383a336c1cf0036382c28c84bb0afa51040e487c10c5a0bbc4388b250ab238143a1848b0241073e00d81cf0cda251c4ab91d50b363b924abcef927fa120c7384947803619b404a81cf00ba02b44a384e712ae035c2788a1092af46448ea859500ba2b44ad14947839e3b6a49dc4831dc923ce2c0895e90ab123c928466d8036073c02c8edb09ce01742788e671ad2054c0a3819b0f9228cc4e28e41035e02844798e8a886f592421b41cf839e215400d41cf803619b40e786d9228e3994478c4831db9073e336801b1ace073c6a284831ad5073e6b5848f039d19b600d86d90cd9073e47881cf01524e0c69d466d8cda51043de87d7249a38fa336c025127619b42608579007602b476081470b924fe44b5914523fa4c2400b84d7030a49144ab493b890e0eba48fc48b1abd073e0e78c0e91c3123c8f34873891e465a42ac03b2d1503d6012936d0f661eac3d788351e6609f401d8091096e24a492e92df055e0aac0948025089e057c41a827d091628648e19313076203d411e8f728d37035ca47466fa28e34a2336c48b075d01669bd8d688037006c02c8ce88b8b)) (q (ReplayFast.packedGroup 6 0x389cb4e81110f7a1f0428b818d03ce15f482287e3277a150a112c0af00ae0484077801b2cf635b46598d691ad60094a20899b0f7a20ac204412194d252446a240ef80ae02bc00d80ad2562172424b80ef291e089416d80d70242590c9ae93810af2542c3388edf1c8a3bd41548a86844b125c88585c902f6101c73581aba702542a077c0af092e451427d92b112d6135c8ff8d011dce155476f405781de025405780ad05860b6c02b83a30356035c8268225227a23c467d42259de2120c68241ab815e015c24c935d003602bc07782c3015a025416d83a3009e1c5c8e3913f00ba00a49b687af1e5e3ccc3db889304fa119c0d588b51eda128c1128ee31d323922112c633027e42ca0d5cedd227a564202bc0ef00520b0c9b687af1e660b6c04a80af015a18b402b84190356510467f9435090e089220cc0af00360b3601789a880af4ac49fc85c9092e565498780d700ae11fc3358fd1099258943c090ef0c210b0e0778029012a02bc00d80ad02f60b0c9568c191cca067c94587b70f661ed4449882d1ed20e8c734859b23ce3dbc2ad848719ba39bc02793fb0886142c81582cc87474ac434d42c381de4ab4733839f1cc9089667d942b19f907b624b910b080d03be00d81e901dd06ae49d8cfc824306ac24b96430dc645142b1928e81df048407782db015e02b465980d70906523c6b5412181de02bc00d802f093229a407a8d3b037e359c2e88d7126ba26a207ac0af238e006a077c01b255a07a46a240b58b0625bc9ae40b3812212ecb4680b0815f02b4059809501de048405780b51d3e3b1c71b802905e206fc0c48a9b1d961ed43f18ec10a3e16042f3828522d2397c5948e86816b089401491ef1c8a188407a848709824fc491887af1e663ce415480b4815f048407780b303da3a7c71b81bf15361ebc3da8f331e5e3da476095532a2a3b2c0048975015d07b69f881ed044b3a8c07d8e3283db18cc014923123e247bc3d78e431c7e3ccc79c82a903da389c89e84431c9107b60568687291a122c66a412181de02cc00d83030a5604847548ec71dbe00a425b8045033e4b9c8f687b70f5e06f440e8f33294e333479c83811d1e0aa40f68e6b0be2110c77a41ed9d8e3aa4056929b0d0e3bb4a4693288243006c077852b01d20c0c05981211d3e316c7608c5725ce1edc3da881d0fc65294743827f0daa3b2c2c1875322b215cc09d851103b21a04346873f20be1e3c1bb94a308821bb416184fc824302cc00d80ef0a56048475192c11cfe1c8c13f8e7f0166006c751819f01de14ac074830303da4f6c0de87b70f6a529c40e87e307021b541e08ead08421062090c01b0a5603a4960812104fa586c0f689290f6e1ebc0de82a9103a529c81a8381030a089489e82d10a92196c316847c844b3a2429e84431dc5048600d852b00524b0402284b706065a740ce827f136247b43db81bd103a529c1c085c502421c8c1e081f3128104860568e651dc6586434340ef824202cc056822527da03bc92e87bd0f624fc491884ec844b048405984a709da00a4112862101ea4c3c12384870912145c297852d098215e42fd839f07e631cc1d18ee48bf73b6c636959b16fe09dc4d944ed9d523a942768ea2844b011425b8ee701563b7a090c0ad02424fb4059822501df03bc74f4225a4ba1ef43d882ef0a2e17ec719961b044917ee92e87bd0fae47bc0c493e6844b4ab47134121803602b4059812104fa129c0f681c91d4a3b6c9738929033e18b43db87af05522074b248cfd005e17ec11244a79d3e3b0c1cf8ec083db240492e819f0f7a339c7514121816618cc090969d033a09fc04d87af0f6a3ccc7b481ed03924ddc1c8d25d1d8107b60568ea51d86399c94d86871dca5234ad141219292006a059c121094e0a6c00d967b03da02cc05695ab15960bbc30580a107223b1a050c62d25b60a4c98780a0872339147478419037e0e4477a460b9dbe31b463882930143497c05044a783da02cc0908091015a35446ae8d6d1a76113c25b82f1037e446c6b887bd0f821f8c6b3851f031a0e442c085e71a963cdc14e8d4483db0b7409040b3803607a46ae8121255a35146b380b31a7606fc2e88d712c3207b2059cd5d008a12dc00d852b0c5a4b046a5827b084e1c8c0d084a7037a529c1c083c11032207440d8f3310d2224405982a920c235c42c0911c894f011425b925d07221efc6b888390b061d4c8ac912b0cd50e461c8925c8243180425392ad1ad235746a28d6d09760724310925d0f821f8c4388d670a3215f49ce85591a961d0c09084870cd1129e253860183d2006a253c0911aa235a46ae84bb039201148f987c10f8a21c46b385190afa02c42ac86150e86129c4cf8120894f35a49568d451ace0724a568d4b00362e545cc813e84774a343da8f690f661eac3d78f330f6e20740cf8021007609fc39190150946129c8a79385276a238c2a281f303e20f1403386ad04750e7e227839e89bb123c26e45d5812a067ca3584df159254522e2c19d2405156e85584a715f913b62be84ec81eb188407a44ed833e011425b84510122072428c91f309da24021cfd5bf10923ccc5dd8615073d130e0c284df22d511669c68f628857079c9dd8a22881346cc8ca40b1889e4492050cf5f1f8e4a7a04fc71b1635006e00d80a10606027c7198dfd01623a8c47b922f039e) (ReplayFast.packedGroup 6 0x46442f184871cd616542738057089e03cc2cc814319ba00c412e854a828749740e381bd1e720aa425b93b5008a03cc0488e771cf638a415a94c90a7a06ec525412180b6397c02b8ec901fe02b434384871d82139c8ea85950116401c3d987cd28de20b43d587b9032e009c090803b028e019c4ae80748243113c67b8b651016041624985990b3a146c28e95b681170354a2b8255265a022c18d927081ff03fc02d90070f5e20d4082804524fa524c0908e65015a050c243948119f504868ea859502422ffc8c8848726ba39bc2c0890d2cfd04868ea859509ce2ffc0904105820a016c76091d50e4e16541578bff1cc50abe5ff89a71c49041680387b51ed21ebc79981c922de0e4207fd0070f6a3da43d78f3300ae03fc0e4916f15cd03fe02d805701e603fc73c9533130903fe3138057004e04144b991ef1c8d016e02b80ff00b6155415491111de50aae3cd858b0a79016e2aa82af0556015c07f8c83200e1ecc3d788351e661edc40e844f032e009c04a809104fa156c25b804516fe47c49da85c922d616642ce84ab0a7a037c02d84750a022164436861b0fd61bdc80c405b8c660abc15582a91906024442285c51106221c3f5886d10221bdc37e851d085a0f0402d94c91d3512ae36484aa8b93139c02b80ff1dc1171630c861b2259124e230916b0b36124a2adc05701fe3b222aac0ff200e1ebc79980571e723b22082c62712e638ec3938ece81ff0b6c80387af1e6644c47ad8f412d0624ac00480ff04fa041476340ffa00e1ebc79992591eb6002449596831e8244c416d87b70ff6041476382b32a7603fa082c057032e02b40799111051a21440828e390c4e4e444b988e7006233ca29fd2310f5e3ccc8a092ce8a7b1f340078101040e05243f44509897a48a47f144ff8afa14640e4894d0caa49ca1cac67d0729129e00d8ea9094e3aaa27ec01b1cd6389c72c8e65121e39b208ac1151cc913d627a8e591cca4d2c73444f5a2623b84755853f1ddd13b67548ea309bb4e2405444a79cb230f461c893e8947006c681447fa926122427a4105a4621ecc3e6802709ce47544c8810488fb22aca4d4441920e447a20cc0ad11c9102628b8b5d1fc9101e13c9370875f0ba497690f68753055c4de43a387aa432c0da439f8b2a0892178d0c70e46109c1618891046e206c2f0903e8587431c213930a850b10bc2138724844b00dc19380510e09045673381151c4d06aea208eda81f7399472f80fb1c4d053666e8e6711d63992090ce652c3e399a002c51f033e160438d94cd22d221840028f2f2a2902d60a3842f210102be1c081f30781006e05a8057015e02b409083031c6606fc00d809503120bc47568ea30a3e25542c087e10bce0a1472c8e7f29220a74674929f00422d7200dc057015e02d4090801b1aa250a48ff829b014102d602b8ea9015e04840d58d51029a33a401082251c6606240df8097229e1ebc3da84a11e663da498182a91d46533405a8eac844b015c7548121035635440a68ce9187e30f461d80af003603cc0568ea303ce3a9c11d94a51cfd053602b80af2922396413e814d1c6606fc46080d915de3a8a0a6c057003602bca488e59015a05347518e7f033e44f421390151d5a248430a92f68357048402b8ea9003602b4b3d8e591d460b7471981bf0ba23ab4ad58b108243015c75286011aa2106467488eb1d4503d68f280ef8b2a27d202bc0af015a03bc04a812101ea015c18182f103561884b43830327e20254056822501ae131424391e50b2a17e44ef4225a7e248c43da87e300520254112839f0586123c8f292170b2a08dc2fc86f8858733541618d04873f390c77882c38a3e06fc2c09169050a1c4c59380a8844b33ec76e848f15a906ae2e481aa80af03bc07a8029012a015c05780ad18fe32046808edf25161ecc3d581e71dda123c11241e7880e0e8a07ac121015e12649fd81e700ae02bc24c812101de00a476f9491033e4a2c73587b50fc603d472281bf0bce4d7477a4225805202b46808eed0d0e4c3411f8e6a8243015c0778121044a00a4057801b015a0b0c01d839f27da4fc48a7923109761ebc3d98e411db63ccc79787ab26060aa48168ee5091e01a40a085d4873f02bc310930f23fe2c941cf8ee51db6123c0cf8c73242e0ebc11f8e66873f51041cf8f3309ba3b72161ccfd073e33ea112cd011dce23ac76f412181de0254057801b005e12649fd93ab0b9e048426084ff0b0a08940dc8509271e47fa112c6212c4a3ff4027871723fe14b4647825f0e5e02241388648824302bc02b93fb09f612640778ee724b63b7a077c01b0242015c07781e9044a0b6c0568d6d01ae0c0c2638d3b0f2e06fc4f340ef80ae048400d817b01de59ec14d8e6b183218844ca845881df015c0778121044a006c0568d6d196635146b5862106060bc4012899b1a7635c4088851f031a160414c9298844b02bc24c93fb14d235b40f3ca2d098104860778057003604840f38225075218848eb9429081200ec1618441047e123c45185a088833b9472186b31d190b0e0128edd05863b6a204ccfd19aa338c3598cfa875334047738eed004a0b0e11f848f075108966598d691ad600944cd8ad683cf02bc24c8a691ada35a426085791ace1f7c27f8d4a8243015c057801b024208946a28e6b19ba399c8eb9429039200eca2084bb23fe))) (q (q (ReplayFast.packedGroup 6 0x4c845bf853906be1edc733804d1cca224cb289509028609441a98e6f0b2a01c41b886e52ada0dfa082c02900ae04140a68121008a24cc7a089350f7e20e4a74949304ba3bb20a6c1051256471c7224105856612f4014805704fa041449985b92756048207fc0070052009c07f8e1117b62f5c4968dee820b586c970943c800f03ec72c8007020a3a940138dfd0ca60526056811590a62812082cc39187a3aa4021827d27b63a8a003c0071cb103fe00d8e12800f001c07dc01b1d55022e13e89351c2232044318ef2800f072401396830f7a022c003827d1c223b7c08289551c89001eb4187c311361fec3de888d0f620acc0e484bb27b63b7c9f5936d25f64284330943d28fe198c00386a30e8e161c4628c39286d022e01381c901f60acc329808b084e4baa07dc653004e09e4045c0ad011637f2057d2c91bc902ae88889bb003a08bc16c40898a324b8a03dc08919d2022403d8cfd19f600a402d408980f60224010803b097a3a940558ea28117214c73f4089804200ec03d84bd004e022470680ab1c150226010803b00f602bc07f81150116008401d84bd0ca602b459e82b301f6230c13c8627029202247444149804202b49a688531c5903fe057807b097a194c07f913105661ef43df88c30f6220ac3d59231030a09e413b80e9007602b451781050c4e4e446158037120a16d42d685b120ce29b4acb4105929224d207fc0af0299022e0458e66815f01ec057810501fe3b6c63a82db02f6189c5ff870f0b2a1adc0cf91e5091e568c77285a914d903fe25e80fe820b02bc03d84bd01fe04140a4819d28e23a220a4c021007612f40554105a4621ebc79991a5236103fe05693ed27e2453a07dc0211dbe4d3472240af80f602bc0568687091e12f407d88eb033a3b74ac48e88815f02b4343844f097a024476d8ee70c2e584c946819f1c821edc3d787b5229e03a4a388893103a1fac7b481bd1d16145c0a1827f0e46060c22e80af0a8d022e0138e0d004200ec25e8653015a0b6c59e82b31dce230c31382791d160226993885129d101ee251801b1dd212ec010803b01fd016e94581490f5d009e0cb8027097607248a78027003601ec68190070f5e052467d40278036065c03d805b08ce02246748b6716d6340c22790070f661ee4416808b1a02202c67d802709ce04148ea408b80f602240458cdd19d22ffc2ca91d519f5022e00d807b011233a48038cfd1a062dac5b3805b1256010c66a894b1a01022600d80890116401c79a84f48117022401d801b004e069c80387af1e663cbc252808b1d5638cc276958f0a11022e80387af1e66006c01d8f2f094a1ecc3d580f309e2051c03d8153032e02540458edd1dde390c27384bd0a7e06ec51941a780760a640d39197090e123c2608edd0af217920d3c01b1d56458c28440898112016c24b80ad012a01eca4780d72c8615e488589b51d4a263c76d4089828e401c3d987ab23c6022425380ad012a01ec06b80f302a6006c27889c509ce1174b1382ff27d63b82044c05b092e130400d81470076009c80387b30f56019c11b87b51ed21f8c3d78f33032e15e40448277034e08144508fe2834f128425e8eab03d63b82044c579028e065ca7a87b50fc6081400d819729ea1ed47b4805b092e02247748eab1de64d7477b87d91dc10226210819729ea1ebc79984bd1fc60aa40a3803b004e1ecc3d5895900cd01ee02d804f0e2e12649fd80f3006201ec044849b256204cc8df8eab02aa3b8419c837d23aa165423440898036016c9d584990062013c07981a70b2256e478a833b066202220d3c05b27f61264018804f003a1364079813d034e1ce203dc653032e00c402d9491009e1c5c9d5849927f6009c0798095015a23048df813d2bd213641579005200e1ecc3e6839100f6022478a812b0b2207641c992c9128501ee079814100f647148bf921c872300c48df88c101e6126c2e3825d02822a3490e8395297d0abe492805a81fb139c88c902701f90aae0328aec846324549d5414990923ccc25e84fe8287185c13f8f5681ff3b840558ee881f707248a7405b80b6006c75580ff01f6016c01391ef1c663a8c94587af1e663ce415492cf234613b207fc05b1d3d03ee00d802701f603fc0a181491d8247bc71f4149804e4a2c39387af13ba38da0a1cee10e4e391a07fc143003603fc76480452d16269c77440ff81f6052407f8ec0829303ec159805b004e4a2c3d78f331e723a7a07dc1430036009c7368e5f1cca03ec25e80450156269c733414380b6129a090cec918b231544968ec681ff0acc2a6408b891e478a02dc0ff015a016c3438487024249f402284b7200e1ebc41a805701e6022c025825719f6340c8ea81430a69022e07f8121015a016c94d90070f5e3ccc79c82a9004e47bc93e80f30116341c72580d5259e08c2045c0ff015a016c343848702424a6c80387af1e6649740e381bd1e720aa441a84b7008a12acb45819710824ed401391ef24fa1ecc02b844f01e6025404884e723aa16540458d0f1a26345466b8599056a14f406c8494828747542ca84e7200e1ebc799925d038e20d425b804509565a2c0cb8841276a3ce43d9844f004e024415a82ab01be140442f88110292440403a405b80b6399480387af1e66048441a84b7008a12acb4581971082009c8f7927d01fe016c3d9809523aa) (ReplayFast.packedGroup 6 0x207c58383f9102d070e07984f109ce113c0028045003635bc25e8d6d0c2e02442cd891922321c6c4148d710fd6160c2998b2e82fb48dc8984089a4fe3572022c01b000a02246b480451ad62e644fc4045800a05f46a281c3008a32cc4d78d50808b00146a88005011235a40be81c3015a07246ae804508fe045469441c982fa02b4118408982fa070c0ec8005038e35c40e481c3097a05f4002808910ea1f14b418d4483b300146a287031a95071e3138476838700146b7417d82fa001400d8d6e834f114425e8091101a08520bec70f02fa1ccc14381df0e1e2ffc14395cb000a2e64586417d8e1e2ffc35b82870c4e194c0028d71173205f46b4829b12e626d439d8d3b2d0e4b641e683d9031a492c323417d800a35c42c082870ca615243a28f9d0b0a2ce20a4c519089e185c0a4415b890e461a0a6c1190236039cabd414b8b3655f2006c14b001612f4006814b8a3e185c25e8a23101600243ed9514829348e496e41219e5a496203dc07b00160036006920481db113c0c681bf085502a62458462811750a41528f9523b200d4313905b263a264c1e882f5207d01ee0df836711d9010e0a384e71489009e2458025007612f43d487bd106e01a49da8f39270a4b7c0a582b52401001e22f8836800b00140138043000e01ec0458bfd14ce2ffc5fc87a28117010c013800714f201ea002c08b0086009c0548021000a12f4af689530f5d022e054803b000a12f40458ea2804f010c003807b000a194c01380ad0c4e25cc07681151bcd03b60548043000e01ec0028653004e02b445681bf0f7a255408a8e0a8153010c003807b000a194c01380ad19960454003804300f6001425e8a670c4e0a1c29592d904de33541c082a927b1022e0c4808a8097026c79592fa80870014003804b01da010c67d8edf15a63992021c005000e010c6808a7b1cd5010e0028007015230e461e8ce91cb2010c94640a9800a185c0cf84bd000e01ec048844f00524b9c3db87af0f66207479987eb0f5620b49da8517024200ec8a791311fc64e147b78149037a305c27e82b5294e33341c0969d0ade1c8c0544121800a001c5b38b6b00863372076c04b000e001425e807b01da340467d8ce90c2e00a4b098cd5294a1372076c2db0096001c03d80ad01da3a8c3438b9d2b3e3b74090819d27e25294b4e4121800a31c4636803b097a022c03c8e3e81db00ec0258005097a02b4946819f0f5e453c41a81bf0242052407686c3187a12ac5fd8b51173a316403c8c7a8293210461c4121800a12f40cf914f037e001c0568c8118fe39147548687173a4ca403c8eec81db001425e928d0f5e3ccc7f182a9033e453c0df82db009602b4076969d28e238cc5ce9589095903b600284bd251a1ebc7998fe3056a0aa40cf914f038e070c3d987ab0f6e2074010803b004e1c8c13f823b12c202a61e0842503de201c03387ed1301012e0038005097a01ec0138095199637f45ec8bdb17ba2f5c7058e110076008422792e7033e185c02191ed144637bc0de8de70a5614fc05481bb1286012c0be83930b2a004c07689b6800b006c0024105a51a03fe7dd85e680f3095c5144005820a3b240138e1301fe001c03d8095015a01e406b81211dde125c260935d0af23bdc770928d033e1ed47b481491de6001492a90ab1c8e128428b914f1d5606f43438ccd08ba18fc0544149800e01ec056809500f2035c0908eef190e26d2090c0ad012a001c03c80d7004e384c07f81211d5600dc14c8ee1091e067c5134121815a0254003807901ae03fc5ce80fa80f3041476481211cda523c77780ff000e01ec05684c5098e3b8424385831d56067c34391e5242e165411b82990f1a01e2090c1051d920484a478eee824303ec07f823f091e485c0cf8ee0820b03ec07f802123de122c003807b096e114464180911dc2391c973819f12e61ee48f2946b22be485c30a884d09c2139432040ff800e340a055c24f17c1013616d8f1f0502531c15d404b84fe581c0a14007800e0b6c78f80270096006c06a8e13190e0ae2025c04d000e035402582db1e3e30fc15c404d804e37f4025c029097a012c8f78a9b0f5e3ccc7978e99009a3b02045c0291311012e003948d0096022c02280ab23e603fc3d788352926390c4d38ee481ff022c022804b01563ce4154800701aa4c8413b8255060902ae3de87bf0f6220e49189493033a11b2025c04b000e0b6c78f812c8097001c0458653004e02b46f380ab2536012c70740ab804e001c5ff93910b2a52346fa860d1c1d022e026800718b60b6c78f80271c0a016e06a82b8809b5244003c0070116013471381051e52399a026c04d134e022c733800700ae022c736802900b63992045c08b005e01340038057015a03fc0908e4701d202aa090c00700ae03fc0828f291dd1041600380570116052402640ff800e022c0268057015a08c4003892b005e013402b80ad015651540748e432bf238da045c04d000e015c20c4071822e130c08e404d81fe001c02b8027009a39b4779808b00524db43d9882d0f5e3ccc3db881d00ae01c4764925d293606f4777825d29d23a448f78b7f033a391c77494a702b63b82038cf2f009e230429c80d91c8e5454770404d81fe001c0828e6b009a013c29c84fc809b001c72f847d1cd2127460c8f1f005e00a402b825d29d247bc2b7969d1c4e)) (q (ReplayFast.packedGroup 6 0xd549258c9d09b614c42af86cd0f0d00ee002827705b6194c9d28d1f04f209f46d88dd727222a8c48a94552222214c01888511b4a36fc6ea8d951326063c2dd8a72801b001413b82db0ca633ec00693a51a3e09e413e8db11bae4e44551945510a607346d28dbf1b6e37546ca8595031e3f7a006c00d003741ec82582f9003624d413e8c9512fd006e13b93a505f2412c83d8d77173609ec4bf8d4c801b012413b80cb20f6003401880832bfe189c98e8997048e00740bc85bc801b412c1548277046e0bacaea87f90fae189c1238517209608ac83d81bd0062096498e910306aa0e040bc80d902d2300a002c00d00862674021800d009a006c77080051d1201bc67d803b22621efc3d595ab278e415470581851c7e008c0a391e3037e1f2403389ad1d461174171817c80df003400280ad1d110016026801b001a3b8415984bd000a3b6c021827b075a42840378ec10fee06f40df8f331c7e3f8c947936319f5001603d8043012200142a4804d0036003477081ab05661f0c3fd95ab21423a22002c07b000a0034088409180f60034002811100f6010c0198549009a006c00680910f5a0c040d88ec11dc20eb47444091801a33ea03dc04326f6006c0068ee1008601ec026800d1cca5a0c15987c301221fec71f90a120aa3a22056d375008501be213806e812303740c3407b801a382a037c2b327b90136021804d00360034770800d1f2a034467d937b1cca287c76e89af1d4501360068ede808700340028d66804f051c080400d804e4dec021804d2b5601bc03d800d1c66389c66a8e2d135e2514721898d1c89003603d84bd004e4dec037800d1cb2337401d80ec801b01ec013800d037e063428f84bd24b21ef43eb8163001202440768ea8812301ec0df92590f7a1f5cb2293a680f7009c02695ab0036010c9bd80ad1cda391c74886b31dd2045400d802726f639b40218e47009a56ac748806f1a0600ec07d8ef309060584777857901da130425b957280df592c013404d8086009c02680d11a321eb2026c043004e00d49bd807b009a38cc6f38e2719aa00940cd8147226200ec3de87bf00de20ac3d586c101f9013603d802726f606fc0268009007654540908cdc809b01ec00684bd2b8a38440268dfc80f7006c02180fb1c26340c5f78e46808b14a438382468087009c82a803526f602b402180450516411c00d8e7f01f639644c989451d51015e707814719fd0116b3780268087009c82a966f00ae009c9bd809109e20134b258153008639b473596271bde5a7466e88fb097a052439192491cce2964243935d0e79010e013964b02a60a2c27880570086384c7488ef31a06139c13d94c48087009cb25815309e2015c9bd80ad056601ec2df8e8f1c223404199842700860b7c5248eed081e011203dc15309e225146fa8ce309ce051c52b404d80ae009c01a937b015a2ada003c489000e524a022c28b006a0b64b3e833b207e44d410d4027808a006c0028d6d1ade185c0138d6900f60134659407b800a3544002807b1ad612740138d69008a006c6b78d6d0c2e2e645ca844f116e2eec6a2886101aa09849bb916f1a960a0c694407b800a01ec6598045003635bc6b680271ad2146430b8031135235740d38d5080f700140138d69008a006c6b78d6d0c2e01360598d50804f00146a88005004e35c400281a31a5201146b68b95009a20a403d8d45025a052c6598f6f1ad501ee0028045003635bc25e8d6d0c2e0acc4a2807b0385052e01b80051732011400d8d6f1ada2e540968257196644240128595001a02a469d80791ab901362c1804d09be00140d18d29089e011400d8d6f097a35b430b8b9501221fac28f8d3b2966352c4a28d45025a05c46594027800a068c6948037009a138426f844f0a92011400d8d6f097a35b430b8b9917262e5c5ca80910e36044c69d80e92966352c4a28d45003a0a040968cb30296223c446882d004e3dbc6ae80791ad5052e30b8005029618e46b5859502d9044e28f92392aa5013600281a31a52011400d8d6f1ada185c0268d710e360604089925510d2224c0a58639278235aa0c0c005034634a4022801b1ade35b430b84bd009a35c42c08a251a7603a4227871b01224a1c28b8185034206041c78d4a809b00140d18d29009a06840c681c39a96529469d404d8226160c00281a31a52113c022801b1ade12f46b6861717322e5404881c31a961c8c254851f1a760134659802502e2222c414814b08c235ac03c899e809b00145cc804c82e320d47998005034634a40748037089e011400d8d6f097a35b430b803b20064be40de84fb128640d496f81711aba11e426041c3800a011400d8d6f1ada51c40068d3a822700140d18d29008a006c6b784bd1ada185c5cc8b95015a3514159894500f6352c69d81ad065600dc295834d13a6044c06b41a3889e0014022801b1ade12f46b68617012203cc0cd84e709e2068c40587eb0ffa1f144148861223215140f587230c6e352c57b8987052a35120d1c51d0a3600140e18d6b01e613c42278045003635bc6b68617097a068c273802b03362e4c5cb81c91ae21c6c92a80d3123221a424385950b3a1664449886d2a1222c413b81d91a8a3c9412b943e83b34954434884b0ef20da447941c98a3a146c27380f30b062cbc554853303762464599839907b216742cc83e51602) (q (ReplayFast.packedGroup 6 0xf464b996212b410f1e0cf819b0f96349a1d6c19f00e606344a58d3a85eb12fc17a434f80aa23442b1855f090a56e477e40af804a123c2ee834f046e0a640cf928d10aa47943d787b30b2a3cbc3d5806b0012189c502931d044a32940574299822a0a640b09491045d0a660d38035042a00a408a8035042a0584117849926ba01bc2c0947d1546145c3f981b0822b00d410a81a7091e0a6416d9191022a072214cc1a702f6010c0d3848f006a085414c919103910a660d3848f006a0854010829908c60e5641983938f724a3214cc299034e123c2ca864b045e00d410a819f029251ac26f9215267a0cbc8de439186060aca1a1c029004233a2180c44f0f6620b43d78021011e12d4ab0913a85bf258c1a942a7804a122c5ef847321e2424c2308463044e466a152c6af0e6d0a4e0a38e14851748c486c90da85070b4c316907306b209d2140c71307e509ae2578667008a15da130c05511a22a5cafb813b0dd1095616994e51199093e46c8cfa849709f4047857d27b6236c46f42458b762882118c1dd1c5d086e0eb90cb12e609ac0604205818e4f12079c75b03ba03ca0efd3db1ed650ea0ecd0d925cd0736b05824b1ebd06fe1a18337098e06fc1328c150d26175c26084871d3a01ec0e68b8b173e2e3c5a98025263608fc020954517462e9c310966d0b421d4c56c8982839b0d0c19b826506820d140e695831896318c603818924fa47944eb8be6839b0d0c19b8265182a07346218c150052317c5b88c01158a424a0e6c19f039a00a4918919123ca1ecc2ca87ab03b2424caf18bd283b3578c5ab41cd96c230cc86e928c837f0b6c066817b050505f613e8617011e00840be41a38a32546a0c0c48b232105f61228ff08297107403e40f3883a0302059c0b314c102865768ae90ec62baa045c00d1a1501ce00d8035a6f6022c3108247006a14b42978072806b476401a80a101e606da01ac08b054e3d7c2ca929f0e261884b0682470a2e4c3ca2380a123b200d49bd937f0b462a0c0c287a30296068c33b821a8297051c0a5867704820c040c0414b82fa0a2c10283dd05490286050814b0159028604583e70c42091c0509429039101ce310930f00e61162045c08b0385052e0d3814b037e098414991d728524a7c15089f6837f022c0df414b8116052c0e6942903bd052e2a4823103b20724a148621261e511c0a59688846306840c6823105be475c12742318c42091c98782a72852583494f8f5f0502095434786b70b1a323a0ecc0250afa188412385190a92077c15394292c1a4a64245848f04621b5c0ec41df852607248eb81de81174dec045438b891e05b2045c2930ca6022c8eb9047006a264a178c48b06e1022e20086530115073e1c582f120aa592c0b081a7056602441c88777039e49421c8d5ab03910bc60d88091034209ec178438ba6f6010a1bfcb3f1edd0dc602085a0821b3e2495a810d0c250da6310929f041619221b3c68129ed0d7e2cd89271edd09468b780ac847709f42b78251258208ea1a6d33102b247e4a24433194722a940328a74863f024410a81a723aa072215fd61d17e9078615e8191221e078415f80c0860b00ac28f923111524bcc3d981f115c90c062be924d038223fa17cc71300950bd62b18480800b00141e342df800a0e2a09cc00502710b660029634857700145d742b9800a2eca15bc00517710ad60028bb4856700146d142af800a3312152c0051b49074600281d08537001415b428b800a36aa143c00519750a0e0028bb6850300145d64261800a365212ac0051b1109460028d8a849f00146c64241800a368211dc0051b3908c60028d90845f00146de421b800a330210ac0051a3908160028dda83d700146c741d9800a365a0e6c0051b3107260028d92838700146e741bf800a37620d8c0051b5d06ae0028dac834f00146da41a3800a32f20c7c0051b4d061e0028dc0830300146dc417d800a374a0b8c0051b8505b60028dca82d300146dd4161800a32fa0a5c00516a905260028bbe825b00145d84121800a2ef2088cb15160a117458441018d0213dc19780f081fb208c0da40fb8b620892076c0170022045a06ec1d72c225572013c4e109ca1e92011c023004d02ce52f876314b902b60028dc8809709f4025407f800a3732037c0051ba1010e0028da8801b0034732800508f5003667d8043001a592c6b3806f016602b403f40b3a33e412c83d80cb05f20a244bf86d118c227c464940ad806241ec1ad904b0596592c02480cb2bee0be455781990256106a03fc0310092412c15480cb01364e8c3db82371126020c1318595043a1d3c18f833080df001401886170ca62f045e1964b1a3e01bc24e825d1b6e00a499090170f6e224c3fd82630b2a407410e8db1125e0c6c21382e90c26183c66782a90dc23f141df86a70702438c84f80eb00fd01be002964b1a3e37540378ccf0312065c6d289491b2901be002922b1b6d010e67d800d1dbe0244329862700de575c148824127d2032c83d904b038e091c00c931d008625fc1e686cd0fe23272037c627012201bc98e4091800a371a03dc0c7098d013612d94a880771b94309401b818e3e52006c00d19f60b8c01d801b04ee0b8c01d865327d2189c98e804d00df41ec8aa8246809b1084021d3d70c624e440188049003a444498e862705f2032c83d81c7048e) (ReplayFast.packedGroup 6 0x13349aa422988a609f47f887b70ff60a0430b88930c76226c01090170e421ebc0478f7905ce0a1c43c85a509c251ac03182ad0452220c443879d053a2042156c4531192232c3ce87e7053b03843cd42879102231c1144281855a08e41734127838605840b882db042a000c08a827d0c2e40547f887b70f5e3cbc09688930c761ed43f187b30f56226c3fd8021202e1c6439087a5103e210c43688791196221411482b1055a22f4010808f033e094c86282ed0b4a08f422787d3028a00f409381fc84a70b8421687d3049f05149e642298c2e0ebc17482e7096a5562096c215061e4ecc09682bb05120e3c06b89ea842700843d2886d10f2169411f8f79218a019c15882ad06c2540a0b8c1c3022a058410a800302e2069a107c83d092105c625c8617011e0e4c05841158006058410a807f02e2083c08a816d034e123c8c8885303910456109807f022a15240b8820f12f22ffc38795012bae189c14e849f27223bf496c836309ae0f4c344817f04a637a2109c07f041e070c08a817102da071c4bc8bff0e1e1adc410806e841f05c40b6807f022a000c0b08215051a575410782b52d11083e14686272baa00840d496890a320adc24785ae830f15e42604171943e01fa08ac0ad00fe04540a489f8822b058410a81c30006083c08a816d284a20dc3d8928c822b061c08a8170841f119c001816d022a02b20b0c1c3039e00d403f408b891e0084945819f1791000e0018160800f03a405e80c1284200440288317082a570c2a84003850232cc10794e5049e022c67482d1000e000c67e8d031996139c1084007841e33a4a72808b000e52cc1148287051200dc9e5832b134604745b68212850f000c30a83c719a908a610794e10b2a00dc195828929ca25eca74824f011633a416880030452006c68b82af264e163c2db86810a1e30b40479597126234dc414827d050d0abe1148ce9000e000c1658f99023a005c7fe84852b2e4792143c0030452337c67081a319b5083e00d820e800f33a40038d03003634042788343050e103c26f80070116000c014827d04224e249df954f1d150a1e1a18007049f067c04542118a3212e430b808f089e00a4058951f09521ee4414809d0c6e1192003c343000e137c127800319f9001e00d8277000e40f4157400784ee08a413e903d050d000e14082111965000625a87d10002000c003421184520b44108827d19b908460b0841919d2121cab8842519aa100420c8ce9090e103c98984df05a2586c3cf85950f5e125c047801b050233ec28f8b690836083c5b68cef2a36160c19580371a061d4c2158823023e08447c392b704320fb43c742118ea64564b2f85750bfa420c108442b8c52005c07380eb026e533c7fd90ef02021a5a212c01b2732083a20ec183002e40ba1dbc71b076e42aa20cc22919ba0b449ae84188803058420094d90837103c16884199a0a44f467d440f84523372200cd0319fe10043db889305a255246744401a7b6022a1fcc0cd209a064416484c7018218ac2b292688453006c6808281196608a40b041138126044a1f2c625048d0f7638f82790b02067c55f854284cf0c0c310904d0b064d743a9844b01ae167c05d83130e6615d44ca81b90ace1444999826705ed0f1eb098cfd0972340a1d6c4972bca171c54b933709ae143c1cf85f7038e099c22d439f8cea245a1a1c2811965083e67d8d01041e338a168c01b1a01083e0b0820f19ba0a046598229826233a2107c28119660e64114820f048d0a06829816084530d0c0d4872304f61854807420f895e083ca6a820f095e338c00d8d0104f6058406080c704ea32cc1c08a7d27b64fcc168420f99c6006c680816105a6340c86388911ed2083c9bb8cfc841f006c6808161057a33741698d03055233ec1078ce3112a431a107c4af12e63354114820f196508a61028160841f006c6808161057a33741548cfb031a09f497493a30f5e1ecc3da82371e5e1f347b48ce9104a558a00dc627041e0a4400d826e841f2db45b49688803733a40398cb3038e34141078cd502c20af466e8627048e006c293875919f9006e0e3816105a601cc6598d0505220af466e8627048e2db45b4883b0a2e33ec2c0801b2cfe08dcab1420f96da2da4114401b9a0633fc00d8d0104fa559cb0d401b8806338c0e38d05003633f43ac854e803705845b68b6907ce006c659840319c60a8c31381c719f626541238d05271a145ca4a8581050102be107823f015e4442107c23f041e0a640638999047e031c065899b00da1ea44158b951aa200949288463073e34a2107c299018e35745ca89990196051c694899b1aa2009410795e50b720e7c444420f897e269c0638b9507ce444405d820f086258cc15185730f464a4a107c1c7086102be94687b30f561edc3fd819f053202ec15480cb05b60bac7bc842f04ee083c0fd81ef09a24d7405783bd12f60a4a107c06d0516121c9ae8eac8417127ca288b77017a57dc05f907f18ba0f9c313947d13ee0a34165931d132a157c2b595d7038e1e3490d938d06460ff4a4a864f0f2208944ea89e1195e40043c38af10d4106feb4280cd03220d3a057c3ad05321774af2820b037e3a7c247925123ca38142ca80af0e29082e14c95e526ba17741e38f8b104e082c10785a3015e3a7a1e3c5dd0b0612fc57085e8875b0a6403983ad078d))))) (q (q (q (ReplayFast.packedGroup 6 0x189c05640e1800a13c497e8153000616cc1e58a5681af28f452a81f31491035600290cb2a6a4332069c13708ae55aa056c003028e23e41998293079644f47054091800a075c066912680ff10d4806407984c21322037c2890099016e8298004809f09540024035a6822862007d0e7000b003c50f804f034e05b4244800f006a08540028121029201bc048404f809e05b4117800f00b6188459291fe80b708bc027816d2c86016c03c93ab0b8e003c24b935d27f65894002802f2216189ca3e84d704be102c1cf405b801e16141dd8078809f016c0e181a70122003c310930f0bba00d410a800500fe121c1c582d90982048400192910af2067c027902b24621ed47b480ad0e26192432683690b6a0a8c53686ed037222ca056c00f006a08540cf943b20fa0e44056407f801e00d410a80910c424c3c002812100df067c07a405b812208bc329800f0c66001408a82990599010e13e8a90801f003c048402b8932000a007c005001e085403f81cf03d2070a007c02b00fe010c0079491045e488c0d3400f80564ab40074043824200ac0b68043045e016c0018a65034d016e01581210292016c0024043800a07b44be800e8057069c021802b04fa01fa015c07f227a067c91887b51ed21ecc41687b7103a1fec44980d3012a04840a4806f005606c4391842726ee431c1e280e1015a070c18d81e7088608bc15482e5046e035444e800281ab00a4002955b015100ae0a4812101a6001406a800f006e246c19594e101ce0cb401540d5a40e0012069c19f000a010c91887b700fe224c0b681210292048c470859b0006549c09f81b081a30bdc087896d03ee07e451d402b8b2a01c2002c0910392049c001812d0932121c00280d109e204a406b80d5034e139c8c3802b105220bc79787411ed2209415980d3209a01ba069c22f01a601fc18189730386188c2dd85d3166104b626280d1824e000c06882150252035400281a703920c7c2f184e70b360c1403f82b306060a62094c0d702d9049e06b816d039221540d3412380fe070c02181cf0246085206ac185033e035206bc0d7093a00149ae80d70252049c03f412984ba00c424e85b119462f8a093c12700de035c24e935d0009049e094821501ae017489e81270272063a093c129042a072406b812709ce489a094d48b01af072400180d70982121c92881a681af00142c18579025200d40a980030392066c0a380d700fe1c6c0969605090e4b940d3412d866a010a094c00502a6072427881a709ce085403c8003028e49f40908149232227141178487058d049e0c281a501ab1eb410a4005824e024406a81a7039202b427392ad008659a410a812929160014001412985b2495a093c09101aa069c0e480ad024e59a48a38214824f010c04880ad0392069c128857d033659a4430886b042a3cbc3f29363249a000c15993a1024d035604880ad025207240d3800f01aa14640a18215025a070c25c85ef034a023c2204143806a04b2094c0ad02520724096c1a7038601fc27381cf042a0694108412991ca003a002c091039200143ea94590566085401a807f11ae049e82a81b08247070c03f816d04fa48aa071c7e70fea0a6a051c2e115bd01e6048800f8006003c0b08215022a069c1ca8f6e801f003c021800302c2085408a8079034e0e2c091407982e2038c056800f0006058410a802125161ed47b487b71126067c08a86330386095c0d3817b2c2a048c2438cc9024e0e6439181430b2a028c2a2851f00de08bc159803b069a01e40dd84f1000a28ca093c003022a058410a8257001e049c2ca80a32d3a0a54ab48219063607240028074824f003cb4e82570006058410a819f001e05c408a863302f6585409191d522d6038424384df199201bc11781c9087a1cac90a85ab2ad1038e0e181150006058410a802127121c6c00780e304ee4a2c0cf85810f6e1ed48b488931ed2145c28f954124aa049c11d84e7031d049e2ca802125161ed43f180a302d2095c0d582412ad24b441c78183129e07aa071c1c3022a1c6c30b800302c22e9410a40e1815a035e2c1806e801f04540e18161042a09f430b80031fe21edc449863b0b2a1ebc797889b202a0b6c0b8812d01c6003c2c385990b2e08540018ff10f6e09f43fd82810c2e224c31d85950f661eac44d8021202e1c6c38c901505b6067c06b80e105524f54174865f050e197421184b5107a1d3446587e7028a00f4248806881c303840d540e3842a0b6c36386c90572197415480d7033e0386a64828929c22742007c1c302c205c416d82150006045413e8617202a3fc43db87af1e5e04b43fd8281112618ec3da87e30f66008480b87b9011e049c28d951b02ce431417682e9047a0ac441687210042023c0cf81ff001e038c26680e10fa61f9c42787dd0b4a07449e98460801f146c229800f040e1f1c3f4887f028a16940fe84e10252133a0ffc51b001200f402f8505210214dc267416782c2085408a80031fe21ebc0e18617024e114c047851b0fd6546c0b882db04fa40543db8f2f025a1fec14088930c761ed43f187b30f561e8401090170e361c843dc819f084610b4114865905c2094c427879d049e20443f388b90fba0a740048061102a0e1c0b381d080c300240cf851b0d8a141426784e10a6e16940ff80610be90a7628d84530042023c033879b03f6) (ReplayFast.packedGroup 6 0x4a343da87e3033e39a463e8c79227a550c77680570c4e08943d1824681930a447464091800a016473480911dda41347788edd20fe016c6b5819f18fa31e431382470a2e0f7474687a3044a24f43c18e0f006204fa048c0591dba016c6b58e69227a41347784059800a45cc002805901ea04c47518005019a02448878e9e81230014064800300b24a343d780f5011e0244719851f2a364ab475540f59d523b7c002805905b605ec04a8091019a064407a81b91902048c089945f06a5044e00280cd0122016404a80f526ae06e207ac0050226050406680f5012201640cf82db02f60324001928d0f5e1ed47228c811e5e3da428f8123029227640f781fb02c6448446994d101b20e8426f81192d3a046c00882c0829300140488e450a3e3204064800300b206440109295087e0d4c77a84390b021fcc7474123800a03340288f4c822700140668059033e0324001928d137a1eccaff87ab02b24004545837d139e3b1c4f081131dda123c2f691e481eb00140488059033e02540648003064206d407a40cf9dd63b44a8f8ed8818b19cc0024089819e2b0202cc005018a001402c895080f303ac2d54059800a033426380590b060014044811326f601e416d89a5019a0164118907f0322024406480031732357469d8d511ace35c409180930a3e554c012886110ca546c4168d6f08c60b2481490210b2a0044ab64113800a03340488497029101e600280cd012203242438079133d022600280cd221e001402c80cd209a01640c581670c2e4dec048808908a212d40c78d3f1aea044c6c1418f800a0224066819100b2062c2ec824502cd022600280590316059c9bd8091019234e46b180891abd062e00280cd276e0fe20b3d37b1add016602c8005012203340c58055276e4dec23380c9000634ec6b78d670126149430b816683174dec6ae818b26f6359a0c5c00526f6062c0498549019a024415e81e11e9a03046b780512996078ca2f8d4a83174dec0488d3a8113147c0498089000505c693185912cee091a0b6c33d242105a6002852b03ae492c20e8fa2827358ac09c87730ede2c6209ccb1b0eea2d22087c021057d0356020847281573a5c0ce8d748123001406a80910b82001404880d5019a04e4055816103220b6c5b18c81087e3b7c064800300424a343d987ab057a443c1838ec7046e3d4a055c005019a058409c819105b62d8c06a8091190210fc08790091dd9024600282db16c604e404880cd02c2043c0c880c90006031415e95b52d3a05a40b6817104fe4dc43da8f6926ee31c40558edc82e30b6c5b18d6b173202aa0b6c2db16c631d40558ee482d300140648003019a06440b08139018a0af488782db2b6a5a740b484c70af22d8c087816d173210fc124830682db0684010818a82d3001416d8b630192000c6388ec11ace10fc246827f22962dea0b3c005017e0aa405e81bd11ba12e4404886f0fd616e427d87af090a4a346ae4161800a01440e980bc8273001404880cd025b1614263412b8a5e0f92087c005019a0b140ea80c081ab45cc00240af8c0e4a4a056c0d5000a02b424380c71a52032c0018e0b251a1ebc41a80af092e381409582dd021e034a095c0050196000c05680af018e34a4705928d092e38143d7808f1bce04b428f8e112a36095470940ada6ba001470580c71a5202b40668def1c2a44f40968e10821f55d470940d581aa049c47440d5821e0352057c0051c16049c694819f17b22f742438e0f015e000c065804920fe57dc0948dfd025624e48f289cf02aa17b41be89e0815f00147078e0b024e34a40cf848700ba37f4a28849f23ce119c70881391bde0584057820a82c346740024139800a033481481be825b00140658153000603340938157036a04b40b08267027200140658003019a049c7058d291bde008494587b30f56059c70790d5015d059e5ee89f882c3001425f80cb02a6055c0da81611c1638542c08ab482c3001406580030273051c51c412d800a032c0a98003019a049c0ab81b526ba13c40968139028e16ccb138a31027e3a8c145845d1dba16c451b413f89e2000c09f8ead0b020452096c00526ba032c00180cd024e055c0da8e0b1a5237f409680050b2a00a494587b50fc61ecc3d584f11bce37bc70a851f085e16042f383dd152a24dc0de8df50f22117415184052b6504b6002802925161ecc416812702ae06d48b591e523aa121c09680030152123c7028e0f2736384c0b080cd2c4e010c70885b115790586002814984c2596a0a1d4d90009049e00280c720d2049c002413f89ce04e60018153028e28ca096c00500624df2094c0050242049e10d8205036d048e5cc8b9506a5048606a81b4821f0014063821a81eb001406480cd23ed02b616e80ad01a70014295824703ae15c42bb826b0b06492c84640ad815a034c002805507a25792069c0050a56075c06940ada6ba0014070852b048e4bf40a98003098215e405680f51c16051c52740f58122043a056c091000615e408a84f1091603d4acf80ad1cbd03d604880030af203d408a410f800604542788153015a589c47c8a56815b000c0a980ad021e295a08acdfd1d46396405a8eac81eb0014278935f02a6000c16e80910a56075c8188e9d01ea589c22e80ad021e3b8402182ff14b60f9c7ec410fa102139c2178e1481eb054c0488a57015b)) (q (ReplayFast.packedGroup 6 0x16540cf81e915e60c6c195969d057a1c8c1e183c5070207ec12f819503ad0d5e19381da838b0c9c0e281da86a34a343da8f690f5e023c04583ff285907160e181c503be2d8c07d41c5834a0714199805d03c2002c24f808b06874d740f141c583c20ccc1a1823706a207142458a1906e209dc2ca944286a30d0c0f0823706664a343d987ab2a8e070a1a7d28d03490d36313964e868709fc0f083330616070c0d2848b251a067c3d9946b23ca1eac2ca8a8b028a0cec1ed969c8677067c94687b51ed218143d788350082122c226889f0d2a11bc2c385a6866b1aa402084b308e211bc3f585870a4613aa199c0c703150ca61da940b01810c9e0d281c3248e0782108c49704210c7e24b9643048a161427d85530e86189c18241118e8a0442189c427126a240c203430f837606e401b846a860f163c54941159fe23dd4a5b4059815a3832003c05902290016003800481e703cc0024305800a01641d64303a96a001217dc34f00090a0e1418004846708cc0024205840a001203dc07b000903ee07d800481bb037400242f7aad60012172c3a300090b7e02c8fd285b7016484342d992ee001216bcfbf00090b4e4b3800485a31c1400242cf86520012166c32700090b2ea6b80048593016447c42c789620012162c73100090b0635a8004857b01642b742bba0a2001215cc05907790adea728004856b583c00242b3901e0012158d0b500090abe02c8a6e855b4fa4002429b80b25a5a14cd20b00090a5694a800485233a74002428780b22ea213fc0591cdd09ae2b8800484cf0164b134265abbe0012131d5e500090986afb800484bf5574002425785f6001212ad07f000909465bb8004849721dc0024249a4360012122ca9700090906630800484773174002423180b253e2117d00b000908ae8748004845351440024225983a001210dcf8100090856817800484274a940024211a7360012105d3d10009081e02c93de83ff234400241f9a17600120f9d0cd000907b6824800483d701647cc40c38186001205cc0b90009014e029800480a3014400241e980b239aa0f3c0591ce1078e02c8e6683c3016472c41df80b230620eec0591ce9076e02c8dee83af016471341d5859600120e9c2d30009074602c8446839f016422441cb80b239ca0e4c2cf0009071602c8e608387016472f41c180b20992065c0cb0009012602480048183030400240bd817a001205fc0bf000906fe0eb80048367077400241b183a600120d5c1db000902de05b8004817702ec00240c7818e001202ac0550009069e02c8e6c834b0164732419d8be650920c8d4e11d0d04267248ee3021235c20c7d0bf0009062e02c8d4482f70164223839d147d059e002953d14fe17620b1c00500a608ac05f40c980b2002c6a28d670192352a0acc05906760d1c224414ba0e600120a4c0050e3a052c060413f9396271c2ef89c882630d441a581e28247439400241138756051c46c8e0c81eb40f400240cd886603343b787690eea2c8a066c0cd0eda1dcc5a740cd963e1d9459040c980ba266c0d08427073240dc54e8b0b037215f44d38d6881632e645ca9688812301647c980031a8a305460c80211cca4a343db87b511263da404896891cd5024602c80051cae06742b783b726ee4e247378e6729b239b202bc00504fa48c43da87e30f6e1fec44987af089e023c25c82630096187c3f585990b3a259c29084270765002e76e805b1ad60244772800b1c1e59a4753400b80b239a402d8d6b1dba002c776827d27b61ed43f187af1e5e024477288d909be15f428c88e31d1a52cc01b832b11ea390a005c05b1ad63b7400580911dca067c42d81de80170164048800b0b0a016c6b58e6904f2071c746400b80b2001402b8eef1dba0244772857d0a3239a402d8d6b18f631dc0058eed1e32000c42d88d28017001425c819f011e09f430b804b04964f6c390871901961ebc3d987b90006547c3d580b10086115400584530425015e26080591dba0244772857d0a32016c6b5819f1cd231ec63b848700ae06f40668ef101923bb413e88d927b6077c56386a50f5e1ecc3da87130e32212441687e3040610843ca87430ab2155c25981250996140c42c886d1d4e166449840c980b2001402b81bd1dba0244772857d00b635ac0cf8e6906263c640018021251a10243da87e30d3a0322066c059000a015c048805b1ad63b747348761227a3bb431084c70e3a437a02bc0051dba016c6b5907b0006024477285190afa234c389805700b2001483d8c7d18f2345c9b382df06e60dec3cc81391de1015e02c80051dba016c6b5907b00064a343da8f690fc6121c32980911dca15f40cf8e6909a2070472180f5019a1134aa18e8d0282530402b40f5800a01640488ee50382390c76e805b1ad641ec001928d0f661eac08784df0afa31f4036902521e2050402b81ef00723b1401b94c101d22b6c16b81b3072e0472066c05901223b940e281cb00b635ac76e85190afa234c63d8c771cd208f411c8807102222bc46786df25462ce459a8ba927ea2c2c1ab8afe812300140668ef129b20164002805b1ad602440658003004239a477781131dda3b749c48e8d04fa03d414494e102a6015c5214113819a3bc40e38a0481eb03347788edd00b635ac0cf859526ba121c8f28ea6819b01640028edd00b635ac04880cb0006) (q (ReplayFast.packedGroup 6 0x2e641a98249082e35a413694ad0512352a037c08700162e545cc82a900de063c02881d500022e545cc80bd04ae44cc11581b507960ea2037c487003635b46b38d510316096c0b3859500de352ca9795051a51059e24b8d5d096a006c6b686170316121c6a88001004a359c23190f5106209dc13d88931136352caa0863921ee01346b887130e86180ca714087890e35440008025003635b46b38b950bba166c0e282fb1ede22241148cd91a9620c441485b9017a02fc130822f0512224c797818d037a07546b7957d2a82528c3898d71064610ec1fa83f1294206141c091211a75000600d8d6d1ace35440c58b95173201240658031016202f4070800b03a607541aa8d6f04b20004043802b1ab9038601880cb04ba0cc404340b18092032c05f401b86c22e6405880490196006c0188351017a059c2c980e10b6a067698e8627003a1fbc12340e186b60b42058c0b1054635445ca8b99033a038424381db091616c49b2864b1aba0d8c39a91bd0a0e09120cec0b10546359c6a88b9517321ccc4b486510c9a002c04688550b6a46f40e284c51a5203ac4f4822904e103866a880b11ace35c40ce836301c234ec3e794391a510d8e6b883611ade02c45ca8b991ad21c243a28631263a088c9c889f507fa13c42d98157155506761b08d6f1aa200946b38b95173216541658463033a07144148d5d111221242dc818d09f60d946b4851906c50d961f386fe86c712e42bd8b7286c308cc058435f809200bc05e80bf06af021cb2b800286a3032c01584c481c3529407040b9892e098c2e385cd048a08446a88b951732054c69480b91ad245bc6b3433b892e098c2e385cd0b7209141088d6f172a2e6444b833b017a084c09d82a9059e594c2838d688677032c0e083cb00ba16cc2788a568383125c131821102a70a244bd405d80ba054a042c05d0381000e0428002810f021c00140838106000a0a7c14f0005096612c800281030204001425d84ba000a198c49d000500b60168002805f00bc00140cb8196000a018c031000501260248002864f067c1a8410dace60432094c49902510c4e1cc831285cb513c40141bb85ca06ea0cec1c503390a2e145814c860f43140a643059ef20532181c37f0299039e07480e681e703cc38442fb86be0532179c6d705dd0b6e86d814c85af07148ad42cd838a3d4a0b4c1691f950b2e03986428587031c826423fa85e05320d5c1ab22d9089e86a814c810b012404240878092021a041c0490105006ea2a801a84470724a0941ff8476319a0f5c0c7014d071611f814c831b015424240d9847630da064c23b18b502e6283850b059d024e07a83c903d9013e0638d3b031a147c049808d1aa2113c19980cb0006352c0dc8427017235b413d804f1ade0b0ca8c8a9d046e12d416d8d5d092e0cc2046c0c71aa20ccc06580030016076c42a8d29019203640748d3b03d62154694823f004a53842ca837108c63574418882910661fec797808d26f20c0c86d40c9818e354406580030016215469480c9038a06140d093ff260d07160638d510196000c0ed800b10aa34a40648333038a53040f5cd4b06be02e46b641c590aa34a40128d3b0a3e208c26f846122ea4b4c414883300123cbc046937903e2436a064c0cb00060ccc005823f018e35440ed8025028258b40f5806d0f5220ac7b784631ada16541ed82db019102e60638b951aa22e6406580030c4e091c50f800b10aa34a498e9111006e27d438680b91132306a0e1c373039d05e619083cb04fa229447b4171811601540b8817927f2069a0bcc14d001505c60a6800b0116125c2608245150a022c24b8187048a13ec2608091018e08ec5b1858503c6062c25c8519251a1ebc31388492c7a0c120a6c14d0122031c0c5819f0349053604880c70316078424791e703d2078424791e50b2a022c11d805516c60b340f0848f04ce51aa094c4970426075417d40cd8116098c24b800a8123131c0458129012203342c240918122022c262821303fe0154a3e931d0abe15a40bc817082530244045823b16c6071cb4440918116523c04582d7012103965238a530ed62942066c0cd03fe580c99b40cd842607fc02a8665090a158c263409180ba02440e180e5006e022c12a821303aa0154130823b00ba2d8c14494e129d24004b1d84f3029a0a2411d821303aa07fc5b1824900aa04a4a7094e912f60d9c1b98485269215b40668307171103363c980cd04fd070e045821303fe06f402a81e10386076c0e28037003a0b2c7fe817182e212120e2c1c50349076e247800a838b07840ed8c0f03ad070e0458055052e039602e84f10592054c13389c4811703947c9808a81cf005c07382c081e7011407941958aba159417980c08117062c1ab81c3064e022c0d281e10616070c245808f01ca0654b4e81a9246251ac8f287af0f661ed42ca87ab1ed22a2c0a2833b04fe41340f1943b16b650b20cac1c303c2122c946819f0f6647943d585952a8e08dc1ed40e5864e0ccc0e283570386022e0d2804103c2122c0478025089e4a340cf87af0f661ed4420946b23ca20d442487ab1ed21384272954715160d940a28195096615f4045942d28760ec434a85890c6a1bd433c822710f6088c42388110e921e6ca8980e4832b078494687b30f562a2caa3848b033e47940f18237251a1ed47b487b7103a) (ReplayFast.packedGroup 6 0xf345014005800a1cf407ac94917d100160c2931d04e604ac9c8915522ba066455780048113021c0798091085e09dc15d87610112074439e817b13b24c740b98272811303cc048808924621edc3fd808704ee10bc3b0863101ea4c74136873705521adc35d954d05d5022604380f3012209e4217827d01123a04759853b263a0fdc07ac3d9079a2762044c08701e6024413e87130b02234c28b808881e7021c13b8713009202f40de80f303c209f407a8581033e179c3f0904512aa55542a185470a2e03fc5f98251189103fe00f8049017a00c4058825d04e6063c0a785be81eb003407a8eb481e7021c079827701ea0552079c049017a06f438987610b02067c0799483033e012405e81bd0fc63da4aaa907d0a8e137c27380830282080415c81d729660162041c049017a00c400f80830492058c0ef822b03ad03ce0cf80ff246103b68758272811309cc754408793e61d840438089051e03b407981af05421cec357874a835f03b43b080f3077103b63b0812c8113021c4f9876101da022409641498ec20ae2044c01f0ec2095406e81b91a6a05240fb80b1005e0a440d7873d029e063c3678088835f012405e876101e609cc2af86fa82931d840bd809081bb07cc06e81ba81db021c4f981af01da052404390d7012105263b08049016202f413082910292159409c81d31f4505263b0829102922c3a148c02f003e1b34197833106bd052602480bd005e1d841f683e902921bec2af82910161081e33d86850e6d052635783890dcd03b60d781490ec216143c382070d5e0e248d58f5107da0f5c19e811b01da0b0426a84ee82931d840a441af835e1d8414a81bb07aa07b41944295835e1d840a481f783e6055c27889d913b610bc13341af89e21d840d783ed07d207dc2c2854903e601640ab8af113b22794a31876b13c107de3b0829504ce10bc3c389d914020e240fb89c0852b13c450a89ff0eda283a0d7c761035e1614103c2071412281c3b28a00840f081c51587731439081e3b3876d143506be0dd81f302ae27944ec876713c5021e4f9876103a2070c1f18377032a021c3b085852cea23f2043c76113e606540e1837703a20f8c10381f3139a021c0938156810f1d844f98207035e070c1ba81f3052a0a6c1578086865f1bbc1be837b01050cb60c28444832b0524079c0f3032a131a05ac58101690c6602a81171f624cb218bc33f0696073a036c06d0ef61dcc3b68b4c80db1dec58e8765163501ae035806d00821bc218ac61700ad0bee356921285a309f4862429388de186c275416d828e016209ac1d30c5a0adc168413185262a2c7654119806e046400e80eb052e04c4061832f02da046a098c037052e0074061813102690b4616880c285ab171c131416d82da04ba0c4c0c7001d05960c481648233005c00880512b862d0c08c42d1a9aa091a148c269048d09ee1c691c484e327bc4df81fb13d9099602480bd05820976018835a849300c40c5412f825e2d0a117c185045b479475641a18016123c0d04229865a5a8210ec12f02cd070e14a81ce835f0a540e1419b80e6003a0aac00d1dc1048602c951f1c2503f602d800e80730b9c81282a9007202fa07bca1f0015039611b955a812f1d2c25f80e4803f04840aa8337003e032c1a28b43018e03dc0c28a770632003c01080970f6620b461d913b04ca0a4407e412182aa007c06380f7030a121c007946b1875007e07b818514ee055400f84c5090e30ec636802528d61184007882f00f63da42bc81210a82309c28f81af17f1048618b89fd062a27ec1cd83a713fe284c3c581c0803f055407b804905aa007c016802f0242003c63682bf18e505560aa819b009200bc16a419b82aa29dc19b8345062a0c6401b8b43023905566068c3a81ef0c6418a8345066e29dc10e80f7018e032c5ec8337068a0c6418a8a77043a055461d8c0d001e065cae48a3281ef0cdc1a28319062a29dc10e815504522f6407b8c0d0336310a07bc9fb01ee2712114c337068a0c6418a8a77043a05544ed8af1181a2f3a10ec11b023e2d0c017405380a6075405f421782c602120e0c3370682073a0d0c48d1d3d053e0a7818b84b2020a0bbd0990c0e4aca099c13302cf0df45a141178bfe045a051caf901462c0a08bc22d06f60212000c27704fa07ac0004101897e1bea078d43517d1030602480cb017a02c401880e1043a0d9c10b8269003a03c40bb8246805700ac12240b986ba191410c4087806e046c08b86e70d7a0402027c3751685003e0c58d67003635b403780871a9609ec0d0800f1ade185c8639013112235a440d83cf0702013c046c1bf1285003e6b380871a96068400d8d6d031607b4007838105ba0f3c6b4881d10d24dda043cd671aa20004012808724a234a40468d5d008202e43d4951700d502e60008d511ace021c9288d29004a1c2a046c00100de35446b3808724a234a40e0808c810f01bc6b3808d0002006c6b68d510916357402a833b208a02e2037c0011aa201bc0ed848b291e3572037ca0d003635b46b3818b00de35bc0e982b70182352c00781bd05ba52b46b4406f810e002c24b8d5d090e006c6b68d671aa2062c30b84b500de02fc060805100a6059c19c825b045234a4a9788130a2a352a114cd510002009400d8d6d03162e64a74824b2a1a352a0b3c1bd003635b46b3818b172a)))) (q (q (ReplayFast.packedGroup 6 0x3f1c0e88211092e3f2c30994c3046e100c74d406d80ee001c3b080190e7a0a848ae8fc7000a074406581e1011601b40f3805505e6125c050811103b901f60228005251a032a03bc0190ec2001c502873c809b177400c8761000e1a2c00280cb038a07441508fc70e761abc03b804d02022c4c56e87111e2a3f6c0a882ef00aa04aa03bc0070291013600c80070ec20a8439d86af1f8e07442f58b02808b06240024013830a34d40cc8037211d001e144804500321d8400386bb0125001e04f8089008a006400287612566538431882b7054a087c00980a1000e01f496494c9071e12bc05d8182800f041c044800500321d840228631054a027c95982b70142040410f801329c2031c065801f043201dc1038549016615e402e8059001e051c003809703b6013412688d5035603fa059c2b500f9028600c87611f9608547d1409f808a00643b086b7012718c439b4089808a01dc3b08019040e2cdc1ef83e3003e0564157808901260b3c5494093a566086414f80c28113001400c83cd07c602ec136404580321e2415180190e6a1cb403980050ec2022436985b10c96188c022880111aa12fc0808169012605dca1c83eb0f09011611d804481130224151807300321d8413980a102fe2d0400c8517013e0014065806d003e1c4c08086fb0af202cc16588d3085e324c77f87a329863be2059c6fb0af2006438980b310ba51b4247848d04c6353c4698ea08167071443e40a184e612bca39409f800a032c00f80190ec21b3c7e58fa30126023449193b081130a8c00c876105de18847af801f26221e8c0e6878d0b0a0b1448e407d800a031c0da81571531011600f8497008a590a03bc0190ec219fa036c14d02e2072a027c1d92a8d011616a8245153e1a5a00cc761008a0c5c0ac81d100320dcc15781c101fd01160278045069a01b2027c005019601dc045842f013e013a036c06d000a032c03b808b085e013c06380b7206e042a036c005019601dc045842f009e011400c82370ec201b494680b50f6e1ecc3fd87ab00fa551c05980891c0e0bb41758277055209b4a70924b1faa2c3a044c0b3000a032c02280190ec202840448b0e816701f403b804f003208dc1b4800501964a343d987ab2a8e022c0368ec680fb0014065801900fa01dc045823700da3aa4050c76100323f54b00804481130224110808c80fb001406580770116006411b806d008a1d84587807d011202341108ea880fb001406580770116006411b806d06d23aa2027c04f00ef001406580190ec2015403b8b0f01260b1c03e81950271024e3848215011101de08b84f904c5013e00280cb00321d84045842f009e01dc27c80050196022c217804f160501de81b8138809f0014065808b003208dc063804f00da01dc0b9408d868e0ce40424077869a0112036c27d0229013e48f8d52808b1d8415c8005008a031c69a81b91539011602781070089013e0228019000a1d8406580c7097e023416e924b01a62c3c08b92b5026646ac1318137061e0bda022c045056a00143b080c701f20232022c06d003200143b080cb0272011430484c0808b0dec7f980850cfa0d1c3ae401981a200640278b0f000a1d8403b8585097e15740ca804502f60bbc0459633068e200c0d080a280ef006409c804f820a024c002804f097e006415a876103a253a403b404f812603443b082af0032215c02780b30141024e3b084130126074203bc005018e055c0da8076832b12fc2b082448127024c04441058ec20744049810482cf113c41a8021011e122c93e83352275052e94687b3105a043c01084e1064e02a2082c7610ebe00642c296750ea902ce03280b281a3032c00240b79ab2122c6b24087833e041200cc0050ec2032c06380b723560064b3a80d10296059c0ca8159055e0ddc0438405009e103437595e70186086c87186810d321ac400b80110a1a176c08e827504da0c24257832d15022aec5568ab314e22ae45448ab1154e1bcc2658657061906563b08019029602dc03641678ec20064068814b2356001406582b10632242a0a5c35903da4af2068c019016e1d84068871d00d903461bb82de803302dc3b0819501a201b40d9876100320bbc0a540d18ec2001405b80c70196059c0d780890ec2065431681d305ba07b41598f2306fa09bc1ea80d0835f1d8405b819500d9059e0ca833903920b64af380c3002e00440b34195855e0ddc143808705be1bac2ba82d91009052e3b0808900d903fe144820a816f1d8405b8f7f0dde3e340ca40b78ec206bc2c281bb010e05ec05b837d01fd02de00287610b0a12fc0d781bb02f6052c307801f016e1bacb4a81d505ca142c12241bba35607240d9932d018506be3b086b1289a1baca7681958b0a0ce407f817b811218b417e412b858e006406140ff800a01b425f80cb01fe04ac3b38b2d055629820b9cecd09163aca0b3c08b06720d248d581670dd604743408511001e09ac9f781b50e5104ae52f8b2b00ca2baa07fc005019603ce0799036816f1d8400280870196007c3668299016e0bd410e8005097e032c04580a3085e03ce526806515b9022603e80450eb5021e1bb81ce806700cc0f54005800a1d840ca83b90ec206540438377000a1dfa043c76103850016002808704ee0aec0074005810e03cc048842f04fa09dc15d8761011200140bd8e4d263a) (ReplayFast.packedGroup 6 0xfe01e800905720cac00f8421294a03a40d694c1296616141928a8f2ce61cd435c8701048e06c405c96a1098d00f600482b91292002415c832b2b5600f40078029810e0014771800500524a2c0cf87b31dea3b2c41691f1004e0384005403d80120ae401e803f031900f600482b92b5601741318497007a003c0028263090e0cac01b94e129d21654b1d813d2d4208bc08d403d800a0174131803d092e121c11d805500120ae419595ab04fe007c21080bf017a04ec1608129001e0a24a7094e904ae1654b1d8379023609c40c2827d23ca3af202ec009057200fe0a9803d856e0ae2013c021009e03940544013804e004a015c28b060639344a48d08804f285c05d8ace80272bec1708ae28013016c0098027084213c402e803d0a92160c056816d001e065c00480d7146606fc0da40098012016c01e800f002602b493e80270b0600ac00f842104ce139c2138e891d82125c16a824504c6141c28585cd122500f600984f100120094015805b001e00f401f826705fe09f404c87b30f56018454580471c1631bc76d8c6b1d82065c10883151dc1011e133827d004a02643d987ab00c22a2c3d7808f089e139c023812080c309f401280990f5e023c2278147075605b45ed8bd70242052c023c2111c0900fe01f82c9064209f4089403f80ba295a01ec0090056004c013803d02e2109c01f81c71be900feb3489691d1500f60138023084e0692011c1c71d110026004802703c2109c03b40098026009c015806103c209f4010809901260024108849704c63a8c2e682450f5e023c02d823508420174755804b0e2623bc036951f1d49002601e81e100c209f4009802101321ecc3d5809300b608d4216842708461f3401585dd00ea00fc0048069008e37ec06d87bb004612443569405107d011e01e81e100c209f4009802101321ecc3d5809300b608d4216842708461f3401585dd00ea00fc0048069090e009c6fe804700c500f66fe8ea3187a004c0f0806104fa008404c87b30f561ed4049805b046a10b421384230f9a00ac2ee8075007e002403482390112121c3d780270fa600f4031d35d1d4900f67b4808f021e15f4a16807d09d200b430c886c8013078411c80750012010401e80631d4237ec61a8807249e1eec3ff84e9063900fe127806b007e019a049c8f7002500fe020803f011330d4403820e80c3016c6a8402b80b6003c009800b00560784213805b046a009c010806101124a2c3d987ab059a3a7a044c021038a3a047508041047e123416b8eb303ca10dc75a40618026008400581c5005607842118427085a016c11a80611bfe3104622814721161ecc3d587cd00ce00249a187bb05f6008a030c02b03c2109c013806100ef3aa40e38e7e80c3004c015805b046a008494587b30f9a01d461e806080eb51a45e640618056078413e800b00260c14154821b037a0714010928b0f661eac127846700b608d403089ab084610b401f80e280c3001413e8305038a008494587b30f56093c3da87e30f6e1e843fd87b90f5e023c211842d0096185c02182810e421c642cb8253100e21b4427879d115e114c28d829d2a3e1fac32c8060805b1c64785402b8016016c0098027029a109c015802d00ea051c0e38d2280eb00b4247802505b61ea4415807524a2118c69185950a2501d60e38d4c805b123c1e583031aee4944698402b8026123c0a6805b005603c40bc828a8057004c0a6842700b6009c01581c7033100ae247828b23ca16540a38074802700ac016801280eb144c6fa402b8196009c01581c7048500ae065807501c209940188049017a02c40e98053003a05ac0ba8ffd005617644ef8421033257cc0fa92c9051218bc1f7863d041a0c8c9fa9499027d01d6065904d004d001e0028d7b175634cc0658049017a02c400f8eeb24ae121c0034027804e01dc15c4027800a009c775809500ea012406580bd04a206f402c8005021101d6002808704fe009c02b92e70f661f343d5819f0052108c213842d00b2139c0a3807500460b8c9304075800a09fc97387b30f9a1eac0cf802928d2139c7f08147004601d400480db0d56019c18e82390ffe32244034057800a3b8a013c005010e09fc15c802701123c0c70c8c971936065c15b8f05001a185c0a3927d00ae3b42044c0052cd23852013c005010e00a413f82b90c660c2c049966925ce15f428c82bf17e21ebc3da83f309ca3da411980891c461bd430e8027117e0a12049c2b9000a386480387af1e5e49349c88e5081130014047844f22de48947114087800a3ab203ec51909c6037c0814077840a003a036c01f0b06142c3ab402d819600b49b9404d9212002a022c01f003300bc024814f04ad004e065802d014a06dc0658049017a02c401680a7014a09a40b78246800f00c41ab40058ec2001c15c8045012a00643b080070e7a001406581d105423ed403b804d02e201f43db881d00263a2c0d4827908520e0404383dd037a145c12391930749004e026807d0f6a3da402280190ec2001c150915d1f6a0254389801320ad013603b8edb00ee0064003876105421cec3578fc7000a0744345804d011201b47e5810111a901b63b080770505013603680070032011400280cb009a02543898e97015609e420387b7103a212c1e0857f070207b477f4089808a01b403b8019000e1d84150873b0d5e)) (q (ReplayFast.packedGroup 6 0x4c00c827d01f9006601d849704c61734122823b0012004c02b80611fe2067c3db87fb007a0144049823700ca0aa40a0821b037a01d42be816d154a2bd4035809507c208c4208801880c3003c02bc0c7291d00ee01180fc8013016c007803b001205340e5403b8012008e00980a1001500260d2800900463b02004c21100ae016c0098ee1001e09f40098617092e098c2e682451fe2010c5d287b70b2a1c4c3fd803d00a208dc154803b043604bc03e841f082200243ca40239d46008c76d805b001e119c24580130046022c0128ff104fa49f498987af0f661e7c35488350f562a2c056814500c2482418d832b17be3a241128ee101120e040f6402380b63a8c233808b0916004c259804118d6003c7f8827d24fa4c4c3d787b30f3e1aa441a882d0b320a4c0b340138026008c0cd401f803e03fa004c00901e5028600482d0800b0014098409f803e046204ec01f06ad026600280ce812f00147754095803e0432049c00905a5023600f9132811300241df40858012420203fc00504fd01f600f94a280f3007c0c7407780120f0203ac009040501c600483c480df0014656406d800a3a4a035c009160501a6004897080cf0014782406380122a8202ec00903f901560028ebe80a30024174403d80120bb2019c0051ae100ae0028baa8047004c01580331d46090450f801f034a008c3d9882d0f5600840ed800b08c60b6c2ca89f5075500ce00f800500560084009803325ce1ecc41680c9007a3b2c02881db24a2118c0778e1480a3125cb218051048900f60198013007a01540e280f6807b00ac0098171019200f202ac00902e2430c97340338012004c015817101b23a7c94687af109200cc0058307000a3ab401ec279038e019a019c005003e3ab424b821126ba061c7558ea50972146418f402b802600ac94687b30f56089c07b402b803e119c04580131d4631c493e8e0b00461ecc3d5822701f6002a011c0051dc6101c01140139dbe001400480fd0026119c0458ea90082113c010808f009e4b9c11b8239047a1ebc3d9883502be1eac4168a8b054e44ec054832109f61b2c0928ef50b2a2bcc0a5819f13720c6c1958ee70db63a3c2c1885f077e09ac40883831c89004e7638005002607fc07e8ea90056121c0ed8263048a3b7c77a85cd006600e4773810f05fe11740344039803e142c03f805c8067002474781e901fa24d47548edf25ce1ed43f187b70ff6067c2438055006606f406182a9062601940c39080806700240fe806505d900ae004802b03d203f449a80211a1202743da87e31d1e002c24b80330552086c0de8187040500ce00480fd124207a2015c02b1d5203f48f2898b28d500ae07e80f51c99004e00481ff01fa3aa4183801300660a2c0158be88067053413c848f012a018c0bc401986d60fea009c0051de900260048013006600e4213801f0162077c00c4039801200cc009806b0162007c6158018806701ac0098009012201b401c803d00de00cc007893513e501be26280af04e500f60b18217011a0aec01b833f06da0de410f83fb2c76134c1394039802601b40358091084e00e450f8009002601ac048842700da00f421086dd00b600e41048277003e003c12d806f1cfe0184743406f80aa095c109403984ee08dc02d828d1d1e00e4037406d802627a4009806b0122109c73f806b002602442138e8900d6004c048842700ea016c007807113e6067c4ef8c2b184a30a40dc806d01ba052c7454075838a002a01cc0911fe21edc3d987fb0f560b9c01c82a904260682038c09105c627a2035c013007a002400f8037038e53840358049016203840a782570cf622ea035c00929d253844a482b702a6004c029803d038e56ac0358607098901ae009803d00121084042963b06f2208c00b80e7017a160c0358cd9031a15b4957406b8026098c0d08a0b138501862458a1901ca470a009c0c7019600f4007808f002607840a6808b034a0d3c227800b092e05c43d7821103d2069ca8f83428027032c063800f007a002421380131cfe071ca7082b71d5216540218eaa8027002406580c7001e109c030803d003e004c0318071038a002c035806d884e00f4004801f08423a1c7448211092e067c01b8e9104c609142e680fb06223a3c17c806c80e3031c0078009007a032c21380610026018c00f80711d0e3a240cf807503b601349e44075818e007c24b8263048a00dc02a8297062204f40dc82d921de29d2038c0c7001e002401e80cb084e01840098063003e01ae01b832b29c253a431889490b2a08a49f88d3700e201e40ed406384fa018c2ca806700d3071c7638edf056e054c0cf933b04c5019e00f93c880c7007ca7089f51d1d004e063800f084e032c0048013009e0bc4aa78e888027032c24580c7001e108411b82e326421ecc3d58a8b03f607bc00984bf014602ec5664061819231c461f8c2b0916067c027832b01ca479202ec49704c6173412282d5003e141c80f806c807b00fc01e40519e6209ca01fc005191500f615c803d054600241958037003e108401f80612bb61c34139822313ea53a4156805d0b5a16d42e5819d023a01449f14061800a00fc01e800905720cac01b95ab003e0a8413994e10b2a4e343d180eb0b0a047c2608185090e08b4007403f807a002401f805d803e09cc3d189f4807f3e2401f80ed0079) (q (ReplayFast.packedGroup 5 0x660078011002607ac09682690d2201ea00bc1bd0025005615480108027002400780bc80230014058400f800a032a004c049000b0064045801301fa3fc43d9801100121eac00780048023003c04340098022005400c808b002603f47f887b7103a224c3d7827d011e18cc02d800f00125904036873d25f601a40d4946500c601dc0dc838104be07b404b809900aa01bc0a54015801e0744008c00f01fa0cac00c80130c6600a2007c00f01fa0064011808a801f0064045800900260094091800f1fe21ed43f1819f005a00d406281d30c5a07e400a810f0afa137c023808500ea05040de82b10566005c0088fec802b006404580131fe21ecc416802100123b0c0c0804f227602a402c823709be1654013826f0496005404f403582860092016c025005a050c752402d8032022c0098123001e3fc43da8f6900124ddc15b8e7e804b009402d80190116004c004802d001e023c7f887af006e113c2458034805b003c00c808b00263fc43d7808f001200b401bceab1d3e068c752402d8032022c009827d0012113c98991c309c200d40cf802c806b006404580131fe21ebc04780091d92547c761402d80120104420802d1dd23214193402d8032022c0098ff10f6e224c004861706024bea012c0190116004c00485490586160c012826b260a003c0478ff104fa067c3db87af1126018411b8239047a00e401a92512626470c02c85950b3200b476490c7006e4074743402d8d96023c00c808b00263fc43d780390f6a3da43d987ab1e5e00240208a8b10820514a9285a710be1c6428e802d1022012c0f88e47070a059201cc019002600247198eab17423a7a012c01901161524004801309f6009401d800f1fe209f47558e9f0f6e05f43fd808500ca00f2012c4fb0032022c0098009004a00d42458057001e3b2495a827d00864e2422e89111d0d00d600c808b0012004c928800f00b23fc413e819f262600e43db879f09ca138440e859500c2017c29b804b1d9200d418d832b00e23a4202fc0190116004c7f887b51ed21ebc41a85870d9200240cf808f004a113c042802d00be057c421887b110a2f7c2e140618032022c0098ff10f6e1fec13e803c8073002492880190116004c7f8827d00b21edc3d7879f112620d42ca8039275e431c0c840578032022c00984870916003c7648ff104fa010c3db85950ff6184c11b803c8077003c00c808b00263fc475595b11d3d00e600c8eab1d92122c06a40198026002411d801903c201fc0a6844f0076023c97387af0016033424b82110b9a09140d386172a3e078c01c90152d3900ee00c83330121006600980190fc21ec47f880fc8033) (ReplayFast.packedGroup 4 0xa003c0188003000e00040c540078022003403c4001801e004400480010026001c002800d000600c413d808d06de005404e80810181000e07e800b000a003c00a80031986005c13e8082802f001c6404003801e001407e8007006200546618003090e038461f8c71033e30140268bea802b002414b8000801b0004007816080170574000c00501c2003c00880050026005c00380fd002a002c018800119023b7c72281e91d5202740c984872462479460787b70b2a38443fd89b900a1000607e800f002600240028031001a09dc15e800100a609740ef801f003a09643b8400d81fa003c0088005002600c4006859b27e234dc243848901920272006c00f0022001407e80171d4630fc719851f114e01146fe400780e6006c00381a5001e005c00381e1098e15e400c4007801e005c2638579000e003400cc19f25ce3eec03a400d800a05540048134800f3a8c00b8007001e131c2bc819f00ea1f843d8809b200e09e40e3800f0022001461080451be5001e0078011000a001c01f8044800f004400b8005001e001c0e9800d010e00c40cf92e70f661ed441687e300ea01742be814100b2056c0014007800e003c0088005005e00640158044800f0014043802100b6001a010c12700650036002800d00cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34074 : (runProg 6 (evenMask 217) (s34074,get4 s34074 0) p34074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h56 h80 h82 h85 h98 h102 h103 h104 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z800 16),(R Z4852 u8 8),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u27 Z1564 27),(R Z6270 u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2683,(R Z7253 u98 98),Z2683,Z2683⟩⟩,⟨⟨Z187,Z3784,Z187,Z187⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5108,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R Z1813 u103 103),(R (R Z6644 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2933 121),(R (R Z7691 u98 98) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z481,Z4144,Z481,Z481⟩,⟨Z1248,(R (R Z5676 u56 56) u120 120),Z1248,Z1248⟩,⟨(R Z2193 u44 44),(R (R Z6866 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3136 121),(R Z7840 u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4588,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,Z6028,Z1447,Z1447⟩,⟨(R u16 Z2451 16),Z7030,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R (R (R Z4894 u8 8) u56 56) u120 120),Z936,Z936⟩,⟨Z1606,(R Z6496 u98 98),Z1606,Z1606⟩,⟨(R u101 Z2729 101),Z7291,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z287,Z3833,Z287,Z287⟩,⟨(R u82 Z1138 82),Z5146,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1879 37),Z6686,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2950 57),(R (R Z7735 u98 98) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z511,Z4228,Z511,Z511⟩,⟨(R Z1331 u18 18),Z5751,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u37 Z2287 37),Z6900,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3175⟩,⟨⟨(R u16 Z687 16),Z4676,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1504,Z6088,Z1504,Z1504⟩,⟨(R Z2563 u18 18),(R Z7058 u98 98),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1010 u18 18),Z4957,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1653 u80 80),(R (R Z6545 u98 98) u110 110),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7378 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3874,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1180,(R (R Z5187 u56 56) u120 120),Z1180,Z1180⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R Z6742 u110 110),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,⟨(R u121 Z2982 121),(R (R (R Z7776 u44 44) u108 108) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,(R (R Z4356 u56 56) u120 120),Z565,Z565⟩,⟨(R u91 Z1383 91),(R (R Z5853 u56 56) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2351 u38 38),Z6931,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u16 Z728 16),(R Z4740 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1524,(R Z6146 u110 110),Z1524,Z1524⟩,⟨Z2616,Z7140,Z2616,Z2616⟩,Z3386⟩⟩,⟨⟨⟨Z150,Z3742,Z150,Z150⟩,⟨Z1034,(R (R Z5053 u56 56) u120 120),Z1034,Z1034⟩,⟨(R Z1734 u38 38),(R Z6580 u110 110),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2830 u56 56),(R Z7654 u110 110),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4044 u8 8),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1206,(R (R Z5386 u56 56) u120 120),Z1206,Z1206⟩,⟨Z2122,Z6827,Z2122,Z2122⟩,⟨Z3089,(R (R (R Z7821 u44 44) u108 108) u110 110),Z3089,Z3089⟩⟩,⟨⟨Z639,(R (R Z4500 u56 56) u120 120),Z639,Z639⟩,⟨(R u27 Z1400 27),(R Z5990 u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,Z7004,Z2414,Z2414⟩,Z3264⟩,⟨⟨(R Z772 u80 80),(R Z4765 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1540,(R Z6210 u110 110),Z1540,Z1540⟩,⟨Z2650,Z7171,Z2650,Z2650⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z920 82),(R Z4858 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u27 Z1571 27),Z6290,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2693,Z7264,Z2693,Z2693⟩⟩,⟨⟨Z191,Z3799,Z191,Z191⟩,⟨(R u85 (R u82 Z1126 82) 85),Z5120,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1821,(R (R Z6651 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u121 Z2937 121),(R (R (R Z7712 u44 44) u108 108) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z488,Z4160,Z488,Z488⟩,⟨(R Z1253 u120 120),Z5724,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2211,(R Z6871 u110 110),Z2211,Z2211⟩,⟨(R u121 Z3143 121),Z7844,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4612,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1470,Z6060,Z1470,Z1470⟩,⟨(R u57 Z2493 57),Z7037,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z954 27),(R Z4902 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1621,(R (R Z6507 u44 44) u108 108),Z1621,Z1621⟩,⟨(R u101 Z2738 101),Z7339,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3840,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1148,(R (R Z5161 u56 56) u120 120),Z1148,Z1148⟩,⟨(R (R u37 Z1888 37) u38 38),Z6698,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2954 57),(R (R (R Z7751 u44 44) u98 98) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4252,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u82 Z1348 82),(R (R Z5783 u56 56) u120 120),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u101 Z2316 101),(R (R Z6910 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨Z691,Z4692,Z691,Z691⟩,⟨Z1508,Z6098,Z1508,Z1508⟩,⟨Z2568,(R (R Z7111 u44 44) u108 108),Z2568,Z2568⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1016 82),Z5003,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1657 u80 80),(R Z6552 u98 98),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7382 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z385,Z3882,Z385,Z385⟩,⟨Z1184,Z5191,Z1184,Z1184⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u120 120),Z6755,(R (R u104 (R Z2063 u102 102) 104) u120 120),(R (R u104 (R Z2063 u102 102) 104) u120 120)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7780 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4408 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1388 91),(R (R Z5869 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,(R Z6982 u98 98),Z2382,Z2382⟩,Z3231⟩,⟨⟨(R u16 Z733 16),(R Z4746 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1528,Z6169,Z1528,Z1528⟩,⟨Z2626,(R (R Z7153 u44 44) u108 108),Z2626,Z2626⟩,Z3412⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3747,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1072 85),Z5066,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1770,Z6600,Z1770,Z1770⟩,⟨Z2850,(R (R Z7669 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z437 65),Z4072,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5412 u56 56) u120 120),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2136,(R (R (R Z6841 u44 44) u98 98) u108 108),Z2136,Z2136⟩,⟨Z3100,(R (R Z7825 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z644,Z4524,Z644,Z644⟩,⟨(R u27 Z1404 27),(R (R Z6002 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2421,(R (R Z7017 u44 44) u108 108),Z2421,Z2421⟩,Z3270⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4795 u8 8) u56 56) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1544,Z6222,Z1544,Z1544⟩,⟨Z2657,(R Z7182 u110 110),Z2657,Z2657⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z926 82),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u91 Z1585 91),Z6457,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2698 u120 120),(R (R Z7275 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3814,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1130 85),(R (R Z5134 u56 56) u120 120),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6658 u110 110),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u121 Z2942 121),(R (R Z7716 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z499,(R (R Z4176 u56 56) u120 120),Z499,Z499⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5737,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2220 u108 108),Z6877,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3155⟩,⟨⟨Z678,Z4628,Z678,Z678⟩,⟨(R u85 Z1482 85),Z6068,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2525 121),Z7044,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3639,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z980 91),Z4911,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,Z6518,Z1628,Z1628⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7349,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3859,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1157,Z5172,Z1157,Z1157⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z6721 u98 98),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2974 121),(R (R Z7755 u98 98) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4280,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1356,(R (R Z5807 u56 56) u120 120),Z1356,Z1356⟩,⟨(R Z2325 u110 110),Z6914,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3197⟩,⟨⟨Z714,(R (R Z4712 u56 56) u120 120),Z714,Z714⟩,⟨Z1512,Z6125,Z1512,Z1512⟩,⟨(R u82 Z2580 82),(R Z7122 u110 110),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3706,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,Z5018,Z1025,Z1025⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6566 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7387 u110 110),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u104 Z392 104),Z3891,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u85 Z1189 85),(R (R Z5323 u56 56) u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2093 121),Z6762,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7786 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4452,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1392 91),(R (R Z5927 u44 44) u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,(R (R (R Z6994 u44 44) u98 98) u108 108),Z2401,Z2401⟩,Z3240⟩,⟨⟨Z750,(R Z4753 u8 8),Z750,Z750⟩,⟨Z1532,(R Z6196 u98 98),Z1532,Z1532⟩,⟨Z2639,(R (R Z7157 u44 44) u108 108),Z2639,Z2639⟩,Z3420⟩⟩,⟨⟨⟨Z172,Z3754,Z172,Z172⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5081,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1788,(R (R (R Z6632 u44 44) u108 108) u110 110),Z1788,Z1788⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7673 u110 110),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z455,(R (R Z4108 u56 56) u120 120),Z455,Z455⟩,⟨Z1230,Z5432,Z1230,Z1230⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R Z6850 u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨Z3105,(R (R Z7829 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z650,Z4547,Z650,Z650⟩,⟨(R u91 Z1424 91),(R Z6006 u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2430 u103 103),(R (R Z7021 u44 44) u108 108),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3277⟩,⟨⟨(R u16 Z784 16),(R Z4808 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1548,Z6231,Z1548,Z1548⟩,⟨Z2667,(R Z7232 u110 110),Z2667,Z2667⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 (R Z931 u81 81) 82),(R Z4886 u8 8),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u91 Z1592 91),(R (R Z6468 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2706 37),(R Z7282 u110 110),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3823,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u82 Z1134 82),Z5141,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u104 Z1851 104),(R Z6670 u110 110),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2946,(R Z7720 u110 110),Z2946,Z2946⟩⟩,⟨⟨Z507,Z4204,Z507,Z507⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5747 u56 56) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),Z6882,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3166⟩,⟨⟨(R u16 Z683 16),Z4652,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1500,(R (R Z6076 u44 44) u108 108),Z1500,Z1500⟩,⟨Z2547,Z7051,Z2547,Z2547⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z995,(R (R Z4917 u56 56) u120 120),Z995,Z995⟩,⟨Z1643,(R (R (R Z6541 u44 44) u98 98) u108 108),Z1643,Z1643⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7364 u110 110),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z332,Z3864,Z332,Z332⟩,⟨(R u85 Z1175 85),Z5176,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1972 37),Z6731,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2978 121),(R Z7763 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4320,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R (R Z5849 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,Z6923,Z2342,Z2342⟩,Z3206⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4728,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1516,(R Z6132 u98 98),Z1516,Z1516⟩,⟨Z2594,(R Z7132 u98 98),Z2594,Z2594⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1029 82),Z5027,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6575 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2825,(R (R (R Z7645 u44 44) u98 98) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z406,(R Z4012 u8 8),Z406,Z406⟩,⟨Z1199,(R (R Z5359 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u121 Z2106 121),Z6778,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3074,Z7796,Z3074,Z3074⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4468,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1396 27),Z5964,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,(R Z6998 u98 98),Z2406,Z2406⟩,Z3258⟩,⟨⟨Z766,(R Z4757 u8 8),Z766,Z766⟩,⟨Z1536,(R (R Z6206 u44 44) u108 108),Z1536,Z1536⟩,⟨Z2645,(R Z7161 u110 110),Z2645,Z2645⟩,Z3446⟩⟩,⟨⟨⟨Z181,Z3775,Z181,Z181⟩,⟨Z1109,Z5090,Z1109,Z1109⟩,⟨Z1800,(R (R Z6638 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u57 Z2929 57),Z7680,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,⟨Z1238,(R (R Z5547 u56 56) u120 120),Z1238,Z1238⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z6855,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z3112 57),(R Z7833 u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z660,Z4572,Z660,Z660⟩,⟨(R u91 Z1428 91),Z6016,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R Z7025 u110 110),Z2435,Z2435⟩,(R Z3290 u56 56)⟩,⟨⟨(R u16 Z793 16),(R Z4812 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1554 27),(R (R Z6266 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2676,Z7244,Z2676,Z2676⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 (R Z801 u8 8) 16),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1565 27),(R Z6272 u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2687,(R Z7254 u98 98),Z2687,Z2687⟩⟩,⟨⟨Z188,Z3786,Z188,Z188⟩,⟨(R u85 Z1123 85),(R (R Z5111 u56 56) u120 120),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1814 u103 103),(R (R Z6645 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2934 121),(R Z7695 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z482,Z4148,Z482,Z482⟩,⟨(R Z1249 u120 120),(R (R Z5713 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2194 u44 44),(R (R Z6867 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3137 121),(R Z7841 u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4596,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1450,Z6032,Z1450,Z1450⟩,⟨(R u104 Z2469 104),Z7033,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z938 27),(R (R (R Z4898 u8 8) u56 56) u120 120),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u16 Z1614 16),Z6500,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u101 Z2732 101),Z7292,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3835,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z1139 82),Z5147,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1880 37),Z6688,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7748 u44 44) u98 98) u108 108) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4232,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 Z1344 82),Z5752,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2290 37),Z6906,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3178⟩,⟨⟨Z688,(R (R Z4680 u56 56) u120 120),Z688,Z688⟩,⟨Z1505,Z6090,Z1505,Z1505⟩,⟨(R Z2564 u18 18),(R (R Z7061 u44 44) u108 108),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3661,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1011 u18 18),(R (R Z4962 u56 56) u120 120),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1654,(R (R Z6546 u98 98) u110 110),Z1654,Z1654⟩,⟨Z2784,(R (R Z7379 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3875,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1181,(R (R Z5188 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),Z6744,(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,⟨Z2999,(R (R Z7777 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z566 16),Z4360,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1384 91),(R (R Z5857 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),(R Z6972 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3211⟩,⟨⟨(R u16 Z729 16),(R Z4741 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1525,(R Z6148 u110 110),Z1525,Z1525⟩,⟨Z2618,Z7141,Z2618,Z2618⟩,Z3388⟩⟩,⟨⟨⟨Z151,Z3743,Z151,Z151⟩,⟨Z1035,Z5062,Z1035,Z1035⟩,⟨(R Z1735 u38 38),Z6586,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2831 u56 56),Z7655,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z4052,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1212,(R (R Z5399 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2124,(R (R Z6832 u44 44) u108 108),Z2124,Z2124⟩,⟨Z3093,(R (R (R Z7822 u44 44) u108 108) u110 110),Z3093,Z3093⟩⟩,⟨⟨Z640,Z4504,Z640,Z640⟩,⟨(R u27 Z1401 27),Z5994,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,Z7005,Z2415,Z2415⟩,Z3265⟩,⟨⟨(R Z773 u80 80),(R Z4766 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1541,(R Z6211 u110 110),Z1541,Z1541⟩,⟨Z2651,(R Z7178 u98 98),Z2651,Z2651⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z922 82),(R Z4861 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u27 Z1572 27),Z6292,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2694 u120 120),(R (R (R Z7272 u44 44) u108 108) u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z192,Z3810,Z192,Z192⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z5123 u56 56) u120 120),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z1822,(R (R Z6652 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u121 Z2939 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z491,Z4164,Z491,Z491⟩,⟨Z1254,(R (R Z5734 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2214,(R Z6872 u110 110),Z2214,Z2214⟩,⟨(R u121 Z3144 121),Z7849,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4616,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1473 u21 21),(R Z6062 u98 98),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2497 57),Z7041,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),(R Z4903 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u16 Z1622 16),(R (R Z6508 u44 44) u108 108),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u101 Z2740 101),(R Z7343 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3841,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1154,Z5164,Z1154,Z1154⟩,⟨(R u101 Z1898 101),Z6700,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2955 57),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z534,Z4264,Z534,Z534⟩,⟨(R u82 Z1350 82),(R (R Z5784 u56 56) u120 120),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u101 Z2317 101),(R Z6911 u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3188⟩,⟨⟨Z702,(R (R Z4696 u56 56) u120 120),Z702,Z702⟩,⟨Z1509,Z6100,Z1509,Z1509⟩,⟨(R u82 Z2571 82),(R Z7112 u110 110),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1018 82),Z5005,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1658 u80 80),(R Z6554 u98 98),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7384 u110 110),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u104 Z386 104),Z3883,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u85 Z1186 85),Z5261,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2067 57),(R (R Z6757 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7781 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4424,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1389 91),(R (R Z5870 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2388,(R (R Z6985 u44 44) u108 108),Z2388,Z2388⟩,Z3233⟩,⟨⟨(R u16 Z734 16),(R Z4748 u8 8),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1529,Z6185,Z1529,Z1529⟩,⟨Z2627,(R (R Z7154 u44 44) u108 108),Z2627,Z2627⟩,Z3413⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3749,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1083 85),(R (R Z5069 u56 56) u120 120),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1773,(R (R (R Z6629 u44 44) u108 108) u110 110),Z1773,Z1773⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7670 u44 44) u108 108),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5413 u56 56) u120 120),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2140 u44 44),(R (R Z6842 u98 98) u110 110),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z3101 u108 108),(R (R Z7826 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z645,Z4528,Z645,Z645⟩,⟨(R u91 Z1421 91),(R (R Z6003 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2424,(R (R Z7018 u44 44) u108 108),Z2424,Z2424⟩,Z3271⟩,⟨⟨(R u16 Z780 16),(R Z4801 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1545,Z6224,Z1545,Z1545⟩,⟨Z2661,Z7184,Z2661,Z2661⟩,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z927 82),(R Z4874 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u91 Z1586 91),(R (R Z6465 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2699 u120 120),(R (R Z7276 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1131 85),Z5136,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6660 u110 110),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u121 Z2943 121),(R (R Z7717 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z501,Z4180,Z501,Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5739 u56 56) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2221 u108 108),Z6878,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3158⟩,⟨⟨Z680,(R (R Z4636 u56 56) u120 120),Z680,Z680⟩,⟨(R u85 Z1487 85),(R (R Z6073 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2537 u81 81),(R (R Z7046 u44 44) u108 108),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z982 91),Z4912,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,(R Z6534 u98 98),Z1634,Z1634⟩,⟨Z2753,(R (R (R Z7355 u44 44) u98 98) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R Z323 u8 8),Z3860,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1158,Z5173,Z1158,Z1158⟩,⟨(R u37 Z1969 37),(R (R Z6724 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2975 121),(R (R Z7756 u98 98) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4292,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1371 27),(R (R Z5812 u56 56) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2332,Z6916,Z2332,Z2332⟩,Z3199⟩,⟨⟨(R Z718 u80 80),(R (R Z4716 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1513,Z6127,Z1513,Z1513⟩,⟨(R u82 Z2582 82),Z7124,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1026 82),Z5020,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6568 u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2806,Z7394,Z2806,Z2806⟩⟩,⟨⟨(R u104 Z395 104),(R (R Z3958 u56 56) u120 120),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u85 Z1190 85),(R (R Z5336 u56 56) u120 120),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2096 121),Z6763,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7787,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4456 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1393 91),Z5954,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,(R (R Z6995 u98 98) u110 110),Z2403,Z2403⟩,Z3245⟩,⟨⟨Z761,(R Z4754 u8 8),Z761,Z761⟩,⟨Z1533,Z6198,Z1533,Z1533⟩,⟨Z2641,(R Z7158 u110 110),Z2641,Z2641⟩,Z3425⟩⟩,⟨⟨⟨Z173,Z3756,Z173,Z173⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5083,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1789,(R (R Z6634 u44 44) u108 108),Z1789,Z1789⟩,⟨(R Z2858 u103 103),(R Z7674 u110 110),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z459,Z4112,Z459,Z459⟩,⟨Z1232,Z5443,Z1232,Z1232⟩,⟨(R (R Z2166 u108 108) u110 110),Z6851,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u57 Z3106 57),(R (R Z7830 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z654,Z4548,Z654,Z654⟩,⟨(R u91 Z1425 91),(R Z6008 u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2432 u103 103),(R Z7022 u110 110),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3280⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4809 u8 8) u56 56) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1549,(R Z6256 u98 98),Z1549,Z1549⟩,⟨(R Z2670 u56 56),(R Z7238 u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 (R Z932 u81 81) 82),(R Z4887 u8 8),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u91 Z1596 91),(R Z6469 u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2708 37),Z7283,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3824,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1135,Z5142,Z1135,Z1135⟩,⟨Z1854,(R Z6671 u110 110),Z1854,Z1854⟩,⟨(R u57 Z2947 57),(R Z7721 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z508,Z4212,Z508,Z508⟩,⟨Z1307,(R (R Z5748 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u37 Z2281 37),(R Z6891 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3172⟩,⟨⟨(R u16 Z684 16),(R (R Z4660 u56 56) u120 120),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1501,(R Z6080 u110 110),Z1501,Z1501⟩,⟨Z2553,Z7052,Z2553,Z2553⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,Z4926,Z999,Z999⟩,⟨Z1645,(R (R (R Z6542 u44 44) u98 98) u108 108),Z1645,Z1645⟩,⟨(R (R Z2776 u38 38) u56 56),Z7368,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨(R u85 Z1176 85),Z5177,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1973 37),Z6736,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2979 121),(R Z7765 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4324,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z5850,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,(R (R Z6925 u44 44) u108 108),Z2345,Z2345⟩,(R Z3207 u110 110)⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4732,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1517,(R (R Z6141 u44 44) u108 108),Z1517,Z1517⟩,⟨Z2600,(R Z7133 u98 98),Z2600,Z2600⟩,Z3382⟩⟩,⟨⟨⟨Z139,Z3721,Z139,Z139⟩,⟨(R u82 Z1030 82),(R (R Z5043 u56 56) u120 120),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6576 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2827 u56 56),(R (R Z7646 u98 98) u110 110),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4023 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1201,Z5366,Z1201,Z1201⟩,⟨(R u121 Z2109 121),Z6820,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z3075 u44 44),(R (R (R Z7818 u44 44) u108 108) u110 110),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4472,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1397 27),Z5965,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2409,(R Z7000 u98 98),Z2409,Z2409⟩,Z3259⟩,⟨⟨Z768,(R Z4759 u8 8),Z768,Z768⟩,⟨Z1537,(R (R Z6207 u44 44) u108 108),Z1537,Z1537⟩,⟨Z2646,(R Z7162 u110 110),Z2646,Z2646⟩,Z3449⟩⟩,⟨⟨⟨Z184,Z3776,Z184,Z184⟩,⟨Z1110,Z5091,Z1110,Z1110⟩,⟨Z1801,(R (R Z6639 u44 44) u108 108),Z1801,Z1801⟩,⟨(R u121 Z2930 121),Z7683,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z475,Z4132,Z475,Z475⟩,⟨Z1239,(R (R Z5568 u56 56) u120 120),Z1239,Z1239⟩,⟨Z2170,(R (R (R Z6863 u44 44) u108 108) u110 110),Z2170,Z2170⟩,⟨(R u57 Z3118 57),(R Z7835 u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4576 u56 56) u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1429 91),Z6025,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2438,(R Z7026 u110 110),Z2438,Z2438⟩,Z3291⟩,⟨⟨(R u16 Z796 16),(R Z4829 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1558 27),(R (R Z6267 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2677,(R Z7248 u98 98),Z2677,Z2677⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4856 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1566 27),Z6277,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2688,(R (R Z7258 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z189,Z3789,Z189,Z189⟩,⟨(R u85 Z1124 85),Z5115,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1817 u103 103),(R (R Z6647 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2935 121),(R Z7696 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,⟨(R Z1250 u120 120),Z5716,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2195 u44 44),(R (R Z6868 u44 44) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3138 121),(R Z7842 u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z671,Z4600,Z671,Z671⟩,⟨Z1463,Z6036,Z1463,Z1463⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),Z7035,(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z941 27),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u16 Z1618 16),(R (R Z6505 u44 44) u108 108),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u101 Z2734 101),Z7334,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3837,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u82 Z1140 82),(R (R Z5153 u56 56) u120 120),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1881 37),Z6689,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2952 57),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4240 u56 56) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1345,(R (R Z5775 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u37 Z2291 37),(R Z6907 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3180⟩,⟨⟨Z689,Z4684,Z689,Z689⟩,⟨Z1506,Z6092,Z1506,Z1506⟩,⟨(R Z2565 u18 18),(R Z7062 u110 110),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1013 u18 18),Z4970,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1655 u80 80),(R (R Z6547 u98 98) u110 110),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2788,(R (R Z7380 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z382,Z3880,Z382,Z382⟩,⟨Z1182,(R (R Z5189 u56 56) u120 120),Z1182,Z1182⟩,⟨(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),Z6745,(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7778 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4364,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1385 91),(R (R Z5863 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),(R (R Z6975 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3219⟩,⟨⟨(R u16 Z731 16),(R Z4742 u8 8),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1526,Z6160,Z1526,Z1526⟩,⟨Z2621,Z7144,Z2621,Z2621⟩,Z3390⟩⟩,⟨⟨⟨Z161,Z3745,Z161,Z161⟩,⟨Z1040,Z5064,Z1040,Z1040⟩,⟨(R Z1737 u38 38),Z6588,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2845,(R (R (R Z7667 u44 44) u108 108) u110 110),Z2845,Z2845⟩⟩,⟨⟨Z429,Z4060,Z429,Z429⟩,⟨(R Z1222 u8 8),(R (R Z5404 u56 56) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2134,(R Z6833 u110 110),Z2134,Z2134⟩,⟨Z3096,(R (R Z7823 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z642,Z4512,Z642,Z642⟩,⟨(R u27 Z1402 27),Z5995,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,Z7006,Z2418,Z2418⟩,Z3267⟩,⟨⟨(R Z774 u80 80),(R Z4767 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1542,(R Z6212 u110 110),Z1542,Z1542⟩,⟨Z2655,Z7179,Z2655,Z2655⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z924 82),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1580 91),Z6449,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2695 u120 120),(R (R Z7273 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z193,Z3811,Z193,Z193⟩,⟨(R u85 (R u82 Z1128 82) 85),Z5125,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1828,(R Z6656 u110 110),Z1828,Z1828⟩,⟨(R u121 Z2940 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z497,Z4168,Z497,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5735,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2217 u108 108),(R Z6873 u110 110),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z3149 121),Z7850,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4620,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u85 Z1475 85),(R Z6064 u98 98),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u121 Z2516 121),Z7042,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z4904,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u16 Z1623 16),(R Z6509 u110 110),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7346 u44 44) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1155,Z5165,Z1155,Z1155⟩,⟨(R u101 Z1899 101),Z6711,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2956 57),(R (R (R Z7753 u44 44) u98 98) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4268,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 Z1351 82),(R (R Z5785 u56 56) u120 120),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2320 101),Z6912,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3193⟩,⟨⟨Z703,Z4700,Z703,Z703⟩,⟨Z1510,Z6102,Z1510,Z1510⟩,⟨(R u82 Z2574 82),(R Z7118 u98 98),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1019 82),(R (R Z5008 u56 56) u120 120),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1659,(R Z6556 u98 98),Z1659,Z1659⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7385 u110 110),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u104 Z389 104),Z3885,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u85 Z1187 85),(R (R Z5273 u56 56) u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2074 57),(R Z6758 u110 110),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7784 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z593,Z4428,Z593,Z593⟩,⟨(R u91 Z1390 91),(R (R Z5871 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2389,(R Z6986 u110 110),Z2389,Z2389⟩,Z3234⟩,⟨⟨Z737,(R Z4751 u8 8),Z737,Z737⟩,⟨Z1530,(R Z6193 u98 98),Z1530,Z1530⟩,⟨Z2630,(R (R Z7155 u44 44) u108 108),Z2630,Z2630⟩,Z3415⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3750,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5071,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1786,(R (R (R Z6630 u44 44) u108 108) u110 110),Z1786,Z1786⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7671 u44 44) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4096,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5414 u56 56) u120 120),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2141 u44 44),(R Z6843 u98 98),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z3102 u108 108),(R (R Z7827 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z647,(R (R Z4540 u56 56) u120 120),Z647,Z647⟩,⟨(R u91 Z1422 91),(R (R Z6004 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R (R Z7019 u44 44) u108 108),Z2427,Z2427⟩,Z3274⟩,⟨⟨(R u16 Z781 16),(R Z4802 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1546,Z6228,Z1546,Z1546⟩,⟨Z2662,Z7187,Z2662,Z2662⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z929 82),(R Z4875 u8 8),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u91 Z1590 91),(R (R Z6466 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,(R (R Z7277 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨(R u82 Z1132 82),Z5138,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6664 u110 110),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u121 Z2944 121),(R Z7718 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z504,Z4184,Z504,Z504⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5742,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,Z6879,Z2222,Z2222⟩,Z3160⟩,⟨⟨Z681,Z4644,Z681,Z681⟩,⟨(R u85 Z1493 85),(R (R Z6074 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2541,(R Z7047 u110 110),Z2541,Z2541⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3642,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z985 u81 81),Z4914,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1636,(R Z6535 u98 98),Z1636,Z1636⟩,⟨Z2758,(R (R Z7356 u98 98) u110 110),Z2758,Z2758⟩⟩,⟨⟨(R Z324 u8 8),Z3861,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1167,(R (R Z5174 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u37 Z1970 37),(R Z6725 u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2976 121),(R (R Z7757 u98 98) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4300 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),(R (R Z5847 u56 56) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2335,Z6921,Z2335,Z2335⟩,Z3202⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z4720 u56 56) u120 120),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1514,Z6128,Z1514,Z1514⟩,⟨(R u82 Z2585 82),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1027 82),Z5022,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6573 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2821,Z7396,Z2821,Z2821⟩⟩,⟨⟨(R u104 Z398 104),(R Z3980 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1193,Z5341,Z1193,Z1193⟩,⟨(R u121 Z2100 121),(R (R Z6772 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3052,Z7793,Z3052,Z3052⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4460,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨Z2404,(R Z6996 u98 98),Z2404,Z2404⟩,Z3246⟩,⟨⟨Z764,(R Z4755 u8 8),Z764,Z764⟩,⟨Z1534,Z6200,Z1534,Z1534⟩,⟨Z2642,(R Z7159 u110 110),Z2642,Z2642⟩,Z3441⟩⟩,⟨⟨⟨Z175,Z3757,Z175,Z175⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z5084 u56 56) u120 120),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1791,(R (R Z6636 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u57 Z2916 57),(R Z7676 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z463,Z4116,Z463,Z463⟩,⟨Z1233,(R (R Z5469 u56 56) u120 120),Z1233,Z1233⟩,⟨(R (R Z2167 u98 98) u108 108),Z6852,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z3110 57),(R (R Z7831 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z656,Z4552,Z656,Z656⟩,⟨(R u91 Z1426 91),Z6010,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2433 u103 103),(R Z7023 u110 110),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3283⟩,⟨⟨(R u16 Z789 16),(R Z4810 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1552,Z6257,Z1552,Z1552⟩,⟨(R Z2672 u56 56),(R (R Z7241 u44 44) u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3603,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u82 (R Z933 u81 81) 82),(R Z4888 u8 8),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u91 Z1597 91),Z6477,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2712 37),Z7285,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3825,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1136,(R (R Z5144 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u104 Z1863 104),(R Z6672 u110 110),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2948 57),Z7728,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z509,Z4220,Z509,Z509⟩,⟨(R Z1329 u18 18),(R (R Z5749 u56 56) u120 120),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u37 Z2284 37),(R (R Z6894 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3173⟩,⟨⟨(R u16 Z685 16),Z4668,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1502,Z6084,Z1502,Z1502⟩,⟨Z2558,Z7056,Z2558,Z2558⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3652,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1006,Z4928,Z1006,Z1006⟩,⟨Z1647,(R (R (R Z6543 u44 44) u98 98) u108 108),Z1647,Z1647⟩,⟨(R (R Z2777 u38 38) u56 56),Z7369,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3868,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u85 Z1177 85),(R (R Z5179 u56 56) u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1974 37),(R Z6738 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2980 121),(R Z7767 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4328,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z5851,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,(R Z6926 u110 110),Z2348,Z2348⟩,(R Z3208 u110 110)⟩,⟨⟨Z724,(R Z4733 u8 8),Z724,Z724⟩,⟨Z1518,(R (R Z6142 u44 44) u108 108),Z1518,Z1518⟩,⟨Z2606,(R (R Z7138 u44 44) u108 108),Z2606,Z2606⟩,Z3384⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R u82 Z1031 82),(R (R Z5051 u56 56) u120 120),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1726,(R Z6577 u110 110),Z1726,Z1726⟩,⟨(R Z2828 u56 56),(R Z7649 u98 98),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4035 u8 8) u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1202,(R (R Z5369 u56 56) u120 120),Z1202,Z1202⟩,⟨Z2112,(R (R Z6822 u44 44) u108 108),Z2112,Z2112⟩,⟨(R Z3076 u44 44),(R (R (R Z7819 u44 44) u108 108) u110 110),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z618,Z4480,Z618,Z618⟩,⟨(R u27 Z1398 27),Z5966,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2411,(R (R Z7002 u44 44) u108 108),Z2411,Z2411⟩,Z3260⟩,⟨⟨Z770,(R Z4761 u8 8),Z770,Z770⟩,⟨Z1538,(R (R Z6208 u44 44) u108 108),Z1538,Z1538⟩,⟨Z2647,Z7163,Z2647,Z2647⟩,Z3463⟩⟩,⟨⟨⟨Z185,Z3780,Z185,Z185⟩,⟨Z1111,(R (R Z5098 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1811,(R (R Z6640 u44 44) u108 108),Z1811,Z1811⟩,⟨(R u121 Z2931 121),(R Z7688 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,⟨Z1241,Z5587,Z1241,Z1241⟩,⟨Z2181,(R (R Z6864 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u57 Z3124 57),(R Z7837 u110 110),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4580,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1430 91),Z6026,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u16 Z2439 16),Z7027,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3293⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4840 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1559 27),(R (R Z6268 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2681,(R (R (R Z7250 u44 44) u98 98) u108 108),Z2681,Z2681⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z852 u18 18) u21 21),(R Z4857 u8 8),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u27 Z1570 27),Z6278,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2689,Z7262,Z2689,Z2689⟩⟩,⟨⟨Z190,Z3792,Z190,Z190⟩,⟨(R u85 Z1125 85),Z5116,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1818,(R (R Z6648 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u121 Z2936 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z485,Z4156,Z485,Z485⟩,⟨(R Z1252 u120 120),(R (R Z5721 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2207,(R Z6870 u110 110),Z2207,Z2207⟩,⟨(R u121 Z3142 121),Z7843,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z672 16),(R (R Z4608 u56 56) u120 120),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R Z1469 u21 21),Z6040,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2490 57),Z7036,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z945 27),(R (R (R Z4900 u8 8) u56 56) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u16 Z1620 16),(R (R Z6506 u44 44) u108 108),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7336 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3839,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1141,Z5158,Z1141,Z1141⟩,⟨(R u37 Z1885 37),Z6691,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2953 57),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4248,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u82 Z1347 82),(R (R Z5779 u56 56) u120 120),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u101 Z2313 101),Z6908,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3181⟩,⟨⟨Z690,Z4688,Z690,Z690⟩,⟨Z1507,Z6094,Z1507,Z1507⟩,⟨(R Z2567 u18 18),(R Z7108 u98 98),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1014,Z5002,Z1014,Z1014⟩,⟨(R Z1656 u80 80),(R (R Z6548 u98 98) u110 110),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2797,(R (R Z7381 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u104 Z383 104),Z3881,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1183,Z5190,Z1183,Z1183⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),Z6747,(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7779 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4368,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1387 91),(R (R Z5865 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),(R Z6976 u110 110),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3225⟩,⟨⟨(R u16 Z732 16),(R Z4745 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1527,Z6168,Z1527,Z1527⟩,⟨Z2623,(R (R (R Z7152 u44 44) u108 108) u110 110),Z2623,Z2623⟩,Z3408⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3746,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1070 85),Z5065,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1765,Z6592,Z1765,Z1765⟩,⟨Z2847,(R (R Z7668 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5408 u56 56) u120 120),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2135,Z6835,Z2135,Z2135⟩,⟨(R Z3099 u108 108),(R (R Z7824 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z643,Z4520,Z643,Z643⟩,⟨(R u27 Z1403 27),(R (R Z6001 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,(R (R (R Z7016 u44 44) u108 108) u110 110),Z2420,Z2420⟩,Z3268⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4780 u8 8) u56 56) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1543,Z6218,Z1543,Z1543⟩,⟨Z2656,(R (R Z7181 u44 44) u108 108),Z2656,Z2656⟩,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z925 82),(R Z4869 u8 8),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u91 Z1584 91),(R Z6453 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2696 u120 120),(R (R Z7274 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3813,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1129 85),Z5127,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1834,(R Z6657 u110 110),Z1834,Z1834⟩,⟨(R u121 Z2941 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z498,Z4172,Z498,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5736,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2219 u108 108),Z6874,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3150 121),Z7852,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z676,Z4624,Z676,Z676⟩,⟨(R u85 Z1481 85),Z6066,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u121 Z2519 121),(R Z7043 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z979 91),Z4910,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u16 Z1626 16),(R Z6512 u110 110),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7347 u110 110),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3858,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1156,Z5171,Z1156,Z1156⟩,⟨(R u101 Z1901 101),Z6712,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2973 121),(R (R Z7754 u98 98) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4272,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u82 Z1353 82),(R (R Z5798 u56 56) u120 120),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u101 Z2322 101),Z6913,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3195⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨Z1511,Z6105,Z1511,Z1511⟩,⟨Z2578,(R (R Z7121 u44 44) u108 108),Z2578,Z2578⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,(R (R Z5017 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6564 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2804 u102 102),(R Z7386 u110 110),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z391,Z3886,Z391,Z391⟩,⟨(R u85 Z1188 85),(R (R Z5294 u56 56) u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2086,Z6760,Z2086,Z2086⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7785 u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z605,Z4436,Z605,Z605⟩,⟨(R u91 Z1391 91),Z5872,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2392,(R Z6992 u98 98),Z2392,Z2392⟩,Z3239⟩,⟨⟨Z739,(R Z4752 u8 8),Z739,Z739⟩,⟨Z1531,(R Z6194 u98 98),Z1531,Z1531⟩,⟨Z2632,(R (R Z7156 u44 44) u108 108),Z2632,Z2632⟩,Z3417⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3752,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5072,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1787,(R (R (R Z6631 u44 44) u108 108) u110 110),Z1787,Z1787⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7672 u44 44) u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4107 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1229,Z5431,Z1229,Z1229⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6849 u44 44) u108 108),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R Z3103 u108 108),(R (R Z7828 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z648,Z4544,Z648,Z648⟩,⟨(R u91 Z1423 91),(R Z6005 u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2429 u103 103),(R (R Z7020 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3276⟩,⟨⟨(R u16 Z783 16),(R Z4806 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1547,Z6229,Z1547,Z1547⟩,⟨Z2663,(R (R Z7231 u44 44) u108 108),Z2663,Z2663⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R Z930 u81 81) 82),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u91 Z1591 91),(R (R Z6467 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),(R Z7279 u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3820,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u82 Z1133 82),Z5139,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u104 Z1850 104),(R Z6669 u110 110),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2945 121),(R Z7719 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z506,Z4188,Z506,Z506⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5743 u56 56) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,Z6880,Z2276,Z2276⟩,Z3161⟩,⟨⟨(R u16 Z682 16),Z4648,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1496,(R (R Z6075 u44 44) u108 108),Z1496,Z1496⟩,⟨Z2542,Z7049,Z2542,Z2542⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3644,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z989,Z4915,Z989,Z989⟩,⟨Z1641,(R Z6536 u98 98),Z1641,Z1641⟩,⟨Z2771,(R (R Z7363 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,⟨(R Z1174 u21 21),Z5175,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1971 37),Z6730,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2977 121),(R Z7759 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4304,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R (R Z5848 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,(R Z6922 u98 98),Z2341,Z2341⟩,(R Z3205 u110 110)⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4724,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1515,(R Z6130 u98 98),Z1515,Z1515⟩,⟨(R Z2588 u98 98),(R (R Z7131 u98 98) u110 110),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1028 82),(R (R Z5025 u56 56) u120 120),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6574 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2824,(R (R Z7636 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R Z400 u80 80),(R Z3992 u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1194,(R (R Z5348 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z6775,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3073 u44 44),Z7795,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z615 u108 108),Z4464,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1395 27),Z5962,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2405,(R Z6997 u98 98),Z2405,Z2405⟩,Z3247⟩,⟨⟨Z765,(R Z4756 u8 8),Z765,Z765⟩,⟨Z1535,(R (R Z6205 u44 44) u108 108),Z1535,Z1535⟩,⟨Z2644,(R Z7160 u110 110),Z2644,Z2644⟩,Z3443⟩⟩,⟨⟨⟨Z176,Z3763,Z176,Z176⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨Z1799,(R (R Z6637 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u57 Z2923 57),Z7678,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z471,Z4124,Z471,Z471⟩,⟨Z1235,(R (R Z5477 u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R Z2168 u98 98) u110 110),Z6853,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u57 Z3111 57),(R (R Z7832 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z657,Z4568,Z657,Z657⟩,⟨(R u91 Z1427 91),Z6014,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2434 u103 103),(R Z7024 u110 110),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u16 Z790 16),(R Z4811 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1553,(R (R Z6265 u44 44) u108 108),Z1553,Z1553⟩,⟨Z2675,(R Z7242 u110 110),Z2675,Z2675⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u82 (R Z934 u81 81) 82),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u91 Z1598 91),(R Z6494 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2714 37),Z7288,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,⟨Z1137,Z5145,Z1137,Z1137⟩,⟨(R (R Z1868 u98 98) u108 108),Z6680,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z510,Z4224,Z510,Z510⟩,⟨Z1330,Z5750,Z1330,Z1330⟩,⟨(R u37 Z2285 37),(R Z6895 u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3174⟩,⟨⟨(R u16 Z686 16),Z4672,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1503,Z6086,Z1503,Z1503⟩,⟨Z2562,Z7057,Z2562,Z2562⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,Z4930,Z1008,Z1008⟩,⟨Z1650,(R (R (R Z6544 u44 44) u98 98) u108 108),Z1650,Z1650⟩,⟨(R Z2778 u38 38),(R (R (R Z7377 u44 44) u108 108) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3873,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u85 Z1178 85),(R (R Z5183 u56 56) u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 Z2055 104),(R (R Z6741 u44 44) u108 108),(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z2981 121),(R Z7768 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z4336,Z560,Z560⟩,⟨(R u91 Z1382 91),Z5852,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2350 u38 38),Z6928,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u16 Z726 16),(R Z4736 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1521,(R (R Z6144 u44 44) u108 108),Z1521,Z1521⟩,⟨Z2613,(R Z7139 u110 110),Z2613,Z2613⟩,Z3385⟩⟩,⟨⟨⟨Z149,Z3724,Z149,Z149⟩,⟨Z1033,(R (R Z5052 u56 56) u120 120),Z1033,Z1033⟩,⟨(R Z1733 u38 38),(R Z6578 u110 110),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2829 u56 56),(R (R Z7653 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4036 u8 8) u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1203,(R (R Z5378 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2117,Z6824,Z2117,Z2117⟩,⟨(R Z3077 u44 44),(R (R (R Z7820 u44 44) u108 108) u110 110),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z621,Z4496,Z621,Z621⟩,⟨(R u27 Z1399 27),Z5981,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2412,(R Z7003 u110 110),Z2412,Z2412⟩,Z3262⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4764 u8 8) u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1539,(R Z6209 u110 110),Z1539,Z1539⟩,⟨Z2649,Z7167,Z2649,Z2649⟩,Z3469⟩⟩,⟨⟨⟨Z186,Z3783,Z186,Z186⟩,⟨Z1115,Z5100,Z1115,Z1115⟩,⟨(R Z1812 u103 103),(R (R Z6642 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u121 Z2932 121),(R (R (R Z7690 u44 44) u98 98) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z480,Z4140,Z480,Z480⟩,⟨Z1244,(R (R Z5634 u56 56) u120 120),Z1244,Z1244⟩,⟨Z2188,(R (R Z6865 u44 44) u108 108),Z2188,Z2188⟩,⟨(R u121 Z3132 121),(R Z7838 u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4584,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1446,Z6027,Z1446,Z1446⟩,⟨(R u16 Z2445 16),Z7028,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3294⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4850 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1560 27),(R Z6269 u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2682,(R (R Z7251 u98 98) u110 110),Z2682,Z2682⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34074 ok34074)
