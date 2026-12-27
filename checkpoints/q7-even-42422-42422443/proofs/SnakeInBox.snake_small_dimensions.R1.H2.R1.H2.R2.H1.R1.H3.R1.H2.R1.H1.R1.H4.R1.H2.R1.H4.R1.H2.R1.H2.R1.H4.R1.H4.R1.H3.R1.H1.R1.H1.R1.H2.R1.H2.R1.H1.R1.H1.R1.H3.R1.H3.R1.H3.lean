import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s19432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955624009812) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 120955406614536) (lf 1433647) (lf 1433647)) (lf 68725987057749) (lf 3326217)) (node (node (lf 9731956873) (lf 837756396002066460) (lf 9731956873) (lf 9731956873)) (node (lf 1515671) (lf 6493992588950267789338) (lf 1515671) (lf 1515671)) (lf 64328745918533) (lf 3293515)) (node (node (lf 119859250946194) (lf 9371954890327439704108) (lf 119859250946194) (lf 119859250946194)) (node (lf 12953526433) (lf 999887086797176864) (lf 12953526433) (lf 12953526433)) (lf 139104396091565) (lf 3539325)) (node (node (lf 24741763391523) (lf 882803944261713956) (lf 24741763391523) (lf 24741763391523)) (node (lf 8043744303020015894674) (lf 882802288686039088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040055) (lf 1026927928699289640))) (node (node (node (lf 106663500726406) (lf 1117019164512288870) (lf 106663500726406) (lf 106663500726406)) (node (lf 855780697969049742) (lf 8707854069482969071624) (lf 855780697969049742) (lf 855780697969049742)) (lf 69825498701855) (lf 3326235)) (node (node (lf 10403111059) (lf 1116991671687872540) (lf 10403111059) (lf 10403111059)) (node (lf 8120705081) (lf 792718202181648410) (lf 8120705081) (lf 8120705081)) (lf 1892455) (lf 3391835)) (node (node (lf 88521357615247) (lf 9150620990736868098106) (lf 88521357615247) (lf 88521357615247)) (node (lf 12027664488512300269574) (lf 8117450188125295378468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 140203907735727) (lf 126456924602470)) (node (node (lf 1026919682631073957) (lf 2023504) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 47834326425623) (lf 990888683635441712) (lf 47834326425623) (lf 47834326425623)) (lf 16980599003) (lf 878300895061114926))) (node (node (node (lf 1122313) (lf 136352864796792) (lf 1122313) (lf 1122313)) (node (lf 132503030849681) (lf 738668408912248846) (lf 132503030849681) (lf 132503030849681)) (lf 8265145767599913156766) (lf 3440943)) (node (node (lf 10671546503) (lf 1144037459110920220) (lf 10671546503) (lf 10671546503)) (node (lf 12953542829) (lf 8781713113267584204826) (lf 12953542829) (lf 12953542829)) (lf 16175112393) (lf 3359079)) (node (node (lf 8191210140077751713934) (lf 1135043461646352504) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1794255) (lf 8781713118765142343716) (lf 1794255) (lf 1794255)) (lf 811091) (lf 1144021517937393688)) (node (node (lf 1384489) (lf 1062957271447273523) (lf 1384489) (lf 1384489)) (node (lf 15101239497) (lf 8590590022) (lf 15101239497) (lf 15101239497)) (lf 1139548161054703836) (lf 1008913530995081268))) (node (node (node (lf 1671312) (lf 9297870665461944008728) (lf 1671312) (lf 1671312)) (node (lf 1482931) (lf 8117360104038119899150) (lf 1482931) (lf 1482931)) (lf 12987084341976450695200) (lf 3440955)) (node (node (lf 1319065) (lf 8264979101420431556638) (lf 1319065) (lf 1319065)) (node (lf 4228243487) (lf 792721500716531744) (lf 4228243487) (lf 4228243487)) (lf 8255283307) (lf 3391859)) (node (node (lf 123705863954577) (lf 12013748250) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302181903) (lf 655430) (lf 5302181903) (lf 5302181903)) (lf 8389566549) (lf 878304192522305566)) (node (node (lf 11342749833) (lf 6051225685288554807304) (lf 11342749833) (lf 11342749833)) (node (lf 8255152219) (lf 1062970466929311836) (lf 8255152219) (lf 8255152219)) (lf 70927023808577) (lf 1008913531800387648)))) (node (node (node (node (lf 155655) (lf 131955758227542) (lf 155655) (lf 155655)) (node (lf 61026184060943) (lf 9127854088) (lf 61026184060943) (lf 61026184060943)) (lf 12839492374438441861204) (lf 3260687)) (node (node (lf 97316511015049) (lf 810740295393411100) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564839) (lf 8117306067439661121562) (lf 1564839) (lf 1564839)) (lf 13134604257418382426180) (lf 3244369)) (node (node (lf 1279072873855819802) (lf 9298113871936450363438) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 581699) (lf 11006509092) (lf 581699) (lf 581699)) (lf 9298240007368015970476) (lf 107212585435160)) (node (node (lf 55528357437477) (lf 135800692539428) (lf 55528357437477) (lf 55528357437477)) (node (lf 1531287651155091538) (lf 96762392526896) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2039929) (lf 1135014319756378152))) (node (node (node (lf 1105927) (lf 138554572824700) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 1062924287440945160) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 105784551419033653416149022) (lf 3359007)) (node (node (lf 14228324498) (lf 1035930175722176540) (lf 14228324498) (lf 14228324498)) (node (lf 12953526453) (lf 8707745992987516633114) (lf 12953526453) (lf 12953526453)) (lf 13208400238163494748198) (lf 3277149)) (node (node (lf 105014166282383) (lf 1144046259633373248) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490495625) (lf 90165322760228) (lf 13490495625) (lf 13490495625)) (lf 8855513644349823500462) (lf 138551552508028)) (node (node (lf 6912548903) (lf 14899634270) (lf 6912548903) (lf 6912548903)) (node (lf 14967038163) (lf 990899676335702084) (lf 14967038163) (lf 14967038163)) (lf 17114816699) (lf 954870335063883822))) (node (node (node (lf 1188972293469052932) (lf 756688302966538264) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 106114751733905) (lf 8781388847497343172622) (lf 106114751733905) (lf 106114751733905)) (lf 9371950412022486253726) (lf 3375413)) (node (node (lf 1253401) (lf 139654083887132) (lf 1253401) (lf 1253401)) (node (lf 16980123821) (lf 8117306070738196004896) (lf 16980123821) (lf 16980123821)) (lf 16712081609) (lf 3539303)) (node (node (lf 53328528793629) (lf 9127223304) (lf 53328528793629) (lf 53328528793629)) (node (lf 1925339) (lf 120958090969136) (lf 1925339) (lf 1925339)) (lf 2007219) (lf 107215269134364)) (node (node (lf 31338833158153) (lf 7986610246) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295834777) (lf 1062971565098647622) (lf 14295834777) (lf 14295834777)) (lf 115457138711704186634616894) (lf 1116999922052169780))) (node (node (node (lf 1171471) (lf 7896017195049270280216) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 8707745986390446866446) (lf 1482805) (lf 1482805)) (lf 123709958095008) (lf 3547567)) (node (node (lf 101715631349897) (lf 9298122870339612098590) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114341567) (lf 882793496485330976) (lf 17114341567) (lf 17114341567)) (lf 15906726115) (lf 3408249)) (node (node (lf 123708011454617) (lf 12013797408) (lf 123708011454617) (lf 123708011454617)) (node (lf 16040845519) (lf 1048646) (lf 16040845519) (lf 16040845519)) (lf 16980582645) (lf 1116999920575774750)) (node (node (lf 12416524425) (lf 8707556831907562078216) (lf 12416524425) (lf 12416524425)) (lf 8255135771) (lf 70926889394241) (lf 1116999922857476160)))) (node (node (node (node (lf 548883) (lf 1035951072684589152) (lf 548883) (lf 548883)) (node (lf 91277957943850287122137102) (lf 8781532959386884407304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1008927827197329612) (lf 3408153)) (node (node (lf 11879587985) (lf 1134999473395925020) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361316282518) (lf 10335338522) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15369789637) (lf 3391829)) (node (node (lf 52229017165851) (lf 8264979113515059462196) (lf 52229017165851) (lf 52229017165851)) (node (lf 1459221260487139394) (lf 130852890460196) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 61030076833839) (lf 107213927612460)) (node (node (lf 88253503491431971867082756) (lf 12013928496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14832804051) (lf 1071953475719970864) (lf 14832804051) (lf 14832804051)) (lf 2056315) (lf 878307491996762156))) (node (node (node (lf 2617368583) (lf 1144052856904466556) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622121) (lf 7231817309306648477710) (lf 35737416622121) (lf 35737416622121)) (lf 123710025162911) (lf 3211553)) (node (node (lf 1237015) (lf 1026937269984591900) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 1062934181703106586) (lf 16711688377) (lf 16711688377)) (lf 1108016365720846502) (lf 3277151)) (node (node (lf 122606218076311) (lf 9298185950421209350228) (lf 122606218076311) (lf 122606218076311)) (node (lf 876623) (lf 990882084149657636) (lf 876623) (lf 876623)) (lf 16175194349) (lf 878297595049787416)) (node (node (lf 11342766215) (lf 882803945067020336) (lf 11342766215) (lf 11342766215)) (node (lf 16711868629) (lf 8707863109667572662340) (lf 16711868629) (lf 16711868629)) (lf 14020102025499227619420) (lf 1035935128356700206))) (node (node (node (lf 900803498022609030) (lf 963853888912588824) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8855301943827497320616) (lf 9530032142) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 53332690051105) (lf 3506485)) (node (node (lf 1261038683667218440) (lf 7895990176750040891422) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 138550948823212) (lf 10738073632) (lf 138550948823212) (lf 138550948823212)) (lf 1117024664420122792) (lf 3260781)) (node (node (lf 53328528777241) (lf 1112496869227397128) (lf 53328528777241) (lf 53328528777241)) (node (lf 15906611405) (lf 11812208688) (lf 15906611405) (lf 15906611405)) (lf 1859795) (lf 123158389325852)) (node (node (lf 11342766245) (lf 129749620490291) (lf 11342766245) (lf 11342766245)) (node (lf 16711950489) (lf 999920069864292432) (lf 16711950489) (lf 16711950489)) (lf 1148555360443678942) (lf 1008913531397734458))) (node (node (node (lf 87420906365063) (lf 7896044216647034552344) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515701) (lf 8707854072781503954958) (lf 1515701) (lf 1515701)) (lf 7181492323) (lf 3260741)) (node (node (lf 32437673631771) (lf 8265096200508301541416) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 87969520730144) (lf 17114325167) (lf 17114325167)) (lf 1941613) (lf 3506553)) (node (node (lf 1008911880453079192) (lf 882803943993278496) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 184724396580942) (lf 15972810832) (lf 184724396580942) (lf 184724396580942)) (lf 16980549813) (lf 878297596123529256)) (node (node (lf 11879686309) (lf 8707583853505326350344) (lf 11879686309) (lf 11879686309)) (lf 16846135515) (lf 3195139) (lf 117661167542358)))) (node (node (node (node (lf 1597575) (lf 1144037463741677664) (lf 1597575) (lf 1597575)) (node (lf 131404458762415) (lf 74775381196808) (lf 131404458762415) (lf 131404458762415)) (lf 1135030266232471756) (lf 3522841)) (node (node (lf 5570256915) (lf 810743593928343580) (lf 5570256915) (lf 5570256915)) (node (lf 3825639449) (lf 129752707727386) (lf 3825639449) (lf 3825639449)) (lf 15906676901) (lf 3408215)) (node (node (lf 52228882915343) (lf 9298167918430513791028) (lf 52228882915343) (lf 52228882915343)) (node (lf 954875284611965122) (lf 792723699739787300) (lf 954875284611965122) (lf 954875284611965122)) (lf 140203907735787) (lf 107215269789760)) (node (node (lf 810742502202319010) (lf 16577495108) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1745093) (lf 1062946276331094064) (lf 1745093) (lf 1745093)) (lf 8523833435) (lf 131954482970668))) (node (node (node (lf 11208302727) (lf 131953476108340) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381414440) (lf 8781370833098833657870) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 140202699612319) (lf 3309861)) (node (node (lf 10268893331) (lf 1135024762163740700) (lf 10268893331) (lf 10268893331)) (node (lf 12819325083) (lf 1062934181703188506) (lf 12819325083) (lf 12819325083)) (lf 16175128777) (lf 3375461)) (node (node (lf 8191075032088930599054) (lf 1117024664016584800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1679555) (lf 8707854084876131860516) (lf 1679555) (lf 1679555)) (lf 958547) (lf 1008913529116033048)) (node (node (lf 11745419399) (lf 107764152582212) (lf 11745419399) (lf 11745419399)) (node (lf 15101255833) (lf 1062957272789778500) (lf 15101255833) (lf 15101255833)) (lf 16980599005) (lf 1144021519413788718))) (node (node (node (lf 122891) (lf 6420178589958019465240) (lf 122891) (lf 122891)) (node (lf 434227) (lf 129751902421006) (lf 434227) (lf 434227)) (lf 70925010313297) (lf 3473719)) (node (node (lf 88520954929289) (lf 8264952079822667284510) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523358271) (lf 130852622024736) (lf 8523358271) (lf 8523358271)) (lf 1117024664285675688) (lf 3285391)) (node (node (lf 10625756967207516225560) (lf 738668412200583182) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 6376005711) (lf 122058944790596) (lf 6376005711) (lf 6376005711)) (lf 8121131109) (lf 139651063988252)) (node (node (lf 97318121808009) (lf 6051171642093026263048) (lf 97318121808009) (lf 97318121808009)) (node (lf 1117015867253129368) (lf 1062971565098647632) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023841401) (lf 1144021520219095098))) (node (node (node (lf 927828394321764486) (lf 9297996766251510611992) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443154597) (lf 8781713106670514438158) (lf 16443154597) (lf 16443154597)) (lf 1876069) (lf 3227975)) (node (node (lf 85232590957989897410068490) (lf 9298113870836938735660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 70922862469153) (lf 87969520812064) (lf 70922862469153) (lf 70922862469153)) (lf 1639378441399517228) (lf 3375485)) (node (node (lf 11208532131) (lf 1071944679626792992) (lf 11208532131) (lf 11208532131)) (node (lf 22549364817) (lf 130856648556636) (lf 22549364817) (lf 22549364817)) (lf 991351) (lf 109964250382376)) (node (node (lf 15906250925) (lf 96766150443016) (lf 15906250925) (lf 15906250925)) (lf 14967070875) (lf 3383707) (lf 16107765955))))) (node (node (node (node (node (lf 90117) (lf 1117009268907638868) (lf 90117) (lf 90117)) (node (lf 26941189316623) (lf 122054918258696) (lf 26941189316623) (lf 26941189316623)) (lf 53332555767837) (lf 3162383)) (node (node (lf 10805715087) (lf 963857187447488540) (lf 10805715087) (lf 10805715087)) (node (lf 1564851) (lf 7231862351899992031258) (lf 1564851) (lf 1564851)) (lf 64328745918501) (lf 3342667)) (node (node (lf 981886983952621714) (lf 6862999539014284247086) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115288670369) (lf 96768029491236) (lf 106115288670369) (lf 106115288670369)) (lf 132507057627309) (lf 3383707)) (node (node (lf 55528088969251) (lf 1112496871106445348) (lf 55528088969251) (lf 55528088969251)) (node (lf 1744981) (lf 882802289357127728) (lf 1744981) (lf 1744981)) (lf 2089207) (lf 1035935127954047016))) (node (node (node (lf 2483101701) (lf 1135033563021803622) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176731410598) (lf 8707863076682223829000) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 52232909938719) (lf 3375389)) (node (node (lf 12147957907) (lf 1135006070465789980) (lf 12147957907) (lf 12147957907)) (node (lf 3825541145) (lf 8191147086930162090010) (lf 3825541145) (lf 3825541145)) (lf 61029808365639) (lf 3539291)) (node (node (lf 122606352326811) (lf 9298276008120105762874) (lf 122606352326811) (lf 122606352326811)) (node (lf 12027736546106338197510) (lf 8191237164420267802660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203773452463) (lf 16107307019)) (node (node (lf 1368103) (lf 14764703795) (lf 1368103) (lf 1368103)) (node (lf 52232641372183) (lf 8707863098672456384560) (lf 52232641372183) (lf 52232641372183)) (lf 16980598971) (lf 878304193596047406))) (node (node (node (lf 1188963496369373188) (lf 131956428898400) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751766673) (lf 8117306060842591354894) (lf 106114751766673) (lf 106114751766673)) (lf 9371954918371161194654) (lf 3178801)) (node (node (lf 14429708439) (lf 1135032458745249820) (lf 14429708439) (lf 14429708439)) (node (lf 12550840493) (lf 90170691190816) (lf 12550840493) (lf 12550840493)) (lf 16175112361) (lf 3408231)) (node (node (lf 1318945) (lf 1144050660901109880) (lf 1318945) (lf 1318945)) (node (lf 1925327) (lf 107763951239216) (lf 1925327) (lf 1925327)) (lf 111830139851395718072385586) (lf 107212987154460)) (node (node (lf 22542605918217) (lf 1062957272185798724) (lf 22542605918217) (lf 22542605918217)) (node (lf 16711950549) (lf 999920069864292422) (lf 16711950549) (lf 16711950549)) (lf 2089087) (lf 1026927929504596020))) (node (node (node (lf 13691617424) (lf 6862945483724127797272) (lf 13691617424) (lf 13691617424)) (node (lf 1532083) (lf 8707655914397899292686) (lf 1532083) (lf 1532083)) (lf 15101321437) (lf 3506491)) (node (node (lf 12416393353) (lf 9150422816960100646942) (lf 12416393353) (lf 12416393353)) (node (lf 12953575611) (lf 8117360113933724549152) (lf 12953575611) (lf 12953575611)) (lf 7449960547) (lf 3473779)) (node (node (lf 123708011454623) (lf 882803943590625306) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449862223) (lf 14764703814) (lf 7449862223) (lf 7449862223)) (lf 8389566517) (lf 878307491057238046)) (node (node (lf 101716705222793) (lf 84671522357256) (lf 101716705222793) (lf 101716705222793)) (node (lf 6241869851) (lf 8781713150650979549278) (lf 6241869851) (lf 6241869851)) (lf 70927023611969) (lf 1026927930309902400)))) (node (node (node (node (lf 286727) (lf 1117010368419266646) (lf 286727) (lf 286727)) (node (lf 61026049777679) (lf 8707655911099364409352) (lf 61026049777679) (lf 61026049777679)) (lf 12839366271999406669852) (lf 3293455)) (node (node (lf 97317584773263) (lf 837761893560287260) (lf 97317584773263) (lf 97317584773263)) (node (lf 1564823) (lf 8707601877799440515098) (lf 1564823) (lf 1564823)) (lf 13134604257418382426148) (lf 3293521)) (node (node (lf 156136825421853) (lf 9298167915131978907694) (lf 156136825421853) (lf 156136825421853)) (node (lf 1614019) (lf 120957285662756) (lf 1614019) (lf 1614019)) (lf 9298226494919463764140) (lf 13087408156)) (node (node (lf 55528894308389) (lf 1062939679261089828) (lf 55528894308389) (lf 55528894308389)) (node (lf 1531287650685304900) (lf 990888681219342384) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 13872528070710259515448) (lf 1144021519011135528))) (node (node (node (lf 1006706695) (lf 139654084452478) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 6051225688587089690638) (lf 1450033) (lf 1450033)) (lf 105785658228184424664121374) (lf 3440927)) (node (node (lf 116560313385106) (lf 1116994970222805020) (lf 116560313385106) (lf 116560313385106)) (node (lf 12416622745) (lf 8781532969282489057306) (lf 12416622745) (lf 12416622745)) (lf 16040911075) (lf 3342685)) (node (node (lf 122606352326799) (lf 138554572865660) (lf 122606352326799) (lf 122606352326799)) (node (lf 13490495625) (lf 990882084149575716) (lf 13490495625) (lf 13490495625)) (lf 9372026984762365821102) (lf 139651064135806)) (node (node (lf 6912598055) (lf 15838576691) (lf 6912598055) (lf 6912598055)) (node (lf 1108007568553951382) (lf 8191345268403510935620) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9372081034554964132026) (lf 963877534318641198))) (node (node (node (lf 92919001391241) (lf 783709901133414424) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607913) (lf 738668412804562958) (lf 132504104607913) (lf 132504104607913)) (lf 1843297) (lf 3391797)) (node (node (lf 18143619768329) (lf 7895981169550786134046) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980025517) (lf 96767761055776) (lf 16980025517) (lf 16980025517)) (lf 16712081577) (lf 3178861)) (node (node (lf 35736342749209) (lf 12013600776) (lf 35736342749209) (lf 35736342749209)) (node (lf 1053962173398220994) (lf 122057602613296) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2023651) (lf 13423370268)) (node (node (lf 31339370061833) (lf 16576544838) (lf 31339370061833) (lf 31339370061833)) (node (lf 16711852185) (lf 1071978764487606342) (lf 16711852185) (lf 16711852185)) (lf 140204578824415) (lf 1135014320561684532))) (node (node (node (lf 9961593097067773902854) (lf 9297969744653746339864) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11363716797751741530148) (lf 990869989521670158) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 6913040483) (lf 3178821)) (node (node (lf 10805780617) (lf 8486511167091189219358) (lf 10805780617) (lf 10805780617)) (node (lf 12819325087) (lf 87966299504672) (lf 12819325087) (lf 12819325087)) (lf 16846266603) (lf 3424633)) (node (node (lf 123708011454609) (lf 10738393120) (lf 123708011454609) (lf 123708011454609)) (node (lf 14966972559) (lf 14764703824) (lf 14966972559) (lf 14966972559)) (lf 16712114357) (lf 1135014319085289502)) (node (node (lf 6789194545579406164104) (lf 8781343808202534502408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 104576584825608357357961242) (lf 70926620958785) (lf 1135014321366990912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131956429316192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 882780302345797640) (lf 97318524477583) (lf 97318524477583)) (lf 1135030266232520916) (lf 3424537)) (node (node (lf 97317584773257) (lf 954857684640038940) (lf 97317584773257) (lf 97317584773257)) (node (lf 1515577) (lf 10335420442) (lf 1515577) (lf 1515577)) (lf 15369789605) (lf 3473749)) (node (node (lf 18144022421519) (lf 9150422829054728552500) (lf 18144022421519) (lf 18144022421519)) (node (lf 1459212463387459588) (lf 11006902308) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 69826438291503) (lf 107214061830190)) (node (node (lf 88255274378863047984037892) (lf 11812134960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832804037) (lf 96765613752368) (lf 14832804037) (lf 14832804037)) (lf 8523849851) (lf 109964250415148))) (node (node (node (lf 4764852231) (lf 109961364504600) (lf 4764852231) (lf 4764852231)) (node (lf 35737416605737) (lf 8117261024846317568014) (lf 35737416605737) (lf 35737416605737)) (lf 140202833862863) (lf 3326241)) (node (node (lf 2080579607) (lf 131955623100444) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 84670985846810) (lf 1531963) (lf 1531963)) (lf 16175128805) (lf 3318163)) (node (node (lf 105014032031887) (lf 9298276022413756923988) (lf 105014032031887) (lf 105014032031887)) (node (lf 876635) (lf 999889283538616356) (lf 876635) (lf 876635)) (lf 16175194289) (lf 878304192119652376)) (node (node (lf 15503532199) (lf 1112496871911751728) (lf 15503532199) (lf 15503532199)) (node (lf 14430150809) (lf 8781650085962545086532) (lf 14430150809) (lf 14430150809)) (lf 14020088513050675347548) (lf 131954482987054))) (node (node (node (lf 900812294115631238) (lf 1035911484024258584) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8855234388183685070992) (lf 9530114062) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 70925010329681) (lf 3359031)) (node (node (lf 10330428900450345598984) (lf 1080959578684112926) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138551351476396) (lf 120957017227296) (lf 138551351476396) (lf 138551351476396)) (lf 1080990369708572840) (lf 3309933)) (node (node (lf 53330676293657) (lf 990890333439754248) (lf 53330676293657) (lf 53330676293657)) (node (lf 1810637) (lf 13153910852) (lf 1810637) (lf 1810637)) (lf 1859763) (lf 16107724828)) (node (node (lf 97318121824393) (lf 135805524607056) (lf 97318121824393) (lf 97318121824393)) (node (lf 16711753881) (lf 1062970465587003472) (lf 16711753881) (lf 16711753881)) (lf 1148555360443678910) (lf 131954483085370))) (node (node (node (lf 96217938927759) (lf 8264979098121896673304) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622757) (lf 990869991937769486) (lf 12416622757) (lf 12416622757)) (lf 15504023779) (lf 3293509)) (node (node (lf 50029859659795) (lf 9298113868637915480104) (lf 50029859659795) (lf 50029859659795)) (node (lf 17114325151) (lf 990879885126402080) (lf 17114325151) (lf 17114325151)) (lf 68726792478821) (lf 3539321)) (node (node (lf 8265006124671624741008) (lf 882793495881351200) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 184724396580942) (lf 1048656) (lf 184724396580942) (lf 184724396580942)) (lf 16443547829) (lf 878300894658461736)) (node (node (lf 11879686309) (lf 90169080578056) (lf 11879686309) (lf 11879686309)) (lf 14832853147) (lf 3326211) (lf 123158725681248)))) (node (node (node (node (lf 1335443) (lf 1117018065000661092) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 990866690986868744) (lf 131403519221903) (lf 131403519221903)) (lf 1826911) (lf 3162395)) (node (node (lf 1237139) (lf 837765192095219740) (lf 1237139) (lf 1237139)) (node (lf 8120639541) (lf 130852219371546) (lf 8120639541) (lf 8120639541)) (lf 16443547813) (lf 3424599)) (node (node (lf 52228882882575) (lf 1026930678686318650) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026932878649893058) (lf 8117360116132747804708) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 140203907735783) (lf 13423370384)) (node (node (lf 1026915284316102818) (lf 1466438) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 2007253) (lf 1071953475720052784) (lf 2007253) (lf 2007253)) (lf 8255266875) (lf 1116999921515298860))) (node (node (node (lf 10134610055) (lf 123158725263456) (lf 10134610055) (lf 10134610055)) (node (lf 132503030849705) (lf 90169483231246) (lf 132503030849705) (lf 132503030849705)) (lf 140202699579551) (lf 3375401)) (node (node (lf 10671562903) (lf 1144031961552699420) (lf 10671562903) (lf 10671562903)) (node (lf 16845856923) (lf 84670985928730) (lf 16845856923) (lf 16845856923)) (lf 16175128745) (lf 3391845)) (node (node (lf 8191210140627843104918) (lf 1135039062526099552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1794253) (lf 8781641061171104284708) (lf 1794253) (lf 1794253)) (lf 1007715) (lf 131954482806808)) (node (node (lf 15503581351) (lf 107764152664132) (lf 15503581351) (lf 15503581351)) (node (lf 16711868617) (lf 120952453726278) (lf 16711868617) (lf 16711868617)) (lf 139104664527069) (lf 878304193998700596))) (node (node (node (lf 221195) (lf 6641539518842936737816) (lf 221195) (lf 221195)) (node (lf 483379) (lf 130851414065166) (lf 483379) (lf 483379)) (lf 53332555735073) (lf 3522871)) (node (node (lf 10268893321) (lf 9150395795362336374814) (lf 10268893321) (lf 10268893321)) (node (lf 4228341807) (lf 10738466848) (lf 4228341807) (lf 4228341807)) (lf 1925227) (lf 3309935)) (node (node (lf 106113677910169) (lf 12013649934) (lf 106113677910169) (lf 106113677910169)) (node (lf 7449747535) (lf 129755526299716) (lf 7449747535) (lf 7449747535)) (lf 8121131093) (lf 878294296917508126)) (node (node (lf 11879653541) (lf 78074452492296) (lf 11879653541) (lf 11879653541)) (node (lf 1794139) (lf 122054381387856) (lf 1794139) (lf 1794139)) (lf 70927023841377) (lf 109964250579008))) (node (node (node (lf 927837190414786694) (lf 9298122867041077215256) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93696104730989123072213014) (lf 1062927585975828494) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 59930162520133) (lf 3162443)) (node (node (lf 102265185853586) (lf 8265105209906579554348) (lf 102265185853586) (lf 102265185853586)) (node (lf 11806208975238511067168) (lf 8191345248612301635616) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1639378441399468076) (lf 3391869)) (node (node (lf 15235063971) (lf 1071944680231256096) (lf 15235063971) (lf 15235063971)) (node (lf 5839167571) (lf 14764998748) (lf 5839167571) (lf 5839167571)) (lf 1040503) (lf 954870334661230632)) (node (node (lf 1417381) (lf 107761266884616) (lf 1417381) (lf 1417381)) (lf 14698569883) (lf 3178761) (lf 136352865214584))))) (node (node (node (node (node (lf 155653) (lf 1135023667417153620) (lf 155653) (lf 155653)) (node (lf 34637904994319) (lf 129751499767816) (lf 34637904994319) (lf 34637904994319)) (lf 68725987057693) (lf 3211535)) (node (node (lf 11879456911) (lf 1008893184392282140) (lf 11879456911) (lf 11879456911)) (node (lf 1466535) (lf 738675005982015514) (lf 1466535) (lf 1466535)) (lf 59930162274341) (lf 3178833)) (node (node (lf 51129505521691) (lf 9150422825756193669166) (lf 51129505521691) (lf 51129505521691)) (node (lf 869299194036617376) (lf 107763145932836) (lf 869299194036617376) (lf 869299194036617376)) (lf 9298240007368016167116) (lf 3441023)) (node (node (lf 29140078370853) (lf 98417297113124) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132995625029) (lf 8117450194722365145136) (lf 51132995625029) (lf 51132995625029)) (lf 2023655) (lf 131954482937896))) (node (node (node (lf 4630585349) (lf 1144040762276560998) (lf 4630585349) (lf 4630585349)) (node (lf 1071953480082833550) (lf 8781650052977196253192) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 69825364451359) (lf 3391773)) (node (node (lf 14295670937) (lf 1008908577555300380) (lf 14295670937) (lf 14295670937)) (node (lf 8120639529) (lf 8707655920994969059354) (lf 8120639529) (lf 8120639529)) (lf 61029808136231) (lf 3178845)) (node (node (lf 88521357582479) (lf 1117024661869101120) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217821735768159698950) (lf 8707745998485074772004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9372026984762366017742) (lf 16107724944)) (node (node (lf 2751782947) (lf 14765416540) (lf 2751782947) (lf 2751782947)) (node (lf 12618104422856248672278) (lf 999895882890199088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816747) (lf 878307492130979886))) (node (node (node (lf 1188972292462395396) (lf 136355549151352) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132504104607917) (lf 8191093037137563779086) (lf 132504104607917) (lf 132504104607917)) (lf 9371954918371161129118) (lf 3309873)) (node (node (lf 14429642887) (lf 136355548954652) (lf 14429642887) (lf 14429642887)) (node (lf 12953493677) (lf 6493992592248802672672) (lf 12953493677) (lf 12953493677)) (lf 16711983305) (lf 3457383)) (node (node (lf 18144022470681) (lf 1144052859924365436) (lf 18144022470681) (lf 18144022470681)) (node (lf 1794243) (lf 11811733552) (lf 1794243) (lf 1794243)) (lf 2023669) (lf 107213658325020)) (node (node (lf 26940786663433) (lf 1112518863486812228) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101239449) (lf 1062970465587003462) (lf 15101239449) (lf 15101239449)) (lf 70927023726687) (lf 1035935128759353396))) (node (node (node (lf 13691617424) (lf 6862972505321892069400) (lf 13691617424) (lf 13691617424)) (node (lf 1466531) (lf 882783596988366862) (lf 1466531) (lf 1466531)) (lf 15101321377) (lf 3350935)) (node (node (lf 1253513) (lf 9297996769550045495326) (lf 1253513) (lf 1253513)) (node (lf 12953575599) (lf 8191147090228696973344) (lf 12953575599) (lf 12953575599)) (lf 8255299691) (lf 3252619)) (node (node (lf 106113677861009) (lf 1112496870435356698) (lf 106113677861009) (lf 106113677861009)) (node (lf 6375989263) (lf 14898937926) (lf 6375989263) (lf 6375989263)) (lf 7852564565) (lf 1008913529518686238)) (node (node (lf 12416589993) (lf 7231817306008113594376) (lf 12416589993) (lf 12416589993)) (node (lf 6376087579) (lf 1071986462277091436) (lf 6376087579) (lf 6376087579)) (lf 70926889590881) (lf 1035935129564659776)))) (node (node (node (node (lf 548871) (lf 1135024766928781398) (lf 548871) (lf 548871)) (node (lf 61027123585039) (lf 8117450172732132589576) (lf 61027123585039) (lf 61027123585039)) (lf 12839492374438441861148) (lf 3326223)) (node (node (lf 10805715081) (lf 954855485616750620) (lf 10805715081) (lf 10805715081)) (node (lf 2023615) (lf 96767358402586) (lf 2023615) (lf 2023615)) (lf 13134604253569890156580) (lf 3342673)) (node (node (lf 1302559) (lf 900822192135553076) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 122056797306916) (lf 1728707) (lf 1728707)) (lf 9298240007367613317292) (lf 107212988088350)) (node (node (lf 55528088969221) (lf 1062939679999754276) (lf 55528088969221) (lf 55528088969221)) (node (lf 14295916741) (lf 999895880608301104) (lf 14295916741) (lf 14295916741)) (lf 1693419988264583224) (lf 878297596391964716))) (node (node (node (lf 4764803079) (lf 1135043458626453624) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 84671925010446) (lf 26941189365801) (lf 26941189365801)) (lf 140202833862875) (lf 3490079)) (node (node (lf 14228553874) (lf 1135009369000722460) (lf 14228553874) (lf 14228553874)) (node (lf 12953526441) (lf 84667764621338) (lf 12953526441) (lf 12953526441)) (lf 15504007335) (lf 3162463)) (node (node (lf 122608365609119) (lf 8412724220483030745172) (lf 122608365609119) (lf 122608365609119)) (node (lf 1646729) (lf 1062939679261245476) (lf 1646729) (lf 1646729)) (lf 9372026984762097385646) (lf 107212584484888)) (node (node (lf 11342766243) (lf 15838666860) (lf 11342766243) (lf 11342766243)) (node (lf 15101255893) (lf 8707854102468317904964) (lf 15101255893) (lf 15101255893)) (lf 2072701) (lf 1008913530592428078))) (node (node (node (lf 110511187435657) (lf 810731499300290584) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030800529) (lf 96766553096206) (lf 132503030800529) (lf 132503030800529)) (lf 53332690051153) (lf 3424565)) (node (node (lf 31338296188937) (lf 8264916051025648255006) (lf 31338296188937) (lf 31338296188937)) (node (lf 138551351525556) (lf 107762877497376) (lf 138551351525556) (lf 138551351525556)) (lf 16174882985) (lf 3195245)) (node (node (lf 53328528793625) (lf 16577003528) (lf 53328528793625) (lf 53328528793625)) (node (lf 14832738501) (lf 129754184122416) (lf 14832738501) (lf 14832738501)) (lf 2056419) (lf 116561319460892)) (node (node (lf 10920724719606218145828) (lf 129754385449030) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16711950537) (lf 1071986461069115462) (lf 16711950537) (lf 16711950537)) (lf 140204578824383) (lf 878307492936286266))) (node (node (node (lf 9961593105863866925062) (lf 900822190256504856) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1387172460663054386) (lf 999877188910628878) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 7181475939) (lf 3195205)) (node (node (lf 12416393353) (lf 8412490009113151242280) (lf 12416393353) (lf 12416393353)) (node (lf 17114325179) (lf 990879885126320160) (lf 17114325179) (lf 17114325179)) (lf 16040943843) (lf 3449251)) (node (node (lf 864779649745617040) (lf 16577200160) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 16040714383) (lf 14898937936) (lf 16040714383) (lf 16040714383)) (lf 16980549861) (lf 1144021518340046878)) (node (node (lf 1417261) (lf 87970057289736) (lf 1417261) (lf 1417261)) (lf 14967087323) (lf 14167680481138641207360) (lf 1144021520621748288)))) (node (node (node (node (lf 1204359) (lf 1117015865977405536) (lf 1204359) (lf 1204359)) (node (lf 131403519221927) (lf 990866690986786824) (lf 131403519221927) (lf 131403519221927)) (lf 1135030266232520908) (lf 3473689)) (node (node (lf 792721505079378056) (lf 1008900880973791260) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 4362543157) (lf 120956614574106) (lf 4362543157) (lf 4362543157)) (lf 16443613413) (lf 3490133)) (node (node (lf 34636831121423) (lf 9297996781644673400884) (lf 34636831121423) (lf 34636831121423)) (node (lf 1459221259480481796) (lf 7231916400593078714404) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13503584176538450182222) (lf 107214464483380)) (node (node (lf 88255274414894044026257412) (lf 16577331248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1810645) (lf 990888681219424304) (lf 1810645) (lf 1810645)) (lf 8389615707) (lf 1008913530458210348))) (node (node (node (lf 9597689991) (lf 86871082516508) (lf 9597689991) (lf 9597689991)) (node (lf 1369121227842879528) (lf 693632416530776078) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 140202833862815) (lf 3391779)) (node (node (lf 5838675991) (lf 1008923970718318620) (lf 5838675991) (lf 5838675991)) (node (lf 1414197357364863026) (lf 990876586591518746) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 15504023721) (lf 3440993)) (node (node (lf 122606218076303) (lf 9150621006130030886998) (lf 122606218076303) (lf 122606218076303)) (node (lf 12175328519692063621130) (lf 1062939679261327396) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16175177905) (lf 878307490654584856)) (node (node (lf 11745419427) (lf 1062946276330856496) (lf 11745419427) (lf 11745419427)) (node (lf 15101255881) (lf 999906878006476868) (lf 15101255881) (lf 15101255881)) (lf 139105067180253) (lf 1116999921649516590))) (node (node (node (lf 900812294652502150) (lf 1134990677302804504) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8855301943827497320592) (lf 120955809267726) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332689952801) (lf 3408183)) (node (node (lf 10805780631) (lf 6862999530218191224862) (lf 10805780631) (lf 10805780631)) (node (lf 4362592315) (lf 122056528871456) (lf 4362592315) (lf 4362592315)) (lf 1117019166727536808) (lf 3342701)) (node (node (lf 10625756950164884652056) (lf 806229005224329230) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1941709) (lf 13153992772) (lf 1941709) (lf 1941709)) (lf 9224480056518695862450) (lf 136352529055772)) (node (node (lf 11879653543) (lf 1112518865097424988) (lf 11879653543) (lf 11879653543)) (node (lf 1008923978503880856) (lf 1071977664975962192) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1148555360443547838) (lf 1116999922454822970))) (node (node (node (lf 113810124972175) (lf 8486340027006813945880) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482917) (lf 8707863079980758712334) (lf 1482917) (lf 1482917)) (lf 15369789603) (lf 3342661)) (node (node (lf 85232590831888008332066826) (lf 9298167911833444024360) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 999887084515360800) (lf 1581121) (lf 1581121)) (lf 1639378441399517284) (lf 3187075)) (node (node (lf 1008911880453030032) (lf 1112496870838009888) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 22549241934) (lf 122060555403356) (lf 22549241934) (lf 22549241934)) (lf 16443416757) (lf 878304193193394216)) (node (node (lf 1450157) (lf 8117306057544056471560) (lf 1450157) (lf 1450157)) (lf 14967070931) (lf 3416479) (lf 125357748936804)))) (node (node (node (node (lf 1597587) (lf 1135032463510175844) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 999873890375827464) (lf 131403384938639) (lf 131403384938639)) (lf 69825498701911) (lf 3195163)) (node (node (lf 1269907) (lf 963865983540641820) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 10335813658) (lf 4362543145) (lf 4362543145)) (lf 15369543845) (lf 3473751)) (node (node (lf 86441664369572614550798358) (lf 9150548933142830039098) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1026937276696404162) (lf 8191147092427720228900) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132507192058031) (lf 123158389719136)) (node (node (lf 1026919682362613922) (lf 2023494) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1761367) (lf 8191345257408394657840) (lf 1761367) (lf 1761367)) (lf 17114833147) (lf 1135014320024813612))) (node (node (node (lf 11208351879) (lf 125357748519012) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783057) (lf 6493992582353198022670) (lf 106114751783057) (lf 106114751783057)) (lf 140202699514015) (lf 3408169)) (node (node (lf 10671546515) (lf 1026943867054456860) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 8707854079378573721626) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16711999657) (lf 3457381)) (node (node (lf 8191210140627843104910) (lf 1144046261780856928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1925325) (lf 8707863092075386617892) (lf 1925325) (lf 1925325)) (lf 1007699) (lf 1116999920173121560)) (node (node (lf 15503515783) (lf 990899676335603763) (lf 15503515783) (lf 15503515783)) (node (lf 14430052505) (lf 122052099571782) (lf 14430052505) (lf 14430052505)) (lf 16980549869) (lf 878307492533633076))) (node (node (node (lf 13758734481) (lf 6862900447727854010392) (lf 13758734481) (lf 13758734481)) (node (lf 417827) (lf 9530507278) (lf 417827) (lf 417827)) (lf 70925010313249) (lf 3359035)) (node (node (lf 10805780617) (lf 9297969747952281223198) (lf 10805780617) (lf 10805780617)) (node (lf 4228341791) (lf 7231916398394055458848) (lf 4228341791) (lf 4228341791)) (lf 7449976939) (lf 3482023)) (node (node (lf 123705863954585) (lf 16577052686) (lf 123705863954585) (lf 123705863954585)) (node (lf 5436465167) (lf 130855037943876) (lf 5436465167) (lf 5436465167)) (lf 8121131061) (lf 783713201077731358)) (node (node (lf 101716168319113) (lf 7231763262812585050120) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376104027) (lf 8707863122861712195676) (lf 6376104027) (lf 6376104027)) (lf 70927023841345) (lf 954870336271843392))) (node (node (node (lf 927837191354318991) (lf 783713199668314140) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564857) (lf 87971265249306) (lf 1564857) (lf 1564857)) (lf 59930162520101) (lf 3195211)) (node (node (lf 119857371898002) (lf 9371909854331165917228) (lf 119857371898002) (lf 119857371898002)) (node (lf 12953575601) (lf 8707854082677108604960) (lf 12953575601) (lf 12953575601)) (lf 139104396091621) (lf 3416479)) (node (node (lf 15235080355) (lf 135800424497184) (lf 15235080355) (lf 15235080355)) (node (lf 6107619411) (lf 129757271130206) (lf 6107619411) (lf 6107619411)) (lf 974951) (lf 963877533915988008)) (node (node (lf 15906218149) (lf 9127378952) (lf 15906218149) (lf 15906218149)) (lf 16846119067) (lf 3211529) (lf 138551888470140))))) (node (node (node (node (node (lf 90119) (lf 1008923977362178134) (lf 90119) (lf 90119)) (node (lf 61027123601455) (lf 130851011411976) (lf 61027123601455) (lf 61027123601455)) (lf 68725718556701) (lf 3244303)) (node (node (lf 88520417992841) (lf 1144001175226662940) (lf 88520417992841) (lf 88520417992841)) (node (lf 1466519) (lf 738675006653104154) (lf 1466519) (lf 1466519)) (lf 64328208785445) (lf 3211601)) (node (node (lf 156132798865434) (lf 8265096203806836424750) (lf 156132798865434) (lf 156132798865434)) (node (lf 565315) (lf 11006427172) (lf 565315) (lf 565315)) (lf 8855504637150434525356) (lf 3309953)) (node (node (lf 24741763391493) (lf 90165322604580) (lf 24741763391493) (lf 24741763391493)) (node (lf 64327672045637) (lf 8707746005082144538672) (lf 64327672045637) (lf 64327672045637)) (lf 2023639) (lf 1116999921246863400))) (node (node (node (lf 4630814725) (lf 136355549569144) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176731410574) (lf 8781713103371979554824) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 69825364418591) (lf 3490077)) (node (node (lf 12080840850) (lf 1026922976333217820) (lf 12080840850) (lf 12080840850)) (node (lf 8120639513) (lf 8117450182627737239578) (lf 8120639513) (lf 8120639513)) (lf 13208400242012121219110) (lf 3195229)) (node (node (lf 122606352326807) (lf 1135039060378615872) (lf 122606352326807) (lf 122606352326807)) (node (lf 1646789) (lf 882795695508586532) (lf 1646789) (lf 1646789)) (lf 9372026984762366017710) (lf 136352529252472)) (node (node (lf 3154452519) (lf 16577691740) (lf 3154452519) (lf 3154452519)) (node (lf 12618104419007622332438) (lf 990899676335620164) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816731) (lf 109964250431534))) (node (node (node (lf 1188972293469052934) (lf 711652306021744664) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 132503030833297) (lf 8707601871202370748430) (lf 132503030833297) (lf 132503030833297)) (lf 9371954918370892693662) (lf 3326257)) (node (node (lf 7895918115861830975622) (lf 138554572242972) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980123829) (lf 738678305187987488) (lf 16980123829) (lf 16980123829)) (lf 16711983273) (lf 3506535)) (node (node (lf 35736342749213) (lf 806229004821676040) (lf 35736342749213) (lf 35736342749213)) (node (lf 1925315) (lf 11811815472) (lf 1925315) (lf 1925315)) (lf 2056437) (lf 107214463729692)) (node (node (lf 26940786647049) (lf 1112519962998456388) (lf 26940786647049) (lf 26940786647049)) (node (lf 16711852233) (lf 1071977664975962182) (lf 16711852233) (lf 16711852233)) (lf 69827243663455) (lf 131954483036212))) (node (node (node (lf 1671340) (lf 6862999526919656341528) (lf 1671340) (lf 1671340)) (node (lf 1466515) (lf 8117450176030667472910) (lf 1466515) (lf 1466515)) (lf 15101304993) (lf 3408193)) (node (node (lf 1515673) (lf 8265105202209998159902) (lf 1515673) (lf 1515673)) (node (lf 12953575583) (lf 8117450185926272122912) (lf 12953575583) (lf 12953575583)) (lf 16040960235) (lf 3375481)) (node (node (lf 123705863905425) (lf 990890334647713818) (lf 123705863905425) (lf 123705863905425)) (node (lf 7449731087) (lf 15838576710) (lf 7449731087) (lf 7449731087)) (lf 7852564533) (lf 131954482855966)) (node (node (lf 11879653513) (lf 693629114774667272) (lf 11879653513) (lf 11879653513)) (lf 6107586587) (lf 70926889590849) (lf 131954483134528)))) (node (node (node (node (lf 286739) (lf 1026943873429831776) (lf 286739) (lf 286739)) (node (lf 11142328850567662002214) (lf 8707745983091911983112) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 12839492372788973043740) (lf 3375385)) (node (node (lf 11879456905) (lf 1008898681950502940) (lf 11879456905) (lf 11879456905)) (node (lf 2023591) (lf 107762474844186) (lf 2023591) (lf 2023591)) (lf 15906676963) (lf 3375445)) (node (node (lf 18144022454287) (lf 7896044232040197341236) (lf 18144022454287) (lf 18144022454287)) (node (lf 1859779) (lf 129753378816036) (lf 1859779) (lf 1859779)) (lf 1957999) (lf 107213659177000)) (node (node (lf 55528894341157) (lf 11811577904) (lf 55528894341157) (lf 55528894341157)) (node (lf 1745107) (lf 1062946276331012144) (lf 1745107) (lf 1745107)) (lf 2040053) (lf 878300894926897196))) (node (node (node (lf 1543626759) (lf 1144050657881211000) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 6493947546356924235790) (lf 35737416622125) (lf 35737416622125)) (lf 140202833862871) (lf 3178785)) (node (node (lf 14228553880) (lf 16107765788) (lf 14228553880) (lf 14228553880)) (node (lf 12953526425) (lf 990876586591436826) (lf 12953526425) (lf 12953526425)) (lf 16040911015) (lf 3211615)) (node (node (lf 87421577519247) (lf 9150593983432754987092) (lf 87421577519247) (lf 87421577519247)) (node (lf 745551) (lf 90168543985700) (lf 745551) (lf 745551)) (lf 9372022478413690945710) (lf 878294296514854936)) (node (node (lf 11745435815) (lf 16577822828) (lf 11745435815) (lf 11745435815)) (node (lf 14430150857) (lf 990899678751719492) (lf 14430150857) (lf 14430150857)) (lf 70926889492573) (lf 1026927929101942830))) (node (node (node (lf 756688309946753158) (lf 837753097467166744) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 132504104607889) (lf 107761669537806) (lf 132504104607889) (lf 132504104607889)) (lf 70925010329693) (lf 3473717)) (node (node (lf 1261038684137005078) (lf 9371720695450234617886) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 138551351525548) (lf 10737991712) (lf 138551351525548) (lf 138551351525548)) (lf 1117024664420122824) (lf 3244397)) (node (node (lf 35736342732825) (lf 882803942382665736) (lf 35736342732825) (lf 35736342732825)) (node (lf 1679557) (lf 130853695766576) (lf 1679557) (lf 1679557)) (lf 2056403) (lf 117660831105052)) (node (node (lf 92919941079177) (lf 120952453726259) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101141145) (lf 129750962896966) (lf 15101141145) (lf 15101141145)) (lf 140203773386943) (lf 109964250529850))) (node (node (node (lf 9961593105864873598986) (lf 7822257240352062128152) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11363716797751741530148) (lf 78073916080142) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 6778806307) (lf 3227973)) (node (node (lf 1269787) (lf 6862999535715749363752) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 1071944679626948640) (lf 12819226783) (lf 12819226783)) (lf 16846282987) (lf 3473785)) (node (node (lf 1008894837821472912) (lf 882793492458659872) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 130856783569038) (lf 15838576720) (lf 130856783569038) (lf 130856783569038)) (lf 16980549845) (lf 878296496611885096)) (node (node (lf 59926672416805) (lf 720650712538939400) (lf 59926672416805) (lf 59926672416805)) (lf 14832853203) (lf 3162371) (lf 116561655914580)))) (node (node (node (node (lf 1335431) (lf 1135030264486920288) (lf 1335431) (lf 1335431)) (node (lf 105015240155279) (lf 1071931485487415304) (lf 105015240155279) (lf 105015240155279)) (lf 1135028616763703500) (lf 3490073)) (node (node (lf 1204243) (lf 1135001672419213340) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 122056126218266) (lf 3825639465) (lf 3825639465)) (lf 15906676933) (lf 3359063)) (node (node (lf 52229017165839) (lf 9298122882434240004148) (lf 52229017165839) (lf 52229017165839)) (node (lf 11953940565910645915652) (lf 792723699068698660) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13503584176538449985582) (lf 107214867136570)) (node (node (lf 125906229469349) (lf 13154803780) (lf 125906229469349) (lf 125906229469349)) (node (lf 16443416773) (lf 999895880608383024) (lf 16443416773) (lf 16443416773)) (lf 8389615675) (lf 1026927928967725100))) (node (node (node (lf 10134560903) (lf 1008893187614048286) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430828) (lf 87970459942926) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 140202699612375) (lf 3195173)) (node (node (lf 5838725143) (lf 1035945568885194780) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751532957909018) (lf 999883785980477466) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16712081639) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 9298185957018279116896) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1695949) (lf 90168544067620) (lf 1695949) (lf 1695949)) (lf 132507124990128) (lf 109964250251288)) (node (node (lf 15503515811) (lf 1062946277069520944) (lf 15503515811) (lf 15503515811)) (node (lf 16711950551) (lf 8781713136357328388164) (lf 16711950551) (lf 16711950551)) (lf 16980599021) (lf 1135014320159031342))) (node (node (node (lf 900812294652559497) (lf 6198817661073102192664) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8855301943827497287824) (lf 122055320911886) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 70925010329633) (lf 3424567)) (node (node (lf 10268893321) (lf 900818892124225566) (lf 10268893321) (lf 10268893321)) (node (lf 4362592287) (lf 129753110380576) (lf 4362592287) (lf 4362592287)) (lf 1117024664419893416) (lf 3162479)) (node (node (lf 10625756967207516225564) (lf 738668407637180430) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5436465223) (lf 120959433146436) (lf 5436465223) (lf 5436465223)) (lf 8389599349) (lf 138551552344092)) (node (node (lf 11342766217) (lf 120958292590684) (lf 11342766217) (lf 11342766217)) (node (lf 1117010369560772760) (lf 120954869743696) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1148553160883421374) (lf 1135014320964337722))) (node (node (node (lf 783713206245908614) (lf 9150422813661565763608) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2007221) (lf 8781650056275731136526) (lf 2007221) (lf 2007221)) (lf 8634112179769926238370) (lf 3162439)) (node (node (lf 85232590957989897477251082) (lf 8265096202707324796972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 70922862583857) (lf 1062937480238071840) (lf 70922862583857) (lf 70922862583857)) (lf 1639370194860933164) (lf 3219847)) (node (node (lf 10699552943005363372067) (lf 135800424103968) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 184724396580942) (lf 129757136912476) (lf 184724396580942) (lf 184724396580942)) (lf 9298276040562678857908) (lf 878307491728326696)) (node (node (lf 15906250925) (lf 8191093033839028895752) (lf 15906250925) (lf 15906250925)) (lf 16846151899) (lf 3514795) (lf 126457260564582)))) (node (node (node (node (lf 1597603) (lf 1144039662764933220) (lf 1597603) (lf 1597603)) (node (lf 131404458745999) (lf 74775381278728) (lf 131404458745999) (lf 131404458745999)) (lf 53332690001951) (lf 3277083)) (node (node (lf 1728659) (lf 837768490630152220) (lf 1728659) (lf 1728659)) (node (lf 4362543129) (lf 7231916395095520575514) (lf 4362543129) (lf 4362543129)) (lf 9003074083391570215076) (lf 3539287)) (node (node (lf 86441664369572614550765582) (lf 9150593969139103825978) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1026937276964839618) (lf 8707655926492527198244) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 140203907735759) (lf 125357412974692)) (node (node (lf 1026919682631049378) (lf 1466448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 52232641470535) (lf 8707854091473201627184) (lf 52232641470535) (lf 52232641470535)) (lf 16980599019) (lf 1144021519279570988))) (node (node (node (lf 747680011046158471) (lf 16107765904) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 132504104607919) (lf 7231862345302922264590) (lf 132504104607919) (lf 132504104607919)) (lf 9371954918371161194702) (lf 3457321)) (node (node (lf 14429642899) (lf 131956428505116) (lf 14429642899) (lf 14429642899)) (node (lf 12953542837) (lf 8707863086577828479002) (lf 12953542837) (lf 12953542837)) (lf 16712081637) (lf 3539301)) (node (node (lf 8191210140627843072142) (lf 9298276029010826690656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1695939) (lf 8781650068370359042084) (lf 1695939) (lf 1695939)) (lf 1007667) (lf 1135014318682636312)) (node (node (lf 8486285992611741450374) (lf 1112510067393658948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16711868569) (lf 129749620490310) (lf 16711868569) (lf 16711868569)) (lf 16980549853) (lf 109964250480692))) (node (node (node (lf 1409168) (lf 9150296712871999160344) (lf 1409168) (lf 1409168)) (node (lf 417811) (lf 7231916388498450808846) (lf 417811) (lf 417811)) (lf 70925010214945) (lf 3391803)) (node (node (lf 12416458905) (lf 900822190659158046) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 792721500045443104) (lf 8523341883) (lf 8523341883)) (lf 7315742819) (lf 3359091)) (node (node (lf 106113677910161) (lf 1112518859862933518) (lf 106113677910161) (lf 106113677910161)) (node (lf 7449731143) (lf 13154385988) (lf 7449731143) (lf 7449731143)) (lf 8389566565) (lf 878297595452440606)) (node (node (lf 12416524453) (lf 8707502788712033533960) (lf 12416524453) (lf 12416524453)) (node (lf 6241869907) (lf 999920072146010204) (lf 6241869907) (lf 6241869907)) (lf 70927023808609) (lf 963877535526600768))) (node (node (node (lf 927837191354310790) (lf 810734797835190300) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515687) (lf 90170288537626) (lf 1515687) (lf 1515687)) (lf 55531981545509) (lf 3244363)) (node (node (lf 119859250970779) (lf 9298167914032467279916) (lf 119859250970779) (lf 119859250970779)) (node (lf 106115691323553) (lf 990879887542419488) (lf 106115691323553) (lf 106115691323553)) (lf 132507057823917) (lf 3473789)) (node (node (lf 1351717) (lf 12013830180) (lf 1351717) (lf 1351717)) (node (lf 6107586579) (lf 130857722298476) (lf 6107586579) (lf 6107586579)) (lf 974935) (lf 1008913530189774888)) (node (node (lf 1941677) (lf 9127460872) (lf 1941677) (lf 1941677)) (lf 1810525) (lf 3227913) (lf 139651400097918))))))
set_option maxRecDepth 524288 in
private def p19432 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f9a254c57d0951129e2be84a686270c1c1894317860e0c5a188c30706210c561838314874b15fc1d246658afe2fca2c5c5790b1516362bc858c874f15fc1d345c98af61722192c309064903e602d80f881ef016c07b432386120c8a07ac05b01e901be02c806e84df0964137406b80b201aa190c3090641186633486188c6b1bb431a45f38cca17ca310c6650c411836332860c8cb31bdc32c40138dee004a31bc6f70c6d1a5635b86948c4f1adc31346b38dba1af2356c6fd0dc119ee37e867a82ef1bf40bb46a38dfa1bea350c6fd0d75197e37e865e8c4b1bf431246298e0618a2340c6b30e0d19e637286788cab1bd432a45ef8dea17ba33fc6f50dad19f637a86ac8a871b8c2a143eb8d460faa33dc6a107d50cd633f83348cb319f419a46578d020cd232ac67b066909ee32c827a8c6b195c13d45f18caa09ea0bbc63502ed004e2f880128be717cc00945ef8bde004a665c061067603f25fdc36100b22fea113c583044d305e2c18c16857b098c15e45d38b06174a1c0c30d07010c6618583188baf160c2eb41bb8b0a06ea258c585096107962b381e488ef0c3c23b431d86160c7218dc30b06350eae2c383aa99170db46654beb8616322a49ac57912691b661858bea8d631b643584cdb8522037c66cc273014d17f633685fc998f0fc46634cd784260a4236dc6b30db50c7e1858393063d33561818cce999b024c1968ccc99a701642fe8605008601ac064810d02dd333e01b8cce99a302346094ccf80720a4260dcc1b03991b3e36784f68c0319943004ccd81d6079c02b4c0184f6150c600865483bf077c1484ccb807a087403d4cc9855e029a097c12f0521331e1f78554998b0cb40284c4383d20a4232dc27b0cd2196a30ec6f70c391a9e62186a698df0c2c1a6832b18dd330e186834a99831f843f685df0fd132fe2d385d4997b00d4027478d8ede1e44118878c997711742064cb984fe088a65bc0e102dd191e3328646996b09cc0cc4c4b88c6312a370c6e10a851bae04e80ac8c5b1adc31646cd80320d2a024c6cd0dee1a1a023c0490002011a35ac6eb0d691a6e376869a996706bc1114cb1806a020403d4caf806a020402946338cca18ca656c4ef09da155261dc30b06520c6a348cc3b0d2132ae00e834a995303240544ca78b9e1112652c30f0aa9328e064804299431bdc3534c9f806a020403c449d86160d3c24e831a928302744a04c9d806a021c03c4c9b813a32661fc80fc992f0d4c64ac08300c1324e19d83370b0e160c21f461f8db2187a110c2210a5d324619c8c8f84ce09940104c8d8b5a13e2322c6b30c89322e1a68c6e991304940948290990f06a45f34c8588b60de2369c6b30da5111e1a780668887111c1a084429907147c28c834a9867160c1768c328bab160c2ea417181c205c2301c6030dea17ea640c395082d06fe25781be8d071a0c19a4c7f8cda1a1a2ffc6e50bfd31f63028c7b8dee1b3263cc4cb07b131de1dc844898eb061458142b784b603c415b4c7384b60ada145c28b060931c6302866d8dee19b2637c3930631197633c86e50c0d0ad6381865d05691936376864c98db1c0c32e4c6b816e1a5a634c5710159185e37885f78bee185c06745f58aba3192136c5f504d9319e247855498cb30f462e4c6381d60142135c25904d5304612d82dd01e23042135c55d04d530462bc82a701663042135c579053609aa630c0e1014d317e178852898af0f2c0534c4b872a104234bc5790ab62fcc2c68c570d2d304608e827b182218aa136c25904d9192e12c8579189509b6325826c98bb096413645d18b0616742e84c5b8dfa1a42628cc5101a131662248468989305146244c2f835630ba62bc7030dcd314e2bc8c5298ab02d4067463f8dba18fa329c2630b520af22fcc27b0ca617e4629c6e70b191bae37686ea98a330a43784c4f8a420892626c63f0dba1bba625c26d0c9617d4374858c989303c453e4c47854a15e412c855d030a09ae2c6826b188b30d4374413d872a02b209cc139051604f2621c6f70c61310617483048c271bb43094c3f8d3a1b1636e86c4987b30dc0674c3b8dfa184236fc5f90dbe150a61ccc190c1d30de3088c358dfa192a619c5a90ba930c62fc865304f51b0638186c0985f033c5fec27b17fa183a30ac63f0dba1852616c4af052130ae19680eb00a930a62fb861697df098c5f74c2784c6160c2d48554984b183c0674c238b2e0ad25f7c5a917dd30861968052983f1b04381860e983b06240e64c1b8d821c0c31d4c198e061a5a113c59d0ba508961128289044d250e0bc81be92830fcc07e4925924a25042ee8942982f0ba42ea4c1583fa0d5403146cf8d9e19be372866e98270d4c0304211842209ec3208c118dda195a354c6d90d51303e1838485004e0c52606c4e7069519ce06e80a68c7319cc3598638981708240364c09804e301e0e3802d008901b602c806c980b0abc1824c03874a150c34c8c018dfa1b8233bc6f50ced2ffe13d864917fb1c0c3294bfb806601b25fcc2f30b3a2fc25fbc6f50c05036606c82908c371bd430d4bf585aa0ad612d82b497e70dec1d24bf18b0610d42ea41b38b0a06cc1484bef85da0af25f6c36d00fd2fae1a7831a8a47160c29181bb837612c25f4c46b0915079614a8259031e09aa0eac1e503aa0a4249ac57d0afe24d25f3c46b094d) (ReplayFast.packedGroup 6 0x1b5a6efcddf00d930460498c109a87350c1b84de3805e044c0354de181ca015a66fccdf008535de10d8d769bbf182c36d85169bbb0d7401583751bb734e40224dd984ea06620e7c1cf02f206626ebc44d06b20dda6a9c33b1aa512a60d4846b0951375608b8da89ba7045437d4d8386b60dda655c3fd057632aa675c3611b051c1626e84e519d5172638285c8872f12641aa81fd072d095e0198bf70cee095c0364dd187c6041407a4cd5869e3352024c04909ed36360128312835f32c468b81ae8d5b11ac27086ad0cd1360e33b8bf70066360c035839d1b19373e01683229b9b02dc3324dcb869e0c626b4c02b06ba010c2ff8d689b9300ac1ae8d4f9a9e010a626c1cd189a16321c4c37b0711371e34383789b8b07142fc4dc380560d7437d86031b4937060d4846b180136fe05b8c5a9b7b17fc34483788d43163435086e8995732ac0804dbb86b60dd26dcc10d17d936de00d819c9b6b0d846c14db386ba0dca6d8c1190df536be21a82f30bad36b61a980669b5715e415380b30c6936a60158cdf008904f613082670279369e20f8c5a994f00946538da5804a010a6d1c35d00d9368613082670159367e012802313011bce379858a9b3b1a141ba40bf817e00826cdc35d00dd36661ae83749b2f31fc1ba4d138aba344a6cac5850b0614926c9c02b0089364604d80a6999f333c02a4d8f89ba0d6c32a4d8d821a11026c5c6e301e9362604680509b0f0f741ac8658883300cc191441388260cec20c41af80a2014c0d780da9b0b17142154d8380660c826c0c35500c135fe0718d7d84e2029a6bdc02d064135e663f8312990f321c6584d7786da01ea032c35500c935d61b68cb08a7302d414c80cf0c1e184460c8c35074a14e462e45a187f203fa0dac021191e06d4148459f8b3e16841a54d73843e04a403e4d718b3a17026b7c55d0b19089e1788521044d35b628d85d69ad702cc0674331866235a634483749acf0d741ba8d4500d935962ce85d49a57016408c83e51a5601aa6b1c3ed06d20d2a6b0cd370dad357e1c084e889d70e042754d5d882210641ed85ad0caa1b2c27c4d5b8cde356634486d69aaf17fc6544d558d5a1ada68dc02d07ba346a327c63f0c9d0bae175834c8c7b073431e848a811714cc0454c1f819e307c35b4d538692141a6a8c3f3082118f6350863c9a9f34e41b94cdf99be17ea6a6c6a90811352e091834c8a1b160426844e98a1a141c2cf84e89a930dac09580789a8f116c087835d1a7e0dca6a2c60d0d19350e32a86849a8302440304d3f8d0a2fdc37d4d3d821e01aa69dc45b06e534e6300868c9a6f19e43444d3587c61962321cbf70c8534ce00a80549a630fe409f4d2f811e3382696c66d062534ae306868298e300941b086fb18e20c5209ac135193534a60058044998b0394662465783de195a693c3990155195e26e86571a1918e631c81929a4b0b6c1084d23869e341a32bc6d30cad1bce32d86f29a430fdc1a54d1f804e121418b4d1d80660d840354ca9804a0c4c65480429a370f841ef80250642010c05a8d1a99530e0c6544d1b86260c541908323070e11ac6014d19865a015a007c3170706003a625c3ed1895341e1938d069a2f327c1778cb09a2b08240374c0b86ce302a689c29b0b150bb62d482ed0ba50bae17581009a230dac09a8c9e80cb023c03246ab8c1a1aaa687c10f0df50e4e1a78393064e0c62686c48517e5342e1ed8654988704341a64bf389ba13da076c1d71885036e07680db052104461f1811108a2186c5f94d0986c6195266bc07900f60bbc66b431b813a0402134c36b069503a618c831b092203a2007c097001e02b413481948267039c148411182220f9407a412f826604ba349c37b08d60e2424586b30d25316e1bd83a50712316c34c4d0787320c62682c65b0d3e0e9433283df0815340e1f1810f0c3e03d2680c0e3199d12ce29584b30a5d33fe066865b0d3d33f61b2811700d533ee04e8cf9872a039405443a987520e0267bc02b008533d6227840899e702340304cf186aa07f40334cef86aa0244032c1f900c9330e1b2811900dd3276053857501511bde095836b193913ae27584e989d2155212bc32304021284294419184ae064232eccc70aaa13ac1a543fb86ca33ba181c3230cba2fea12bc269015d04961fd85548117022c37b821b191604a40928c8903aa0c0c12b45bb88d606a425385650d861a8424545b586a214142dd85b5198e330c2aa4cef823201aa676c36d193d125e24b83270db1319e24a8c6699d7122c2a1c6b30a8533a6100823499cf01e401d829089270d9c249439789ce14c4283438d8bfa0c4a074c38d072e155206cc0e901b1339624c819a99c70e6466a4ce183e6017a060c291017a03040104cdf97ee01aa30fc61f0c1201aa27dc5af09f5337600a805099ab0ca418c4ca78bfa0c52643c33700c13046075805681a730a40694bf38d4a102a5f3c34f00c1124e0158c0a82f705ec24947078b9e0a42356c6ad0d851c0e1ee86828dfb0f8c07b411b8236196a1a6c09d01f90bfe17f8cd4863f0d3418f46fb805601aa06fc0d501be0a42249c493095611da37bc08b04360db403e46f5813a02a2376c1e100a91b961048bfa8dc7002403546e189ba082428b46dd83a6078c14846d786ae0dd235ec14518211aee1b48ca68d6f15f464346698afa)) (q (ReplayFast.packedGroup 6 0x1a0419883571bb6373c5968e5903961adc22a86c10dce16346044a85840e0cc45428b070d0e1a2c34485ff004a19b418a8d8d0aca0d6c20d86850cee1a041988ddb1c2635ec0e580cb18b61a5c22d8c09962617b617c85af0bd92a1620d868719420cc45968b2b08b604d454283e3020a10342d78b2e965b0094343866d062a363434485ff0d0a19dc1ab8ddb1c2635ec6e780cb0823199461f86b6840f081c5bb8e2316cd081e34485ff040e30245b341919cb606441988411142f1b5c1bc845f165d26365868b1114fe0d64724498b9b5a397c0f68c8c882300140c883311cb62c1c01286870cda0c546c6856507061a242ff86850cee0cc41ff830706ae39646bd8e1309ba032c62d8e2f0c8229fa0c8ce5b000a06446fc8b0f08220e0c6c686750c0230247304191804a1a1c34486370cda17fc6c68383161e071c02380450192002c6d681ed0321081e01286870cda0c546c685650d1217fc3428677131626345968207142d39866258bc8882337e46dd83ff1cb210445e441338d0e19b418a84790266363272dc00509da395436b8c8516c539661ab8e589bff00b46ff4e558d0e38a63368db99b1a00947304a1786ae00b46e78045142b07145f44005929a00144f640b980b63952002c005140a0cc44f94005940a001405c8a1706e902e650b8e65000602e2279c4dd09f102e634384ed01720c1c7338a0082670e0c72d40b989ba281a002c00506ea32141ab84ed14290016502800506ae27f2002c6871cca000c00284ed1402116c4a5861d060e09d47338311070602bc0568db90172087c10e813286230ccc3368ca1062213cc2044db984ea38a405689e3002a36e46e84e678cb2361c1f18a03026a278a732c6870cda398e1898e61862a0e0c23c8e5a9cbb39740ce4e5f86a6105a72dc1fb1cb5397600d80ac9cb709d4718c0ad0036067a6ffc357004a1a1c34286890cda19dc2ff8d8d062a373c6bd80450aca06a41bd86ac98a737fc2e3c6c50ddd145e02d8e30894b1b046294207804a36ec343866d062a0c4c2b286890bfe1a1433b868b0db60d6c7098dcf1af6128c252848b019a032c1bd86b90d7e196c3828c190dbe081c28b85c70749396601286d71bb61a1c34281c50cda19dc18983151b9e35ec2b286690712336634a86c697d32fa433486c10d711b3e5b884dd0d9e2c22071c0e319b11bb619686ec9caf0db410b4e5587c6363a729c4dd0d9d394619681e1195d393e7178a8c8d9f009c24281ef0d9d2e361ab8359171939360fd805e9c9713745a74217865a085a5e6c35b06ae2f3204dc0d7013602a2600c5951801392626e8e2e81b70cb406d40c781ae026c0634331981e009c24281ef0cde0cc43674cb587060c420eec1dd1969391e13a80ae9c8b0f7422884089c870f8c72146eb890a1c7a320c6eb06a60fcc3208dac9c8307ec13a82d080e302740fd82751bca017c053833b01ce0d340388e409c8704142054e41813a0ce419d8021069a05e40974657860e195a71fc2f908ae055a71ec05b07c634ec6c786848823118c1a983ed082138ee0fd8dd883bf07440ef4cc58102250e01a8cc4895f12bc4a145f18cbe17c271cc09d014d38be02d8e2e84ab12140f784f6842f00d404081ae80fb085c03e82e704a938de19d83490a11335e01e8cd6942f0d6c1ab8a16997b037465e4aef86b60d5c5774b01889a1164580465d86a219721a1c337068538d61af8d7a9c67387c6fc4e3186b238be1f28654978f0d6c1ab8bc69c5b116c22f8b7a97bf116c5ef4e2b84ce098c0804bdf88aa117c5ef4e29813a09d4056412587fa049263fc31318fe0de2713c36b025601f2673cc8919cd38962c380c3052114362c2850c9a5731fc6eb4d0384ea068231cc0270c710c9e1b28d2a81d30c9c07445d1820a340a167c5d1059d37561b28dd49c470d5c69d4d6b853235aa088c1050221311614d8c449ae715642c6417784ba05da665c083199510661b08418990f02046434d6f853635ba1fac36d1ae50ea61fa83a898970d4c62546cf8d9e0c52276c3531bc905ee276817a86870d0c2844e2186ea387e63f83149c3b02ec09f4e1b85f208da70cc1e100ad385e1ee84289afb039c6be4c5f98be149270ac35d060e016412f825d005600941ba85f30d19384e0168da49c230d5c6e74d0d83de3432707cc7f06e1036e06d80549a6703946994c63806a021c6314e0d802a02a2669c02b19a5382e05180209bf30d646fc46f9805633f22d8c6df0df216c2652c30d1949382604e8ca8893b0c9c24e404980921b5a703c023038e376a6a5c3f91a9534fe1ae8d3f1a7535461a98d508c7318e418a4df988aa0dca684c35d1a7514b61ee8d088a4f14b41a18526988b37e46228d129c0b0d540334e03813a03ea167c5d718660ba416745678ace3172700c41f1b9937fe2ac82a50b15308e6368c229bfb069c0e64dfb8ac631726fcc55d04dd37de2cb8c729beb0bc42eb4df38b161a8e2d886a30dd1377e1b38dde80631a2c1bb402f805e00c431a425786c2095a320c2cb082d083e31a8641041d0cd633783348e3b1c740104ccb8242332c0308015066e01e2699cd3319f137c6046805e9bdf08d414e82369bdb0144266804e8b7f16fc2aa4deb892608243214de997ee36726d8c3651b61190e32182349bcf0d1c2974de583f6019a6edc02d1bb6) (ReplayFast.packedGroup 6 0x9840554121839602d40678691071103e6154829081ef117c1bc40df81ca1bb2002c0df000a332c07b8a9281bf016c002831101ee325c06f80f902420f8c367830716322e6c5c48c0f06be19aa090cb3117aa394c5ca40f98a2e001206fc0050106037c1b68079002a038402f816d058a029a06fc00501ee037c0908a9281bf0014095831101ee0c1c06f85170d9e2e5c58c8b9b06c609ca06fc005010603dc645833506e200941d189a107c604a40868c8901be09c418080a7015e05d404b838308960c4c33586710c361aa407c8409056616b416643a384ce0e8a28bc0831c990e8e1308c6086e318644ff4335992e2daa188cb6f01ef001407b858684e7016c1f284dd066904461c18d8c81ef09cc07b811106220d6466583071c9619d41d14311999609cc07b811107462d3c1ad831106e2112c5a5808302561c12188c083060e1a1405c8aa30256119465b427381ee0444139835906ea1a1420d833101060c1c6658e4d131909ce07b8111060e332c64b82730622145c6dd868501722a5a28bcadf17950c4607b8083025611946a48ac500522aec6dd427396ea020c09584651a92389c5e38029007a0dd4111868905ca17fc0b980c91b4903de5a68ccb192e09cc5bb83dd153226ac4d68b6700b603da139c111004a2df4041812b08ca35247138bcd005200f4111837505ca1a240b985ff1945044654282730222020c64583f506da325c66583111691044628b80290a1e04445a245179996020c64583f506da35245a583a3062311341ac8083060e19d41b88687132a2644336831101be339c6078383129a2c0a1d1cc97169109ce54283310106322c1fa850f004a050c28b8ac504e6005401d85f71bae1a1c336831508f60e8c4cd899d19b62c1a1d1cdd70d0a19dc1ac83a31af517de2878af084e70cc40418c8b07ea0db42878025028601e40868b1706b211346eb8c7f0d0e1a141c1866d0cfa0c5470b847b074603846d080af133a2c1c1398ce68747375c34485ff0d0a19dc0128ddb1c22384c1d181cb038a17dc2534b178a1e2b14578cb6515bf00b40884ac58662020c20d812b08ca3524014811115760de422c805f03f62cba55dc0250d1217fc02180c902dd145e64b8ccb1576143c5ba8b6306b20dd43428677060e38442be89a3152a37fc28b4abb992e020c287841b1a9200a45b18111804a0d5c36b86870d0a1a2433686770bfe36340888314950b2d34287819116cd253613980ae832300946ed86d7038e06422c3c587000919d66eb8e4f0d09161e2c3861913f9161e33a86190b0e0c1c6658c97129a280c5008dd70d0a281c05c89e2929b020c09584650e0b3524713803d04460b9407081728b0f325c33a861906ae020c64583f506da0c1c6658587140211346eb86870d0a19b44a6894b13c6339c06f8e2f0e0a0c422c3c08319160fd4501894d129604ac23280df02dd110e2c3858308851c161c18c0f015e09cc4f94675940a18661968c628c0303b406c8056866b0cd460745fd88b20de2271c0e11c8d11b634f84118c32033a207c02d0223009408842d38712336435b41119bb635ec1918e13016a104207bc359004a0c1c1ba8ddb0d0e1a140e3866d0cb219dc0c88d8d062a11b46bd8565073e1c12077c4e30e0901c62c083d8800b33140028b4715a227fc5b780f713fe03bc5b7802509da398c1698de50ce219d40148009005a1aa43008c91008e0e0c5b68111081e272c038440f808e0e0c2768ab51c8a16bc55d411182222daa077c0ef15a10b4e0128e630bfa011402182bd8382032436340ef81de04d454940ef93fe2dbc07780f78bda2c22077c9ff150a36e433586710cea1aa430081050c360dac1f180ef03f609d40238de507060cec205840f089616b472082d305660b8c07b82bd021a16a42224a8598962daa363c2751c76006c053435f89ba0d7c32a463989ba0d7c32c45ed804a303c24281ef038e19d431c86011a5116ee1c383851805011e13a80af015a032400d8047038238ea1d4c2e90bad081e1c783a8826711742f64005998a00142dd813306b60d5c5c84133800a081c0998af106e904ce00289f9004a04cc1ba45bb8b76001410386c715962e342878a85158a0dcc6fc845f17492b16343866d181e2b1458b4a858a1e05fc5428b8d15be34ec6fc8b9c95bf2e345a28ac5804a1a1c33683150d1217fc3428677005a373c7098045019b1adc0d480cd18352a162878a851bf22d2a542cb8d0d0a19dc5428d7b16892a1601286870cda0c542408d8d0d0a19dc1ff83890d1e1b045a28dcf0d6e376a363c5bb040e001454286c715be2b14576cd5b181d1b1e625850f08362bb4363850f08362bb45788d3b17412bc6343866d181e2c0a576c45f06f21a1c596866d181e2c5a542c5bb000a2b2c6258a8506ae2e2c22d8e291b8d2a1620d850f150a0dcc5968b44950b116c5a446c786ae2e4a2ddc00513f1081e0028b4c832300b41ab80250d0e1a14344866d0cee17fc6c683151b9e16ec0224005800a081c0c88331158500160c880051caa1b5c1bc84ed15da116457845f78bee1b1a1d4c09f0751081e56b8191800a396c0c8820706622a1436b8c8516552a160028e5b0322081c54286870cda1a242ff868506623024583850f066200b41838e09131930261988b07004a1a1c33683151b1a159434286770d16))) (q (q (ReplayFast.packedGroup 6 0xb9c09b431986322fac19b833b18b110861c085ab0aa9107e2c182e901f104de09b80fb962e03ea20ec1b7037a382a109c213083a22d421388c0883b108420f88ba84272214441841d110d01de01e821300ed06c644a88970802224a093c1b1024d2e2e0418be6960303ac68c4057865a015a4b4c5210445015e07680568dbb03b4667461b97220c4a0fec1fd033511b630686f888870d5c012802d158a25a434386850d1219b433b85ff062635ec0228385016a0a8c23683a48607317c6b242ff80660d8418141e386ba043c0e9c06b17ee186a0d6c08100c505ce1ae866b0cde2fdc33b86891a3a36d420f8372824f06b4010409386da3032038c0eb1822078c0e98093025a049c71280710db9024e0758093088605cc17f8050817b30cc1798139027e32fc05e8100950b151c2a6849e93af02ec494c43502752496144827d03d51b8e1ae86e31a11240668e8d451589233e3368d5680fb01f41a78369119d23f6016896891f70d2412b48cf86163484074407d867a01f210fc21f17d9233610e812e9197069c1168c1c8c87190c47d88cd084e2402321c643119610744674643883e108447e449b893624943218928939b33f46a28df88d1f020403044af8046301a24dc5c30d1d07460e884ae84f3126c13c49b988b62c02370c3670dc10bae04e82ea818f00dc0634087810e32f24d4c5791b891ab624086ac92ab0d5c4aa86e4934b2fdc33b8a84933b02741fc810d01f90c0e29585250402128418143f586da020c64583f519cd0d7e184835e933702344c8c0eb065a3862371c6870dc61a124c6c10f1109261601181c700891976247865c92ff18ac08e41d5810a001203ec4ef01d100ee6bb803b043614cc03e81d480631b4c018496986ae353a4b3cbf318fa1b924b1c3671a290e361c68cf6928b03740b649278a420bc42e9423b847632ca347c9250d1e190e2f086428d1f176449346438bce2512036c64300d90ff61fe868e92c30204609495b83fe36b2371c61d17ee1b8a4a5c10f1a39251e0468be69193317408486270ca123162be846b1aa90d0e1a1852a908b232446285df117d10ce219842d069520e66b08e1083b30764032478f81c21baa07ac61d01e91b361b686cd17d91bae1ca80ae8d4b098413380a68aa70e8c032454986aa3252205c4e706a2358a132c08d1b01098e044800483b3037460140f7804a2e2a032c26500ca25a44cd81d912b602046c0406581ee265c032822b000a256c4b4899b03b30d74131826700660dd43428bf719fa01ac4b181d884cb09944bf80f704ca01944a58d9f08150996130826503f606640cf8499098e130c0bf80f70a920984422826b10711526032822b012a00144cb440b838e376c4cd41d980d6043c4b040f787323682032c99117c225a403280f712b504461cc8dca81ef154c2a480f70d4a044404781d9081600a4019878f191e27344c2849f0dd626e2205c35d17ee01ac0868cfd081625820ecc1f303b1102e1318267128d044607b840b0221258e086894782060fe44d441118506259c4a389530222258a4a9c1f5088d1a9620589a50c371a14684440b81ee2f344b040f7827a03dc094c08f0b7d03de087835d01ee254c22d810507c6186c31786a502aa102c0648383025103de087835d0df62fdc3428d4701ee275a4aacbf70d0a34ea30dcbf70c361b8a141c283050e098c13380fb1a6238aa032c99112d22f84131826703f201944a5895b12aa25845e689a5133a34fa4aacd471b5a2692088c45b004a25546848dc90d0e03243368111025107660ec898c980709841338d2697c32cb44c84bd783fe38125e6c3f31c55197624a865c800f001c0068d8e8d1f027415d810087171b7c347838a97972f6c2288bd6978f13cc369868b0dad02e605c868487d7196c1f54ba188f232d2024c4dd009107c60f881db04ea2e825d2c341082d2e86056801b1bb12e761c98a0e972717fc6ac4b91870635425c6c0f717c12e2e01686870d0a1a2433686770bfe0c54708804508f212840e084d081cf039c0974b2d810a16fa1b1c3e3020a0d8a3c7c30b191d1a463c7818b0f2d16fe0fa805e86030c0460745b98b7216fa2a2c5810b0a15142a58690872311745e8409f8722027c0544b0384ea2c0a58bcd3102011b8e08786e31ba12c0e18a831308f20e0c7184ac586ae0dca514c1b503720a42114c27f045118f622f8a28834b060c0d2422984fa08a2274c4e9013e2b12237c349082d06960d2846f0c792bc622c8a2895bf116452e4ac59aa6357a55dc10f1ba12a8e072831095330d9c1f281191b09015e0298d0100ad2a1620c8db51a3a2fec0d58669187e380210cc32d1bc1037e01480de842b085410c412984ce04a24cec10d01f526562c2858109ad263613082650331022604489428b6319bc3448d98802f376400b80de8433086414841d583aa094a1bfc37f0b61253605a8c5a81f3098407c47058df605346d944af807a12ba376c2a518991b3e6668a068d23127c26a4675802e0142325c02b19bd149e2c185268bef112c6d9458783e2340a28ac3fd0aa9119e6bc83748343126c2b881a086f30e0c696437189b2135c239849e86c716bc65d43358af615f428a431184ea38e213cc58f04f20e6c2bb430186b6365a159c1c119d109ce2338395082509c60708395015104ae2ae864a8253) (ReplayFast.packedGroup 6 0x100c203892e81f7092426c81b105fa092412781650192111c7028067010a0dc419b833b112603ec1de844116e6297454e81251a8e2822097c31916f622440b28319025e2b4c7168b6a825f065c18c8891014609d412781b3025e0b1c15f82c50ae600f41fb842101f20214449412f858a0cdc03340f985fa03e4448823d0492093c13a8197007a06cc2b982c5058e04bc1de8381040e10742e9854d0b4a104c443441d84c2172c6568ca5083a14a21c0cc170693153c1d542cf886e32fa097c275014602942b98261025e107416783490b4e14a42e942cf870211041678cad0a51108649d85d912790fde124824f02ca111c7028067010a0dc419b833b11260ef422088b112710d0e0e384d88633065c5f0428995ca23c457141eb8b5632920cbc0e5055607ac0d9819702d20b14442805e83d70b14155828903d6017a144c3cf04ea05a41e281b30ae60aac4ca8421060a0b9c17483f708e60a2424f83b906310a260d982ab02d20b1c162899508420c1417283f708e60ba41448343096110860518261058e0b140d98573078a09d417e83b901f204bc20e83f688270c2c19c8509093d07ae1278169060a0ee46d681eb00cd0fde01e84d683d723d423441b985ca08f418241b585ca08fc1824187854a163203bc5730a9609d4129403d87a209d405180a5036615cc25f8581058a0afc16380c904c2038407283bf025e06e403b81b1007a224c70184c709b2019c1298337067611d42208e0b005204940828a2d1526273454b4125958628dc56a89ed14fa2b440c3811911ed00f616380a5037206d403b888f058a06c413081b30ae6160425f80a304ea0efc09780e501c20afc155812507ee11d4705803d01f207ac17384d9045a123c248805f03aa2b747018105153d0fde1628275036615cc129cbd7088e127a092c1b3058a06d425f84c7010a094a03bc261058e0b140d985730b0212fc05280a304ea0efc09780e1057e0aac20982e7112603e403b803d00ea382c0be8125112a081c2aa83f7087e02146204413858a38140d980a5014609d41df84ad066e15cc13082c5058e104c072833b08822dd42c084bf025e11e4064844700be127c54284751c16108401484d11442329c5d644d184ea143445a44ad858a019a210c41b182e190a0dac261058e0b140d985730b0212fc05280a304ea0efc09782ab036906e60d983d3084106d617281b9036904be185830f067213ac24f4077912600f417383bf01c216040978077112a31041b5843f068a230a210c4bf115d100645988bf0802231a1a1c4e7068506ce05281b2863b04144c641b3858e0b1441e82ab014609d44488067063a12b40d9842102ca0cdc19d84d111da2f5c07288f289a323e4182431d858a019c19c889109a20c7413a8bd70492151426944ad80961ad40f541b3858a019c19d83371122059441e84d108420b1c1558261095a23e41e881b3117923e617382e9179923d619d833705ce0ba422448ed8362062426c483d89a223d4476883c825f380c18d8893025e0d041a28b9091db03944768bd703aa059413a842101920254286c50d161523b647a84d1063a09d4051842117ae0b141558bad137e019c19c80e509a628345908b8503de071c476812703d523d6268831d04ea10845eb82c5057e017c033833906760c6c47a89bf16422ea40728a0d0046134c5c281c71bb62e9a269c4d105fa092412780f9083a134a47ac05f02ca03240ea88f516722bf45e98abd14e2009c08788f701ca288247bc35d0c9523d60b280c9090a2b245988a8914860d7408780e513ea009432548b5969207bc58548b196f62b4c22b8b74880724fc2018932910b092449241b3849e06ca268c3d309a101de1478885116201da268c4d1112122c6449813b06d62e92268c4d111611436286802314011436500808516d635a452a44d1849e092417e82c500ce0ce4268850d01f122c61e78bd7058a0b1c155889102ca013413a88b5036212b445881eb09b20624479c447012a075458248b182ca0aac45848b591220594026842117ae225a458c2890609134620e84d0912f0b14223809503aa2d5a448c2c500bd223e447890b08062422447c407080a241a446c005170d12b645a88b0836306c444684ad11fd2236203840511ed136644784d9080a1004446488f91e623d42018890824b049418d44d9912e223a256c40311f110860728420836706cc26c4421858e2f840b483c508de2f5c15f82ab04c20f3c051827504ee0f441dc8beb095a0c1414682e90842136426a84ab0a6d10866638420895b09841558be102d20b1c1e283cf014609d418f83d10772118c15f8beb04ee11bc5eb82fd09b213542a28d6d01f21074256834508412fae49282fd049606ce0d984ce924b24941824be1858e02942094bcd98ee11a25d2c28f19ad2e4601e88c385120a3c4614b1786720d1c28548c3836a01ea45ec169060922c646188b1080222f235ac339024d0ade16e82b688c31ad42304937867e379a498c2a5119524b611686ec91e311442268ae091830d5428248bb866e2e9245ac8b50806101449848b5925a101c49b489791e2101c47a4445866e0cec222489582b60b9c09d41b985ca06e407c489382b604da376c1a70dd92216701810102b6221409b446f867a11ba443c41d09ad22161a08cd689d7142471b84ea826f)) (q (ReplayFast.packedGroup 6 0x21ea1ddc86910b602dc1dd432991b2246407880b3065110766118648882714e446843d9849e0ba40b282c5109a052406c843700ba05ac14b8849099a31e20a6c57d0afe22da0a4c24f058a05340ff81490a6d06e642d81b911b90eee42d83bb10d50ca62cb83288777165c1a5c0f106510ad616d82b4859f184c067426b853237ea134c2c5029a249c2d28268829b093c1748165084904ae078843e824b2ffc6fd405d81a6093c174858301f60c1413f82ad03fe017429b85210a320494095842d01b1049612781ff05d20b14069805d0a6e147c2908165024a0cb404a807f002a029a095cc830d9a006406d8094824b093c29b85190a420ba418282ad02ca04941678c830d9a006402a8094824b093c1748305056205941ec40d381a6057c174824f060a0a040b282c5024a175421c805d084a320a092c51f0a32172c1a5813a81a70ba41278165058a174c212812480eb09ac069815f05d2093c18282930502059416482c1058a05342d2812b027e04ec03a834b80ba32aa095c24f05d2034c0af830504d60a4c16082c50b96049409587ba829b17542e98439086a10ec0a687330291053620d812b113e24444878151016a0532135c2e9049e034c0af83050562059416082c5122621dc455826b0baa106c21a843b123e24740a8853884d70ba412780d302be0c1415882c10faa169c092814980ba320a092c5a50b4e093c1d4843d0695034e16482c1049e0ba416280d3024a052448987d511c6248c12c82991bf6192413585a70b4a09a4482818b1242146c0ff853684d3093c29083a90a6e140c134822484d7249c2e989050a3624840c5c57d0865052609282c1058a13240a480b311bd052615884c9097e093c6208143121a0a6448d8c3d0acd0496160824f05d205940698877056231040b58873058a219c42e884f059221e42b1840510da0eec1e3887110de02dc6d340d3849e0ba40b282c905820b1406985d5124e174c20d850f0a3604940a1816b0316219c427887910ca21d4439829b0bca06ac209814883170a9c0c5889f083a22020c5c2a7029a02cc0c5414d854e17d448a89110aae179420284610b150496174824f02ca034c2e9851b124e175416482c1058a0c1414982ad08421104092826b029a1d82220c579025623bc46a889f122a240c48880b30aae069c17081490bca14fc37944338356028a210c51b0a1e219c399884f10f2219443a8863034e09ac43981490bca104e29d8d130b8e129a135c51900ba10ca0b2c1651809034e16082c501a60a6c153886681a7153416482c1049e0ba416280d302d60c1413f82ad08420494135812b10cd09ae0a6818b825623520a6c145016617d42204125913e213c4548881111606a42ae82590af2163413586e70316028c453889b09fe148429b40d38b220b24160824f05d20b140928305055a11140a4884f110205340694149882621740a48474882705442094445858222944708873028a11ca092c2c105920b140a181251222111447041258286049444f88ad0bca344c3748c351bf504962c8841310ce21e42ae85e50249104e0dc88e5083a2452069c5910b120b24160824f058a104c2398475113e22b4427888b0aba17940598b510b16311437881c701a511d623a886710f215742f284051be511d605985f5122a06e62f28405037111ce16082c51222111620e8872888324542ab86170b1910fe0598328884b007405344218a3612c21a5c34b0a0614da20ec0b30be9104e46a812b11c5100e01384668803158c46443f789ce14c429243f184122d72018c459006213ea1f7c34101250ef61f8859f082d0e9e5fb84dd0caa0034605434187de0d0432e43818a120dc62db85bd19490d6e1ee85af19e90d260e3802304250d0e22b8a9886530b74639811d0c5a198a0e9c35d03a508660f38218863307e470242fd889a0f746a142d981223382038c32908ca01c2133c3690cd623ec13342ab83de071c6f542898b2e0ada039c073189d03d607a860484cf19ac3378ceb0d12112c56242538dca28da109c02b1b26180c605420f87ba13ec2d7844f1a9a1b42003c2090d961b5436980070cfe191c34586e1046e178c6c141d99bba359c1ba8d69038607243428bf700d60b84059820e80770db401d41b9854e155c6f941b38542156c0a58d6b186e317206cc2e9197d031613a8e5c81830bbc06040bf818a02fa068c0b506f60e9c61c80d080a7014c01c80370c01014e028805303ae03620d8c4dd06ce1a0a0cbc1d9133d01e60b1807880db08241b3806c805f14042ec87ea800f0d6c26e86cb0cfe0cd436a864717ee08243708c0b00de08dc6f782d9000e109401785990b9104be13082670ce5049668984050d4503ee2a9899e818710ec17980c30692175207ccd671ad2376c34281a705462fdc0e6806b0c76028e17080b3186101de0158ca6807b0aac16382c5036615cc01e819701ca0c644488165014a09d403b8095124a0c140dc82e705d2111c702806704a6075419b833d088a154425983ab0a6e028c07c889703621364447812508ba08b414440f996a22ebc5098343164d028e4228213176901de0d982c500ee2244124824f01ca059413a80a3014a065c01e81b30ae60b1415f82c7025e03ec20084471c0a019c0428371066e0cec44983bd01f21104092845d08b2113c57a41258842) (q (ReplayFast.packedGroup 6 0x7fc0c58581061611ca0c5c18b03fe08bc025830f051610fc113852305e2133c6b2841b104e0a842f5881317f210bc3b38809016e1a5c1e08800887f0a2c0c5822f09e2012c187843f0a6206ec26b8787099a1fea26bc2a10bc2207c412855908d61a84244443f868e0ce42838491104d0a2e0c581ff009613f414581ff06160c342c1859d08ea319a0c5c18b0eee1f9c26687da83ff062c025843f03fe103c266842489a320bc2ee882c887f062c02584330f0a13243bc422f831607dc025830b00320cfc11787770ee213443c4843f0bd21e143bf85311b5e134a268c04b03ee062c11784d70b02134226bc7710eee0c2c00c833f08661e1c2f585e10efe1e2c3c28bf90a62134e03f819a805f1fa43f6802f0fcd12462f385e110621404415422f8316012c11787a5092207fc21b4491809612443dc858309a303ec1b844918bc21ecc26587b4845f062c0fb804b06161244268822f0b0211ca268c30b0b0611ca117c30b045e1f9c3f680fb0a6212ec1b887e50a26271a117c30b09a2178441380fb0a020dc4117879a89a30c2c41580fb0a020dc43cf822f845e26ca248c18b03ee012c1858019067e12440ff819b00fe0fc425a882d0bd6178440b8daf106112d602584450bce17746d7882e87e3012c3f587e90bb217943f68daf0fc107fe1a383390996131c282419b949e0fc45a1418b8316063c0ff819a89230d1c19c833f0a6214a425a850483370d1c19c850909862c5a0c7c30b046e11ca0c5c30b003e062c3c280fb0a0213f43b7878103360b1c3b9818f091f260c1b844758aa626ea239c99706e1062e0fb804b061e1e243c2853108e61e1c2ec85e50f161dfc17485d30bae36bc2c885a9083610bc3ad87750efa096c05b847504fe0a4c15782a909621cbc3b987831ade1b9c0c582230ee111d6620814306961d12239c7850f1213c41a38339096e12fc3c1850b0f0211ac2af84890d661bfc16087450eea165c2d98405080e1dfc1e1877a88c31e1415687e6888b179c2f488148883006419f807b02be01fa21fc7890bba1e2a21ec5830b3a329221dc347067e092c15681b50a5d10e63fd87fd0bb21ffa21bc1dd0f4910ce2198788885b10b441144338eee179c3c3442d9042179c3f244258fb61fec2f387fc83ef14d411b80fb03ed10861218724881f20a441385e70fcd0f6640988290bca209a1ddc30b16ad0a2e41585e1104d08de1858998844320ac2ee882883fb0c2c5664153803e006400e871c82970d141dd404b80962dca026c605119e181a025c04b16a20ce40fa8066809707f456d828b17ae012c5e7833906623794597404b845601345eb8537000a07f4032834506720c3c1868357009613b40a585b9082e0e0c2018b1282970d1c19f81378b0a0a3414785830441012e0268bd7045614dc287835706ea1a1433b868b0c8a001419c804b026e019c20e8345003a07b41608075046e04041008937094212e420c874b14e6041451a404b867201845eb822b000a07f404a83d908421de40f0804b0e6e052c0a98901081e29ea210c35706ea1a145fb822b000a08c41198bfb0f2629ec0fd840f8662292a1ecc22b17ae00140fe832d012904de3ed84c1099a12e426487e30eee1f943f48c530d6d01365eb81fd15b61fe411581fd0e4a0a2c0028095009a1cec19c801d00ce1d4c0a2814f0ece1f9c1608281026d0e0612b868483fb10740418a5d083a02345048b6905162dcc0fe838116a2046e0128ddd038a072c01285b106260c54019835d0dae385441c8d670d0a1a242be86b7040a2fdc33b85ff081e1b2408d86fa83fb01a41c08b510516143c10483d9004a0d24249821317ee07043428dbb166e07f429b82250f6507f600f849903f90f661b3838116a210741ec86e517ee1a141ba808d143d0e06048841c839b028c31d81cc83ef0d1c19c81f70701107619c8060882703ac1968d88809f0704064804e87b30ce46798a1885170c2c5af428185020a2a1ddc01d01f90ca63728d451b75092e156824b188107763db85e70f69038e0ee801b01c50ad61538c510ab616320dcc2a31ae5034e2b1818504de193c069414d819e18540e6412585ba041e078842081b30a642b18c6481a708b46fe4075849e0ba4162816501a601740a1814901b210dc20d810700ea220c423853910fd01d60a480d9086e0ba42d385d30a36041c0a6824f02ca0b140578927083601740b5814300ea096c16482dd03722154426884b10a621441ec81ab016e04920dcc1b90b2e0ca444c82b5054e0a8c4508889078e31e215ac0b3056a3092194c59704d6192415a8539113906e645185391171041e12782e902ca0b14057814901b2106c164805d086e05ac0a180d300ea041c0dc82dd01e202cc1a5811d0a7a165c31586130d360e940678299122d06e606c841b086e0b140dc88dd0a7223a20dcc2e901b2169c2e9851b124e106c162859707760ca40dc88db078e235a1ddc0d9083610dc12d8299082609ac16d8649077623ac473857d035602d461843bb84d6194431384050215041e12782e902ca0b140a485a7124e036420d843700ba050c069807505920eec083885910c20b6c212841d1bf5109614d829710be132c42b44219bee04243138662820f052406c841b086e01740a18075049e0ba40b282c905ba03c4083862318da18a4144811d016e) (ReplayFast.packedGroup 6 0x3204234410b83ba06ac1858b5b04460be411882330cd21b0c312865f021616bc3eb82b70ed50b3602a82cd0b0603ec13b8ca4858f0c3c1868277184d01ee1a2801d020201ec07e421f89a2179c2f0883080f30b1c03c8339067d01e600e80ad072a0074056856f00aa00bc02585c100f2167411b821f0fc10b1e02580550fd20b1c19c8079067f0b2c03342f7803a02b2163c01d046e160c2ce80fb194a15bc6344237846e20642f08814846f17ac2f1882e8467103c21984c3103a179c40d421f8bbe1fb20c2c30f061606140c487cb103a15cc24f41f789921ff20d9c3cd0ff9059e02a802f00961d240fb81670eaa06cc2f485e30eae1d642b48d708367059c3aa875100e70f4400e807282cf07dc02a8749005e012c15085e70bd617843ab87510eb235c45fc856f0ae21d0c3a6874703661cb40b38469083610bc635874e82cf1d440b3870a83ef01543a4804b061e0c340fb82330eaa17843ac8583043d08ce02a874903ee0c3c1868581043f03ec2dc41f780960d1419c84150eae105c2f383c30ea906b6413882b0bb220a203fc5df104d01ce1e180a880ab063c0398055058a0b24025801d014e02b40b483cb07b101ce02a80730842063a039c055003a01fc1628269068e0c2c00c833f00e501fe02a83470616006419f81ad060a01ce17282e905ce14ac03f8072835b0bd402a82b108c20aa43cc87c7188e209a02ac33900aa019a0cdc7cb188e20b20c5c7950efe1eb43e080d3102d01560c5841d049e066c07d802f00960d1c1a28019067e0b1416082c900ea0b442d58537035a06d4182852f09660a3417384bb0972329410f8577012a0f1402a41ad803a0b14664419b883a062c15881b5096e00bc1278c410335062e0c5841c833724dc29b418b8316063c2c080fb068e0d1403a82c1059216ac119418b8316063e19c80668317050c017830b16b6012c16282c10592062c0b581630e4e1c2c39487170e2a1c342d7829b01e210020c5c2c905a201d420e4171814e0abc620407b886a30ca03cc01d014e0f14056402f83ee05c42988079044a01e4163818f035a05c4298802f031607dc025830b03361e843db87b504b20a5c2ae85d90bca1ee43d682e90ba60ea42178daf0b521eac3af87a3016e0b7403d8237060901ee2bc830f04fe12c43d881a90bf101e6163818f035a00bc0fb804b061e0c3400e807b05820b8c58b8495184e0b4403c826999920c1203dc2c7031e06b40b88531005e07dc134807b05ca32e40da407b803a00bc0fb82c700320cfc03f807b05ce05940534269809609a403c82d185a20bdc40c85d9102d0bde2ef85e510610b46416882f0bb6205203cc019067e05ac03c426988820d1400c83a91a9209a416842c7805e09ee19c84ac82571d943a887d102561ce211bc30b044a066c3db87b50e2617940b587ac835b03ec2c083710b0203ec0d682338b1e32920d6c171005e12fc1a383390a160ac429881f7068a0c2c00c82c10b5601d462083a91a9208940cd871282e30d1c19c81ad0a0a05c41a38339035a141401781f7061a08cc163827b046e319a163c30b08e909ee1a383390a120b04162804b07b20d142d582e9060a050c0b4816310521f1c39d876701660362119c02f003a0abc0fec2a9014d06b60c581c1035a09ec01782c703160c2c3cc87c7030a260424741ad859200ba039c19b0f6500be03987e7031601cc0fe87e9054a15e402581ad005e07dc278850109fe14c43f587e307e217942ab87630fc20bdc0dd89271bea1f942d4842f035211ac3e687df0912096c11942f78616006419f84d30f4907f603981fd051713243ed41fd80e61f9a0d6c1fd00e6062c0fb87910fce08b43d28531038209ec19c830b044a0a2c0e381ad13f50a2e1858b0484f7007c672423385ba1acc05b827a83770c3c28e81ba845f1a440c281890f85088e1858b4283fb0c2c0fb8b42833b08bc26084bf084901ce18581f71686012c03982f903f901ce0c58233033a012c039822104461344264828a853b0a3c41885e3102d0a3e2f485dd10310a2e3fe85dd0ffd01ce0ce82f500960d1c19c80730a0a08be2078171898a1fe2039c18b009608c40ce82f503ee08bc22585e90f6e1ca40398170845f06740c58531046208bc3db881708ca37d2117c18b033a14c411784bf096e012c17b8231053a07dc278801f0032007414587ad0e3a204440789270afa06a42af846b0b2216a424487d10d72096c3608c310dbe12a41d0880700e60efc3b280b30e710a2e0ce818b0a6208bc25f84b701f6160c02582f704620a7417a830f061a36bc145856b07a2329461383b708ca0f0c2c88df50f461cc43d487b10f5e1eac12d80b50ac20dec2be8dc085170d1400e80fd17de0b32117c04b05f208c417a830f086e148c4938df5085a16442d4841b035208bc14584450bce12d421787d50ed2202c05b834b0ea90a2e41687290fae205c0b081670eae1dac35e873e845f17a42f5882c83ff111441685eb102d06760c581f703fe0672111c5e109221e7a0ffc26105ea0704185833f05960dc42c2828d051e160c4d983f70466088c3c6419d831607040fb804b061606740ff822f05160dc44d882f912e10a2e4d982f912e908be0e0822e83ff0c2c0ff8371136625440e38982845f006461541ff9362253c0e38980833b007c24c819c8317))))) (q (q (q (ReplayFast.packedGroup 6 0xc3418780a30fda01cc61387cd04b6029406c87e90aae012c2f287e10b060984652859100f615e4207802f02121d8c1f882f300f204e428785210a3604ec39a8069086e10b405882a705b606ac32d846904221c041ff822b0b6613c40024109861a0c3c05180550fda01cc61380a501b21fa402585e50fc21d241a28339021a03c40a28735078a105c23440c3861a0c3c05180550fda01cc61380d90fd2012c2f287e10e92030c1dc876301e2051439a407380aa029406c87e90aae012c2f287e10e92028c3f683450672151c2ba80730fba105c3b18407084a0ed423487df083636fa06cc055046d029602a80a501b208da083c3d30fb50366052801d031e0b1409e40a5809603640838109014a1794051815b02a50426127816b07b1041e06c804b00aa103c083853307e1041e02a80a5009617943f081070146015409287ec81b3012c05285e50146015406c87ed0fc20424092c4651865042602580a50bca015406c87e10212058438c410981b20294083c14301e301543b187cd0b2e012c2f287e10e920adc07886610cc6189c08484070fba059c16e825b014601543f6804b081e041c6d540d9809602942f2814301460d1400f8019003a04940ad82d107b21c74174815f02ca1d9407e873901b21f4412d859705ba0a240958661083636ac1d48d6d0a4220440d587ac82b7012c2f2812502860d1400e816302d605a407e870d0e561c240ad80d90e2d056e05982e90e4a096c2cb82dd056e0d2c330841b1b560ea46b685210e4206ac38941258ea205ac38540a580aa1fa413d80550fd21f240d180a5024a09ac39e4125902a01543f480a3105e050c1a2801d02b61da407e8755080a036409287d481b30ba432940a580aa1fa4051882f05d20d1400e864918da029439e815b0ed203f43aa82890ca61f52052c0a3105e029405980b50ed2030c40540a58f92050c06c40a380aa012c2e180a505a206b40ae85d90fd2067405181a382d61c9a051c04b0bb206cc05182e3003a09a2051c04b0bb21f242c9857b068a00743ea82df03661d5408080a30f0e0ab425d843b036a0c1441087b505ce144c3b480f11535028e1408563052e07ac3da81a701460c141738769056e19843268c5c8147096413e82af0e7a37ec32480a3034630c20f5c29704b20b940dd81b510420abc0d4873d1bf619246368c31056e068e05a8769101610c409d41998f361f2400f8787033208b463a419d814a0154025815d0bb21fa42e181ad05a20aa40d182bf009617643ea875503660c1414082e7007a1da439e80b3028a06720d9c24f0e4d068e02585d90286058c0b487690e7a1d54059819d057e1f520cec593056e03c41a58663084e189c4058109080e0eb4401415d809602942e182d1003a05740ce83cf0151067602580a50b8610e20aec0a500aa1fac02585c3035a0574127872882bb170c02580a501f601543f5815d0aea068c16882a9033a0c120d1c347068a0a3417181ea833b05ac394415d8f9606740ae8788833b012c05285c3035a133421c418782d60c120aec0a5105a15740c386e9186a0a6c62e40a5809602940ae88290bb6204a052c4c90ffa132402585db014a053e3f983c30fdd029602585db07061fcc00e83d10151015602582f5014a170c2ee80550366087a052c0a51062012c0ce82f5105a0a840a7881d0ab2068c252822083470294418804b033a07fc17a882d0542053c40e8425076a20342ac85791b5e0bb43b587d705ae096c05b85f90096103c0d184cd08650886207850f0a42146c21b842d03bb06ac33441a3881e06a40d3842d037610da0cec0a5009606740d98222833b02940fb414f80960bd40ce411f918a1fda052c0a5023e012c2f4814f0096088c26487f282bb0f343fc414f814a047c1e6874a828f1fdc25d8778823f012c2f38754820f041c28d8521085a06ac21b41078346012c207830f096210b40d581a9086e10cc178823a814b012c2f485e705ea0074110840f03fe087c05280a70e7a02a4163829f029e1f5412d82d5020e1da417984b5075a10d46b68521101610b449a81dc820f02cc14482cf0cc1029602585e9044207fc10f807b05ea103c2f380790ed2051c08382d7014a0ecc3e4815d1016096414a8dfb0faa15fc05b8649186a16a46198c310c52199c493841b023e0bec1018436820f051c00e80ad10060b1c20387d505aa041a110c22107a20f4c3f9422180960c3c186801d193a02a41e183c707620a74111873918f2201c61384b7053e053c3bf857f016a1f4440881a9019e096c16a8bfc83bb10dc05a8c2e82bb00743e480a7052a37ec3248c6d05121da403cc2f302ba275a039c2f317e1015614e87ed0fd6176c3f0402f84660ce419f8073009600bc02a807903ee0882039c04b005e0154039828e80ab00bc02a804b0fda1fac2ed80730fc100be03c8055005e077411bc28b0fcd08ce03c801d027b315c056402f80f200bc2b4859d087a04f42e041dd80f2012c0398223099207743fe4223905217a440941dd8bd21fca039c07300f1042e11b8cc080f30154085804b00f21fac017830b16b616bc1a283390776105c02a807902161fac02587e90bca1f841e0842482cf0f1439a410b809601e410f816703fe01ec19c806717de01542078061048e00bc29b85210a3610b42878345059a16442e5810b02c2) (ReplayFast.packedGroup 6 0x2fdc6ed81cb10722b340028e21019e183c36082530d6d03c624b80f0821311645a840f1959e03c4081c0231bb6071c56540d9804a0362078c0f101fb009456640f1959a2b3c27880d986ae1b5c6ed8e2108ce20e434286890aca11ac33b85ff091635ec70986bf016a0a8c20840ab86ae1b5c710846710721a14344856508d606a433b85ff09162fa471a8e130d7202d405540d38032139c1b6835107de16d2061c02b06ba008c0ec40bd84ba097c2f740bb9b5a0fcc05240ad804a0c5a052c09d063603f4175813f01760b0c0534055813a2c24051805519f62c2a051c10d022e326458640558066074a010c019036e06f4010401d815a0f24053400789ba001c27b4019803a006402a407f889a240203dc357158a34dc1914079804a35a200cc01900f6007403c882d078e034a03cc01d00fe205c03d80d3014613341e487890e7e130440e81b90de230a43ab83af02a201e440640a38b12036403fc07b0782034a03dc2f5003a107403f82e9017a030c05180a500f6061c00c879d0552066c23040d9803a0362052c0c3003a02f406c40a38186007420e8249047a090c0528019014620b2061c0c307a6034a05ec07f003a10741a28149049e00640fb8019003a0d1c19c80d3105a1334260850b0a6e148405140a5883a0d1c19c824f04861422051c789100a1edc3ce80a50ab624b203fc01d0145012e4f48a2113e21b8c4ef401d820603c405e80d3003a012c03f83c707a602a2081c0d3099203c405e83390096049408540f1803a034c1e783c1015102f62c1859d01e203ec05e82f680ff01fc41540f1861e0c34081407b803210740b582e904860b040b282810eae01ec3eb873f189224a43b540d987b2012a069c0fb0212036408f80f101a60152078c0d902121f6c3f980f10ff5047e3ed87f30ffe178c02541098256042206cc0d90ff1042600c87fc81b304243bc811f0ff60a9402580190ffa03643fa85590b1a1bbc31f813b027a140429b84d50a361ffc2f082c90fb504f63fd87790fea1e4c49887a70376135209dc41d0482091c3d388cb0f25047e3bc841d01f6112c187830d0b020f4425f83b7029e006439b87f50fe215943fe82a3016a15fc1bd8569087a15543ff85910b461f3c12d82df02561f6c08f82410f4e069c2f88bf4823f00643fe858101f60dc400c87fd0b0203ec187830d0ad215542d187cf04b6164425f87f50a6e143c25b811e82570ce4092c2c900cd042608484cb0ff5042625d841d049a03ec00c87fd01b21fd408487db02d60ab421d83050a6e0a341b841098ab200643fe804b0382051c20e824d01f60a842f0858d0ffe1b9c3748227087a1b0461a87a70ae206ac3df866903ca143c3c985010a6d036619c856d1bca0362081c2610ae21552078c5eb00950366187830b09fa127a03fc07f1025034e2b4843c817b15bc21e40ab9832199202ac05500321faa051c019014620c2052c17f030901e61538c5480eb08740e840198b5a0062039c32f1a3501760e589a8805f1374356401f861218e200cc02f009602ac02e83d9003e093c00c401f80e600bc052804b015601741ec82d104963104154829304fe0ba44b4801f0f0e1e6c3da80d30f91007e2f2818a8033007c00c801d0e4e179438e4073805e012c055805d05a20f64052801d048a0b140b8405d80e60f3c017801d00ba0afc053405d8146029405e805d0e8204341a2801d0fb2040c624875880bb02f40868075005e029403c805d0582052c384871718921c2a03cc0a5005e01d4055807301b2042462082a9049601e40cc87b480f300bc05280ab00e601d406c810918820aa412582930aae01cc03a84b90982163458b80790dce1ba429b86c1186a143c078878303ba1dc2078c22f0d6e09bc3e240d9849608ac122824f047e1c9c38787130e2213042ab86ed03121c7a05ec075005e0294051801d017a1db417380d903fa0c1206cc24f0e5502f60178075014a007405e81fd188102f6127870d0a6636ba03ac073005e0294051801910560ed407885791012036411580750f8e0afc3e9875300f6096c1e7873b054e02d462487671b5e10d428780bd00d235dc10d82490f661e140d38d2480eb01cc03a83cf0e7501d603a80f0820f001404a40f18156209a039c0730ff1036601780a310560ba40528305055e0aa439d87c700eb03646b74073805e0294051807304961ffa039c0ab005e029408380750f0e01cc2ab8c4105260abc154872f01e21dca03ac7fb054a1c6c1278075188204243c982a90f4e034c3df4109988209fc1748968820f02ac21c804a81e3163406cc6e9186a09aa03cc7af0f021e5c03c87c2815702ac3fc83d3078e030e00e80a8815700bc15880ab0992028c3ff40ab805e029419c8c41048a093c0314079852e034a039c24f0e1d00be02a8073020e00bc00e87db078e02aa039c0550fd2012c052802f0f7a158c14d85e50fc201cc03c84248163046453e4079876a11a43ef83ff07821f7462e83890d2a1942039c05500961fa42f287e1005e1ef42b180a30fda106c21784350fbe1d8c05b842500f21994039407980aa1fa414d826d0d3101ce1e087dc805f028c02a87ed0b06012c187830d04c203643f485e50fc21d240398ca5184e16443e680c30fbe00bc20d84350ec603c415b80b7028a198439a869b078a19943ee402f80aa)) (q (ReplayFast.packedGroup 6 0xcac52a8081029505160a2815b95da2d5a0a7ca430102098c590834f065630ec0a5ccaf098620fa0a2c06513aa29c4040803504c62eb41a7832b1876372c0d78caf00a20dac26183c517ba115442140a38086052c0ad814f00d2028c4fd8953012a2f9a051cd3f1a8e051453f809d01450516711868517ee2fec33b8e11035615f41ab8d7b0d1217fc3438ca11a7e044c08a8033139a016422d83090046364c67b80bd0392051468241819516326c59e41739552326c5d8414f8086056c0a5814f1a4627ea0a7c173029e348c5a18b2d149d05ce6918b0482e3348c5ad415b8086056c5858a0102ba05ae36b8033139a008c02c835706121a143448bf70cee02f42ff8bfb1bc6374c7088d7b1b2615f40d581c90cb61b2434f83a50a820df41af84a682bb2e34019868517ee33f44a58d1d17ba267455e415b8296056c0ae8b2d1a46299a0aeca01172612bc6918b8482b7348c590414b86ae010c0a5845b1c461a1c342866d17ee19dc0ad806900b200cc4e686e303a62fec6f184191b6a043408a81ab0afa05a40b58c0f0096326c511415b8086052c0ad815d1c461a1c3368c0f165a29620aece230d1217fc34286770d0e19b422d822b02ba143c4f980cd805a009447e8e11008a033418a415d9c461a1c336845b165a05720b3c6791b69052e0218b0b02961a1c3368c0f16ed058e5968a7082b70d5c0ad845b1c461a1c34286890cda2fdc33b85ff02c6059c02c8033139a1b8c0e98bfb1bc610646da810d022a06ac2be816902d727dc64d89e082d30c2401288fd1b1a02f467f8dcc82cf19b40028357061228f44ec8a4712b2255c016802511fa36347088045062a03241c18385038a00bc37a81271455058e71186850cee2fdc343866d000a0d5c1848161004e303c23f831302c6016401989cd17f6378c20c8db5017a19942be81ab0b761a741f086c50cb2059627284a682c7277c0a78a6282bb0c2452489d9148e02e401288fd1b1a28ac064815c82b7056c2878163000a27d458d811b1485056e002815b02c7058c01989cd0dae1a1c0af866d181e28820b1c00514e20cc453041619c46009c70f415f804a0d5c34386850d1219b433b85ff1b1a0c546bd8e13090e25320aec3830de9056e59d8b1b0652290a0a9c3c5107505461f181271c861034272856106f60e2a0a7ce231a7212ba0a6c45f16a1052e7168ac4824f016c69a410389ba00cc02c8357061236ec05c8d6705fa1a1c342820d003e2fdc33b83df1a3a040c190401980320ef2060c0190181047e00c8a28817f006405f40f18032049a069c019191d031e4dc8afe8087010c1a980d300c1010e06380fd0085031e06980430432031a05cc0b91b75031e5678acb01e2052c08f80c70085052e0698d80828f161c5d081f081a7034c047804281a72b2c0a380d3012a13b44ad8c6f15ae2b0c1988acc828f2b2c069809517ae03c407e8acf023e031e0638ad7159a1b5c198868515862fdc6f28d1d0676310a063cad314fa047c56b83e300660c241ae805900ca2b344b6807f0dae359c1988ad50d0e1a141008ac306d219645fb867703f6136c68e84191b6a0434250839d04ea031c29780e3039e1c1a09ec0e50de9047e0698a3681fb0d3c671407f823201fa078c0d301e103de30f86fc81e32bbc51b8ad9159e2b2c6f486e48087010c4f640d381a6010c4a189ec81a7010c04089ec812700642738355012614c41b6840b01a60d0425588c106060fda021c0f10086051c56780fd01ee047c1c98533146e04f4566414781e2010c07b80fd159e047c0a34149804600b4184814a828f051c0a48a3682971a1405e8685023a19dc2be8e108293143c56981491bae052c56a414980b2008c01683090d0a02f40a4414b80ca17f44be807c829325ac08e41478a66143c51b813d15ce25cc4b7811d0bfa2ba209ecc0f04ce05cc56a40f38b0a149a031c36d010a14cc01d8063067a3652061c1f51b59010e07b80fd004603c4567802d06ae0c2408f80f3018636ec5e380491bb620e434386850d12157c23e81c3039215f433b85ff1af6010c05a8a3700b2359c00f80bd041a0df460040c3845625e44bd80c3147103ce011802d06ae0c2456c84dd1b76376c41c86870d0a1a240e181c9031206042be8c7b17ee19dc2ff84f51af6010c05a8a3700b2359c68e801f002602f4106837d01e6108c2ca812b07d504ee0fc8dac82570164011835706121a1c3428bf70cee2fec68e8e111af6376c1058511041a02dc0e486590a5a04ea039c05906ae0c2434386850d1219b45fb86770bfe2fec70880730a22195208ec059004600b41ab83090d0e1a143448bf70cee17fc5fd8d1d1c2235ec02281ab05c202dc0e486350cb618ac36484a708e219646c383e3023903de56780f101fa008c09580f6827718d41f1897e8257125c56b40f78dae0d5c34286771af60e740328ad7159a25b40fc83550a6a388423380f708f20e0c2c784e8823f2cb407840f9805a0d5c07c8dba81fb047c07e4125907206ac6ed8d690546073207ecacf01fa03c2081c0b70206047207ec22b01fa2b32081c62b0d360e9207ec3570dae1a1433b8d7b0d1217fc41c80251c26376c15180b503520532078cacf02062b3c07880fd023f127456140fd81fa2b2a085cc1f1c4103f607e83570dae1a1433b8d7b005a1a242ff8043016a) (ReplayFast.packedGroup 6 0x2d646c3800311fa0af46ed40199c461a242ff86850cee1a1c33684f108b605fc5ae80190009015624e8cf101422d6a011c49d00aa008a01ac6870d0a028c3444023808600d424e8023182a02045004035893a05fc01a845501562eaa01ac03516ad008e0118bac814719b433b85ff01990146003804300a237941a780bd01462cb41ab84f1000a0dac18480db1c7a03b468889fa81db01944f28965042d036e1b580651422271c10b40a3817a37941a78051165a13c41b58065000a028a05ecde500a2010c05e8b2d09e2001471186890bfe1a1c650845b069e04d402383831c862a3a05ec34f00ab2cb4278800516ad01460288054814728344df821681270d541a78bac80ab010c02a845f08b612745d7405580aa0dac24e80650126271410b8a0e8127305404089fa80ab0d5c18480431bca0d541a783731382270c5db8bad0d0e1a146508677107235ec2518135155204140a840519bca0d54050402380d2058c002401984560332003c00700320154021802300a2312c1c98043006627345ac406d8b02132c25e8c5f01d90156021802300a201541c9806d13f62584527406d9b5a381c0fa8b4280ab053c028caed00a200cc4e68b0d07da0da42318ceb0d0a285a028c4f1182607545768a3a8047008c287805100aa256c05e405598960e540198043139a256c5118b3d01ca026c07e832d013e112c1d583d480a301a46d68c13008207d404a40238126008c032805500a20e4c03689c5141e395c534406d872601b45274051805a014202acc13010a0c6406d40518082304c0218065012a312c1c9806d17622e1c22a80508047024c0218023189636b4609839506a6019402a832d01ca33e404d8d330dd6027c00d83ab05960f5c20b846f0b02163c26384bd08ee331a02ac0a3063202144ef40238a1e0ffc02a8022812701941c980f9029a28fc4c18092815700940558dda81f30e4c6098dad01f2028c5eb807c81f307e40428a4681470194083809500db139c298809306da3652027c32909ba0d5c6dd868b0db60cd418080251c2a03e200cc019000e013c1c98043014605140a7816b13f605541ff8b4309ba00cc02c830903de0824372806d12ce377c302860b031a11f424181830af631ec00f8645002613cc2cc8e1b04be0dfa0a7c3931609028e0a280a3029e0e54320815b1b5a07b426e835306ae0c246ae844b02be0dda0adc05b0726056a0afc68718f6007c1ed898a82b728c44b089e4829f381c36b8687029e2cb463d84dd072a19044c583db003e016c516414f8dae1a1c63d84dd072a36b4320898b03da0f6c024801f08f2016c18f8a9e81470e4c26e835706121b5c3428395189619045918e2f1505013e00c800707fe0d5c021804f00b200cc4e680a309ba36ec343868518f6007c5fb86771296378c6da837d074a1a6433d859509f207b46d640a395da00cc4e68c4b167d013e27883570612013c26e8dbb06021a141ca8c13189619040ea8a451c5e28aa027c4f11622009c2428e331826312c0ea8a768033001c03280a3029e013c0348353072a312c1b7801916b626bc074414d87262c92027c0a300862c3c0a6804f02ab023c609404f87fe013c0138033139a288c231863d12022b14087868702b627a20a6c043014605545878027065200cc4e68ba308c605344808ac5021e1a1c552815b8cda186a027c033009d05565a080fd08be2f920a7c95b000d05161c98b5c81fb00cc4e6802712022b1403d81130d0e1a143368bf70cee0c4c18a8bfb1b6a11fc0d58665187e129a027c9cd009d02f65ce8c6f16b5028e4ad80a30179036e1c98a68817b0e4c5ad40a392b62964050cb2d000901561ab845502be0dd2011c023005a0d5c03d8ac50d0e1a14344815f0cda19dc2ff8e331b1a35ec022848705a501466de8984809f057c36b4035805a0d5c0128ac500f61a1c342866d0cee363418a83210aca1a4a003cbd7014603f40288043000e028c01a804f00aa02f40948b4280ab00cc0f1845b1202273408680550252326c58e405582522a02027c0330086116c1ab806512aa0ddc4e6868517ee34745fd810d0402013c05e805516b2168464c899916ba0ae400a801b014203b40df80da80ab010c01981e3151d013e01981e300aa29fa01ac035009e05140a78145149d053e0448b42828b12140b0404f809e098c0948a3c809f28fc0448b14806b05141988035009e293c22d835706ee1a1411580650102053c1ee850f06be14dc391414f96ba26646768d75013a35fc466404f96b234445274035828a0cc40f7845b06ae0ddc34686330d1619145478105029e0cdc5278081006a32c464f8201021a08d40278154829f1a3c52741459476098c582405180a203f405140518086001c028814f0289054e37181d3021a05ca0a7cb5b017b0d5c69d868517ee378c5fd86770066273402c845b06120584013807b18fe36d423f80bd0afa06ac33285bb0d3a0f8436281651a85052e019845b12022734371810d17c6326c56041458066116c48089cd0dc604340c04051800e028c0a2804308b629641958dcb010200d40a98050828b028c5ad826314b101f652382631649001e0518043028a2ddc0a58b0b00ca0d3c61d8479000e2d240478be6800f00cc0f789cd1346269c5ba800700fa2de20a5cb7702b62c2a0a2c0a30086053c0a2834f1876))) (q (q (ReplayFast.packedGroup 6 0xdc01c816d0a5e107c0534035806a000c022802280770cec19b803a808b13c4002808d149a0cc44c88a3a806b000c0118019128e04bc5278999006a0fd201dc5cf025a112201ac1e9010d008e00c8003004614cc16c80911a822f9c19b833d006a350419e833706ae095c6ce403581f614cc6ca808b14aa276c07d85331b2a022c52780351476295c6958c0e806b03ec2998d950116050c20d8adf0885008e01d80230006348c1d18019006a27e45a180190a1e000c0a1804500b2264c4c78b4b1bae052402340458092000a01ac0331ace080c01a89fb06ae0dd43428677083215f46da8bf71a3a02dc343866d00b20c244a48045140601fc17e839f13c600bc0708cb50de901164a48ca10836352c4f18a0907c6049c22c85af09be13842dd8408806b050c28780351c0e0d5c1ba868517ee347408686890bfe1a1c6508033160a26640bd804516b20fec54780e1013a1bd41a68c9d071e1452022cd4b151e2d7c1f184590b5e0204204403b9a4600ec02240498286106c0848442808b13c45a18005149900ee69184f10076276c00289fa8077348c00c850f0006050c7038035160a000c0a180190a1e00d46918517149d00d61ab83750d0a19dc6bd88390d1217fc0128e131bb602d40e5810a8047348c00c8063008900660018023006a0064679835516fd006601a802300322f5c513403580460064001803519de33345024035800600d467983551a46008c01d804906522d32024ccf306aa296201dc355007500d6691802300322f5c5078a0b000a0ca44ef4023806a000c01180190d9d00d601184f10032000c69183a3006a020c00280611422271c19b80871a2e07a40eb8ce6806b008c52d8b4f0006008c00c835706ea1a2c342864517ee34740868a0701ba023402f816d03da0bd411c81c11601008e001801f0032008c69184f100060c246dd80b90d16191402480351996020c00289e500be2a7c0438c8703da0aca024c143020500d669180350092297c1808a3c8093293c1988a3a806b005c4ed40238032348c00184dd09e20d5c1848dbb0d0a012401a8ccb000a008c5068e2f0dee2eaa024cdbb0d0a2fdc3728b48806b014453040198006006400fc0910b7d0066691801917ae007c01a800516b900d65eb80191a46007c01a8b4e808f0094016835706ea359c7108467024a1a144d28900806b296c08d8b5c803f000c184803500d2332c041800500be07b40248bc70abe007c05c8a9f1c0e3934582401f9072128c2be8dbb0d0e008c4de8b8500b6381c00f848d07ce0fa42a140359b761a242ff86870cda00b40018143061200d405c80e10206011c5178e0914bd011e18480b91b761a242ff86870cda00b47038047004a32a46ed809d03821b1c5154047947e0c44518403586ae36ec34286771af61a242ff86870cda00d45308a67004a0c4c18a8e131bb6159409040359b761a145fb8493009e2e1200ccbd70006348c00c8035010616fc01d40358006050c01a804705b229645878b77135a26ac0958dba808f2e7c5c389b7136a298c0398dba806b36ec342868917ee17fc37284af01b229a200ccbd716fd000e0038003003214cc0258043006a379419e83370702388a01ac04b0086019400c8d2f093a01540bf850f0456116c52789db006a388a00cc49d002e012c021801909e2393408389fb06ae34ec34485ff0d0e328422d8065012a041c03a8999008e37941c1833b1c862a3c18880e70699012e021804b006627341ab83750d0a2fdc5ba894b1a3a267454a40638a1e2d5c5a4811b1401012e24e801900ca011402a8a54808b2d5c278800514a9008e5198005154d006624e839700860064022817f002e00cc03489cd0046012c51140238156008a022c39702b9006624e80630086019400c850f02fe0e5c534804513be005e0f08016808b388c34485ff0d0a19dc343866d08b600b406680251b1a384418a8045070e2852031c49d00ca0e5c01d805583e6018a01dc00516b5006600c839714e1006624e8397175a275400c81d503e600ea00cc0051759000e00380030032010c24e805500b200cc06b845b03c6036c6c186870d0a007c5fb83db1a3a0434071834d151d038e22d8d830d0a2fdc68e810d00b21a1c00f83db006625540f1804f01c60d346978a8c81c70d344f140db80aa035c01981e301b6078401981e3002e036e01980db14222aac69f89cd021a326c5d940db88b600cc02c8e2300f624044e686870d0a15f40868113022a19b45fb867717f636d40d5816913d6326c51240d780aa2de402c86d70d0e1a1400f8bf707b6252c68e810d069a2a5202ac06514aa296c02a81e101ad005e0fd801681af0d5c1848e3d03f637943638e3b01c62574516833b01ae05e405ec2eb0521015602a8a4f08b6360c343866d0147076c0a340818706011a02ac0951c9900660018007093a006402a804319e202041ab83091c461a145fb867714b2016401986e303a627345fd8419157e04342888d0b0699006600c8055008633c4040804b0252116c52c895512021b8c4ce8aa48097116c4ef8901021a326c0254081829629e202accf116ed01461948a548033106c0bf8043005a00640558cf10047054c5344019808633c40ae8a708007001c02880430046015424e84f10006028472889fa800713c422d83091c461a1c00c84dd0142) (ReplayFast.packedGroup 6 0x27346fc80030016000434386850d1a31ec31b866d17ee19f43198d9b01aa01ac05581ef00a9017602e801880f3001c5654055890a09540ca81931a3e0ccc11880550102056203bc005012500a6014801901120052014c0050032023c0f3809300ee010c4e6802918410016625807900d6001406a8003019a02145288019000e010c00186e315462a42042c005002a0064003804300060d743718d3b0d0e19b4583848503de347c0188383027a2aca03cc129003101de666801880c3348c5a1405d800e010a00ccd230116000c4fe8bd700ee08ac00c8107182601dc5eb801900c200942d8831500560d740018e1501a201e41ba868b0d0a1a045fb8da30df60814059805d016a010c5b1813316d1006603b80610b623634012831500560d7402c8bd7016a0cc46b3847b01a201e41ba820303961a143468bf70df602cc06481430706009418380a9012e17cc0bb801880c301dc5eb822b000a005202fc06100be0cec052407780062d140488077010a304a055c003160d01de00a8091027600ac060809100d602ac4e68b7d1b5a07cc0018077160d02ae04880ab0085033e0288ad48183312c048cb2d002a034c0358091003e00ac0018bd70182010c4e68bc88183000c5eb80d900861b8c558409180d6034c048802b0006030402189cd16c9030600180d901810246001809105b2033c6078b0681a701ac52a802b0006036c0698043139a2f0a06dc0d901a6010c0018aaf06ba37a468740d986ba009464d810d1b861bec064860506f21bd203bc35d090a303c03b866b0cde2fdc344870481a7000c5eb809105b2033c5e28003181e2caa067c35d004a19bc33686890bee334a060ca910dc6010a055c3531a8100b61fc812300590236114811e80d7348c04540279a1a31f44b1400f804e003a02bc0cf069900e60558b82806f022c5aa401580062942003c61904ca001c07d8537011a2c0425d84c3082600dc0468b0103d2075c075832d0cea337403080a7193a02a419b833d00be0b144a2838f026e11dc06085550072015a003cbd7128e01ac0698087002a2e1c003899b06ba2c7c6688b9f08b2383c075802701b60c4a069c06b19a22d2404385af065a0364495406b80d6034a06dc3831c1a104a035c08d1c9a021c00a808b04c633440358a5114aa116406d8a3a80d701ac0f68df080d7023458081c1082600a4075835d19a203741bb868b0d0a19145fb823900d60bd4086816c81bb000c22c8b6281b70d5c7078c0e81a702d400acb5504c603ac046808700c20cec02f80d90826005401b80a9014e0b1416180d3128a0c6c23283c302820bcc24d40d9811a017c07582cb059202bc05380d30782337205cc309017101ce13b807281af2e640018b8e81ab000c5a240d381c205d2068c0251bb9033e1758e1d062100fe1438285007e034a066c00316c5031e06f89cc817f025c65440b1860e02c4249406f8c0a01ba05cc0b10dc902de5b980b580062d9a032c52900ca30b2058c60d00fd02ae0018b808127000c5b2408b80062d4a025c04b1689021e5b4800316e5011e0828046810701641d3405d8ab20172017c57d005d020614c80d080ff01640d8407d80862baa03dcdb7014d01d605f83aa80c7018c03a807b07222bd2031c06317962be203dc457089e2bca03ac45f1372114c57d4073873602ba032c2f305de14aa031cbdf018d016e318862f0c3a2fdc6c5405586ba045c22a842880a709d406a8d90808f0d84019804680a3045c058404f825a1aea025c003168d012617c845d02ad011e08780f6808b0384188403b84ea029a01cc5cd0a5d00d62e582fe805b0aec07f402381ea347200cc611019d001e4468a628007000c00c84ed000d00660018dad00271e3c16582728007000c0098cf306aa251c0118b5b0006004c6798355067a0cdc04680dd0046154c00c835704c601144af8a71008e29d401683730d0a19dc01a8ded002a00a401b803901520c841c1839d080600ec66d8a46805b257c2a9844b02ea05bc173802c806b098c4af85530069011e679835504c6257c19e8337011a03744a380410aa60d5c2268dd70d0a19dc5808413065a00d40f084cb005220cc03e8841064202d415a8402806b0234209832d0052014c03d84a118bd00b619680528027000c0118553006a00642998d41067a0cdc6ca808b01222f9c67782d90a1e050c0098a0f138627040498a69164a04746d984591771004e00180230aa600d400c85331a820cf419b8d9501160244677822b008e2964012802d06ae0c2402c82570bf619ac3428da51b2636346548315158a0a8c2b28097089606940098cd2808f000c0118553006a00642998d41067a0cdc6ca808b19de277c51082570d0a2bc4562403597ae011c01a80230032000c0248a050286143c36b805902920362024c02316ed011e01a80190006050c0238049072e012c4fd850f009e36cc22c8b5e809f01640a48b048097125c024c02302e1011e5eb80230126341c5d640358046006428780350092360400280468093000c0418035004600642878bd7008f298c0c889de806b008c0018035171615245ad403586ae0dd401180190d1217fc6918a5f13ba29a42578397147d008e0018023199a00d40018023011a33cc00c833d066e011606e835706ea1a145fb867704ae34745fd84191bda043410084a1002a)) (q (ReplayFast.packedGroup 6 0x24400d80d4805303545eb8017009600c430683dd083608240008069023200a409c822510fa1d74082807f01f900a65eb804b07ba348c0038029020500c6104849312c6330c060800700a100261f184dd06ce03cc03f80090c422aea017c1ef002e0d9c02c865701061b2c5f98479065a1b6401b402d802e0aac09a4029806e005c05880aa8037006c006801180221742012c3f9000a01a414180d90222326c04e82eb006e04340988d7d014a005402680f101560394667401b821e049c0374015813a35f405e4005800a007c02540058456001c0008005015600ac04483670926181c33c801b0c0a19b4012830706920c541898387070a005401282130382124c302866d062a11e403d4015822a352c077812701a1001601b802f069e350424e8031002e001404082ab00d5001600a8031002e0d3c034803f0066001401480b901d20f8c01680d080670aac0254031892e040a017c037002a02aa011c02b0412377a00dc57d0afe0c9408e40178002022200ac007032e01c2000cd230001003e02c836508da01b2000c001002a003c01b8bd70206006c00380168037038435284651bca014c363833b1926013c0ef40158002003c01b801500332f5c0814015800e005400bc0ab009617b40054015802a001c07081fb04ea138c01d83830036067c23c80ab015a19ac5fb80931b62035200ac0e10dea0e0c04e827117ae011408180a90016347c33886a9026e024a007c01f0003000401b40038676015a000cbd7005e00040018025001e005406b810b01fa071c08483611b5204340878c9b01a5005600a8c4b002e02a404880d50046006200bc0dd01ee005c03540158006027464d810d009a0292007c0030082041c72640039896000c00780d301ae03d408480fd021e0f8c082836100b6012405b400f800600540488c4b001e02d403b806b003304bc02e400f8152005c06a803306c2043c4a585d1025a181400c86370cda12140f7800e8047005c06a810f025a021a00bc0b316a2252c3558362802b005c0554003815601a414180e5065a03640014001805e01d4021801501fa034c62580f5020a0f8c087811b0002009401580fb040e0da4183850f0a66042401a8361008e252c638802300c636a407986070132042c2cd8679090e23146e740158086312c0188a7d01b60f8c03e81130a6603ec1038369006a0314031866b181e0052018c0a50a66312c1b4841b00c200c2031c1f302f6076c2aa81a104f101861b08025005607d4033833d04ae17ec3358ca9181e2c0c04b85d101a100c61b08025018e043c4a58c710c9618143038481019619b40184043993604c4086809d01f60da4026806100850136015804d1a39010e29981f51afa019c10a806480630c4c62d8166805f2f5c0488043008200bc0188069012a018c02f80ce806307d429980ff00ce0cdc19e808504ae19ac60780a3006100be0208069022e00bc031c0951826017c09c8062805f1be430385ff0c0a19b41b2802b018607d42998067066e0cf4704802f01a603d405f85d0805f1be430486b1022e0d9401783dd08a210ac2e182ff014900be37c86070cf2045c1b2802500560c1c08f8077018e36d46e78c71064e37541cf81a9005d01b6183870280872f5c036806900ea026c02180e70256025408b805f0272030408288348137026c067809f01fe03f406980d701ea0d941f2810500b6048405b409f8122026c067809f019a037c076812d01d5027e04d80a908a201a409c8469063a035204dc103012604f41c180e5062202a4025800b010e12140924075825202aa031c46900c620da036cc130276041c1968cf90036039404f8395015e026c6d08dad1a660b2c45d846f00da01d41eb413b811e02aa09bc35b010d048608b8e3e819f048406741358456001c05540c999a202aa062c3610612016432a84db04ad019619e806480f7009413a80c500f60e0c064838c82670c1c193412f821e04b608283630d4e012201ac4ef006904ae04a8c1300a90486087812081e7049c3028d3c80cb03cc032408386ce020a092c1ef041d048e086894100a1048608b80cc800300044e9411f8002273a08ec0011391046e00089d0822b00044c34113800225da085c001166904260008bbe820700045b740ff80022f6207ec00115ed03e60008b9a81ef00045ca40f580022f4a076c00117a103ae0008bda81cf000450e40e380022f5206fc001172d03760008ae081b7000457940d98002268206ac0011525034e0008ab881a3000454340cd80022ada063c0011569030600089e6816b000455640b380022a82055c00113fd02a60008b6a814b00045b0409380022db2048c00115a1022e0008a52811300045b8408580022ef2040c001165101de0008bba80d700045c440618002272a02ec001178101560008a1a808700044f7403180022cca014c001163100660008b36802b0004563400b80022c22002c98900032f5c0004003993602741fc82eb026235fc36e400180062d9c000801900d6098c00a4001803200040148007000a010c063809280030004005805500d60064001826300ba290424281ef06b229ac0188a6e80bb001400c800100d6098c0018a6c80ab0004014801900c2098c526400b800200641a980030016098c528400b8006348c00c868f14c900060148019008201dc02e8455022e) (q (ReplayFast.packedGroup 4 0x4c04a400b8032001c00284dd00461714043400780120014015801900020e5432080c3001e03e400680b2800b00141cc8cd5015500160028003000e015409480f6800f00141b2841b0032000402c80691826032405d80ab011e01e407c80b3007213741f283070cb21abc00540058456000c0348005026a04aa002c22b0006001c00281170246036a002c00519f60022002c22b000e106c03481390456006400084f100d214dc1128005002d003e1c98038801b1374099400b86862d42004c0030151001610488d28007000c00f800300d22f5c0fa85bf12a6019c047833b012200141a682eb001604fc00189530b7e023c0fa806706760cf4002834d00160bac07d800100d200940078009040e0f3c01e82770019003e0fa806706760bac04e8101067a01cc37a80a7071e0afc1e0800d99260ff404e8555002a0234078802102fa09442608476801704c400b81030156024c01b84dd001d001600b80050031002604e801d0049001606a8009001a0d9c00880088007005c0258005013a006400183f9193604040868025003a09d4161800b088e009c01b4003800a01a400d80290016000c6f240298126012c00d801900d2001402f809507ba00ba00dc019000a012c01680450015001600c802900360014049401b802e012c26e820906ce) (ReplayFast.packedGroup 1 0x691803717ae028404580030002024a001cc4b00110006003822b000a0104000800300d2002c0718c131b5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19432 : (runProg 6 (evenMask 217) (s19432,get4 s19432 0) p19432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h56 h70 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u78 := (R u94 (R u74 (R u70 Z714 70) 74) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s19432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4608 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R (R Z6812 u21 21) u85 85),Z1148,Z1148⟩,Z2341,Z3359⟩,⟨⟨(R u70 Z380 70),(R Z5061 u78 78),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u91 Z1381 91),Z7308,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2558,Z3668⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z5493,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u94 Z1644 94),(R Z7482 u128 128),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2794,Z3879⟩,⟨⟨Z884,Z6362,Z884,Z884⟩,⟨Z2112,(R Z7643 u99 99),Z2112,Z2112⟩,(R u121 (R u91 Z3029 91) 121),Z4292⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4700,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1195 u85 85),Z6871,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2392,Z3449⟩,⟨⟨(R u65 Z443 65),(R Z5124 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1401 27),(R Z7335 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2594,Z3735⟩,⟨⟨Z752,Z5699,Z752,Z752⟩,⟨(R Z1787 u36 36),Z7525,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2841,(R Z4032 u8 8)⟩,⟨⟨(R Z935 u66 66),(R (R (R Z6420 u21 21) u85 85) u104 104),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z2185,(R Z7677 u128 128),Z2185,Z2185⟩,(R u121 Z3137 121),Z4372⟩⟩,⟨⟨⟨Z141,(R (R Z4865 u8 8) u36 36),Z141,Z141⟩,⟨Z1237,(R Z7086 u99 99),Z1237,Z1237⟩,Z2430,Z3539⟩,⟨⟨(R u91 Z555 91),(R Z5177 u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1528 94),Z7395,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u116 Z2685 116),Z3784⟩,⟨⟨Z776,(R Z5869 u56 56),Z776,Z776⟩,⟨(R u101 Z1895 101),Z7564,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2926 57),Z4120⟩,⟨⟨Z989,Z6557,Z989,Z989⟩,⟨(R u108 Z2260 108),(R (R (R Z7775 u99 99) u104 104) u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3205 u128 128),Z4444⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),Z4935,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7112,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2458 u44 44),Z3593⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z5251,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1570 27),(R Z7426 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2708 37),Z3835⟩,⟨⟨Z812,(R (R Z6242 u21 21) u85 85),Z812,Z812⟩,⟨(R u37 Z1971 37),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2952 57),Z4208⟩,⟨⟨(R u116 Z1031 116),Z6765,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z2284 37),(R Z7841 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3271,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4636 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1158,(R (R (R Z6817 u21 21) u85 85) u128 128),Z1158,Z1158⟩,(R Z2350 u38 38),Z3386⟩,⟨⟨Z385,(R Z5075 u78 78),Z385,Z385⟩,⟨(R u91 Z1387 91),Z7314,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2562 u52 52),Z3691⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z5557,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2803,(R Z3976 u8 8)⟩,⟨⟨Z896,(R Z6372 u104 104),Z896,Z896⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7652 u99 99) u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3052,Z4308⟩⟩,⟨⟨⟨Z88,(R Z4716 u56 56),Z88,Z88⟩,⟨(R Z1200 u85 85),(R Z6882 u128 128),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2404,Z3460⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u78 78),(R Z5133 u78 78),(R (R u74 (R Z507 u66 66) 74) u78 78),(R (R u74 (R Z507 u66 66) 74) u78 78)⟩,⟨(R u91 Z1421 91),Z7359,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2618 u52 52),Z3746⟩,⟨⟨Z758,(R Z5749 u56 56),Z758,Z758⟩,⟨(R u108 Z1859 108),(R (R Z7531 u99 99) u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2855,(R Z4044 u8 8)⟩,⟨⟨(R u27 Z945 27),(R (R Z6430 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z2197 108),(R Z7742 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3144 121),Z4388⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4905 u78 78),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1244,Z7093,Z1244,Z1244⟩,Z2434,Z3563⟩,⟨⟨Z565,(R (R Z5189 u56 56) u78 78),Z565,Z565⟩,⟨(R u94 Z1541 94),Z7405,(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u116 Z2690 116),Z3792⟩,⟨⟨Z781,(R (R Z5977 u21 21) u85 85),Z781,Z781⟩,⟨(R u101 Z1901 101),(R (R Z7572 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2934 121),(R Z4148 u78 78)⟩,⟨⟨Z1003,(R (R Z6571 u99 99) u104 104),Z1003,Z1003⟩,⟨(R u108 Z2264 108),(R Z7788 u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3234,Z4460⟩⟩,⟨⟨⟨Z300,Z4983,Z300,Z300⟩,⟨Z1307,Z7134,Z1307,Z1307⟩,(R (R Z2485 u104 104) u128 128),Z3620⟩,⟨⟨Z608,Z5290,Z608,Z608⟩,⟨(R u91 Z1586 91),(R Z7452 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2732 101),Z3859⟩,⟨⟨Z822,(R (R Z6298 u21 21) u85 85),Z822,Z822⟩,⟨(R u101 Z1998 101),(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2973 121),Z4244⟩,⟨⟨(R u116 Z1035 116),Z6776,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u37 Z2296 37),Z3280,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4656,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1173,Z6846,Z1173,Z1173⟩,(R Z2377 u78 78),Z3433⟩,⟨⟨(R u70 Z393 70),(R Z5086 u78 78),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u91 Z1393 91),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u116 Z2570 116),Z3708⟩,⟨⟨Z728,Z5591,Z728,Z728⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7499 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2819,(R Z3992 u8 8)⟩,⟨⟨Z904,(R (R Z6402 u21 21) u85 85),Z904,Z904⟩,⟨(R u74 Z2150 74),(R Z7658 u99 99),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3105,Z4328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4732,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1206,Z7058,Z1206,Z1206⟩,Z2415,Z3470⟩,⟨⟨Z512,(R Z5159 u78 78),Z512,Z512⟩,⟨(R u91 Z1427 91),(R Z7367 u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2646 u99 99),Z3754⟩,⟨⟨Z763,Z5805,Z763,Z763⟩,⟨(R u37 Z1880 37),(R Z7540 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u116 Z2886 116),Z4068⟩,⟨⟨(R u91 Z970 91),Z6454,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z2252 108),Z7760,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3181 u30 30),Z4404⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4913 u78 78),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1249,(R (R (R Z7098 u21 21) u85 85) u99 99),Z1249,Z1249⟩,Z2439,Z3569⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z5227,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,(R u116 Z2695 116),Z3814⟩,⟨⟨Z790,Z5992,Z790,Z790⟩,⟨(R u101 Z1939 101),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2942 121),(R Z4164 u78 78)⟩,⟨⟨(R u116 Z1019 116),(R Z6617 u104 104),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z2268 108),(R Z7803 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3258 u128 128),Z4488⟩⟩,⟨⟨⟨Z331,Z4994,Z331,Z331⟩,⟨(R u94 (R u74 Z1345 74) 94),Z7160,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,(R u57 Z2499 57),Z3637⟩,⟨⟨Z621,Z5383,Z621,Z621⟩,⟨(R u91 Z1597 91),(R (R Z7460 u99 99) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2753,Z3863⟩,⟨⟨(R Z826 u78 78),Z6310,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z7610 u21 21) u85 85) u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2979 121),Z4260⟩,⟨⟨(R u94 Z1132 94),Z6790,(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u101 Z2310 101),Z3319,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1183,(R (R Z6855 u99 99) u128 128),Z1183,Z1183⟩,(R Z2381 u78 78),Z3439⟩,⟨⟨(R u1 Z424 1),(R Z5102 u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1397 27),(R (R Z7329 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2580 116),Z3718⟩,⟨⟨Z739,Z5636,Z739,Z739⟩,⟨(R Z1760 u66 66),(R Z7504 u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2834,(R Z4008 u8 8)⟩,⟨⟨(R Z930 u66 66),(R (R Z6412 u21 21) u85 85),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z7664 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 Z3117 57),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4834 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7080,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2424,Z3495⟩,⟨⟨(R u91 Z541 91),(R Z5170 u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1476 94),(R Z7374 u104 104),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u116 Z2679 116),Z3775⟩,⟨⟨Z772,(R Z5847 u56 56),Z772,Z772⟩,⟨(R u101 Z1890 101),Z7554,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2917 57),Z4096⟩,⟨⟨(R u91 Z979 91),(R Z6534 u99 99),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z2256 108),(R Z7767 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u94 Z3194 94),Z4420⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4923,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7104 u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2449,Z3577⟩,⟨⟨Z596,Z5240,Z596,Z596⟩,⟨(R u27 Z1560 27),(R (R Z7421 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2699 116),Z3823⟩,⟨⟨(R Z802 u8 8),Z6115,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 Z1960 37),(R (R Z7592 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2948 57),(R Z4188 u78 78)⟩,⟨⟨Z1027,Z6734,Z1027,Z1027⟩,⟨(R u108 Z2274 108),(R Z7809 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3265,Z4512⟩⟩,⟨⟨⟨(R Z348 u69 69),Z5000,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u74 Z1353 74),Z7170,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2541,Z3645⟩,⟨⟨Z644,Z5479,Z644,Z644⟩,⟨Z1626,(R (R Z7467 u104 104) u128 128),Z1626,Z1626⟩,(R (R Z2777 u38 38) u56 56),Z3873⟩,⟨⟨(R u65 Z859 65),Z6341,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7621 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4276 u36 36)⟩,⟨⟨(R u70 Z1137 70),(R (R Z6806 u21 21) u85 85),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u101 Z2317 101),Z3341,(R (R Z4576 u36 36) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4612,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1154,(R (R Z6813 u21 21) u85 85),Z1154,Z1154⟩,Z2342,Z3382⟩,⟨⟨(R u70 Z381 70),(R Z5065 u78 78),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u91 Z1383 91),Z7310,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2559,Z3670⟩,⟨⟨(R Z670 u69 69),Z5509,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1649,(R (R Z7489 u21 21) u85 85),Z1649,Z1649⟩,Z2795,Z3881⟩,⟨⟨Z887,Z6364,Z887,Z887⟩,⟨Z2117,(R Z7644 u104 104),Z2117,Z2117⟩,(R u121 (R u91 Z3038 91) 121),Z4296⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4704,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u85 85),Z6875,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2395,Z3451⟩,⟨⟨(R u74 Z488 74),(R Z5125 u78 78),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1402 27),Z7338,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2606,Z3741⟩,⟨⟨Z754,Z5705,Z754,Z754⟩,⟨(R Z1788 u36 36),Z7526,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2850,(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z936,(R (R Z6425 u21 21) u85 85),Z936,Z936⟩,⟨Z2188,Z7679,Z2188,Z2188⟩,(R u121 Z3138 121),Z4376⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4885 u8 8) u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1241,Z7089,Z1241,Z1241⟩,Z2431,Z3545⟩,⟨⟨(R u91 Z557 91),(R Z5181 u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1531 94),(R (R Z7398 u21 21) u85 85),(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u116 Z2686 116),Z3786⟩,⟨⟨Z777,(R Z5870 u56 56),Z777,Z777⟩,⟨(R u101 Z1896 101),(R (R Z7568 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2929 57),(R Z4124 u78 78)⟩,⟨⟨Z992,Z6559,Z992,Z992⟩,⟨(R u108 Z2261 108),(R Z7782 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3211,Z4448⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z4940,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7115,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2462 108),Z3595⟩,⟨⟨(R u74 Z605 74),Z5255,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1580 91),Z7428,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2712 37),Z3839⟩,⟨⟨Z813,Z6254,Z813,Z813⟩,⟨(R u37 Z1972 37),(R (R (R Z7599 u21 21) u85 85) u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2953 57),Z4212⟩,⟨⟨Z1032,(R (R Z6766 u21 21) u85 85),Z1032,Z1032⟩,⟨(R u37 Z2285 37),Z7846,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3274,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4640,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1167,Z6826,Z1167,Z1167⟩,(R Z2351 u38 38),Z3388⟩,⟨⟨Z387,(R Z5076 u78 78),Z387,Z387⟩,⟨(R u91 Z1388 91),Z7317,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2563 u52 52),Z3694⟩,⟨⟨(R (R (R Z697 u6 6) u10 10) u30 30),Z5570,(R (R (R Z697 u6 6) u10 10) u30 30),(R (R (R Z697 u6 6) u10 10) u30 30)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7495 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2804,(R (R Z3980 u8 8) u78 78)⟩,⟨⟨Z898,Z6389,Z898,Z898⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z7654 u99 99),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R Z3074 u52 52),Z4312⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4720 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,Z7054,Z1201,Z1201⟩,Z2406,Z3463⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z5135 u78 78),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1423 91),Z7360,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2621 116),Z3749⟩,⟨⟨Z759,(R (R Z5784 u36 36) u56 56),Z759,Z759⟩,⟨(R u116 Z1860 116),(R Z7533 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2856,(R Z4048 u8 8)⟩,⟨⟨(R u27 Z954 27),(R (R Z6437 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2222 u99 99),Z7754,(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3155,Z4392⟩⟩,⟨⟨⟨Z184,(R Z4907 u78 78),Z184,Z184⟩,⟨Z1245,(R Z7094 u128 128),Z1245,Z1245⟩,Z2435,Z3564⟩,⟨⟨Z570,Z5214,Z570,Z570⟩,⟨(R u94 Z1544 94),(R (R Z7411 u21 21) u85 85),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u116 Z2691 116),Z3810⟩,⟨⟨Z783,(R (R Z5978 u21 21) u85 85),Z783,Z783⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7573 u21 21) u85 85),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2936 121),(R (R Z4152 u36 36) u78 78)⟩,⟨⟨Z1006,(R (R Z6572 u99 99) u104 104),Z1006,Z1006⟩,⟨(R u108 Z2265 108),(R Z7789 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3251,Z4464⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4989,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1329 u30 30),(R Z7139 u99 99),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u57 Z2490 57),Z3632⟩,⟨⟨(R u108 Z609 108),Z5293,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1591 91),(R (R Z7453 u99 99) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2734 101),Z3860⟩,⟨⟨Z823,(R (R Z6299 u21 21) u85 85),Z823,Z823⟩,⟨(R u101 Z1999 101),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2976 121),Z4248⟩,⟨⟨Z1036,Z6777,Z1036,Z1036⟩,Z2299,Z3283,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4660 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,(R Z6847 u128 128),Z1180,Z1180⟩,(R Z2378 u78 78),Z3434⟩,⟨⟨Z396,(R Z5093 u78 78),Z396,Z396⟩,⟨Z1394,(R (R (R Z7324 u21 21) u85 85) u104 104),Z1394,Z1394⟩,(R u116 Z2571 116),Z3712⟩,⟨⟨Z729,Z5595,Z729,Z729⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z7500 u21 21) u85 85) u128 128),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2824,(R Z3996 u8 8)⟩,⟨⟨Z906,(R (R Z6403 u21 21) u85 85),Z906,Z906⟩,⟨(R u108 Z2154 108),(R (R Z7659 u99 99) u128 128),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z3106 57),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4741 u8 8) u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1212,Z7062,Z1212,Z1212⟩,Z2416,Z3475⟩,⟨⟨(R u27 Z518 27),(R (R Z5161 u56 56) u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,(R (R Z7369 u99 99) u128 128),Z1447,Z1447⟩,(R u116 Z2674 116),Z3756⟩,⟨⟨Z764,Z5814,Z764,Z764⟩,⟨(R u37 Z1885 37),(R Z7541 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u116 Z2892 116),Z4076⟩,⟨⟨(R u91 Z971 91),Z6456,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z2253 108),Z7761,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3183 u30 30),(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4916 u78 78),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1250,(R (R (R Z7099 u21 21) u85 85) u104 104),Z1250,Z1250⟩,Z2443,Z3572⟩,⟨⟨(R Z590 u44 44),(R Z5231 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 (R Z1552 u78 78) 94),(R (R Z7417 u21 21) u85 85),(R u94 (R Z1552 u78 78) 94),(R u94 (R Z1552 u78 78) 94)⟩,(R u116 Z2696 116),Z3816⟩,⟨⟨Z796,Z6006,Z796,Z796⟩,⟨(R u101 (R u70 Z1940 70) 101),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,(R u121 Z2943 121),(R (R Z4176 u56 56) u78 78)⟩,⟨⟨Z1021,(R Z6620 u104 104),Z1021,Z1021⟩,⟨(R u108 Z2269 108),(R Z7805 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3259 u128 128),(R Z4500 u56 56)⟩⟩,⟨⟨⟨Z334,Z4995,Z334,Z334⟩,⟨(R u74 Z1347 74),(R Z7162 u128 128),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u121 Z2516 121),Z3639⟩,⟨⟨Z631,Z5388,Z631,Z631⟩,⟨(R u91 Z1598 91),(R Z7462 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2758,Z3864⟩,⟨⟨Z828,Z6311,Z828,Z828⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2981 121),Z4264⟩,⟨⟨(R u70 Z1133 70),(R (R Z6793 u21 21) u85 85),(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u101 Z2311 101),Z3327,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1184,(R Z6857 u104 104),Z1184,Z1184⟩,Z2382,Z3441⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5103 u78 78),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1398 27),(R (R Z7330 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2582 116),Z3719⟩,⟨⟨Z742,(R Z5666 u36 36),Z742,Z742⟩,⟨(R Z1761 u66 66),Z7506,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2837,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R Z932 u66 66),(R (R (R Z6414 u21 21) u85 85) u99 99),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7665 u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 Z3123 57),Z4360⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4861 u8 8) u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1234,(R (R Z7082 u21 21) u85 85),Z1234,Z1234⟩,Z2427,Z3508⟩,⟨⟨(R u91 Z544 91),(R Z5171 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1483 94),(R (R Z7376 u104 104) u128 128),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u116 Z2680 116),Z3776⟩,⟨⟨Z773,(R Z5848 u56 56),Z773,Z773⟩,⟨(R u101 Z1891 101),Z7555,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2923 57),(R Z4108 u56 56)⟩,⟨⟨(R u91 Z980 91),(R Z6538 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z2257 108),(R (R Z7770 u99 99) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3201,Z4424⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4924,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7105 u21 21) u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2450,Z3579⟩,⟨⟨(R u108 Z600 108),Z5244,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1564 27),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2700,Z3824⟩,⟨⟨Z809,(R (R Z6118 u21 21) u85 85),Z809,Z809⟩,⟨(R u37 Z1961 37),(R (R Z7594 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2949 57),Z4192⟩,⟨⟨(R u116 Z1028 116),(R (R Z6735 u21 21) u85 85),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2276,(R (R Z7811 u104 104) u128 128),Z2276,Z2276⟩,Z3267,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z5034,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u27 Z1377 27),(R Z7171 u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2547,Z3661⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z5481,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R Z1627 u30 30),Z7474,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R (R Z2779 u38 38) u56 56),Z3874⟩,⟨⟨(R u65 Z866 65),Z6343,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u57 Z2067 57),(R (R (R Z7622 u21 21) u85 85) u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3012 27) 57),Z4280⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R (R Z6808 u21 21) u85 85),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,(R u101 Z2320 101),Z3351,(R Z4580 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1156,(R (R Z6815 u21 21) u85 85),Z1156,Z1156⟩,Z2345,Z3384⟩,⟨⟨(R u70 Z382 70),(R Z5066 u78 78),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u91 Z1384 91),(R Z7311 u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2560,Z3689⟩,⟨⟨Z675,Z5529,Z675,Z675⟩,⟨(R Z1657 u128 128),(R (R Z7491 u21 21) u85 85),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2800,Z3883⟩,⟨⟨Z894,(R Z6366 u99 99),Z894,Z894⟩,⟨Z2122,Z7646,Z2122,Z2122⟩,(R u121 (R u91 Z3040 91) 121),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u85 85),Z6876,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2398,Z3452⟩,⟨⟨(R u74 Z501 74),(R Z5131 u78 78),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1403 27),Z7340,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2613,Z3742⟩,⟨⟨Z755,(R Z5747 u56 56),Z755,Z755⟩,⟨Z1791,Z7528,Z1791,Z1791⟩,Z2853,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u27 Z938 27),(R (R Z6426 u21 21) u85 85),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z2193 u44 44),(R Z7681 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3142 121),Z4380⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4898 u8 8) u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1242,Z7090,Z1242,Z1242⟩,Z2432,Z3550⟩,⟨⟨(R u91 Z558 91),(R (R Z5187 u56 56) u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1537 94),Z7399,(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u116 Z2687 116),Z3789⟩,⟨⟨Z778,(R Z5871 u56 56),Z778,Z778⟩,⟨(R u101 Z1898 101),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2930 121),(R Z4128 u78 78)⟩,⟨⟨Z995,Z6560,Z995,Z995⟩,⟨(R u108 Z2262 108),(R Z7784 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3219,Z4452⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u78 78),Z4967,(R (R u70 (R Z297 u69 69) 70) u78 78),(R (R u70 (R Z297 u69 69) 70) u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7128 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2468 108),Z3613⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z5256,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1584 91),Z7429,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2714 37),Z3854⟩,⟨⟨Z820,Z6256,Z820,Z820⟩,⟨(R u37 Z1973 37),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2954 57),Z4228⟩,⟨⟨(R u116 Z1033 116),Z6769,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z2291 37),(R Z7852 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3276,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4644,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1168,Z6842,Z1168,Z1168⟩,(R Z2353 u38 38),Z3390⟩,⟨⟨(R u70 Z390 70),(R Z5079 u78 78),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u91 Z1389 91),(R (R Z7320 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2565 u52 52),Z3696⟩,⟨⟨Z724,(R Z5588 u36 36),Z724,Z724⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7496 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2805,(R Z3984 u8 8)⟩,⟨⟨Z899,Z6391,Z899,Z899⟩,⟨(R u108 Z2145 108),(R Z7655 u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3076 u44 44) u52 52),Z4316⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1202,(R (R Z7055 u21 21) u85 85),Z1202,Z1202⟩,Z2411,Z3465⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),(R Z5136 u78 78),(R (R u74 (R Z510 u66 66) 74) u78 78),(R (R u74 (R Z510 u66 66) 74) u78 78)⟩,⟨(R u91 Z1425 91),(R (R Z7362 u99 99) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2624 116),Z3750⟩,⟨⟨Z760,Z5796,Z760,Z760⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7536 u99 99),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2857,(R Z4052 u78 78)⟩,⟨⟨(R u91 Z964 91),(R (R Z6439 u21 21) u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z2250 108),Z7756,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3158,Z4396⟩⟩,⟨⟨⟨Z185,(R Z4908 u78 78),Z185,Z185⟩,⟨Z1246,(R (R Z7095 u21 21) u85 85),Z1246,Z1246⟩,Z2437,Z3566⟩,⟨⟨Z582,Z5215,Z582,Z582⟩,⟨(R u94 (R Z1549 u78 78) 94),(R (R Z7413 u21 21) u85 85),(R u94 (R Z1549 u78 78) 94),(R u94 (R Z1549 u78 78) 94)⟩,(R u116 Z2692 116),Z3811⟩,⟨⟨Z784,(R (R Z5980 u21 21) u85 85),Z784,Z784⟩,⟨(R u101 Z1936 101),(R (R Z7575 u21 21) u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2939 121),(R Z4156 u78 78)⟩,⟨⟨(R Z1011 u52 52),(R Z6590 u99 99),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z2266 108),(R Z7794 u99 99),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3252,Z4472⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4992 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z7140 u99 99),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,(R u57 Z2493 57),Z3633⟩,⟨⟨(R u108 Z611 108),Z5321,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1592 91),(R Z7455 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2738 101),Z3861⟩,⟨⟨(R Z824 u78 78),(R (R Z6300 u21 21) u85 85),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u101 Z2000 101),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2977 121),Z4252⟩,⟨⟨Z1095,(R (R Z6780 u21 21) u85 85),Z1095,Z1095⟩,(R u101 Z2304 101),(R Z3290 u56 56),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4664,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,(R Z6850 u99 99),Z1181,Z1181⟩,(R Z2379 u78 78),Z3436⟩,⟨⟨(R Z404 u104 104),(R Z5095 u78 78),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u27 Z1395 27),(R (R Z7326 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u116 Z2578 116),Z3713⟩,⟨⟨Z732,Z5596,Z732,Z732⟩,⟨(R (R Z1735 u36 36) u38 38),Z7502,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2827 u56 56),(R Z4000 u8 8)⟩,⟨⟨Z908,(R (R Z6404 u21 21) u85 85),Z908,Z908⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z7661 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 Z3111 57),Z4344⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4751 u8 8) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z7067 u128 128),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2418,Z3479⟩,⟨⟨(R u27 Z522 27),(R Z5165 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z7371 u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u116 Z2677 116),Z3760⟩,⟨⟨Z765,Z5829,Z765,Z765⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7543 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u116 Z2898 116),Z4080⟩,⟨⟨(R u91 Z973 91),Z6481,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z2254 108),(R Z7762 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3192,Z4412⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4919 u78 78),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1251,(R (R Z7101 u21 21) u85 85),Z1251,Z1251⟩,Z2444,Z3574⟩,⟨⟨(R u74 Z592 74),Z5235,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1554 27),(R (R Z7418 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2697 116),Z3817⟩,⟨⟨(R Z799 u8 8),Z6106,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R u121 Z2945 121),(R Z4180 u78 78)⟩,⟨⟨(R u116 Z1022 116),Z6664,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z2271 108),(R Z7806 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3260 u128 128),Z4504⟩⟩,⟨⟨⟨Z335,Z4997,Z335,Z335⟩,⟨(R u94 (R u74 Z1350 74) 94),Z7164,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,(R u121 Z2523 121),Z3641⟩,⟨⟨Z640,Z5401,Z640,Z640⟩,⟨Z1606,(R Z7463 u104 104),Z1606,Z1606⟩,(R (R Z2774 u38 38) u56 56),Z3866⟩,⟨⟨(R Z829 u78 78),Z6312,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7618 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2982 121),Z4268⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),Z6800,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,(R u101 Z2313 101),Z3331,(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R Z6858 u104 104),Z1193,Z1193⟩,Z2388,Z3443⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5107 u78 78),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1399 27),(R (R (R Z7331 u21 21) u85 85) u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2583 116),Z3721⟩,⟨⟨Z747,Z5684,Z747,Z747⟩,⟨(R Z1762 u66 66),Z7507,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2839,(R Z4024 u8 8)⟩,⟨⟨(R Z933 u66 66),(R (R (R Z6416 u21 21) u85 85) u99 99),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z2170,Z7673,Z2170,Z2170⟩,(R u121 Z3132 121),Z4364⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4862 u8 8) u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,Z7083,Z1235,Z1235⟩,Z2428,Z3509⟩,⟨⟨(R u91 Z550 91),(R Z5172 u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1499 u85 85),Z7385,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2682 116),Z3780⟩,⟨⟨Z774,(R Z5849 u56 56),Z774,Z774⟩,⟨(R u101 Z1892 101),Z7558,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2924 57),Z4112⟩,⟨⟨(R u91 Z982 91),Z6545,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2258 108),(R (R Z7771 u99 99) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u94 Z3202 94),Z4428⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4925,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7106 u21 21) u85 85) u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2451,Z3589⟩,⟨⟨(R u74 Z602 74),Z5245,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1565 27),Z7424,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 Z2703 37),Z3830⟩,⟨⟨Z810,(R (R Z6120 u21 21) u85 85),Z810,Z810⟩,⟨(R u37 Z1962 37),(R (R Z7595 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2950 57),Z4199⟩,⟨⟨Z1029,Z6738,Z1029,Z1029⟩,⟨(R u37 Z2278 37),Z7834,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3268,Z4520⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z5059 u78 78),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1379 91),(R (R Z7294 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2548,Z3663⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z5487,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u94 Z1634 94),Z7476,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2790,Z3875⟩,⟨⟨(R u65 Z872 65),(R Z6348 u128 128),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u57 Z2076 57),(R (R Z7624 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3014 27) 57),Z4284⟩,⟨⟨(R u70 Z1140 70),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u101 Z2322 101),Z3352,(R Z4584 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4624,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1157,(R (R Z6816 u21 21) u85 85),Z1157,Z1157⟩,Z2348,Z3385⟩,⟨⟨Z384,(R Z5072 u78 78),Z384,Z384⟩,⟨(R u91 Z1385 91),(R Z7312 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2561,Z3690⟩,⟨⟨(R (R (R Z692 u6 6) u10 10) u30 30),Z5552,(R (R (R Z692 u6 6) u10 10) u30 30),(R (R (R Z692 u6 6) u10 10) u30 30)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2802,Z3891⟩,⟨⟨Z895,(R Z6369 u104 104),Z895,Z895⟩,⟨Z2134,Z7649,Z2134,Z2134⟩,(R u121 (R u91 Z3041 91) 121),Z4304⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4712 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u85 85),Z6881,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2401,Z3456⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u78 78),(R Z5132 u78 78),(R (R u74 (R Z506 u66 66) 74) u78 78),(R (R u74 (R Z506 u66 66) 74) u78 78)⟩,⟨(R u27 Z1404 27),Z7356,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2616 u52 52),Z3743⟩,⟨⟨Z757,(R Z5748 u56 56),Z757,Z757⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7530 u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2854,(R Z4040 u8 8)⟩,⟨⟨(R u27 Z941 27),(R (R Z6428 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z2194 u44 44),(R Z7735 u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3143 121),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4904 u78 78),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1243,Z7092,Z1243,Z1243⟩,Z2433,Z3551⟩,⟨⟨Z560,(R (R Z5188 u56 56) u78 78),Z560,Z560⟩,⟨(R u94 Z1539 94),(R Z7403 u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u116 Z2688 116),Z3791⟩,⟨⟨Z780,Z5966,Z780,Z780⟩,⟨(R u101 Z1899 101),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2931 121),(R Z4140 u78 78)⟩,⟨⟨Z1001,Z6564,Z1001,Z1001⟩,⟨(R u108 Z2263 108),(R Z7785 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3225,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),Z4979,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7131,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2474 108),Z3615⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z5285,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1585 91),Z7447,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2729 101),Z3858⟩,⟨⟨Z821,Z6270,Z821,Z821⟩,⟨(R u37 Z1974 37),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2955 57),(R Z4240 u56 56)⟩,⟨⟨(R u116 Z1034 116),(R Z6771 u104 104),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u37 Z2294 37),Z3277,(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4652,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1170 u21 21),Z6845,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R Z2354 u38 38),Z3432⟩,⟨⟨(R u70 Z391 70),(R Z5081 u78 78),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u91 Z1391 91),(R (R Z7322 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u116 Z2568 116),Z3707⟩,⟨⟨Z726,Z5590,Z726,Z726⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7498 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2806,(R Z3988 u8 8)⟩,⟨⟨Z901,(R (R Z6401 u21 21) u85 85),Z901,Z901⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z7657 u99 99),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u116 (R u108 Z3092 108) 116),Z4320⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4728,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,Z7056,Z1203,Z1203⟩,Z2414,Z3469⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u78 78),(R (R (R Z5153 u36 36) u56 56) u78 78),(R (R u74 (R Z511 u66 66) 74) u78 78),(R (R u74 (R Z511 u66 66) 74) u78 78)⟩,⟨(R u91 Z1426 91),(R Z7364 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2627 116),Z3752⟩,⟨⟨Z761,Z5799,Z761,Z761⟩,⟨(R u37 Z1879 37),(R (R Z7538 u99 99) u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2858,Z4060⟩,⟨⟨(R u91 Z967 91),(R (R Z6440 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2251 108),(R Z7758 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3172,Z4400⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4909 u78 78),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1247,(R (R Z7097 u21 21) u85 85),Z1247,Z1247⟩,Z2438,Z3568⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5221,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u94 (R Z1550 u78 78) 94),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,(R u116 Z2694 116),Z3813⟩,⟨⟨Z789,Z5990,Z789,Z789⟩,⟨(R u101 (R u70 Z1938 70) 101),(R (R Z7576 u21 21) u85 85),(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,(R u121 Z2940 121),(R Z4160 u78 78)⟩,⟨⟨Z1018,(R Z6605 u104 104),Z1018,Z1018⟩,⟨(R u108 Z2267 108),(R (R Z7795 u99 99) u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3257,(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4993,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1331 u10 10),(R (R Z7144 u99 99) u128 128),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u57 Z2497 57),Z3635⟩,⟨⟨Z618,Z5340,Z618,Z618⟩,⟨(R u91 Z1596 91),(R Z7459 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2740 101),Z3862⟩,⟨⟨(R Z825 u78 78),Z6309,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z2009 u99 99) u104 104),(R (R (R Z7609 u21 21) u85 85) u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u121 Z2978 121),Z4256⟩,⟨⟨Z1108,(R Z6785 u104 104),Z1108,Z1108⟩,(R u101 Z2307 101),Z3317,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,(R Z6854 u99 99),Z1182,Z1182⟩,(R Z2380 u78 78),Z3437⟩,⟨⟨Z406,(R Z5100 u78 78),Z406,Z406⟩,⟨(R u27 Z1396 27),(R (R Z7327 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u116 Z2579 116),Z3716⟩,⟨⟨Z733,Z5630,Z733,Z733⟩,⟨(R Z1737 u38 38),(R Z7503 u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2830 u56 56),(R Z4004 u8 8)⟩,⟨⟨Z924,(R (R Z6410 u21 21) u85 85),Z924,Z924⟩,⟨(R u108 Z2157 108),(R Z7662 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3112 57),Z4348⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4777 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7069 u21 21) u85 85),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2420,Z3489⟩,⟨⟨(R u27 Z531 27),(R Z5167 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1470 u30 30),(R Z7372 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 Z2678 116),Z3763⟩,⟨⟨Z771,Z5841,Z771,Z771⟩,⟨(R u101 Z1889 101),(R (R Z7545 u104 104) u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2909 u104 104) u128 128),(R Z4084 u36 36)⟩,⟨⟨(R u91 Z977 91),Z6483,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z2255 108),Z7766,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u94 Z3193 94),Z4416⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4921,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1252,(R (R Z7102 u21 21) u85 85),Z1252,Z1252⟩,Z2445,Z3575⟩,⟨⟨(R u74 Z593 74),(R Z5237 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1559 27),(R (R Z7420 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2698 116),Z3818⟩,⟨⟨(R Z801 u8 8),Z6113,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1959 37),(R (R Z7591 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2947 57),(R Z4184 u78 78)⟩,⟨⟨(R u116 Z1025 116),(R Z6670 u128 128),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z2273 108),(R (R Z7807 u104 104) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3262 u128 128),Z4508⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4999,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u94 (R u74 Z1352 74) 94),Z7165,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,Z2537,Z3642⟩,⟨⟨Z642,Z5474,Z642,Z642⟩,⟨Z1615,(R Z7465 u104 104),Z1615,Z1615⟩,(R (R Z2776 u38 38) u56 56),Z3868⟩,⟨⟨(R Z852 u21 21),(R Z6320 u104 104),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7620 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2998,Z4272⟩,⟨⟨(R u94 Z1136 94),Z6801,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u101 Z2316 101),Z3337,(R Z4572 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1194,(R (R Z6862 u104 104) u128 128),Z1194,Z1194⟩,Z2389,Z3446⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5115 u78 78),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1400 27),Z7333,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2592,Z3724⟩,⟨⟨Z749,Z5690,Z749,Z749⟩,⟨(R Z1763 u66 66),Z7509,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2840,(R Z4028 u8 8)⟩,⟨⟨(R Z934 u66 66),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z2181,Z7675,Z2181,Z2181⟩,(R u121 Z3136 121),Z4368⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1236,Z7085,Z1236,Z1236⟩,Z2429,Z3512⟩,⟨⟨(R u91 Z554 91),(R (R Z5174 u56 56) u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1527 94),Z7389,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u116 Z2684 116),Z3783⟩,⟨⟨Z775,Z5850,Z775,Z775⟩,⟨(R u101 Z1894 101),Z7559,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2925 57),Z4116⟩,⟨⟨Z985,Z6548,Z985,Z985⟩,⟨(R u108 Z2259 108),(R (R Z7773 u99 99) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u94 Z3203 94),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),Z4934,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7108,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2455,Z3591⟩,⟨⟨(R u74 Z603 74),(R Z5248 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1566 27),(R Z7425 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2706 37),Z3833⟩,⟨⟨Z811,Z6160,Z811,Z811⟩,⟨(R u37 Z1970 37),(R (R (R Z7596 u21 21) u85 85) u128 128),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2951 57),Z4200⟩,⟨⟨(R u116 Z1030 116),Z6745,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z2281 37),(R Z7836 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3270,Z4524⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z5060 u78 78),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1380 91),(R (R Z7307 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2551,Z3665⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z5492,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1640,(R Z7478 u128 128),Z1640,Z1640⟩,Z2792,Z3877⟩,⟨⟨Z883,(R (R Z6350 u21 21) u85 85),Z883,Z883⟩,⟨(R u57 Z2083 57),(R (R Z7630 u21 21) u85 85),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u57 (R u27 Z3015 27) 57),Z4288⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,Z2329,Z3353,(R Z4588 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19432 ok19432)
