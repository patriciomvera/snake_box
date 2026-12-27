import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 96766150443016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 130855037943876) (lf 1859779) (lf 1859779)) (lf 62129856716849)) (node (node (lf 110512261111941) (lf 878296495806578716) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 120955675049996) (lf 1433647) (lf 1433647)) (lf 6107619411) (lf 17114816747)) (node (node (lf 31338296188937) (lf 136350717116456) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515671) (lf 8117414153830718210074) (lf 1515671) (lf 1515671)) (lf 68725718556701) (lf 3547567)) (node (node (lf 17044242358287) (lf 8412670146501176623132) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187741) (lf 103365904662576) (lf 106115557187741) (lf 106115557187741)) (lf 1925227) (lf 3440955))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 8781587002582412951560) (lf 15503581351) (lf 15503581351)) (lf 127007083520135) (lf 1007715)) (node (node (lf 1206988890263601156) (lf 1116999921515298860) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176731410598) (lf 8707601871202370748430) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14832804037) (lf 16980598973)) (node (node (lf 120407194837147) (lf 105565196386356) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 90170691190816) (lf 12953526453) (lf 12953526453)) (lf 17047404702) (lf 3260687)) (node (node (lf 7010483411371519295630) (lf 7379562415175108132908) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592303) (lf 129755526299716) (lf 4362592303) (lf 4362592303)) (lf 68727060930661) (lf 3162439))) (node (node (node (lf 565253) (lf 13087522846) (lf 565253) (lf 565253)) (node (lf 101716168319113) (lf 8707556834106585333772) (lf 101716168319113) (lf 101716168319113)) (lf 13490495625) (lf 8389566565)) (node (node (lf 95667109314694) (lf 131951596797976) (lf 95667109314694) (lf 95667109314694)) (node (lf 11216124835161333678124) (lf 8781496933888400261134) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 16711868617) (lf 1720444884832075838)) (node (node (lf 51129237069837) (lf 139650862661696) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528610971) (lf 114359947362336) (lf 138001528610971) (lf 138001528610971)) (lf 1876069) (lf 3490079)) (node (node (lf 106113677910169) (lf 6493893499862860808200) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 103365904662576) (lf 12819226783) (lf 12819226783)) (lf 1135039063399416036) (lf 3490135))) (node (node (node (lf 11208302727) (lf 15302418532) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 120955675049996) (lf 59926403915789) (lf 59926403915789)) (lf 5436465167) (lf 2039929)) (node (node (lf 10182981059645553180676) (lf 138548935098396) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 33538930286629) (lf 8781370839695903424538) (lf 33538930286629) (lf 33538930286629)) (lf 6107586587) (lf 17114734785)) (node (node (lf 121506572230797) (lf 6862963500321660567580) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 6936768495413189017636) (lf 68723570860061) (lf 68723570860061)) (lf 1062975421309026468) (lf 3506479)) (node (node (lf 55528894341157) (lf 6493992579054663139336) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575585) (lf 107764756545596) (lf 12953575585) (lf 12953575585)) (lf 132507192090855) (lf 3359079)))) (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 7305757404690416893960) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 120959567364166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 132507192107217)) (node (node (lf 900812293645844612) (lf 954870333855924252) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049777679) (lf 130851279847436) (lf 61026049777679) (lf 61026049777679)) (lf 14430134419) (lf 16846119099)) (node (node (lf 10268893321) (lf 105564659515436) (lf 10268893321) (lf 10268893321)) (node (lf 104465954029718) (lf 8781532969282489057306) (lf 104465954029718) (lf 104465954029718)) (lf 12839492374438441811996) (lf 3227913)) (node (node (lf 88521357615247) (lf 9150611967044938924060) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021021) (lf 1441840) (lf 139100906021021) (lf 139100906021021)) (lf 7449960547) (lf 3309885))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 129751499767816) (lf 26940786663433) (lf 26940786663433)) (lf 1035945575395639430) (lf 2056437)) (node (node (lf 774704907278172292) (lf 878304193998700596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 107761669537806) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1098999269653364932) (lf 16980549869)) (node (node (lf 8043618172539944263818) (lf 105565599039546) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 1310752) (lf 12953526441) (lf 12953526441)) (lf 193520556802080) (lf 3195157)) (node (node (lf 53328528793625) (lf 1135001672419639340) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 129755660517446) (lf 4228341791) (lf 4228341791)) (lf 13429788193594314408036) (lf 3162443))) (node (node (node (lf 13221568645) (lf 13087653934) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 7231844329804901122060) (lf 828755251310133384) (lf 828755251310133384)) (lf 876623) (lf 7852564533)) (node (node (lf 221203) (lf 95667980976156) (lf 221203) (lf 221203)) (node (lf 132503030849709) (lf 8707754993589701623822) (lf 132503030849709) (lf 132503030849709)) (lf 14295834777) (lf 2089211)) (node (node (lf 6241394717) (lf 139651399532616) (lf 6241394717) (lf 6241394717)) (node (lf 137451571470490) (lf 129753110380576) (lf 137451571470490) (lf 137451571470490)) (lf 13134604257418382426148) (lf 3326241)) (node (node (lf 105563922088092) (lf 8707502788712033533960) (lf 105563922088092) (lf 105563922088092)) (node (lf 35738222010401) (lf 107763951239216) (lf 35738222010401) (lf 35738222010401)) (lf 1135039063399366828) (lf 3293533))) (node (node (node (lf 13355835527) (lf 16644137080) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 96766418878476) (lf 130304007577765) (lf 130304007577765)) (lf 1712209) (lf 25233924152)) (node (node (lf 5838725143) (lf 95668115193886) (lf 5838725143) (lf 5838725143)) (node (lf 134702859460773) (lf 96767358402586) (lf 134702859460773) (lf 134702859460773)) (lf 14832853147) (lf 16712081601)) (node (node (lf 121508719763613) (lf 8412490002516081475612) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221912093) (lf 103365099356196) (lf 35738221912093) (lf 35738221912093)) (lf 1892455) (lf 3309873)) (node (node (lf 88255274414894044227608580) (lf 8117306057544056471560) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953559217) (lf 114361826410556) (lf 12953559217) (lf 12953559217)) (lf 140203907735727) (lf 3506535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 7674728314962298044424) (lf 6912598055) (lf 6912598055)) (node (lf 954873085387358340) (lf 8781713137456840015942) (lf 954873085387358340) (lf 954873085387358340)) (lf 132507191877809)) (node (node (lf 106507) (lf 878296495940796446) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 6493947546356924235790) (lf 97318524477583) (lf 97318524477583)) (lf 51132995625029) (lf 68726792364093)) (node (node (lf 12416393353) (lf 11543511084) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 114359544709146) (lf 3825639449) (lf 3825639449)) (lf 121510666338460) (lf 3195149)) (node (node (lf 10805829783) (lf 9372080982320913285148) (lf 10805829783) (lf 10805829783)) (node (lf 106115557073053) (lf 108864268189756) (lf 106115557073053) (lf 106115557073053)) (lf 15906726115) (lf 3522881))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218145828) (lf 8117206980551277395980) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 44535120453641) (lf 2056403)) (node (node (lf 774704907278172292) (lf 1116999922052169780) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 129751902421006) (lf 35737416622121) (lf 35737416622121)) (lf 1761491) (lf 16980484285)) (node (node (lf 2214830107) (lf 131953878499386) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 8707655924293503942688) (lf 16711622825) (lf 16711622825)) (lf 7181492323) (lf 3326229)) (node (node (lf 53330676293661) (lf 5239505895649074839560) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341855) (lf 129756331606096) (lf 8523341855) (lf 8523341855)) (lf 13429788193594314358828) (lf 3211601))) (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 90169349013516) (lf 33538393350181) (lf 33538393350181)) (lf 1794243) (lf 16712114357)) (node (node (lf 115459056910483) (lf 109961632350236) (lf 115459056910483) (lf 115459056910483)) (node (lf 132504104607917) (lf 8707854072781503954958) (lf 132504104607917) (lf 132504104607917)) (lf 117661972889752) (lf 2089151)) (node (node (lf 4093878285) (lf 125358687682646) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026797) (lf 103365099356196) (lf 35738222026797) (lf 35738222026797)) (lf 130307497681061) (lf 3227941)) (node (node (lf 1306097770557636643) (lf 6493947543058389352456) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 11806208975238779502624) (lf 8117504237917893689392) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 69826572574823) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 17047249022) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 8117450174931155845132) (lf 103915460010125) (lf 103915460010125)) (lf 1513271053890756686) (lf 8389615675)) (node (node (lf 14429642899) (lf 98967321215016) (lf 14429642899) (lf 14429642899)) (node (lf 134152768102564) (lf 114359544709146) (lf 134152768102564) (lf 134152768102564)) (lf 14698569883) (lf 139654890127552)) (node (node (lf 990895282853224602) (lf 810733701276532764) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570810925) (lf 8781541981979301953572) (lf 68723570810925) (lf 68723570810925)) (lf 1612349146650951718) (lf 3522869)) (node (node (lf 125905692598437) (lf 108860778528776) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953526433) (lf 7674737355146901635140) (lf 12953526433) (lf 12953526433)) (lf 1144046262788374758) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 7674737322161552801800) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 129757136912476) (lf 1630279) (lf 1630279)) (lf 16174948529)) (node (node (lf 1171595) (lf 1026927928699289640) (lf 1171595) (lf 1171595)) (node (lf 131403519221903) (lf 87970459942926) (lf 131403519221903) (lf 131403519221903)) (lf 7852433477) (lf 14020088513050138345532)) (node (node (lf 85232590831888008332066826) (lf 138550008840236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 8781641055673546145818) (lf 8120705081) (lf 8120705081)) (lf 17114521759) (lf 3326221)) (node (node (lf 105014032031887) (lf 6862999537914772619308) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905906333) (lf 130854501072956) (lf 139100905906333) (lf 139100905906333)) (lf 1126030764565946594) (lf 3227973))) (node (node (node (lf 106501) (lf 3539327) (lf 106501) (lf 106501)) (node (lf 92919941079177) (lf 5903651734897633214476) (lf 92919941079177) (lf 92919941079177)) (lf 14027399367) (lf 8389599349)) (node (node (lf 9961593097067773902854) (lf 1117018065000661092) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695672361) (lf 96766553096206) (lf 62125695672361) (lf 62125695672361)) (lf 14430036119) (lf 139104664395965)) (node (node (lf 1946378253) (lf 12885688384) (lf 1946378253) (lf 1946378253)) (node (lf 1414197357364871227) (lf 8117450185926272122912) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 15772459235) (lf 3195163)) (node (node (lf 10625756967207516225564) (lf 76974940848136) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 130856648556636) (lf 17114341567) (lf 17114341567)) (lf 139104396091621) (lf 3359063))) (node (node (node (lf 2617368583) (lf 14228676692) (lf 2617368583) (lf 2617368583)) (node (lf 59927477755949) (lf 8707601870102859120652) (lf 59927477755949) (lf 59927477755949)) (lf 1925259) (lf 16443547861)) (node (node (lf 5704687641) (lf 125354795368476) (lf 5704687641) (lf 5704687641)) (node (lf 1080969475564880044) (lf 8781713106670514438158) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1794139) (lf 17114833137)) (node (node (lf 88521223397517) (lf 136355548954736) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504349) (lf 120957285662756) (lf 33539064504349) (lf 33539064504349)) (lf 130307497435301) (lf 3424553)) (node (node (lf 29139809902627) (lf 7231844327605877866504) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115691421857) (lf 8781641067768174051376) (lf 106115691421857) (lf 106115691421857)) (lf 69826438291503) (lf 3391845))) (node (node (node (lf 9740205152083657170950) (lf 1116999920173121560) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062952877965025444) (lf 108861046964236) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 16107839688) (lf 17114833147)) (node (node (lf 1677910025) (lf 116559507521576) (lf 1677910025) (lf 1677910025)) (node (lf 516135) (lf 7231916395095520575514) (lf 516135) (lf 516135)) (lf 51133398294557) (lf 3195139)) (node (node (lf 1302559) (lf 837755299040804892) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 8781641061171104284708) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 130857387704486) (lf 3506487)) (node (node (lf 125905692565637) (lf 129751499767816) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 8781587035567761784900) (lf 581699) (lf 581699)) (lf 1144045712696983726) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 8707655911099364409352) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 8781713136357328388164) (lf 1613893) (lf 1613893)) (lf 62129722499121)) (node (node (lf 110512261243017) (lf 878297595318222876) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189316623) (lf 8707854071681992327180) (lf 26941189316623) (lf 26941189316623)) (lf 14698586323) (lf 17114816731)) (node (node (lf 10330428900450345598984) (lf 138549740404776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564839) (lf 7305793443383040573466) (lf 1564839) (lf 1564839)) (lf 12839366271999406669852) (lf 3383707)) (node (node (lf 34636696870927) (lf 9150539909450900865052) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472891) (lf 107763951239216) (lf 139101174472891) (lf 139101174472891)) (lf 7449976939) (lf 3522875))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 120955406614536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1035945575462789314) (lf 1007699)) (node (node (lf 1206988891270258698) (lf 1144021519279570988) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1071953480082833550) (lf 8781388847497343172622) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16443482325) (lf 139105067180253)) (node (node (lf 102815008776339) (lf 109963242962996) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 90170691190816) (lf 12416622761) (lf 12416622761)) (lf 139652608213150) (lf 3293455)) (node (node (lf 1318945) (lf 9298023798844391161900) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 130855037943876) (lf 4362592287) (lf 4362592287)) (lf 62129722662957) (lf 3211591))) (node (node (node (lf 4630814725) (lf 11275427880) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222793) (lf 8781343810401557757964) (lf 101716705222793) (lf 101716705222793)) (lf 14027399305) (lf 8389566549)) (node (node (lf 95668115988618) (lf 86871887822876) (lf 95668115988618) (lf 95668115988618)) (node (lf 11216124835161333661736) (lf 107761669537806) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14430052505) (lf 210015244730430)) (node (node (lf 51131384569883) (lf 125357748158536) (lf 51131384569883) (lf 51131384569883)) (node (lf 104466222637210) (lf 8781587015776552484896) (lf 104466222637210) (lf 104466222637210)) (lf 59930162520133) (lf 3178785)) (node (node (lf 106113677893785) (lf 7305550239107557474312) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 8707709976285125509168) (lf 17114325167) (lf 17114325167)) (lf 1080994218402152620) (lf 3539287))) (node (node (node (lf 13355786375) (lf 15436636262) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 1146892) (lf 59927477723149) (lf 59927477723149)) (lf 7449731143) (lf 25233924212)) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (node (lf 4094074917) (lf 6493992588950267789338) (lf 4094074917) (lf 4094074917)) (lf 1810651) (lf 16980582641)) (node (node (lf 121508719730843) (lf 7084324429206577840156) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977645) (lf 8117360116132747804708) (lf 35738221977645) (lf 35738221977645)) (lf 1099004218327990436) (lf 3178801)) (node (node (lf 88253503491431971867082756) (lf 6936714436824497684488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557171377) (lf 8781532987974186729532) (lf 106115557171377) (lf 106115557171377)) (lf 140203907735787) (lf 3408231)))) (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 8117414143935113560072) (lf 3154452519) (lf 3154452519)) (node (lf 11953940559313576148996) (lf 8781641079862801956934) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507192107185)) (node (node (lf 7379454317793297612932) (lf 963877533110681628) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123585039) (lf 8781713105571002810380) (lf 61027123585039) (lf 61027123585039)) (lf 14698569875) (lf 9372081034554964132026)) (node (node (lf 101715631349897) (lf 109962706092076) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 7674737332057157451802) (lf 1515577) (lf 1515577)) (lf 139103053766813) (lf 3260681)) (node (node (lf 105014166282395) (lf 9298185919634883772444) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 129754184122416) (lf 106115557138605) (lf 106115557138605)) (lf 8255299691) (lf 3350935))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 130851011411976) (lf 26940786647049) (lf 26940786647049)) (lf 1646665) (lf 2007267)) (node (node (lf 85771370446980) (lf 878307492533633076) (lf 85771370446980) (lf 85771370446980)) (node (lf 1450033) (lf 108861181181966) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 16980549853)) (node (node (lf 8043618171440365453450) (lf 116560715481146) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 130852622024736) (lf 12953526425) (lf 12953526425)) (lf 193520556703776) (lf 3227925)) (node (node (lf 53330676293663) (lf 7084387492795500675124) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 130855172161606) (lf 8523341883) (lf 8523341883)) (lf 13429734148749317144620) (lf 3195211))) (node (node (node (lf 11074117765) (lf 12080734260) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802173576) (lf 8117288045344570212364) (lf 828759099802173576) (lf 828759099802173576)) (lf 647179) (lf 16980582645)) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 8781541969884674048014) (lf 106114751783081) (lf 106114751783081)) (lf 16711852185) (lf 17114816703)) (node (node (lf 33537319477261) (lf 14227865684) (lf 33537319477261) (lf 33537319477261)) (node (lf 137451705688218) (lf 130852622024736) (lf 137451705688218) (lf 137451705688218)) (lf 13134568224772871192612) (lf 3457315)) (node (node (lf 105563922088088) (lf 8781289765007005958152) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738221944865) (lf 8707746005082144538672) (lf 35738221944865) (lf 35738221944865)) (lf 1957999) (lf 3342685))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 8707655913298387664908) (lf 103915728511117) (lf 103915728511117)) (lf 62128917192777) (lf 2039993)) (node (node (lf 10671562903) (lf 136350046027806) (lf 10671562903) (lf 10671562903)) (node (lf 103366442524836) (lf 103364428267546) (lf 103366442524836) (lf 103366442524836)) (lf 1794259) (lf 139654890193136)) (node (node (lf 121508719730829) (lf 9297933718055750565916) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311917) (lf 8707709969688055742500) (lf 68723839311917) (lf 68723839311917)) (lf 61029808136231) (lf 3326257)) (node (node (lf 99517145063587) (lf 90169080578056) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953559201) (lf 120958896275516) (lf 12953559201) (lf 12953559201)) (lf 140203773485287) (lf 3539303)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 8117450172732132589576) (lf 11342766243) (lf 11342766243)) (node (lf 1026930679425286276) (lf 120960238452816) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175177937)) (node (node (lf 122891) (lf 878297595452440606) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 84671925010446) (lf 131403519221927) (lf 131403519221927)) (lf 5704933445) (lf 14020088513050675347548)) (node (node (lf 828750302635278472) (lf 125355869110316) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639541) (lf 8781587012478017601562) (lf 8120639541) (lf 8120639541)) (lf 138553297944732) (lf 3244301)) (node (node (lf 105014166282383) (lf 7822176178857304195102) (lf 105014166282383) (lf 105014166282383)) (node (lf 103915996946589) (lf 120958896275516) (lf 103915996946589) (lf 103915996946589)) (lf 16846266603) (lf 3547567))) (node (node (node (lf 73733) (lf 3408255) (lf 73733) (lf 73733)) (node (lf 10920724715757726105608) (lf 78074720927756) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 44535120437257) (lf 1859795)) (node (node (lf 1171471) (lf 878307492936286266) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 130851414065166) (lf 62125695688745) (lf 62125695688745)) (lf 14430134471) (lf 16980353213)) (node (node (lf 18143888236557) (lf 136351925076026) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 8117414157129253093408) (lf 16711622809) (lf 16711622809)) (lf 6913024035) (lf 3424537)) (node (node (lf 53330676293657) (lf 76974940848136) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 130855843250256) (lf 12953575611) (lf 12953575611)) (lf 132507057873125) (lf 3244369))) (node (node (node (lf 1006706695) (lf 12886040640) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 6493992581253686394892) (lf 26941055082509) (lf 26941055082509)) (lf 1925315) (lf 16980549861)) (node (node (lf 1946361875) (lf 116558702215196) (lf 1946361875) (lf 1946361875)) (node (lf 864788446912544936) (lf 8781641049076476379150) (lf 864788446912544936) (lf 864788446912544936)) (lf 136353804877976) (lf 17114816751)) (node (node (lf 6241361933) (lf 16912449632) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026781) (lf 107763145932836) (lf 35738222026781) (lf 35738222026781)) (lf 125909316706469) (lf 3309861)) (node (node (lf 11208532131) (lf 7231817306008113594376) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238511067168) (lf 114361021104176) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 62129856897071) (lf 3490145))) (node (node (node (lf 9740061028098481635332) (lf 878297595049787416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884133) (lf 107761535320076) (lf 130304812884133) (lf 130304812884133)) (lf 1513271053890756680) (lf 8523833435)) (node (node (lf 14429708439) (lf 102265856147496) (lf 14429708439) (lf 14429708439)) (node (lf 134153036538020) (lf 1261594) (lf 134153036538020) (lf 134153036538020)) (lf 16846119067) (lf 139654621692096)) (node (node (lf 8117414157133615939724) (lf 9297969746852769595420) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 114360215797796) (lf 68723570810909) (lf 68723570810909)) (lf 131407143526599) (lf 3359031)) (node (node (lf 99517145063557) (lf 114358336749576) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953460897) (lf 108864805060676) (lf 12953460897) (lf 12953460897)) (lf 1080995317913796782) (lf 3195245)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 108860778528776) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 130856648556636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1085498367919390896)) (node (node (lf 1269899) (lf 878300894926897196) (lf 1269899) (lf 1269899)) (node (lf 131403384938639) (lf 8781370833098833657870) (lf 131403384938639) (lf 131403384938639)) (lf 14832804051) (lf 14020088509751603462204)) (node (node (lf 85232590957989897477251082) (lf 105564793733166) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 129752707727386) (lf 3825541145) (lf 3825541145)) (lf 17047437526) (lf 3162383)) (node (node (lf 10671579279) (lf 7084360466799689891884) (lf 10671579279) (lf 10671579279)) (node (lf 9298010295745849426076) (lf 114362363281476) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1941613) (lf 3260741))) (node (node (node (lf 2483134469) (lf 13087473688) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 6936669403027247153164) (lf 97318121824393) (lf 97318121824393)) (lf 114912455614601) (lf 8121131109)) (node (node (lf 9961593105863866925062) (lf 85772107743256) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62126769446957) (lf 8707655914397899292686) (lf 62126769446957) (lf 62126769446957)) (lf 14430150857) (lf 139104127525053)) (node (node (lf 4093878299) (lf 125357211287616) (lf 4093878299) (lf 4093878299)) (node (lf 11585104751533025091610) (lf 107762877497376) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 15772475619) (lf 3277083)) (node (node (lf 10625756967207516209176) (lf 5682236760618164142088) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 1933420) (lf 12819325103) (lf 12819325103)) (lf 132507057823917) (lf 3408215))) (node (node (node (lf 4764852231) (lf 14362894422) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 96766418878476) (lf 59926672416781) (lf 59926672416781)) (lf 128657491771530) (lf 16443547829)) (node (node (lf 10182836931263069306884) (lf 126454307012636) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1080969475564880040) (lf 6936696432321592819738) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 6241869907) (lf 17114833089)) (node (node (lf 103914654638235) (lf 138555109113976) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 1343524) (lf 68723570860085) (lf 68723570860085)) (lf 134705543946405) (lf 3457321)) (node (node (lf 29140078370853) (lf 7674566185375712411656) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575613) (lf 129754184122416) (lf 12953575613) (lf 12953575613)) (lf 110621361578709332567834702) (lf 3424613))) (node (node (node (lf 9740205152083657170948) (lf 878288799225069596) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062946280693858444) (lf 8707754992490189996044) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1966289) (lf 16980599019)) (node (node (lf 18143619768329) (lf 11275075624) (lf 18143619768329) (lf 18143619768329)) (node (lf 1396149973103722518) (lf 96767358402586) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 68725987057749) (lf 3252619)) (node (node (lf 18144022454287) (lf 8412553052910864777244) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 129753378816036) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 127008761233574) (lf 3522871)) (node (node (lf 125906229436549) (lf 130851011411976) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 120959433146436) (lf 1614019) (lf 1614019)) (lf 1974385) (lf 3342701))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 8781442887394336833544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 8117504250012521594950) (lf 55531042054213) (lf 55531042054213)) (lf 1657386792662171696)) (node (node (lf 756688309476966532) (lf 878300893853155356) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34637904994319) (lf 8781641047976964751372) (lf 34637904994319) (lf 34637904994319)) (lf 14295916691) (lf 17114816699)) (node (node (lf 88520954929289) (lf 98967589650476) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 107762474844186) (lf 1564823) (lf 1564823)) (lf 12839492374438441861148) (lf 3178761)) (node (node (lf 10551816850933027127318) (lf 9298113862040845713436) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 103916399599773) (lf 114361021104176) (lf 103916399599773) (lf 103916399599773)) (lf 7315742819) (lf 3195197))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 8707854069482969071624) (lf 1384489) (lf 1384489)) (lf 963880284776317062) (lf 811091)) (node (node (lf 9887652997285959254020) (lf 954870335063883822) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731410574) (lf 96766553096206) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16443416773) (lf 139105067180221)) (node (node (lf 6862900449933387776138) (lf 131953475846196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 114359947362336) (lf 12416622745) (lf 12416622745)) (lf 53332555735073) (lf 3326223)) (node (node (lf 18144022470681) (lf 954857685445673004) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 120959567364166) (lf 8523358271) (lf 8523358271)) (lf 68727060930605) (lf 3227975))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802173604) (lf 87970325725196) (lf 828759099802173604) (lf 828759099802173604)) (lf 936859236700815496) (lf 8389566517)) (node (node (lf 783713206178758790) (lf 92369446043676) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524526761) (lf 8707745986390446866446) (lf 97318524526761) (lf 97318524526761)) (lf 16711868569) (lf 210015244632126)) (node (node (lf 2214830093) (lf 131954818023496) (lf 2214830093) (lf 2214830093)) (node (lf 137451705696443) (lf 120957017227296) (lf 137451705696443) (lf 137451705696443)) (lf 64328745918533) (lf 3211553)) (node (node (lf 864779649745649816) (lf 8117206978352254140424) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325151) (lf 7674728336952530599984) (lf 17114325151) (lf 17114325151)) (lf 1135039063399415980) (lf 3195229))) (node (node (node (lf 10134610055) (lf 16107266160) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511141) (lf 130851279847436) (lf 103915728511141) (lf 103915728511141)) (lf 5302181903) (lf 206716307144760)) (node (node (lf 2080579607) (lf 92369580261406) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966136868) (lf 7231862351899992031258) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14832853203) (lf 16980582593)) (node (node (lf 103914654638221) (lf 7822194192156302082076) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977629) (lf 8707655926492527198244) (lf 35738221977629) (lf 35738221977629)) (lf 9003074083391570215076) (lf 3211569)) (node (node (lf 88255274414894044227608610) (lf 7231862342004387381256) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171361) (lf 108864268189756) (lf 106115557171361) (lf 106115557171361)) (lf 140203907735783) (lf 3424615)))) (node (node (node (node (lf 548871) (lf 3473779) (lf 548871) (lf 548871)) (node (lf 6912548903) (lf 103363220307976) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910645915652) (lf 129755660517446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194321)) (node (node (lf 900812294652502150) (lf 1026927927893983260) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142328850567662002214) (lf 6051225688587089690638) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 10805780617) (lf 116559775957036) (lf 10805780617) (lf 10805780617)) (node (lf 4362543157) (lf 108861986488346) (lf 4362543157) (lf 4362543157)) (lf 139103053717661) (lf 3326217)) (node (node (lf 10805829787) (lf 9371972895929856196636) (lf 10805829787) (lf 10805829787)) (node (lf 106115557138589) (lf 130853695766576) (lf 106115557138589) (lf 106115557138589)) (lf 13355992209000642732130) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 5682236762817187397644) (lf 31338833158153) (lf 31338833158153)) (lf 44535120453701) (lf 2007251)) (node (node (lf 94567463469188) (lf 1026927929504596020) (lf 94567463469188) (lf 94567463469188)) (node (lf 26941189365801) (lf 114358739402766) (lf 26941189365801) (lf 26941189365801)) (lf 188022327492630) (lf 16980549821)) (node (node (lf 8043618172539877081226) (lf 12483035194) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 7231916398394055458848) (lf 16711688377) (lf 16711688377)) (lf 1585320401323032608) (lf 3277077)) (node (node (lf 35736342732825) (lf 9298023803242437673012) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 120960238452816) (lf 4228243487) (lf 4228243487)) (lf 13429788193594314407980) (lf 3342667))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (node (lf 828759099802157192) (lf 87970325725196) (lf 828759099802157192) (lf 828759099802157192)) (lf 876635) (lf 16712114405)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 114358739402766) (lf 132503030849705) (lf 132503030849705)) (lf 16711753881) (lf 2089199)) (node (node (lf 51129505521677) (lf 125358553464916) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 8781713116566119088160) (lf 1548349) (lf 1548349)) (lf 13134604257418382180388) (lf 3522851)) (node (node (lf 105563922071704) (lf 6051225685288554807304) (lf 105563922071704) (lf 105563922071704)) (node (lf 11806208975238779568176) (lf 8781532981377116962864) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 62129856929895) (lf 3318163))) (node (node (node (lf 13356032135) (lf 16912572540) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 8117414146134136815628) (lf 130304812916909) (lf 130304812916909)) (lf 1513262256791076936) (lf 2056315)) (node (node (lf 10268893319) (lf 94569274638376) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675520925860) (lf 107762474844186) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 2056411) (lf 1144052860462170304)) (node (node (lf 846764701413228684) (lf 6862999529118679597084) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311901) (lf 107763145932836) (lf 68723839311901) (lf 68723839311901)) (lf 1612349146651181094) (lf 3391797)) (node (node (lf 125905692565667) (lf 96766150443016) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115288670369) (lf 129754989428796) (lf 106115288670369) (lf 106115288670369)) (lf 131407411994799) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 107761266884616) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 129756331606096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175177905)) (node (node (lf 221195) (lf 878296496611885096) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 8707556835206096961550) (lf 105015240155279) (lf 105015240155279)) (lf 64327672045637) (lf 14020088513050675347516)) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 120956614574106) (lf 4362543145) (lf 4362543145)) (lf 1135028616763703452) (lf 3260685)) (node (node (lf 10805829775) (lf 9150539910550412492830) (lf 10805829775) (lf 10805829775)) (node (lf 139100905971885) (lf 1540156) (lf 139100905971885) (lf 139100905971885)) (lf 16040943843) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218145800) (lf 8707502790911056789516) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13490512069) (lf 137455329886418)) (node (node (lf 25840603750407) (lf 1026927930309902400) (lf 25840603750407) (lf 25840603750407)) (node (lf 62126769446959) (lf 7231916388498450808846) (lf 62126769446959) (lf 62126769446959)) (lf 1761479) (lf 139104664527069)) (node (node (lf 33537319477275) (lf 138550948364346) (lf 33537319477275) (lf 33537319477275)) (node (lf 9150449853405299277976) (lf 8707709967489032486944) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7181459491) (lf 3490073)) (node (node (lf 10625612834976808796184) (lf 6493884492663606050824) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575599) (lf 1802332) (lf 12953575599) (lf 12953575599)) (lf 139104396091627) (lf 3293521))) (node (node (node (lf 4764803079) (lf 13087801408) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 8117306059743079727116) (lf 59926672416805) (lf 59926672416805)) (lf 1925339) (lf 16980549845)) (node (node (lf 5704458259) (lf 117658213859356) (lf 5704458259) (lf 5704458259)) (node (lf 8855301943827497320616) (lf 129751902421006) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 136353804779672) (lf 17114718399)) (node (node (lf 6241624093) (lf 136354743648356) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 108862657576996) (lf 68723839311931) (lf 68723839311931)) (lf 134706081079493) (lf 3375401)) (node (node (lf 15235063971) (lf 84671522357256) (lf 15235063971) (lf 15235063971)) (node (lf 11806208974138999439392) (lf 120958090969136) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 69826572574767) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 878304192119652376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 8707745985290935238668) (lf 130303739076749) (lf 130303739076749)) (lf 16107839688) (lf 8523833403)) (node (node (lf 7895918115861830975622) (lf 105564391079976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 129752707727386) (lf 516153) (lf 516153)) (lf 1810525) (lf 138555110064320)) (node (node (lf 990895282651873420) (lf 7084387479601361141788) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570745373) (lf 120957285662756) (lf 68723570745373) (lf 68723570745373)) (lf 131407143297191) (lf 3424567)) (node (node (lf 125906229469349) (lf 120955406614536) (lf 125906229469349) (lf 125906229469349)) (node (lf 7121298999747529801888) (lf 114362363281476) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1144046262788374702) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 8781541966586139164680) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 130857722298476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007733)) (node (node (lf 1155085) (lf 878304193461829676) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 7231862345302922264590) (lf 131404458745999) (lf 131404458745999)) (lf 14295916741) (lf 16980599021)) (node (node (lf 85232590957988797898440714) (lf 131953073193006) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 130852219371546) (lf 8120639529) (lf 8120639529)) (lf 14631485598) (lf 3211535)) (node (node (lf 10671546511) (lf 9297969755648862617644) (lf 10671546511) (lf 10671546511)) (node (lf 9298023808193998979228) (lf 120959433146436) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 62129722712165) (lf 3293509))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222821) (lf 8117261023746805940236) (lf 101716705222821) (lf 101716705222821)) (lf 13490512009) (lf 8121131093)) (node (node (lf 9961593105864873598986) (lf 92369177608216) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62126769446953) (lf 8781442890692871716878) (lf 62126769446953) (lf 62126769446953)) (lf 16711868629) (lf 9335178535360133824700)) (node (node (lf 6241361947) (lf 131954281152576) (lf 6241361947) (lf 6241361947)) (node (lf 1414197357364863002) (lf 108862389141536) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 15504007331) (lf 3326235)) (node (node (lf 88521357631641) (lf 6051171642093026263048) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 1949806) (lf 12819325087) (lf 12819325087)) (lf 139104396091565) (lf 3424599))) (node (node (node (lf 9597689991) (lf 1138784) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 103363488743436) (lf 33538124849165) (lf 33538124849165)) (lf 5436465223) (lf 16443416757)) (node (node (lf 10182981046451145162756) (lf 131951865233436) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1080969475564863656) (lf 8117288053041151606810) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8255152219) (lf 17114800369)) (node (node (lf 121506840682651) (lf 9297942723055982067736) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064438813) (lf 129753378816036) (lf 33539064438813) (lf 33539064438813)) (lf 1099008066820260036) (lf 3506473)) (node (node (lf 55528357437477) (lf 87970057289736) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691323553) (lf 130853695766576) (lf 106115691323553) (lf 106115691323553)) (lf 110620845065368920025317422) (lf 3457381))) (node (node (node (lf 92919001325703) (lf 878294296783290396) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877965025420) (lf 8781541968785162420236) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16107839688) (lf 16980599003)) (node (node (lf 2214797321) (lf 125355600674856) (lf 2214797321) (lf 2214797321)) (node (lf 1564857) (lf 8707655920994969059354) (lf 1564857) (lf 1564857)) (lf 53332555767837) (lf 3326211)) (node (node (lf 18144022421519) (lf 9297996768450533867548) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 130852890460196) (lf 106115557187765) (lf 106115557187765)) (lf 130857387475110) (lf 3359035)) (node (node (lf 6641602578041397330052) (lf 7231916385199915925512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 8707854102468317904964) (lf 1630403) (lf 1630403)) (lf 62129856946257) (lf 3162479))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 8412526040113757855876) (lf 7231970428395444469768) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940565910847266882) (lf 114362497499206) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16175194349)) (node (node (lf 900803497552822404) (lf 878307490923020316) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 129751768203276) (lf 61026184060943) (lf 61026184060943)) (lf 14698602707) (lf 16846250171)) (node (node (lf 10805780631) (lf 102266124582956) (lf 10805780631) (lf 10805780631)) (node (lf 1368215) (lf 8707745992987516633114) (lf 1368215) (lf 1368215)) (lf 12839492372788973043740) (lf 3211529)) (node (node (lf 88521357615255) (lf 1134992876326617116) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 120958090969136) (lf 139100906021037) (lf 139100906021037)) (lf 8255283307) (lf 3277117))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 8781641045777941495816) (lf 22542605918217) (lf 22542605918217)) (lf 1035937878814244998) (lf 1666398940121808978)) (node (node (lf 95118293049477) (lf 107214061436974) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 103363622961166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 134705007206597) (lf 139105067049149)) (node (node (lf 8043492070650799079562) (lf 138550545711156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 120957017227296) (lf 16711622837) (lf 16711622837)) (lf 193520556802128) (lf 3178773)) (node (node (lf 53328528793629) (lf 9298113870836938735660) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341807) (lf 1622086) (lf 4228341807) (lf 4228341807)) (lf 68726792429613) (lf 3293511))) (node (node (node (lf 11074084997) (lf 13087637548) (lf 11074084997) (lf 11074084997)) (node (lf 792726454291169416) (lf 6936696424625011425292) (lf 792726454291169416) (lf 792726454291169416)) (lf 745551) (lf 7852564565)) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 108861181181966) (lf 106114751783085) (lf 106114751783085)) (lf 16711852233) (lf 17114816751)) (node (node (lf 4093911069) (lf 138551887888456) (lf 4093911069) (lf 4093911069)) (node (lf 1126004373065261210) (lf 8781641058972081029152) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 59930162274341) (lf 3277089)) (node (node (lf 88521290514584) (lf 78074452492296) (lf 88521290514584) (lf 88521290514584)) (node (lf 1581121) (lf 8117450194722365145136) (lf 1581121) (lf 1581121)) (lf 1135037413930598572) (lf 3277149))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 8117360102938608271372) (lf 97318390243469) (lf 97318390243469)) (lf 7449731087) (lf 206716307144760)) (node (node (lf 5838675991) (lf 94568603549726) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447589) (lf 90170288537626) (lf 103916265447589) (lf 103916265447589)) (lf 16846135515) (lf 16980517057)) (node (node (lf 121506840682637) (lf 774704904257503260) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311925) (lf 8781442902787499622436) (lf 68723839311925) (lf 68723839311925)) (lf 1099008066820014244) (lf 3244337)) (node (node (lf 88255274378863047984037892) (lf 7674584199774221926408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 8781541995173441486908) (lf 106115557105825) (lf 106115557105825)) (lf 132507192058031) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 6912532515) (lf 7305793433487435923464) (lf 6912532515) (lf 6912532515)) (node (lf 1026937276696404162) (lf 130855172161606) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16175194289)) (node (node (lf 900812294652502148) (lf 1144021518205829148) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11142328850567594819598) (lf 84671925010446) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1744981) (lf 68727732019261)) (node (node (lf 12416458905) (lf 117659287601196) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 8781541976481743814682) (lf 3825639465) (lf 3825639465)) (lf 138553297944788) (lf 3178765)) (node (node (lf 88521357582479) (lf 9298275991627431346204) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 107764756545596) (lf 139101174472885) (lf 139101174472885)) (lf 16040960235) (lf 3440961))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 7305550241306580729868) (lf 31339370061833) (lf 31339370061833)) (lf 40136939708425) (lf 2056419)) (node (node (lf 94568470126730) (lf 1080971125033140276) (lf 94568470126730) (lf 94568470126730)) (node (lf 62125695688749) (lf 1163278) (lf 62125695688749) (lf 62125695688749)) (lf 188022327394326) (lf 16980484317)) (node (node (lf 1286173) (lf 125356808634426) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 96767761055776) (lf 12416524441) (lf 12416524441)) (lf 6913040483) (lf 3293461)) (node (node (lf 53328528777241) (lf 9150539925943575281722) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341871) (lf 1704016) (lf 8523341871) (lf 8523341871)) (lf 13429788191944845590572) (lf 3178833))) (node (node (node (lf 13221798021) (lf 12483387450) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 8781370831999322030092) (lf 1417261) (lf 1417261)) (lf 12175328519692063621130) (lf 16712114389)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 120955809267726) (lf 132503030833321) (lf 132503030833321)) (lf 136353804878024) (lf 17114718399)) (node (node (lf 51131384602653) (lf 138552693194836) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026805) (lf 96768029491236) (lf 35738222026805) (lf 35738222026805)) (lf 130307497681093) (lf 3195173)) (node (node (lf 1335331) (lf 84671522357256) (lf 1335331) (lf 1335331)) (node (lf 11806208975238779568160) (lf 108863462883376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 62129856929839) (lf 3375457))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 103363488743436) (lf 130304007577741) (lf 130304007577741)) (lf 1513271052884099144) (lf 8523849851)) (node (node (lf 10671546515) (lf 95668786282536) (lf 10671546515) (lf 10671546515)) (node (lf 134153036562613) (lf 108861986488346) (lf 134153036562613) (lf 134153036562613)) (lf 1794203) (lf 139654890193088)) (node (node (lf 990879889489084556) (lf 7084360458003596869660) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33538661785629) (lf 108862657576996) (lf 33538661785629) (lf 33538661785629)) (lf 1612345298024710182) (lf 3473717)) (node (node (lf 99517413531813) (lf 107761266884616) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953526449) (lf 130854501072956) (lf 12953526449) (lf 12953526449)) (lf 140203773452463) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 8707745983091911983112) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276495052932) (lf 130855843250256) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507057660081)) (node (node (lf 1155211) (lf 878300894658461736) (lf 1155211) (lf 1155211)) (node (lf 131404458762415) (lf 8781343811501069385742) (lf 131404458762415) (lf 131404458762415)) (lf 6241820741) (lf 14020088513050675216444)) (node (node (lf 32437673631771) (lf 136350985551916) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 8707854079378573721626) (lf 4362543129) (lf 4362543129)) (lf 138553297895580) (lf 3293453)) (node (node (lf 12819112095) (lf 7822257249148155150376) (lf 12819112095) (lf 12819112095)) (node (lf 139100905971869) (lf 129754989428796) (lf 139100905971869) (lf 139100905971869)) (lf 16846282987) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 8781289767206029213708) (lf 97318121824421) (lf 97318121824421)) (lf 110514274869385) (lf 2007157)) (node (node (lf 9961448981879698046982) (lf 1116999922857476160) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416605737) (lf 8117360104038119899150) (lf 35737416605737) (lf 35737416605737)) (lf 1761431) (lf 139104664527037)) (node (node (lf 51129505521691) (lf 109964048269376) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 7674728328156437577760) (lf 1531963) (lf 1531963)) (lf 15504023779) (lf 3162395)) (node (node (lf 10625756950164884652056) (lf 7305541231908302716936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575583) (lf 129757136912476) (lf 12953575583) (lf 12953575583)) (lf 139104127639781) (lf 3342673))) (node (node (node (lf 1543626759) (lf 13423370312) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350157) (lf 90169349013516) (lf 33538393350157) (lf 33538393350157)) (lf 1794187) (lf 16980549813)) (node (node (lf 5704491033) (lf 10469769244) (lf 5704491033) (lf 5704491033)) (node (lf 1080961229026328744) (lf 130851414065166) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 136353670561944) (lf 17114833145)) (node (node (lf 51131384569869) (lf 138553766936676) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 114360215797796) (lf 33539064504365) (lf 33539064504365)) (lf 134706081079461) (lf 3408169)) (node (node (lf 1351717) (lf 8781343808202534502408) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 8707854091473201627184) (lf 106115691421873) (lf 106115691421873)) (lf 61030076833839) (lf 3375461))) (node (node (node (lf 9740205152082650513412) (lf 878307490654584856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884109) (lf 7674737324360576057356) (lf 130304812884109) (lf 130304812884109)) (lf 1712328) (lf 8255266875)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (node (lf 466983) (lf 130852219371546) (lf 466983) (lf 466983)) (lf 68725987057755) (lf 3162371)) (node (node (lf 990895282853224588) (lf 7822257242551085383708) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 95507501207548606221221916) (lf 8707854084876131860516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 130857387704518) (lf 3473719)) (node (node (lf 125906229502117) (lf 1114120) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 8707800059272789360708) (lf 565315) (lf 565315)) (lf 1144046262788341934) (lf 3260781)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 114358336749576) (lf 11745419399) (lf 11745419399)) (lf 98531217821735768159698950) (lf 958563)) (node (node (lf 1206980094170578948) (lf 1026927928967725100) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 855780697969049742) (lf 7305649321597894688782) (lf 855780697969049742) (lf 855780697969049742)) (lf 121510330785989) (lf 16980599005)) (node (node (lf 102815008792731) (lf 102266661453876) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 8781713113267584204826) (lf 8120639513) (lf 8120639513)) (lf 17047437470) (lf 3244303)) (node (node (lf 12819095695) (lf 7084387488397454164012) (lf 12819095695) (lf 12819095695)) (node (lf 4362592315) (lf 1605700) (lf 4362592315) (lf 4362592315)) (lf 68727060930667) (lf 3342661))) (node (node (node (lf 303109) (lf 13087506460) (lf 303109) (lf 303109)) (node (lf 97318121808009) (lf 84671790792716) (lf 97318121808009) (lf 97318121808009)) (lf 14027399365) (lf 8121131061)) (node (node (lf 86871016292486) (lf 109961363914776) (lf 86871016292486) (lf 86871016292486)) (node (lf 11216124826914795126824) (lf 103363622961166) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14430150809) (lf 2089087)) (node (node (lf 33537051025421) (lf 136352327729216) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001394393243) (lf 8781541979780278698016) (lf 138001394393243) (lf 138001394393243)) (lf 8634112179769926238370) (lf 3440927)) (node (node (lf 106113677910173) (lf 78074452492296) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 130857722298476) (lf 17114325179) (lf 17114325179)) (lf 139104127590573) (lf 3473751))) (node (node (node (lf 10134560903) (lf 1597536) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 108861046964236) (lf 59927477723173) (lf 59927477723173)) (lf 7449747535) (lf 9298276040562678857908)) (node (node (lf 10182981059645553131524) (lf 136349911810076) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1482805) (lf 87971265249306) (lf 1482805) (lf 1482805)) (lf 6241869851) (lf 17114800321)) (node (node (lf 103914386186381) (lf 6641602571436743295004) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 130852890460196) (lf 68723570860077) (lf 68723570860077)) (lf 1099008066820260004) (lf 3440943)) (node (node (lf 55528894308389) (lf 90169080578056) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575601) (lf 7305793462074738245692) (lf 12953575601) (lf 12953575601)) (lf 110621361578709332567638062) (lf 3539301))) (node (node (node (lf 110511187370117) (lf 774704907143184412) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 114358605185036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5839167571) (lf 16980598971)) (node (node (lf 3825410057) (lf 131952670539816) (lf 3825410057) (lf 3825410057)) (node (lf 1515687) (lf 8781442897289941483546) (lf 1515687) (lf 1515687)) (lf 68725987057693) (lf 3514795)) (node (node (lf 34636831121423) (lf 9298023790048298139676) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187757) (lf 8781713118765142343716) (lf 106115557187757) (lf 106115557187757)) (lf 1071983720075411622) (lf 3391803)) (node (node (lf 8412526040113757855906) (lf 8117360100739585015816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 129755526299716) (lf 1728707) (lf 1728707)) (lf 62129856946225) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p24767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c60e8d77174e118c3b4825910151da612c8d230132118c155844b08921a445a38a85144e0f2c05187170f9a1fe43b485ab05820b0c2a08281044a08ac0628d5316f135de68f8d6e9aeb32cc4e54d1f89c6147c23d84771ac21b64287480b95121f9622485ad0ff21f3438b8d1e8ed7205c3f243a78f161daa147c80b0c4d03ee1d3820b01f60a3a6b9c01f040135c600e80be8e831f543a040cb8416118c232844b088e0de41bd830f074e0464065828e9a3f112c051411b826a0f2c225844704ae347c38b870f0e221f3440f88210ed21cdc3a282c10586046408d81b504160e9c065831b051d35be5d3845d175d35b63e287b09a7b1fcc41087b08e531bc469e85f480f72084394407980f6000403c4d6b860a0fd20ddc7150e8e06ea6b4c60d0d9a11d425d851a8e57203c3954d67902a1f426b2c737103e1e523dec8170f79358e10a82a09ac312ec28e474381fa33240da8737103e1d0a6afc3330611357627185129ab7017402280888e931e2c3a44d5988b6355e2cb85950c69355604c80c29aa7004c00f827d0401354606480da9a9f1b5428f4d4d8d9a17d26a5c3bd1a9319fc1a24d47880218d26a2c04501551e1641087849a871fcc2d64d4186560fd269fcd01039533262258447199134f614083c7058134ee34283449a7302ac057804b04f134de02e8c669a6b02fc00980aa9a671a1c1a247198f161c62698c0f700e934be25085109a3f112c68f474790021d1a3e2c8210f890a3e3ba88170ebe0a3a3bac77505f534b63f28817106934ae08783089a53026468e8013017d349e2718d069a43025c6904d25829e1412691c0991a43017405f4d1f8296028a68ec0991a37059c0554d198062028268bccfb0f6934562248d049a27027c3878711103e208439b87070232002403b4d1182d20732687c43518e134360188076998704cc67a80c919851cee400873a9a17183c2fa4d09896a146a683c6cd0a3d1a8635086ad0c69341667f80a09a0709941694c2f8d22098c0ab85ad185e028a3e4cced0f9134061f083f1061133fe61785ac811703dc0d9808b044a0b0a67ec6f50bd21bba67dc7cd0ed133e60ca851c99ef1edc3e5846d088e140a660c03d198102c60118015016133d60488039028a027a679c18f03260c22678c20d183d33be292847299db1f343fc4ceb809e10522f1c5e308b533a602484410829339e198824a99cb19bc2ea86c099c70c941774ce18c1a11ea66fc0750e371c6c40f87048f5b1eb42274cdd8f2e1ec266dc03d19b3028466bc46d19ab1c643c587b699a70ef41a14c9f81421c4c03b8709901e1c22417cc9f105d334638e8ccf90421fca666c1170675332e18082fd034120c6418882e9993032408c4cc7997e0282662c71d0f2f20843cb4cc3823230c43874cc1813e102465fc7190f161e7a65ec7a5101e1c7a3c8c7910f2620b23bec8310ef932ee1e0829e99732f4c5e7842d179132de10c857a991f323c41e4cb5821a021a64ac63f192932ce2218476996312d428e4caf898611da656c49b0c6932561898c9485530f0c2f48215055132ae1e185f299530c0c17e824a987f08c417d8c3f0ea931b60c282fb18da1cfa653c0e908fd329609d815102aa28f23b8c5370aed1c063808770991f026c04b8c8f0136025c0a28131029228f2651c38f0642328632b82ee993f20c44084235863a08d23adc8070eb51e3e3c78815902e2052522c141148908d611a86678cce32763ad88071031326e19082ee993316f413e4c97863a18fc0ed8c958cce0b943b6881299270f140d04c8f991e054c09e8a3899231c043c84c8f8136025c525813915b9323658a8a8102662d12399c8170e65322e23f820d183e1f9e3df87b9900e1f9a381c7030f71202638188090c4d1ee63dc847e991314dc2bd476d904e1db23b9c7030ee60bea4f3c78f0eb3205c3ac47e190621f8239ac65b05e11bfe37f873493cb279c21689e4969f1a1431a4a5b969e2e2c1308a5a9703098c5c04c878ce20ce2642c1dd0461320e3f088310ea90a9641887b885470a8c18182a499031e6c396c8010e5931fe274812698fb19fc1a44c7b8ca61af4317c62f0abd159e10e853d0af115862b0862b0acd31e60b3804d015531de32c855c98eb0cbc1254c73809631721efc3ef07be0c22638c4b5084902b604b8275009602b23fac7f50f33203c3cc4c6f809a104a636c8170ee9109e1fe842698d7025c02680ac98d3099c056424d843215f2123c24705fe0932633c0990181319629b857898c700ec12980a118c30afc38888210ec9317e04c80bf0182022404380f307820cbc6154c5d812e02b237dc0a10e261bec3cc840a98b720043e34c5987ee151c2054c5787ee151c021840a98ab163c22d4c538c2e11ea628c79d0ea71f343a94c4f89d618d2626c2871889312e277845a8ea300ec3a880a181220282624c043045610bc623c05500ed311604980ba988712b431387bb104e202a3d0c81f0f4131062ff85aa987f20c43b94c3d850217ec16b4c3b847e022261cc05b017530de3878c35903e1c6a619c105061130c640f8736985f1fe43e687168ea3079c389880f0ea130b627d86430d2d1f4e3ea87d288ff11fc2564c2b84320c22614c3a303560f4a613c5ef184b08842bf4c238ba608441464c218a5e15221e6c30d069e0f3260fc52f0ad9) (q (ReplayFast.packedGroup 6 0x18d2660c0470c1608fc16b8ae105ba0a4c6608c33821630ca6d6c03d085e081c6d5c1dd081536a621e80889b4f1e8c388809e9b4b123c06e4da38096099c0544da18d9a146a6cfc0c9027a04626cecc350171366e39d87210171366606481189b2f17ec11282da9b2b036403948278a86209a6c9c79509be1d326c8c4411015363e01f81e901be15042478416884712d42114d8d9a26102a6c5c42f08113626086808c9b0f017c0424d85809a02aa6c1c053189936061f981ca851f0a3c3f14d7f8bf214842b484ab083d35f60e9802c9af70fcc30782da9af3054c0514d778b5a35d622685048ab7154c2ad86349ae313bc6834d6f892e10326b4c6cd0de1354e61884df0232003c3a64d4589be032408e47a78bba200c3d34d43808e350a2edc5690d7e176a6a1c23f01092c661ee8b189a7700c404f4d398532319a661c0530171330658c808498d3096c68c4c5f85323552580c05318891e463c88696953701a40624a4f81420004622482783a21d2a412c685077e0d12410c2871871207e00480b8902f160c14385de901f08ec406c2430611201e03480be8ffb014c3878c3518891fbe0188a9a8fdb017462f47dd812233023edc09519851d0e09887428df700f437d47d988ba293a047c45d011d1f561fb8b008f27025c634440987ee1022206c3f70819101e1fb840688170fdc205441f87f2107a08ec095023910761fc841c8233025408c40bd812602f205bc093016d02e604980b888370fe420d43cd873e0f3204fc091013d028e04880a2814b024405246f98f261be23c1c7930f051dd640b87748f17205c3ed46fd8f161bf239ec78b0e791cc63c587308e4b1e2c392444f9042113a008c82100211d3e410874e8f831f543e041d1900e07423e6c8070fb90a3e413828e8f57209c41247a9904e1f623bfc8270efd1e263e687888f4b203c3d2474d903e1d3237bc81f0ded1de640f87fc8c4f2034313458d8fde16323bbc7ed0b19113e3d5844e8e9b1ea422742fb8ef20bea3a5c77705f507463a581d08df31d340e840118df2004237ec6fd00211bde37b80109a6b05640554c3988ca024c61c4d2b8092104a674c3fb19d133961d78ce499d70fec6754c7f813631fa094c09b0251049604d81248257026c095412d813604b2214c3fd0851108e1fe8422818b026406241278136049a246c3ff091902be04b80ae8153025c054442587fa109229fc4010a7d103e1fd840e882f0fec20b441587f61052209c3fb082502fe04c80be8157025c0554c8387f6320a637c3fb18dd347e24785109a3710f40434d138f2e1c1a641c04f094e156c20b4a3989ce28e263cc2910611200e3e68802985f0fec250841696f3138c67c4b4d83b2036a5a3c10d0399104602483fb094211042084b1987da017a05dc05b01260fe4383871d0f4601d403b80b90176106c07383ad04162a6a580c03d04c2151c37d4adb81261c1c38e8075017203dc0bc81c680bf017c56d4ae187ba0a5c16d4a4f8122293a56dc06106112b6604b8d1a95a7160c2ef4a9b9a1a01d418d8c3e952f138c28e4a8b990608c2542c7f50b55297604b81671a8928f6216803d147a11ba527c031149d1c363c5870c949f28f40474a43812e31e251ec7b10e22027a047c43108dd02360468013011d0a6e1fd84a1009e1042103c0551a1907fe103801703fd030604c80670536030251dc6530d7928e627286348187030c5d74a3782e6231a3bdc2fb0f261dea061c0c308ba180c5d4473990421ce2513c8150cc5202e1fd841088970264277819b089520064008a47147604dc5364801900204cc0a68b0090032ccc0a08ada8fef096c52e47f38e0e1c4641087108f0f0ffc22d40c3974e35bc0618ce10f0d1f1e1fd804f08251e1e2318bee8ed303f403a47458f8e20043cd473789c61442061cba708ca118c6b780c319c22b5a225cd71024d052e34885ac828710fc23b411b8062344a065c49717fd030e0658099032a02fc0328067018635bc06584771a02072c69583c309861482080c32b1ad6044a065cd6f174e118c23280cb0556040408d81431532053c5674143825e02640a18d39027f04fc0a58135029e28f20a1c4ef03360264094851f1a9e34ea09fc13f02ae050c51c413f949604fc56e411b825e046c22587371536053c5694737812e066c69a444b889604d40a78b1888972d1c0a18ae08237046c5a38157149d046e0a5814f1509040609784e30a2235a40a38a9b1a3e066c09d8ae081f7030c2f4851e819735bc6708d6f174e118c22580cb183a11942318b2b02f21f943b483cb04b211242d687f30fee208440087450eca1e1c0da87f905860de408080fa8197112c0bc8d6f174e118c23284e30196046c54d8ad9079609646ba84490e8603f454b81b502c21d1428988210d1a350a08dcba708c635bc22581790336046c39b87e588ee110c515473787961d0c58e411b88c62d2a065c46308ca2b5c271817908c611940cd80cb169a2a2c08d8b1e81970964231844910161a342d687e50fe21fcc3fb8a4f1486207c410880107961cdc3b287870ff2032c161480b82da144a225cba708c611946bb844b15ae025c23180bf0186004c1408c1d18ba093c3b484490b5a1fcc410876516961fe61e582c08ed31a4460d444b9aee2e9c2318465089611243b48a3715b230bc5694769974e) (ReplayFast.packedGroup 6 0xb279fca570a8e2a1a79ec053016d3cee3d588328f9f20c43e74f3988c211ba79bccdd08dd3cd602084089e67115430385c09cd718fc7354f318e0220b2797c77d10453cb601e8cc708113cae22e846e9e5300d4793c05300ed1bee1fb86fa9e4b30d461c40f5802a004c07a4f238c1a11d2790c58308be1d3278fc60308e1342e3668d0a9e3b05e428e4f1b9dd210b478cc7b11e2f1e5c6e24f15833602fa789c06308492d1e1f98b469e2312f42124f0f8e261e64204848f0a2d3c362308cc29e17016c20e4f0987820a82725c1311c953c1e01e8eaa9e0b021c04482151c853c0e02285549e0305ac13580ae9dff00540554cff99fe029277ec1970322203a77dc05b08353be6277818d0a393bde6a280df06b6141a77ac6910a0d367e26f8d9e9de71d142834ef188121d142814eef831202fa776ccd508e13bae0188053160202e46868075075a0394156820b0fdd3ba62168e989dcf00e40a9809e9dcb015420d4ee399ba1022726c03d013d1c9e07e8131019203743938c3518623932770c013003a13a40b0812b18fe02a428983bd070e352276fc20d04653b7631d86629db713bc094421b805a086c18449e793ce0f4a33ec0e50352040a33dc67b0cfa116a76cc3af0d813b5e009801f04090a7614e81931aa93b56216846c9da7059c2884ed18c86140434b4ecf80d2319a1e7c3a5079d3b361cb8ce29d970e8c764c3190cca1e3c1e7444988921ecc2374ec78c06023a762c46108de3a7c6224c598b1e1712545c7130e221e6462c8a8b08153b0e271845a9d8300ec13080a09d1b3a340474ebf8a22145c26c868d0e9a1fc42d6479380961e4a75ec605100a3aee3b587bd0ada18942564a8b80aa1c1c3d1807500ee107418d8a8a9d730a3c678449580aa12523b7c75b0edd1d5e11887570a913ade0ca81ca9d6b11542e14eb389d214423abc7a90ead1da601987689d63126c2518df29d5f3ab466a8e989d5b00c4755c14d013d3aa6346850e9d4f3a5c2364ea582ce3812087c4e90255041e0878107061136766ce87049be313bc6f84ea3832a02fa2c9c3f3094f06340e4449f8b261644253849f0c693a861f982dc9d3f1c943db4e9d8f5e30d46614e9b82f602e274cc52508d93a5e38687b69d2b1b342904e9380aa375e0188dd69d231abc2874e8f8ab209a420b8db10b853a363d287b29adb35b42844e8b99aa0282744c4df089d3a1e0ca8c5e9d0b00e40504e83986a1d8a6acc3fd1ab13a062c785f49ceb00dc232842f19863316662840a98a3196c73a400b801601da1a3c67f068d079e62881e69cff089416b4e7d8e1a01da73dcc79033b067405f4e7989da13ac2a74e778086151c2064c4380b6119405c449589ba136c01b842f083601d407384090816106c20e84950a5e310a73ac1f705d939ce0cf8d209ce30a1c05e4d4b8256352c0934e6f80c6109c3f684249cdb018c1fe843d18e131362338c4c9cd70c4c3324e69860e0a82732c4e3096a399422d8e678a7610a2732c4b50af210a20ccc19918fd398e3cd879f0e5a1c3472fce5f01b9395e0208055085e395a730c5130a22195433d86349cbf002403a4e5d89c612d421485eb0a35396e24784089cb3014c0208e578ed2344c6e2c0411b8939560cd8d208aab09bc62e454f8a9e155431a4e538e3a333c62047cb8e4a1f2a728c5dd1c9f200c3914e4d80a63882725c03300a61da438387050e7230d47104e4982f6330a723c4a1086a202a722c5471883160c6204e3780920fec695880b0a9e36c471b8dae9c87044408483089c831c4467a4e3f8ca6157a63cc0bf18f2319a71ec05d1a8538ee0ce819f061131e61e08c789c73011c02e8c3a9c6f13cc22d4199833234ce22d8d33025538d6271850e9c671c1c3888d3a9c6305e40624b4d969a1bda6ebc1451bae1da2545c20d151633c2717c77b0f8612b423f84db0a0538b62ad8d2a9b37137c0bd8d9b023138ae00f820298ab0ff462a4e29836e389e3a387209c4b011c0434e2380da0c22710c17b1c3f332405c4e1d8192037270dc3bd06893866258848c9c2f016c232817b0266385605c8c37013d384e2c78c4b8136312a708c5591b71383e02980749c1b37dc04f4e0b808a02aa704c2751c0f012c0544e0584de02ba701ccbf1add380639687149bff094c0504df59bea30e26fec329048937ee0f5802c9a4706546914df9818233cc6914df7997e102a6fac71d0e2202826f9c5930b2218d26f8c18d024d37be20e82810ad217ca6f6c3fb08b537ae35785c69bd312cc2464de7804e08023e3c5590f8d3756129822b1baa081a6f2c41d197a30e26f1c2530456378668c87f31a191d4600587509bbf043c0e64ddd89e218d26edc52f041a15b432387e30f5215223c3c6b50d4628e43c386349bb30eec6a44dd78fe6027a6dcc58f04d236e2624c253189237563f98d189ba7054c24b87dc9ba31e5c3848dad9b5a3462617c04f0ab230ba6e7c4131016116c2a785550906373627686349b97125c06e4dc9986e30e26e3c6af0b8110de21b85591a55371624b8408998309a46604dc384de31aa6e0c179078e072a6dfc04f0ab2105a313c5490f9a189a3dcc7b90e9536f605f8065061136ee2c78db98c16170a6c1c4671b0536de1fb8055085e1bf43cf84089b6b011c02e823f1b6704340424db18b2616446d7c49d094a))) (q (ReplayFast.packedGroup 6 0x27a83bc1951aa90b9e17381fe9b7b196c1764cf399e636f283ac0f3061140c63bc87ae81df017404c880f010203ba7ded06b1e55185e221861683cf010c0f34f5f84c63ef2710c1311c4136de01b8db69b3704dc6cd47ed808a1fb207dc09901f5354e04a8d529eaf19048184a4f88c2293a4b0c9611ead3ba622e8ee89ea310cc7a8411d82720472765c6391d95205e2ff88169df7119477d4f5580823d7a393c0330e4d374e1a68f5496c3096c5b04b8184b62e026b7c3f71ba518fe0208d6e86270c4c31f5073874a406a785c4651e1519d61d586749c3313ac70c4d71831a35c26a2c13d1a892a16542840aa00f0e348035071809a202a5b5c32516d53b3632b8ecca0df41ac237506d87ce0b7221dc063087630ea835ccdd081541a61da82a6a0cf17fc2ee4cab995617c280fc047203d41960c583dd0391418e0868d109c0700f47018ee6a0c31a342d84d1f9f4e347c726505f87ee1f7282ec04d0151416e273854ea0b301547a650579e323a6282ac45d08623e82722c2551c89414e13b8c5c8c2f185c23c4c3b808e30ea6bcccbf1af13fe62388cd51ff132d602e8cb4a0a310b462b4adb80a62b6a827c075075a082c07287ee9a8f0ffc6a3504d80a205e405f419982c213a404b80ab002a00640cc48099012208a67bc2750b8d1cc62928433006e125c07e814919ee1c343988e5ea09703f470ec1311c3941260348d0ea08f117c2fe846e9cff0a0473f504589d205746974e9d88c23a7474c50438f2a1e7c3cc8c350e1a1ecc6228077056611ba0f3c1e708153bee2178efaa0830134250880aa07f05dc094503d896a134281dc42b08ed40e62308e98a06f123c7d34e7d9cfa1e7a6ecc05d1a7136566ca81e8870f0e1c6ec4d7d87fa01b46be48018ce21a5a09fc13f100140d632e8ce2a06708442e98c1ea0630dac817c5a70d2940b631d902b863a1992814c1e105c9409e18f8f58a04b20543344a27944e20a2811c2a5104518fe31f82e4a043195c176501f847e080280ec6710675406e33786c2a0330eec2fa46c190621b0280bc7ab10253f5e2338fd69d9318e476450158d66144a33ac6750d8538ce01880531c6601da62cc60b18b1404e191865b03ea0bc2808c5411c19279e18a89e70461403e19382eea01b0c9c32882ec9bdf11946f7500b8eea1d7c146500985020b6a803c65d1935401630a90038d621712800c6bb0b89217642f885d00593ffe21c847c8da31b440cb851e9ffb0cbc1844ffb817a3a0c1604ff9829a028a7fbc04705ce09040fe4ff5857e0c541604ff382d63f927f8c161015137fe01d8dfe9fdf1ae431a4fed84a23eb27f5cd83050e3fa23a1c13b02f60f2c07e87429fd33a0c15f4fe580963f92713c6351aae100476147438e8606d47138cc288e314942384fe7809609c462e4fe584e202a27f1c5e70c353f3e02a84311f9e023a7f0c6e7039934a60ca8d289fbf0c941754fd79fae31127eec4b51efd3f6e14c8ece9fb3015c0be80b89b3b367403a41b982f20f1c0dc4d73802635ca7ebc7231006177a3d3c4630f4e3e827eac0f703953f4e17189269fa31184029846f1f9f3a5c03b4fcd8862023c74b82069f97011462e4fc998c2028a688c3e71a21061e0b2826b015103360668187024d3f1e19182ea9f8b05940544fc3847e0b727e0c5570aa218d27dfceed1dcd105602484149f7b1a442c18cfe9f770ea43bd4fb9841a14bc2b74fb782fe330a7dac45f0bfa11c27d2c4651f493ece22f846e8b17160c2c586269bdf016c61a87a11bde31127d8c20103fe0754174863487370b7c19b868d07353ebe13b80ae9f5b0f2c1614fab89be04dc08c4d91808a36427d4c03708661022782cd371ce63c127d3c03d08110a3e2978587051e307a7d2c7a1186a016c77d80b909563c722dac4550b6a14527d1c43908ed3e8602a841c9f3f096c0504d1f825e347a7cec70d00f13e6e12d8d149f3302fc0e5806500ce34027cbc0f703993e5630984749f2706544034d0f87fa343a7c8c06918e30ff46384f8f8d6217227c6c3e31f1708f416e4f8989c63a42711c06b1c453e1e01c809f19aa3caa759c1611d653e16183824a9f070cbc0894f81982a10b46064b3582a2051459a4f7f89c6146a7bec04d082d3dee02984611d4f3a9c03a4f7980aa10bc03a4f7788c6106a66bccd7013d3dd61fe845a9ee704cc7264f7180d210927b7c43314513db63d488129ed710cc2364e2b802638aa7b4c45f0c0211ba718ce310369386e0958e1b024d3d9e013820292430d444904f6589563d8e2328efa81b322ec46580d911a53d86230846c9ebf054404f4f5d91a2234c20288d89eb7059c0574f598c7a19924d5c16b0151258e2ad89629263249449e834f1261258e027841692c30da41b7835d1355257e4b08f5712be0d3c4b14f5792c20d4c1ac899a98b309a462c499f80a6367403b499997761cee1318b94823b032401c873b023925864b0899906ca267a7aac25717022e2a7a9cb6514d52d4612c825516a13d4601b8d8d1e993d3e1f581c89e9b10cc01b80749e9700f40504f4988c2311266fc05319be31127a3c1691e8b1acc28b4f438e221ec42374f418c0e3162706c03d1c192f0e2b984288e771cec38a80a496d719741784b6184c609845b04b6596d62f0c12e8b6496d7095c1298b6a94b3094452c40ef81de) (q (ReplayFast.packedGroup 6 0x396e0238cb49a6334c469a4b8d8f2a396a1f2c3e5175d14560ca80c487cb14545318b8d07c938c62c185dc971b10cc2158b8d1a7f01144fb4b8d996a27da3e4c7c90b610f9628a8a6307ca3d6a574c5fd21890f968768ae907ca40c45c681951f263a8c83b806705420f0c29084ab1e2e1e8c8468bce95d343b457483e51a3a34fc78c8ae89a7f180c0ca8f931d4641dc842805100ce11bc15087b3076a1c240e580f71e992ba65748bda8e8b37143a290ea9a63004c7774ae987ca00dc85f81951f263a8c83b90cf00a2019c150846f076a1ecc0e587091a610f967188d3f002602fc0bc818915d20f948654d3f9c6243c40328d3501820a74879810715d243a469f50f39c6240c2878cd35017e05e481890ef9aca2ba2818cd1d17a938c681890ef009638c2877d03121de3c6630181951f263c6423780c302ca3d3a877cd1d176940c681890ed80263a8a875c4df092e04f428150e982f23592818cd1d18323e4c8748c0d08ba40c2874c7951b8940c60ca87a11dca12ac74a4f5b9eb614527e2c2711f893d6e69189f687cb030414e8cf3020e34747ad8167009607341f28278991740c4569458b80aa00dc03b8ee5083a41640738c8a8b1316242c54e63885217bc2904d51a06a0bbc32b85168217011c0858ddc8a2b14545d74135826a03f41718d50892b0fdc3d084950e99372e2c184630e99079e2c18463089d002e01b8c570a8e0954115879f03ce1c340054cdd8f8212b2640c03701fa371424b81491cc51fb66e28c811b95145666e87ed0a2a298a873cf3718ad389e14085f6897b138c6d084b10d9a12f434f86ab1c4d145628a8b88a1ab1a1c1a444bd8a1e12f43754ea98aea10a26edc05508ba00dc3d887af0f661e5c3d087091f52102c7d08ddb00ed14565948515177638c62248b5a83c7002c0f1451593ee38c428a90d51d513eb630182591f59435622f90d49d531cc45dc45159c6214547b48bbc9757075429f45159c622eec4fb80370f621e5c20585411f52123c3d9870900f6333c3d783f71756180c0258769000e2ef42c18f2109b23aa412785ad0d1a145409790e703a63c12754c0fd00f2089402580a903fe04bc16f908697571ec43cb8fa9091e1ecc38487af199e3fcc30183f701fa1da482c800717562e442c18f2104b2136475485ac9c632eec4fb8e310e622ed2718cff30c060264718846f018601a472ec3fd1cb938c67f987b70e921ecc38487b519f6180c07e876900a22e541e587f9028e0a0471850e781fa421c03c82df044a080a872c4b11b41438e355850ea187025486150e180d212d421450df8b0616b26bbc2590d22053c6bb4e5d9cba3b0a06ac0d50ded11263018448a1bb191c86dcc21183e1f843eb4cdd99ba2eba542c5830bfe2a12861c4df1e4133763f690c314c633745dd4e69860a39a286cc3b707220fd286bc5471645337666e8b28a18b151c8624a858086151c12a8a84a1a713242874cdd99ba2e22865cd6517a933763018d371cde0a04869822521ae3374301846f0f621e5c62b90cb16b5435e0228e0b18ba05ac12780c31a2d434e301804500ba021426184c921a6435466ec45d18121494020849719b9435682b8bb4a1a7180c04c84e30a223174287851b0186093c34686d908de219c3d8845b199e16042d650d18c02219a867c45f08ba3042866c16b04f1345e2378d17057d432e739819d048143260f08c948483090411c8308a18f03ac18447f984b21fe2224cc570086151c12a879908922a12862c5831509430e531843d1cdd43062fe8bdca17f180460e4dcb826e00dc07e80c91b95052e12c814aa0fb066c83e812c9b3304c46cc50bd89be04dc2814f099e121a7c3558cad1d6542ee0678d569e8b058c7a250b9812a137c23890b79e421eba288c4e302d614423ffc5830ffe177c35f851ea16b1afc2ef50b389d21452784c16121513c164038f091d9d1fb63f68f04a1630edc1fa4f0588563c1453f8e6f215f301c2178a1e9e0b10ac219842d143629e4737c05d008a3c123f6c42b00d210942138e6f215e29fc3f681d7048e100c2b08c1517a6287c2a3822b11f942be215843313ee01a421384250fda298a737d0af085639bc84450af885642b4737c069084e109473787ed008e295a856c43313ed42ae2158f908d7342a428886b9147142a62898517094628e2853c2951aaa0edc16c4add827205140a98adca14b07fc65182dc9bcf00546f34b5784ba2d5a0cec0650339428e26f81410a0942861fe844510ad427e22a85c4a133062409445b58b9216d42e34b3382a605445994cbf814a32fc2044b5fa1322d7a84ec2950326031284dc081011935966e28d651b3d287622f845d1439426612e8b98a12f125c5ba509584da1aec2e44d799af23712849c03d21233a2c2374b3f88be117459f45198a32134a077c153168902067678295100e017412180ef0102109c21280f3185503be1218ecf052a0a4440383fd1bb2017473790750852159c077500184da4002847c5c108aa143a846c4631dc9422e30a82990b1e3532844c42b143e10bc7c88c06a10f03f43b4800901b50b9e11e82e69cf738f40888e7aa10b117c22e8c0a9cf7017473d5083885a11ba840cd49025541fe2168f2aa0fb007405f4ddd84820212279c4f31bb933762048cdd08e541ee22a85c6a0f310ac6384eed9dda) (ReplayFast.packedGroup 6 0x64c215894505a6063e02e909d018a063c85b4945816e064c21582d30f4f0a541488d89048633ca169c193085611f405b8193215a42220c9c0b7032636d42b587a71f8602dc0c98dd905a62eca3d3c0b71f86064c6ec846905a62ef20c9c0b7032634e402882990c1e35ec8498225007a327c4fb4193977a064c2b5c61908f5064e0c98249175d0b4e37d803d1eb63182124c5fd1289064e5de8263049e02dc2b582d318ce019c1248d550326319c03387a68493186412442d3816e15ac76782d304c62e544fb8ba7175e340c2fe906285a702dc2b58ecf049e0984131803d16d22dcc4f58b6f07d617f41698fce8ad7098c13080b705560a0414882950ad62d6c3d3c24f172a33cc30c8f8c8ad7100c7c984450b06098c13081a3172a27dc5d78ba707d617f46458fcd0f4e24dc2b589e7874a279a85bc80f1b110fb62178ba684930b6416b83ed0491424e14e80c10532093c16c83ed19e50b4e11282d2a10309941734eb79d4641dc0338295020e33cc1f68eb6a0c708947e64d0387ce340a827c18d1961413632d8ce29fef089405e4d939b2637127afce23097210a26cec15117d5361e0298d9c9af328340ab8a229a871bec67fc54716b52b9e85b90468ea3005484046d189c63e9228cc15101490a4e68c87f31c1d02f61f3904c816f02dc05e829304c2098c21583f3007a043404681cd1b0208fc097817916d2027c688815b0e1e2dd45738c311b3d0a4e05e80b7155e04341f9842b08fa0a4c01e808d044a07346c0812f014a1c3c61a8e6d02f21b445d7842d0a322dba368c54718c210b45b7451988c21d4405c4293885608fc6c440bd817a02dc221847c817b2b84149860f0bf602dc5578519049e098c05e8be9021a08fc1f982d31a86007c7fb8d810782017a05ec23f07e6093c1698281007a118479c87b10f5e1c4461a809f017a04bc0bc81c88a3300f48188c170a322fa48318d791825146601e8583206208fc02383f31ebe304c0a880a519fe1c4c34684e30f32102424786d1021a361c6c0866b0a321bba818c46121210a4e1498ae09f8709845ad4ae18faa2d6a149c0b707e608fc7e182db049e2abc5d78281047e00f405084610e1e3d6c61a8bbd188a2b8414980511866350a7a3cd79159d02de7a380b70c322eba3f7c46700a61c3c3898c350e1202e462287ef00e902de5578f47016d3f167e281cc816f40c405b4f3d9c4631c205bcf3d049e0fcc16e82d9044a0a044fb80531c6634340978705039230d405b4f3d9e7a40c6215847d175d3cf623d83f3007a287c68c80530e1e1c4c61a870900ea01dc07b82251e793f1607581c888fb186423e4f4787e62abc7a38fc504c227ac21990309f8b3d1c01e8aaf0556028438b8ced1f8a413c2198a2b212627aa827c03d0faa413a7e2d0ad0c1e00f4050871108c20fcc3ea8fc513d53d1e55781d7219e43b48568263007a11841f9809107ee40c45158a0d0b0617f479c87b10e221e5c227809f081213e42478f47144540c623090310bf63ce4775c7af0f6630d43848eeaa1db2abc86781d7007a0aac856904ea1d30d9c482504f81421c4c384870f186a11847ad8a2b00a62c0405c904f00ed433e1f9860f219e27dc2199030a19f42b401e80a10e22183c23083f31f8a27da865c6b30de143162c185fd0b59424e2a390858b0617f42d54ee39dc611ba826c26505b93d7e0ab8f5ea063014c127803d198a0a0416a82251fa201dc2d18d8c998b014c01e84611d8a2c042d18cc49917411c22f85fd19153cf60e582db02f20a0479e47ef81ca0eb414487ee81f700f407d50098e221e5c68f4fc580a61c1c38e8d0d1602089480440b782f202da656c4a3195932fe01e850f0a26123c0978cbe9f3713a40b185129e6f17f422f8f369eb717f422f90909e9b089416f81fe87070e0c6a44e8b841e0742731c42f040d035606a80749c63301c5a08e93143d376e20081d5005931862a38b728187030c5d744b789d204b207ac4b701e91f3e36187cf0a512cfe6308f9e8187030c8558b3e9ba3117c7184cc9885a10cc50d4b3f81862a2e2168ba6943b066c0b6494588be424a28ace8b1e5511ce3d887b31ba2376a061c0c317110f9606b905881f7117454540c387ca2eec301803d1f3e1c443d8847304b63cb42378f9b09f61a347958f69091e03ec28a80c3032a306c3edc4b5152d030e061811d181514563ed80690a291f6e34680c3181204760b4851681f70f945dd8603007a3e7c38887b108e6096c796846f1f3613ec3468f2b1ed21c5c67d848f023a03ec3ed8ecf05020b041e38ecf100e0f04034819d096a10a430d82210dea19ac18447db888e28740618b3f1816145c0b18b0f1bae41343ed40fb8c0600f47cf87110f6211cc12d8f2d08de3e6c27d868d1e561c3c618871719f6100c07d80691d9e12d421485e70bde17b439440fb888a33246048945161a138c0cd80fa8a2b065425a8e630a2937e61908308823b348c08e48098e221e5c04f80d71f4d042e02e810b1bf104767368b8907ca00f45dd860304b63e7c37d8f2d0e1e1c442a28543091e30c43d88f691e5611bc23984471f36030c34684fb069a3d34842851702c62c3c249811d100219c44044f4d9812332428b81631619332659e8c090266138c683817919913c661298b5c9e2f012c7e24eef80d2109c76782211e09)))) (q (q (ReplayFast.packedGroup 6 0x1abc13485590c2a1722574ca4d13d724dc23180811652389c50a89eb15d22c8c2158d030536288a681c5251f7d2c8e7a68ae98bfa28a24f5c7c7085605144f58f8694af1a3428449eb809e17ec747493795d224dc52b8081164634f44f54937975e2ba449b8d031e8e10b43ee8a869e8f020421684631372015482b876915021c1c3cb8fa9091e3e22681c937149927a6357908f1d62170249bcae916523d1c165842d010203ec04884631452288c0a28a3d0bf6340c165842d028a38342a089371f2627a27a3c42d1d253cde2a0908e95d32ba45af8baf165210c402a84631c4e39ec54387690e121ecc74c8a8109421854272c6af1d22423c272905a9cf710c46ecc0551bb139ce3d987090ed125c617189709c7b38d470c86a695d32ba45d78a731676389e2188e929bb317f43b48e971f65356e2188bf49a7b10bc7494b5f810227da5abc08113b92ba60408a1495bb0c7411848db8d22142245fc5390b310a560248441196902060408d3700ba0a4414a8049088222fa040c081173d22fe7218086901b29cc1308b6c8c2f226c0ef889e847734f48424081810208ec5ad8e3d1a6e39cc45f42e7885a303a11dc23b1bb22ef211dc081008a017430b842b011208ec04382e71a6d185e04086171f9634dc16284431ab5185e30b87dd175d185e30b8bba8fbb3cdc62b47a780862ba2040c08114c5185e04085b59e06298a2bec5c50b9216442b14081a1260b545dd86171a46020216ed08916b5090e0868d8081b30fcc0e640818102424c71340819cf6020469b82910f4e0a54849809d07ee01740ce80bf033605bc56e8e0d0fba036440688c481b3077484b408181021e9c1278d372126036416682dc831f00f43888797013e102c204812f0b69036635d8494810334dc1488dd9010210f42be87a71652424c04e83f700de0aac5ab8177031e05143ee88db091e090c04182eb01b12d5e5af8b57126f051422f8cf51c1a1c442a087b1212a3d1a3d3ce7b2126017405f819b1ed609b43d389369ed734dc1488dd9010210f42be805d017e066c594909300de00f404e82ab028a05b405287130f32102c204848f0e6e231c16288db8c8e231446d820d046a425c46f81df201a232a681c03d20d924de04e8add02de231a45fc2911c851e9e27186bb197d0b7613682dc8597340c774418f828a3832040c0810f4e063c04041ad825a049c0ad83448103424c69b8f6b01022ca41658295052200f45d78e43174e117445f8937035a06cc66b4f6b9a6e0a541488f6a85bb185416e50958bf611ba7cdc6bb1f35424e2158477085634dc14882951516390c84d4fef8d663e6a353c6a71fdd2a2e5458baea10f014c3b44fab89de04aa68fc6d10e1e1e5468f448d8936123211ec23d046e0c2240fc17b103e3eaa808d011210d422612e8b94a10f35bc5da4fd59b8a1e6c39684971aca03240bc8fd501b9418e2a09062a023389c30a803d202241b605087130f32102c2a08f2d091e418e357908ea023093c30a8dac9f87102c20485b58a82123c2da439d82d20f9c13686bb073a4254809906c9ed7390c0464b5796ae2fa27a3c24f1dab1abc2e44dad8d5e1252505c45d1da927a6505825d13d112562e4909f1e8e144a239c45d1ed6117401e80910f621ebc3d987110f2e1c246d684730816102424a864709221622795cf2b08ba41542c585cd09293e4e1368f8e9c8300f405087130f32102c38787a1186a3cb472090309f1b30d43d08e409e8f04bc8084e7f82f63eaa720cc611599069e0d381af1b0d36d679c85fb1b69389e16a8bba9b6b3c9c73f8b00987b014c79384611e7231141128c3c9a8730d45804c798e0a081a5bec14115291cee35d85b48d1f1a3c2d642d581f632cc5d780fb0e76376416a803d0faa3d6c73d8b7c8e772ebc16a80fb007a028437d8f2d1eb61c3c61a87a11cda2abc5668ba685ab0b5439d4ae18ad2389a566cf0b1ec6310c61c8211183e1f9c653443b877217d2173c2951c850b5621d86fb01f62b3413282d51c7a1504173805d021231e2566c43b1a850b5621d80fb15c208fc13286fb0a8235cc16a8db5175d0b5657080fb047e099421d8acd007a02843878c35206217ec1f482d5050230e471cce6d174d2b36570826501f608fc21d86fb0a8235cc71c8db5159938e621d8f47007a3d6c56b86cd0c1e0fa486542dd87d20b7221dc0fb08763f0c71c84431f8603ec21d8dd9016e2ca47208baf177a2e9c2fe8f4d828a3e1a720c43d1c7136d62218c3a928b05e4621443b81f602dc01e83f7128a3f0c21d8b29155e2e9c0a28e170fba35bc579848f1e8a2ed24a2c945155e2ebc0a2803d013e383438885a30f623ce2681ccd51e0d33162478e3498c330e42e98f0a81f703ec4fb42498256033c31a40fb81f63e8c1248dd71289092602a8ba681f72ebc07d89f683271acc0b640fb855600f46308249014203ec0c98cc51d9e2e9a662cc61007a25145578c9f81421c443d8870f186a11841498c8b998606a47b04c6195c2093c4a2803d028a03f467a8e0d0e261504384872b00f23d348434945816e2ca20c9c0b70502064c5948aaf053225145de4b7384ca058c6f38c7e96df1e843874b6987d20b524a2d0471c821ec23fec4610f621ebc3d98711186a1c2469d8cc3034a383a169c4ef1961064e01e8461198a1ff405040b7816e) (q (ReplayFast.packedGroup 6 0xf7404380f5101d078e01a87650ece1d3c38481e2800b07a400281e48c5f18a43175039a1ae2d2240fc461103e40e24d6d05f1c1a26b451e4da78062369c7854ded8b1e37b2827c4ef209d3a9e02a8ea6a043355c7df4f8d9f4a37be22a8dee9c87123c70e49ad9f1a1c3a4d1c4a31c690186046808900c2390a4cec1791b3d266e4ce899b06ea0dbc4d6499b933a268c1b9899a933b0da41b68365133931de32c84a90c6631da797c6710d2a3216797833a8d37082c1568c8486470c8c8104699842a42b230ec6990c3a1a6a643c32306110f561d48c8687a30f5417a83d0a1830c1c0894c47806a08ac6234dd384562d6a5c0cdd317011d467808750a17f068c07d50af8c0642fa745c6032181332666490ae902f06fc86c44f188ce205a0eac55103a91236278848c969b14cc74540bb88ca02ea2a2c03f16990a3e2a2828e9a67026c699411b812a046a72fc0331cbd398622a8e60a11311748448820a1f313bc0cd8d06a1ef138c7694acd986a1e845664de580b61b342fa85f1050215a46f24cf381820a746794ddf87e2377a6e8c5fd1ba1372e1fc8dca972f10e47c84b8197022e5a87ac3f30de139062168e408a2b00f4216851498db02b476a481f8f62207c3d7453f806a08ac03b41d583aa15cc29f40f9875a0c6c10580f918d943ce39f81849e5308ac79450f188de3a5c70750ed8f6213dc7da48db91b6030a6d5c0370e121e646d58f26993f00c464f4dad845636b2753c45d08623a9a668cc4119a22082867ccab053d39c62338e70a19710fc8204fd580823f5278cc25b1e312d96202890c96c3005400e8088803f2d845b24017803e005c04450c3892e234a5bbc25304b62dda85bcfb3054142b61e090749fd33fa4622509d80da15e284dc5ed044215e284bc1611b0942563578512a12715047be40d580660352272c4a109c935ee14c8d7a8abf0124695880b0cb214e42af45378a6e36ba6e7c3fb0026006c6e7508f89de026c7ba49ab84ee26aa844c601186a1ebc238481f8e7230d440f4e37813638da842c03d07ee024426f9084a0db1c743d187b120d942163a6870f1ed541f6009806d18ca104a3f7c70f186a360c3f7506d98c23ce2225c15f089541962c185ff0295416e33a882f1cd5415e68780131c8d3f960cd851e9aef149430184710f621f146678d769e831ac47a046098c1211ea7e9c1411a753ae601880a49aeb057c7f2453d80ba031210ec21d0a7a15ea4bac17b188516be05187170e2a33b462d8d750b5d1dbe172876f046525862978eb892bf257c4b0897512da0d444b7497586c60d5c4ba40ed81d603b405f453f8b2214fa788c4c71e213efe1fd8ec29f67319c1e080be81df3ecc0778a4c9f6705240a28a809f271abc7a04f6b8282027a5b6c03108622db41278c9e891310c422e8eae81e3122407880d08ea305842748ad90a2641943a84e8d9d1a41527a6c069084d3d1e2308b00823b1aec08e4f1b82ca3eba787c4331ed23a7c6c14ef18b1e3b0a76ac08101853a160ac8e0a949f1ec43d78711186a293a741c03d1c1a02840978f0e888f14940209057092e111c7784449885a1122718c45d1e3536d621984489b5b180c7e74da588621da26a8ce830ff1335e216901096db118401884310ffa2db423681a71a75305613581708a0b1f1423080930a4a04dc26f8471089e167c2824b7b88c205ec6618c350f5e1c743e280530126149409b84df1b3611c4282800f0b3e113a5bac6911fa52db601884610e1e1c4c3888c350e121ec46da4b5f886640425a0c03919ad2c8e277907c92ff25fc1ad897491b710cc16a414f829e236a2bcc53b0af1287e0a48a708967031c6d2448d896612324a4c179069e06d23b8d0c519da1ed4047456780623d6a267d0c30f5d093612687710ace0802231c2611eb503ee5948a1f175e03ec0408b4116be2db42318035086201543b48b230e0e3c0403d8b9f1b0a31ac0b0826f163604d45f644638832100c222843100aa118c07e87691ea21c1c38287090a821e5c3d087b31f5241548469083091e174425585fb099e25245dd86d704de17225b6cb7516f6370c5b64b75886201545bd80fd19023d445ba854115d12d5e1358c6a968302045d78e7b13ed2c462188b10964710c402a84630ed21c243d98e99176e370c5ce4b1180aa39cc0474a1f8f2603ea4f5cdc513dd27a621590408537123c83840fb81f60a6c53f448d819e123249bc3251aa10a6e07d8081143e03ec20c8081053642bc718429b81f624dc4f48b4100aa2fd46eb842b053527a60188055012203ec49b83f913d62d0407e81451bae33d42158bf518261c3c3898dcb0e121cac26c84df00e62c44112819b13d2147428f84b10d92156a4f4c04f19d6123c07082df13d127ae07d8937083202045fa8c150f8e10ac71849e98406007c78a42cb806201d43f98e8481f702044f580fb137210b42318055149a03f482b87691ea22a0438485410f66420c82385fb13d22a1a07dc9eb085a24dc04080fb16ae2c8c1658091085a118c0a28a3d1c1a17ec2a089e885970b2c5114b5781f62d5a681c6151da92ba630a89e881f710b404080fb1a7a10b42318b4904d20f946b7846f168a17ec6d643e58f621ecc38887970e1234ec1f28fa893d724dc04089eb15d226e4539843100aa118c3b487090f663a648238a81150e) (ReplayFast.packedGroup 6 0xa8c111421792c6085a22cc30308b11e0e22985c688b3026410d8c66842f41ec28f40e182a63b9c70080e083e7045c19281f316d608e4109c3eb022507ce08b838b071a1cec5da816d822e0e341c790c3022e0e3c5e64117864a40d487d821702da0c0c1fa81c10386045c6518fdf202607bc0f980a90f06430c87d8217064a05b418183f50382070c08b8ca320263f7c0f781f301521e0c81a85171192259c43f8213082e171c3fb421388b2114c109487f90fe220410947f797021fdc533825914e9232687d8217064a05b418183f50382070c76d4783a06a145c8888bcd025241ec79f41179946045a314c86710920acc4224117864a18a487d8783022e24d487d8933119243ec47588f28f9f19bc1d887ce91d743ec4968217064a05b418183f5034614044b2898686771f4c29441178f060c9410b816d06060fd446481c11256140432183610ce225ec4148823102a1df419d8117042e0c940b6830307ea0704475433b8752333208bc9871eb20bd419d811711c924ae4a988c90f06085c192816d06060fd40d182ef0c6e13f44b4895a8f0740d44a7903512962324192821702da0c0c1fa81c121f640d427f892b132a26bc1d4811706c219c419d8783105a0bbc31b897a9257232427f8325042e05b418183f5038243ec81a8639125624da4c0c3b1203524ae27f86392056204c3d5892b12f70d8440049379326265c1d4811706c219c4642880091930c9410b816d06060fd40e1903511a60c9410b816d06060fd40e189371192235c3468a07034613ec46f89698cc625966b38528926f232410b816d21f60c9418183f5038640d447086db06be25a2464c3250c531944177416d994605b21afc8d30c7a237a0b6c629119205b449b83df21f640d4192835f18a225944c1897b131a26044c48a072205260e81a89370c5223240b68965131e18ec3238982931f43ec1ef89370c5223240b6896512d3233446f910311c525966fc83b707be2f7a1afc629119205b449b8df9076e0f7c10b90fb12d22e545b0903512ca191c28b835f131e13ec5c3498f92fa2644881898f17bf13142904b61a1f624dc31488c902da2e5481a896516c2095c28b835f14c213ec4704b61926e18a4464816d118d1fde5e087f717d925a65ca8629119205b449b90fb064a25a432d82ee940f18f4321898e82db070c0b648c9a06a2d844648ecd1c69261e18e8f5892f32fa4503843117bd0d7e4bc835f130d2d863148d0102e2232686c8fde8c5337e41db90fb206a232422a8129025a070c7668ce3002a18a4315865b1fbe143c0bb91171bce09d46a78598919337e41db8ea907be085c87d90352166070c7668ce3220a18ac3288fdf008e1bac4648177222e2d84221843d015a15ec2fc861aa22f07bc62e5115892e2b3a5b0cb6109de04b2889c0ab04f9440e331882f0ce942ce87d8df9076e3b6a7d5c59b04f124de7d58df9076e43ec7ef83250226011c09789371db602ac4c24fab87c237e279fc27d1e7e2e4a5e6c12f22062f32754c3b51bf1262e05f829e92cf0c944c5496383823eaa1afc35f12cd12de0368ea8842f085c8599035064a3f7c177862d0c52258c25b842b173e44368088a62842f085c0e1910d02d9085e10b910d8f263f7a882c3252219085e81a8ca307e6085c0bb88c989d2143a333c081220e28ca10bc32507e612dc0898083206a0bbc32d86511fbe232487d8667042e4412333c1d705560b1c3335111825e24dc4c25105824a379c7ef4ca583a60802464c3f3025e328c46490b3194a04fa859cda31fbd3296651812f206a145a464c12f206a42cc0978fdf1b4603ba333c8c511a6232446f820b15ba0c7431e8666930b32944bbca6f02a62faa25bc4b71fbd25964b2897706be261279fcf3f126a0d7448c4f3f86ea0d844834c3b9e7e29ca25bcce30cb60c9487d8c3b206a0fcc25b8da319d603bc8824c3ba1f60c9449b84b78386044c11f804700c22d8461d83b71ae6099c25b51059eba2e7a6adccc9220a356c5f94fab876e3eaa887c5b90ab90f7e1dc8df8842f07041ef81d3042d3eae7d581a0a21b070c089510b864a044a884cce9022512de0bb84b702d9262e177862d01a125a64c5897b06be25a2883d011158544166648a14852700c414951038a0213fc4a54c9d95ba18e464e510198262a046048cd717f5327664e8662a1ff17142ae50fd80ce02fa87dc32507660bbc3148344a1872f3446b84fb11a52f36470894f09fa254a5e2d0c3179a17f45e250c38c0617fc5fc4a75950629d40aa90c292d7259c4b584fb12c9085e19282ef0226196c80f4213842e084a14dc42b0535436602580aaa1af3e9438250ad821a11040464d1b80c6043468d47fd80621ff22f4c5e905413c760498c350e9a02e426c8f1c9ffb184c5f64d1f89c6347a7eac5cd1f413bf68088a6e9bef00dc6fb8d1883773ab40a681ba8a0b11840bd8d9b0172003c38e8c350f5e1412076c05d0182021c0448fb301da3ff2203c4fb080d373e0f78322859b020c19782cd0495084e109802c9b1318ec33245d58baa0ebc332882f0d8935b63098ffe9927343c21a8dcf00da15e421142a7842a0a9a2adc55b12c618d432e820485ab10b416a4b19827a3f52407c6af0a2d1d9e2928d6d1d3107a627184b518e232c47bf81e580d6324a07acd891dfa362408681cb1632))) (q (ReplayFast.packedGroup 6 0x253e2a090610a2525367cf8cd51e3d1ae685486b909361a9a09cc13915e5252e14c82d8928f0cbc19884d48b6f16dc22d49379cf237b2352c45304ee1a942e246b78d3a1aa46a346a58d4a1adc6a345a9889a16a249ac22b006a1fca39dc16b0e7524be06484df092e37143ca879b18621cb462d8ef6925711742188e98922f3bf45f0491387423b22178c7990f661e7c3868795186a30f2164c0130592319a046c44107f6157c6254017847e0bc400b808d209a07f2487c7951bde238a486c25b18821fc43fd8c350e3231340008f9e9217095411587ac91e710c46ea48eb80a6118401b84332085239e21987a11e55238e2168fa50f292326275845a9187237415d88ce906f10cc0298dab0e3e3d222bac0371b1a3c9a213c06d0aea109a411c4411cdd20067b490db20a91fde2a08dc68fe7014c793871b18991eb62ff8fea8f23163c30590008f0731ac60a8d848ee7181c6a642d798ce019416b90a704791cd646288dd057a233a1e7c1b109fe1e441e743c18782431a34dc64506ce0b92345c4ed0a35040e07381028cbb0ec4653901b0f8220da316c651201d0e2608f8cd2868f0e241a3462b8d2243122bece090ab236fc24f850d19ed132e2479092890b05ac7d7445987e635a222bc42f1f4110362c184670f590f6e725829b0e4d08e6029823887b313dc6e540c5943a03121d5c031075602821ebc28708ce3fa21d5c7f31cc50e3e2198fd086bf13fc34b42f5847e42b2120c1651b0908e661a8f48842f10cc01b805308c2168c2378ec511023f443d7820b063630d434d80b90eaa07ce1d680e50ee5045e219888080fb014c7a8406193fe054c4da405f8756043408b838d071e07cc03e805f069a0df4030821703ea132428b845901de234c46288e106be237c4668801202e261a02fc07d03e6017c0fd81f50111017e192811707b6017a111c3fb0802158a10bc11707160e341ec4213807a331c20641f380fa0c9439a41eb8d16351a0e9c57d0ac101fe1308bba80c301f42668117064a1cd403f8061022505b615c8bd48153090450f8a4880c307ec80983db00c101fe1f5811680fb01fc265807f16d6045c1c5832500fa0f9c1eb811302da37e203ec117064a084c0548117071a0e2c03f8b6b0cba085c1c7810d0992088c647807d090a34ac254407d80fa07ac02381f310ba20fc27f886e82db011c11c40a9842e074c054816d11922e1a054c117071a0e2c03f8b6b1c0e02a20b6c1170716245c489838f06fa0d3417a40a9842e298203fc0a9042e045c1c5838d064a01fc08983d902da2a0203fc117071a0e3c22c807e881f296c12a8a5080ff045c1f3862b0152085c03f8a611e2e115a03fc117015201fc10b838b071a02bc316840f14e118b64858b65122518ae10b81d3022e0e341c78459176d115e5c3825516b109060a981451671038601c80e0815302a408b838b071a0df41c7834d048218b447342f585ea18aa120c117071a0e3c22c824085eb405c76e42f1847e088a120c11703a6085c03f82f1176e098412d832505ea0fa412042f599d644241f38b6285e302a403f8117071a0df41c7834d1eba115c17885a712aa253449786390ce225ec4148823102a1df47ac82f506710bc610b81d3176d02a608b83250152084a120cbfd04b62f1a054c07f064a194417881170716088c1ed824080ff133408b838d071e116408b878307ce01fc1c5838d0152085c3fb8ce9088610f488047f7822e0f9c8854783822e1e0c1ed8df88f07045c1c7838d08b21fdc10b81d307160df41a688c300fe02a4471878311cf244c48c89170c56190451348e380fe045c1c58325194a020c08948c3822e0e3c1c684590fee130c10b81d307160df41a681c1015e230c60c825b1501232612d8bb69187243c48c8907118e243447386711da2408c653407f864a01fc08947f7842e045c1c6838f0fed220623090f090ff030c5e547f788b22f52316c96b0fee18b44d447f78a0213fc4d2478396ee2a0c12a8a548c5b13f44d3462b9232241c48b86391001115e4a78957080a251a1efcf1914b5085e08b8325042e084a11cc2391949085e08b838d071e145c5b580470716126c10b845708a213a427380d103e63ec210bc117071a0e3c28941f3808e01f46fd41d3822e0e2c1c6838f20f6144c08b838d071607cc1ec81d3042d0f6602280a883a70c9408b838f06fa0e341c581d307be41ec3158128842f0c9408b838f06fa0e341c581d307be41ec1a6862b042e230c47088cd11b2231c4718671075219048178f3b0d85085e08b81d303e6085c1ec462b876e41d428d43d9991a0f6451f814d15bd0f663158c8c8447011c6b98088842f0f6461941f383a6045c88583d91bf1074e08b838b064a085c1f381f303a6407c08941f3822e0e2c10b838d1f5e0f9c0f98b6b0e76088a315c137148911665e690c2842f085c1d5c117064a084a10bc1f3022e0e2c10b8b6b03a6011c1004217822e0e3c1c585c90c0e045c1c5838d0e760c0c192805f071e17247d781f30f06166c1be834d021a1b8410b862b194a1164178862d0c6e034408a80ef11c2233447183ab1e5d18ae023822396b603bc46288d903ba231a10bc117071e0e2c2e4838d0dc20df41118015042d088e08b838f071617241928303071a07cc370805f06fa329404482f1087a18ac2bb8217004e) (q (ReplayFast.packedGroup 6 0x114400c89af0156144c61e438188a200a409689af02550aa641782a88697047c370834b031b11440c6851e8697047c1f083eb06850a9e20083fb0c6e18e4320855d1171047e0d181030c1a11a420081db07fe00840e5811f0dde0f1475186c9031a0a9c31a863706960e04260886b0cca206c3e9852b10bd130618f8317116d0ede332886a870321dc43c887510e60d54489411f82061b7423b84510741040e1c08103023e1afc22886ef0743130428d4381823e10041fe8cb70d7e114c1fd801900420ff4431885714da021c1c089550bf221242ec889918010e0635f8b648207047c337840107fa32dc00c80210dd2040c536808710c621ac31c8663102220c44c082a9108225544244367803202ac599898682071ba4194811f0cde10041fe8cb703b60fec0158019004200a4222861900de218c435885d10760c7c3348811103620c437f89810552210442483b70d32216c0818675034606bc42883f5070220fa154c5d91db1047e2b185e903b60d9c43886dd0552169c30c885503460fec0158019004200a41fe885710d6217442483190c7206ac0d883a119721994420883f079620441e280eb0efa068408a811f203a214230cc3fb07fa18622d3c02b0032008401485a68c33020c22243678bd221c436e82a910d621544248913069a0dac1b38847131221322f4c1db0042319c10a85e910e1169e42a885d036620ea2b1c6e110e111e61ef884687df42dc15143e990de218c435886110aa211c31c83190b4e14bc3328f6d0a910b9e1fe842b08f23322168c45308020fec2b1864d03e243fa162c3711929076e0ed82cf03ba076c167847b03b608fc1fe8401196e21bc167886708a60fec00c82d1058a211c62e85c50b4a2ffc5438f8120210b46431886708a60fec00c83fd109217cc2e98c01182e0b9c8088a890aaa158460e85a110c10b3e1fd801907fa185430c82cf14da211c62e823f101a15845458861202230ea0edc1db10d608d42b58a6c846b0064010823483b721bc0ed86610c721bd4163c845055610041fe860f0c3215dc536886300de30ca0edc2c703b621aa163c01900421ba423d8a6d046b2f3404441db87de0fa442282ab0c7240ac40c875b03b60b441638849041608d403781dd88f629b20edc845005600641fe884703b62d6c56e820104120834644886283b7075c0ed81dd109a36f44304c2788020ff4105820d1092309c43148a986ce0d54454456388020fec2b14a3d812228f22f4c3c30bd107ae1dc81ea99c700dc7bc473b84ee1cea464c3ff11911166307845899bf09b480248db88d2236a66ac03d08150b3610a82cc88e710b423940bb806202ea3ffc5fd0ffd1fbe01887ee999b11946f24cc78bfa42e2147c583051d32ae72e8e64994b0c047af4c8f809e3a3a646c4411c6d28f622e8a3c91b7166c46d44478292111a231c03b08c522661738c16826b00d409a41e787f2079a44bc40107fa32da0f0c6171132225c0f0889487670fec1ff864f095107ae2298451076607aa3b0c38510491d063a08760990b10041fd864d0ab93186229843b876a10ea406c80d17fd305620083fd182930f64c2883e85d310041fd802b003215842ae82e903f9299e6d98a66984b10041fe85e71849185e30b81db03ba22b2619c20d0469255e5548957170530562f285768af7114c20083fd0af52f7e33c8d468d370c3434d45638c9a158a5e6c4cd01092e1e0158019004200a442e4b778cb221625b5d0eb1c3a06a46cf4b6588a2147a5b0c60121212cfe61a87a118c115fe0188cde843308642bf45d190c6174443848b391560d6c4594b3986a20d3c44d4b33803231741c880aa95d3215443783671099162e01b88eb0812102c2308ec70f5e1ecc3d087090b152a0e300908283e707cc3aa823094eb10b4232803d08123cb47718795055e3c924d6c42d08ca02444d68e4c94e3089407b808494db0fec1fe8a679ab6428252dc13b008224ba52ac6530ab9294602a842f006e37143ca879f186a1e843868c3918863c2c03b807512ff0eb4072820d01fe402a4bec97f069e0d9c4be4a4b8c06374c7e74a49813613a462a4a3b9476386a523c61308f52916031843d1c4928ee0678fc0932f054c5da4993932e051c4c94a2792ce32242f84a1f8d622faa50eca231372380c50a463f9de618fa503ccad1c3126d68838ab88af70c0c2bd8caa8f9324dc20943d7a0e231bc24785410f92141a000c5ff04b60f5c1438001167d2556197895486bf18e4337835e935f0edc0df83f4935307742d38641205a206440987cd0f5615243108f56934f0af411882f907a52696138905c932f2ccc4c981551495265633f86bc9327264c0a2814914d9264e5998a46932313bc7f2498f876e0ed46aa42e58c3a3cc4172498d8b7e28ea1a3c11f077a0d1a1cac3951b9d0e261c28388931307bc7e34987838635024c1c32107160fd23c7c31907a61e3c6c4488d8942145a442cf43014510a6711842885f70bec3e084ae90fb21f444281df11191dbe32481df0edd25ee0728fba92d7010c7714969999642c24b3c5f1044217d22e1c5590b85087610e857b080200b24b1cd83050e119c728461f8e363c9a2a6c6af0c2a09a457485c5213e155c6f9849b1d21152e2a5861f0a99255e1438ba2881f012440543df87be103c54341e99f2207a24aac2150781) (ReplayFast.packedGroup 6 0x7ac1b380ef07e9080e0818019004204140428089099a21aa077c02b0032080c5ad80ef0c2e0e4443e41df88020ffc45b86ef116a22ac5a781df058a3252099c103003200840828089010a1334264865f02120444221886f00de02940ed840107fe0f1c18a86ef169e18d4162866d0d961b1c184861b0412166c34a8829102a199445c876f116104160998105014a040c0ed802b00320084014884510de08d44248c2510c6088c36e86e9190a2174438885510c20adc320884720e620d43b58cf10b9609141b68355054e20fa122d07310661eac3378697185a13d41d988588447040c422886f026600ac00c8021005221ac18e86390cca206c3e9822310aa091441f885d036213fc29442a790a20e2405f82a2848b040c42281050266029443782351092088c42a82b7108e076c67e86ef048a1d8442a886b10a20e7c76482a91cd2068c2d382ff022509161a68355104a2142111c86b10de18e40818845063a19944088831014a076c0158019004200a4370887110ba2604420867510a2088c423824506ea0d341b8883f135e0c8442642458cde18e418e866510261eac64b8c2d06be213442c9007107d088e00c8222846b0ac442a86e10dd221c443583af063a18e433288111062406a111c37f0712444a0f7c4f7089d04ce052861314d90416052810303b610041fd83fd108a21bc53686130c1a15dc431820d020a04cc0eb8bcf17922804217885710aa327443586dd099a21c42d389e682670fec2b0886117b633fc5e4410582062114431820d10de02940ed83fb0dd221ac64e8bdb1792075c2a3856110c1029623d8a6d014a040c11a86f4814b114c0528105071617141be802908a20e340958b3303de076c1f5886f048a20fc5988a6b02662bf2082c22308f60412111c0a50642076c1fa830500be088a082c103014a29b400c8021010a041402f421d820621120f7c103108a21bc052810303de0c840ed845308a2006401088670c520ae41da884713060e2c62885c1054e218410e8bed0c8221441b08671107e2e1c8038817130e216442080851076143c27d831b144a1a4c114897b1059087600c83431a6a09f20eec0c31579029608180a500560064101821d16b5029605282e7020607bc00c802103ba021419582d103b60ba41fa83b50c510ba61c882e885cf040c00c802103ba021404482d108a202ac86980ef107d0b461fd801900420ff423d8a66814b150408181db07f600641fe82d105d2093c05280ab05ce2f2423d8cb90df50b9e0ed8a68814b040c16882e903b6150409782e70d4a29a4127810303b60fec05242e785a2040c174812f049e15040ed83fb0ac23f9c53480a597920064010803d014a1c4c3cc8cd50856022417342e988a6171417442d183b62f0411182d110de21341b9883e85a3076c5e083fd15d2261c1818c6117ba32244c383b9063d088e0818019004202140ee421d8206211442681df10c100962298019004a008401483fd12ce08742f841ef908a219c15e88548207040c43781ef04460b440f7886f0206091217bc89b192a2282168c1f1054d0aa601083ee84470aa4111821503b637f2154c1ef10de040c15482d1054d0aa608186f4848b219c2d2884683df0aa408181ef06621bd20f7c223042a076c0f78244858b22a445942a9844608540ed81ef1bf9007e5f6801f14b23d4a0f7c86f0206075c0f782d103e207d44358847058a21320f7c86f061a0aa444b81d708020ffc41d885510c2218c18b864118421f7c3d487cd0e02204c415869b1b122134435865103de18d4423866d1ead0aa622981030b820aa4111821503b60fec17b906901862f2c60190d117ed0bde0eb886f0206218444b86410b96114c2f888630dbe308443590db0f520bdc4098668863f1744433430d8042040c1118955017e08540ed829f0af60a8a154c10308f50a9e43085a110cd088e0818453054e17d410c886f10e22124433886319ca20d43b5881520662184168886b1cd621340fa865b04450a9e08181db10de0a9c36f82a8859b2e141438aac85530084633845107f600ac00c80291092219c42e886b0c720aa410c88630d92174c10886631022204c40d87e10f561f4c819856d0ae2218431082cd08d62b5c6008e8b11c6101c34942cd88020ffc293863509f62dda154c45308020ff4154421988020ff410c42a9996e17ca153c84910de10041ff86cd0d9218d442a810310ce0ad40ed84510056006401080290dea217444b864f10c6143c42c85d309f62f62081c10310dd070e7f38170823f0c047c24103820611dc22181c3023e040c30981db08020ff465b886310aa20ec19486e90dc2092c153886b10e2085418f86650cde0aa442441c3820611dc228844303861b741d041c3878e040c30982a708020ff465b81db048e075c0e1884d03ea07bc1f441c3861a1a6c3b68813076d047e08f810308ee076c1978083218231d208fc10308ee184c23481db08a2047c26682cd01060a9c65490d3098613240e1834b069a215443581a307023b2c48981bd11250d2e0d18019069606f405584c1110e3be44c244c190d60e0618c866510361f4c1c0891306da20fa1c0c8a7114a220c280852c8697114428e41c388a200a437083eb0382070c1b38127130a223c444887b0cba222a08fc11f08a21b8428f81db023e0ca41f5834b0702))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8482a41f39d1a08442188fcf11020c6c0f9423b84ce0a6416b423588aa341a119c0e9030a1cfc3de84ac84471174218906f1dc641fc7468fcf0a5e191c3d9820d0e121d5c18d8ce2843b138c6d04219a0de437477142158bf6243a104c229100108167be848f20ba171c0978a56840700dc22e843103d7125c77141e188ba10c483f906f1dc63a343d787b30c8e14bc10687a10e12152486d908d19c61f5c073870283bf36ec04c893683b703941d6900a836308ec23741338d5e12541278cbf1d0611543fb4117891e1052088c5830bfe258a001c05b08ca366c0018e1682130dcc1b78918820b0d6c1ac88e0820710c462340efa0aa2dbc68c408582d6405202fc36d079d00ae01b8116805308542f9402597aa17fc60d4021860235aa00fc03d1be9006602f80190d3e1aac6a3401980be006400f80ab08a2040c01086e30db2078400f81030042017c00c80ab18ba1b64438802510aa0e64371886b0b7a195c76680ef0d7a20ec42c866d0222409a010c02b00520064010885d18ba02ac02f847b020a21347668395010a29b2082c02510aa219c02f801918ba02ac1cc8133020a192c084413380be006462e80ab0732076c1a7813317d10426012885500be10041ff8bc10c6a0d3c33f88508207009442a805f0032007c62e80ab07320aac3c985550212403436b864b0dc6213443889950d7a11ec43383a510a219b4081401f804a017c20083ff003e0aac42a81090c961b8c36b847b10ce21c41d286350d6e1a84336867f10a2040c426832705da06c411f8a6c83630ffc02f81090c96100415586e308f61a8435b86d710e2009442a88670c6a19b41d2867f10a2040c426832705da075c01580290032008442e86c31072324441a8759108a0b6c18a8c2907a608c442085a704120f02084c02b00520064010885d004a0aac02f840107f621ac082884d0cae2f7c37986150aba2184167863b058d0416012885510d60c6402f8e6b103a324461483cd108221441a3883f03620d941e84103869e0f345f48bed0f1a17f4360401f804a2154084847b0206017c00f8399020a2f045f488670267180c35b8bec820b017c081801f021204140d181330d6e076c02f839910a219fc1a38995131a2104325886107461e3c43541db80be21444338387056a2122099c05f069e04cc35b810900be040c00f83990d7a19e4433805f0206007c1cc827f03ae0d3c08281a310e2213433a8ecd072a20d441c883b108a1d646488317134d007e084805f08020ffc0f586a10d6e007c32b899503bd007e08481eb07fe017c20086a117821adc08281a3020600ac00c8b3903b6192c6428995040a007c44e41db83d60ffc012805f08021a845e08b390d6e00ac00c86f317be194c10281db003e227c10183a30f1d007e1b1801f115e168c4564203913a0d1c44841db91620d8c4504109820a040c02f86e30db204240ed805f08a207860f083470a3d0786435887110a2416c42641db804a017c1cb8ecd0646072c0fa834710d621c44288861031b18ec881410983b6042402f840107f600ac00c818d0cae0784887820083c3017c32b86d90dc610041ff82190d6e18d41ef866d11422254451889f022240b20c6c1db00be10041fd802b003207f40c681e10ca6080a0c6c1db00be1b8c0c6802b003207f41a686b107be0bda0c6c103020a017c36c818d02e9086620083fb040716e42b241db80be040c1cc8c9882230e9440888310d85041602f840107fe1a84088805f08020ffc082867f0c690416082805f03b61b8c43541db83b604240ef81eb908e0aec43341df9782211c1a8885083b7017c35b827c820b2ca402f8103004a169c0828ecd10be215402f8319035621644268f591082204c1a3876d10a20d3c18981d702ee0e64358847882230444081413380be195c426411180be1ab40bb4109804a2152081c10300be10041ff86a08207017c22880291a9630f2012c05f194600ac01480190042017c01288590caa0424088885d09ea21340d18965020504461fd83ff0951042602f802510b21954084883f003202ac20083fb07fe044435384a8822310041ff863508a200a433f869f025604fa084c05f004a2164082c65501dd040e02f8e6b0dca21aa077c3fb07fe14342544025804a017c37386db0dca219c438886b063a18f42ea9103109221441da8382804b017c20083fb108a009436d821901de219c2e886e510d618f433188110fc220c408188610ca61adc2ae41038432218c02f86db10e2307c17c86c481df1b9c02f402580be1b9c01286db00bd02968578e8b17b5017e08188450206041400c8021011202142648859014a040c08280190042021404484cd01de1bbc02f854109921144287844310de10ac03785fb07f60ff43218203063a217c33284fb10321d6c613823318262fec60480431f7903be08180190042041404280890986029437084510a35017e08180190042041404280890992216410e886f0c86040c00c8021020a021408480ef00be080c33188111032204c3f0875b0f56217c27d8861063a02940818105003200840428089099a1bbc60a810d09921144287844310de10ac03781db07f6304c5a28bd517f621544318c2713520f2c60f8edf0f4e1872077c86f0c86040c00c8021020a02140448111021a133426484510a1e076c32f813303be) (q (ReplayFast.packedGroup 6 0x2340d8804483e7163c6e341b988620f4a0d8c1b10372166c04b83670b2a165c6568e351c7e3df45cf41b996b60afc0dc41b1965206c40f982d1174210442508a2907b63acc58d41f3812e07ca15fc5fb012e12f20f9c42d09c63e943d7907f0bf612f20d8c1b103e60b4420a41f396522d6c218805503e60b4456a8d390ed23c04770870717da114c58d41f380aa10c45ad845d05a22f6c29f87050f423b94255821c83632ca45ad846903620b4456a8ed513f107860618ad4836310b4201846900de06c41f78f01088a2fb417182f683630ed483f85fb00aa10b40d881e10e0e1da20f0c0430f2e3ea4205848f20c506c623480c3080104de01b81e11f9d021616b842d0fba00dc0f94045857e02340228b29036202145ad85fd026e0f4a042cb5b0742016c22e8431006a02142508eb31c962c72042c4e3010a2f8c3b48e4b01fa051c3838b091b0e01ec0bc847883632ca41c38e7b03620a6c23480fb07b106c61c38b5b0bfa117412a8451009a41042508417085615040d8445196520e1c73d82ab0b3627bc7e590cd1c150e8e04a8a8e870f166c5d1804d0942105c31788bf07f9077601a8dac808b0afc0468b29008a0e8c5ad4045885a166c23481dd0bfa160c82387dd0f62333c3cb838708a226f479a8045091e112671a868d0b5a093c62e4387885a37620eec59b08d22d6c22481dd070e27ec0408ab2870f41443cf870d085a0e1a23cc16109c63acc2598126874b010416b842d00b61da41d28222835310b402d81a90ed223ac3828acd1f510afe15f808c88b7084423f87e70ad9114e03d813488a303ec06142bf857e2eea20aca29080f10445ff4401885a01543b4870700f61e5c7d4848f0a223acc5f6813515290ffe300822b1fd90ff604b836687f701546d243ef8d5e09bc30a909f0b8a3ac428743d9940210445e443d3973e0ebe20889f6874328ac2088c00857f09dc27180971f12097e24d825e8537271c2088ac284ef1ad44d1425f9be60d2a0d2c6bb04ee26ac0b5802f1f85057e01b83ae826f0f64047408d8742298c0d28bb504be04dc0468b2905362bca09bcbbb16522ed40d28b5b026e06dc22e8d77172a057c7054137826e06de5578081171104de12a852508ba3c7c3db87490f6a33ec3018aaf15e604dc0db425f97762ed45948b5b04be2e7a0dbc04500ba34dc690828102f20afc53881b68537149440f829b12ea1f2c85e43a3889206e42fe845d085a41443ca8c350f42310c61c8fd91e163d8c0bf821118463aec3af41b988ba10b487341a596522d6c5da81b9034a27da0dccb5b037227da12fccff07a506e6594843100aa24ac1d180350f621ecc3db8ccf0f2e1c243a48077177641445cf81b904be0fbc5ca41b9844a14945de8b89155e183c0dc43ef96ae2e221f4c40319fe15842228942834b24ac3d78c3518721e8482a82110862117477287b30e121ec43e28e9d02fa05fc29280351e4e383c11681a51c5d097e12f862a85b71a4469241b98532317c6c2812f03720b6a1ecc431006a024c22e87af0f6630d43d0870918723f647db90551dca3c9c108822d0ef61fac3e184ad0c4a12046e5856c87af20841438d50835339d40d4807c83e7016c82385fd0f5e3b1461a81f318850ece7d4840b02062b3438243a1874216d41d98bb4876f04bc247842b076d0f4e2168ee9008641aa1d9cb2916b627dc29283b287a30db41e643cf84223af21dac055085a39ca1d2cb3f0e090e861d083b514c60e945cf8441008a025c3e443a5874a2ca21e6cc4f06950ede3468766876b0e8422e8b29074a0ed45448a69150229cc300852500921104238880b0f62123c3e290bd191a28fa1dacb29176a2e245de9089173e11047378aae874b2d6c5da8525074a28041d9c035075f03f475343a596b627dc1d1c92b1d2e040a1d0cb29073f38c45da4397812a3a221cac589089d0e2e3008c1a870f01543b443838882341c27684eb1c5908d611a8d0a870302847c6870e846717f402d809308ba0fe482383031d8a1ec43d7828b03ce30d43d084db188608cc20d437d82f20a046bf4019803216da1b9c0191c250dbe00c8ef086db006433d436780323b0a10dc01904350d8600c8d3286bf006465543598032312a1a7c0190bc50d2e00c845a805b006401643498b0617f4048803b04c23b04682870f0e2243b46e543478b06180c048845d129a3e7c191cd0507b21c3a18fc7ff050214f218ec4410f8d0c663019090862f1aec18ac315049e14547968e830bf6123c79b4315831e1ec483f85fb09290c4e3cb8cd4861b04fc51b42f98c020be217bc2f712450b1617184411b220b144914303899e411a16bc46105ad0be61438ec485ef0bcc8068fdf0946135a102c2750ab20812176c60304b21a441eb42e78b1e0b9a174c45d08de1ec43d787c5199e141c56685b085cf181c66642d790423a7c54142d18032025c77842cf8d120d22163c07b0e9e363a162c4a505e50ad602a84e31a4e36840bc84ab017232f477242a7812600d422e843107f21ec43d78c350f422cfc61c8c4320aa3b947e782890bae0a2c074822d054e113a154c093006a015422e843107f21ec43d787b3186a1e843848c3918864154772807704220eb4074822d0eea1dec39f87eb0ada14c422784df03090a9e3ba84df21e509f6359888c848b015461a87a11e92) (ReplayFast.packedGroup 6 0x1de299820f012a2d3437c87bf0fd615b40f384e10959010e04e8419026e0ce402180c115e601dc3c9804d030e2e545ad8793009a061c162407797761e4c5ad83f9060601dc06dcaaf1d0e2ef203bc04d030e11744fb803307f20c0c6c2812f18d6093c0d182a908de01dc1cb859f172a0b8c06d40778066015415587070e3a1e8c03b80751872310c4bf905481b7032403d87390f0a036c6cf837b090303dc6e040c18086370c19c40438086027420c813717122bcc05680c0853b31ac22090ad03e231ba138c1651349030622e83f904e22abc5dd860308de1ec439c8d9f02f203041818bbc8183030414e844d820e3e6220ec6f90fd615b2021c04317110b1e54689bb03ba2a52021caf3083a027420c813700862e7c16382e9852a2aba163cb5b009a04f4064824118ba093c4fb8b950456040c17182c70e0d052e0aa8691029611341744479960e274c0ee8ae4883b027420c8137067231ac120827900b60be41738bbc84e32eec09e84df00b60be422e83f904e10ea623c8b5a873730d43d08c391e160a0c298856d0ed61dda19cc043173d09c6301846f1d8a1ec43d78283050a1f1439c83970f42367c6a285870b0a3c2c7b1856d0fc61fa43bf87c10672329c77a423b83ba2d6a10ac2b31e4d010e04e8419026e010c5da41b7836e2b3a021c0430b36068c22e83f9073601046e284970f2a3b8c61a87a10bf617f4301821504e20844549823b16390e6e2cd81a308ba11a41fc84190082371424b87951dc630d43d085fb0bfa180c10a827104222a4c04083e88423310c61c8f0b1ec60eb410880e9030a3aec39f427188d2030c2548a90842b125c04a84df1b2604f42cf859d0c7d010e10a8bb7015a010a10ac0430f26010c22e8469015a030c1388afd09ae2a54020849705ae3b8c10a8b1e84e3137c0208dc5092e032409e8a5b0f2a1e6c5f68c310e5a316c0b282711a8a037c1cd850680872ed4021803700aa11741d48dc5092e1e7c771870d0bf601dc11283f31d4209bc57a43a980860ea401b80551b8a1e7c38680771ba62bea1d4c03700aa11741fc80951b8a125c064813d1aca364c3ca879b0f3e3b8c6db8c310f421cb438685351a8a107420d8e5f0cee0ea42e6820f01ce03fc3bd858c8087010c24089f51e063062240c04308ba01046e284970f2a3b8c61a83f31d6e1204781810d152a25146c044818bf61e544dd8b3f121e275a1f9c3f31631010e22e80430902348c5ea849b152201046e284970f2a3b8c59f85fb0953243c57f449b94b62c641f58bc08903280c4ff8f1b0951010e2408d231d46275400980ab025e27d423480c31e36126c021892f1419120624089c7159e2a4c08684f71aca296c27544f79e36296c55f448189022c5416b845d0082371424b8ee30bf6243c57b448189022ed408682d708ba01046b28a5b1b8a125c0bc8ee3038e17ec0b2890f173112062408a2289d705e45f68165038d135e6e28b16899f17f477144cd8b020d9a265c4190987027404644c188060aac234827513f2180c83f86d10f5d12ce0bc84ab152d12a65e08a5b13a1126e4e68a5b13c512560ac8df08903117424089ed13be371424b82d712d608544fd448188ba00dc6e284970f2a23ac7718b3f14a111fe12a825117d911e61738bbd126a27da1d9c03711d60eca229c9c1018627f213ac9bf018627ba0dbc08113e904de046813714c61e4c5da8b2904ea06dc02d850508ba2bcc6ba8b891aee2e521fdc081155d06de5948bb504ea11741fd8431036e27da1fdc45d07f606de2298d77036d114e5ca82711f950fee22e8e990f661c241fd89f688a32c444e7441581862aba1dbcb8f01862a9a13acb2904ea105422e83b7177510565948275015a1052200c4ef1b410f66276859706950ede2c78e090ab21f1c6df83b719ed0ed623482db81862ffa102c0c317f904de0468137040a298c59483b507b2016c5da85250a0a10042fe8fb50f621f146678af31aea0b6c5ca441796222802200c45d163a35d45f78d770f262f721ecc45d07f22b5c56785fd198e14942388a930f6235d43e28ccf157e0b6e16d84cb029d0ed65578bb507b242243c98e3117910816046813714c62ca41028275076a307456a90890f262f6a1dac45d1c1215643e38dbf025e10ac24787670d1a36c467b4205965208141da8401082b38c45ff440196520f642008f031c622b0c8448bc888032ca47188a1487b338c460043b5840a2b3c60c8c1b14462fec78182d717a908165948055040a0ed40eb8b29159e0e945fd43b59652306c292815f18010e1e0568bba85ef02b460e4275815a306209bc08d026e298a102c92b0f661c246d24137826e166c5948469040a0bdc1c383b50f26117413a8a011aee11741fc8a2b141a331c6ba89d4876b208c511438788ba0fe46008bfb142a331c72a8b0485ef1e4c7458b1085b71a442d482da84eb382c72a81c2840b1e4c0614137826e2ca4102824d015a208c514424d815a2ffa102c099173e093449587b10f8a2eec2928dbf1b620812126c04b183209d46df8559049a0b4624e8db1094a2eac6e6834a826f2ca42348c6d03ae04dc29282d0826f11a45118c1b026e03ec3008bd485a311a4636815f13ed031604c84a109c638d47df8d2f0b2a38fc20b8015002638f406242bf83ba29a20d8ca73082226e2046ca63008b))) (q (ReplayFast.packedGroup 6 0x34c408a81a308ba016c03b8d7112ae371424b80410f2a3b8c2fe80c081eb03043d7407788d23114762871d0f2e37146b88bc4808b027420c8045026e0a740024045800a1e4c022800500ee10ac21887c71451011604e8419000a011414e8136808b027420c8137000a1e4c0028271012e01dc215843118de41c45068a010a82154c12c815f1b5e137c4ea8d3107b2271c6688a2a800b2ed404e8419008a04dc218842b0206001421580f504e900160a58c6b1b8631bc83882411b0a093c2a0848f025e0a9c4fc800516b50a9e120865905e6370c5ad8c7b16ea2e5213ac4690832356a081c045020608ce2168b9e842332d4557420f996a2a4a081cb89041e027420c8045026e040c635824f085641c463786591c160594179812f1d0a123c2a0809716b600142dd8b9505c6249430089371779001601f8bed16360b8c06490ad01be089439787530009083e04e8419026e040c70581651f5631aa0afc15505d9040e022843113ed01de017809d083204dc6988aaf00ee0114017809d083204dc0ac82c480ef00bc04e8419026e056482e824f008a09c45c4807717290116022802f013a106409b8d31159e083c081815f008a00bc04e8419026e05645a3802f02b238146988211158a27246e2879f0e1a416407b80d8842300bc0ac8d31042241443ee879f0e1a036407b8ce31ae2272a108c02f1a622aa2107c10302be0114017809d08ba106409b8d3102b22a747028041092e2a8477185fd1ae22a8a081c02f013a106409b8e8516b600bc04e8419026e34c40af804515722b0c4e38dc51a26040a0afc02f013a106409b814b82b23612022c09d083204dc022802f02b2164a042cdc501821e52022c14b010a01140af8bd50346083c5ee82a7208d083e1198b6682bf35c4017414b810a08ec0224085805e3a144fb407788ba180c23787b1199e016c17c814a808b011403b8b89034600bc08a808500b60be45bf81030e0a030661a87a10421021603783a8808b01145ed8373005d01160228bba80ef00bc7428a01005e3a144fc8045805e3a141d4402f810a01140af802f00ee030410784cb148609d45ad8af70fba2c1213acad9002634e4547420f8b3611a420c8a9101862be40eeca430985011602280858f2609d2022c04502be00bc060809d0832023452181dd15da021457b41dd81820b5c022c02f0182027420c83390089057e13a879304ea00bc060809d083202347528b1a805f0774017815f058e075c02a809507f203245888da5006617f4383870500221e8482a820f043b14cc20e41dd843a0774017421d80ee00bc0af821d0b36030423482db074a28142fe841685b70c8403b815f043a166c060846905b6166c23483a588220aa216dc45319060b6a190c02f058f068c265421d805e068c0af80c1013a117420c89750e3e30d43d287af011a3d8c23784ab0f260874745402f82be03045948a5d02ce09d45218da3005e0b1c6948aa8858f166c234841907d10a3e2cd83e8827704ec17188cb1fbe0bac19081cc805f2ca40608167015e093c56c802f1486057c22e82c7074a43dc6ae8adb091e1a343cb8f35051e2e8a1d2c2c701820b5e22e82b4858f057c0608b2914ba290c56c802f08ba0b1c87b848f13de133c4fd42c7818209d404b860f09790aa655280c317050a3e2fe877082bf057c13a81dd8832068c04e87930119057e0608b2914862ca4060815f03ba09d603b8b8883bb3c047528bec82bf057c59441a990fe2aea0afc13b0182059c52e846908321114468407782be01dc0d480c108222ca43018b1113ed06a60af860300ee2ca458880c105523fcc22e815f0c0611bc3d78c3500ee06a40ee8aeb055211a413a8c6d15d909d6576815f0c06117423787b519f601dc59487f91f5a082c3d8879700823cd424c849315261174301846f0f621e5c20582590f5e1e8466782d71e160a3c347896083bb030403b815f08ba180c23787af186a0aa4594897503ba3fcc2cd82ab08d20eda0eec45d02be180c23787af186a01dc59489750f62030466787b519f606a43cb87f9050234dc12c86031586025c79a848f1c6a1a3426685ac8353180c5948451165225d42cd82ab08d209d20afc077165203040ee815f05523fcc2be8bed079603047f98bed00aa2ca422e80fd1b4a051c382870b0f421d1c77284b30369057e06082a91fe6075c0ee8077165202b45f683b3058e2c1c54a83a50352057a1d9c2a9015a0aac1da42c796521d0c55841dd855207740568b1a83bb03040ee82a90afa0b1a16dc097204212c410e42c7882228a2154c41900ee130a0eec07709960aac23481dd015a0b6a0eecaaf00ee2ca4060805b12ea05ec38e871f0e721e947b184ab1b32136417c81dd1b422efa0eec09706de2ef203bc0c114860aa40608a5d00ee0ecc163804b1a3a2bb4547805503b90b1e02a859b055611a423c80c3058e077617c858a80ef0aa41d981dd00ed0ece154859b0182297426089ee85530aa4579433994ba2752154c0c1148603040b382a9058b38245dd42a9855611a415482db0552030452e8ba1008213045ae822b058a1fcc55842c587662ac2154c0c102ce297423484191e360aac2228b5b048e234447b813b0456283203bc03300aa032404a845d07f23b1c30187b10f5e1ecc74680110f421c24772807501ce01da060c0431769) (q (ReplayFast.packedGroup 6 0x2b5208ec3fb024a3b9a062c02f16520aac08e80c5029e27da0c3c03b01421c3c61a8c4302f230e41408349046a28aa0a7c03b014204963878c35188605e412140fb81f62ca208ecb29005e03ee75b8aae81b71e8402d83f90512173c2e9874d083e137426d84ad0f761f0c3bf877b067a0f24170837681830534348814f018216ba062c431030d01fe017807f165203145b683d2818b01fc01780c51652389c234829b013203ec1b783a0818b01fc5cf8b29082203147138a28818b01fc0178b9f000a0f4c2188463177a2abc14c80c480ff01fc5cf80db0942047416e40db807606e422e90910bf62e7c272807f805e06e4092807f005e0ebc155818703b6172c06d41db80aa117401d80a10e1e1e8420d84ab005e0aac0c381b108c62de456b41b196f22b52092c03b000a2ffc1308463180206c456186671a7235ec50a8051024906c622e90910bf60e020c3c05b007611740509091052637843878b3f045a089c61a8c3903b6310a09dc3f9027500be0178b8882bf10b418b402f800a298c0178b5a82673d2c38887b10e261c2438787a1085a3cb437d864708ba00f402182091cc500be099815f005e10b44798d6f1445057e017813316b611742168dff04a61c4c66d879902be2ca42928bb482bf3904691842d1b8a2b3a099c13316b5052e216845d20fe1ebc61a87a118723c2c141821882671174017842d007a010c12990911c8217ec099846903c100be0178b8882771d343d08fd4805f2e7c07a8b5b11e600bc1d7825308ba00ec5b0842b0c0237fc3878c35104223cc4fb814b02762ca20a5cff9176904ee0248210805f00bc5de4137a08a04e2076c525029a3bb202fc58304b61804048845d00b620841438cd10e3a1c8c7eb8a4f0e22333c0f38cfb1e3e028c862867305823fd4320805e805f2e7c07a802f16b603b409b8b8881db03b45c44117832a3a52076cb5b1bfe1c3c38a8c3118b604ec08b80490882052c594815f08820124076415f95aa2b3c4058525029a123c28190bd09b22a4c04d8dec82971104024829515aa2b3c4058d2b093a153c36983731cf22a4c4ce851e82772d6c6ff87130e561c5c67d8253007611744a680430c0610ac08b804902762ca42928acf00ba43e458a808b8116390c207413b85d2045e08b8b5a824b08946f0403588ba10c40188042805f2d6c0178035024a2f2409bc8f307a5049601a8b5b005e11742088125140210c415a41258822045e47989f6806b2d6c0178005036229a45398035149612847c48a86805f2e2407a802f173e11745ad8dff0e1e040e61a805b188a0a0408181158b1e1dca081c4410abe1b3406340f5800a298a063c05b186a1e84622837d188503062a08116805f00bc4fb408d8d3a36ba017c05b0b961174218802f006202340978d3b1c66369c3ec8e150e1e1c4c1068c350f421c246228ee500ea0eb415980e90636402a046c02f0b9602345ea88f316b5023e1598dc8811b00c4218805b08ba1224594808d15b61c447b5809f0182055c3828bc100ea0fac7cb408d89122ca4018843108ba01dc56d87111ed6346406082b918f102163d887b30e221c2468c82b91a1901de018843108ba3f3404790910f5e0ab4792402f886200bc002807705ce29aa03bc02f000a2a0420c808d0346172c5ad843100b611741fc8f29006a08ac3838705133e30d43d080c1188a3e847728181072e0a0c298839b0ada188c66e87e8805f00bc4fb812f01ea34ec3ec870f0bf61b34122406195b62ca2017c59b000a10640178061165204dc03b89ff13c20534130827b118d01de22e825b0c063fe44fa40618b36001402d845d00ee02144f0806104c200ec70a88c702f23d3c13f4085800a2d6c760870f186a310c0bc81c9010a096c2cd8139118e0fac13f4085800a2d6c760870f186a310c0bc81c9038e03dc02d809307f227d43018ec10e2e33ec12d83c705861c4c395870f0b36054c463854504fe0dfc063812480ef00144d9402f88ba1064218802f034604dc7578c9f0062010c1308b62805f10c422e8b2900ee03d40188043005e10c45b18ae3010a3f4a07ac005047629a203bc115165210c422e803300ee010c07a802f805e3b0207acb631dce021638880ba80ef172c00282bf0862001452980f51d8d010e12d8318805f1c4456d400580861e4c04e8419005e001404e841902ce0232017c08d00860014705807708d210647808751005e10c44f2842d12f204ec4e9407780860014026807704ce3fc44f4802e80ef001420c81dc8087010c1198043085641040024043808600bc002816109d24252022c09706ce16547844043800a00bc0b090d9000a00bc0b084e90a261acc13c80b11a95005e1028ad0800b2ed4002809d083201146d18043010a011400282670096027420c842b002e061c09b40438086056409b4045808a001403b8103085a0932081c09d083204dc0218e85010901de04e8419026e01141198076810b02140228005013a106409b8da302b209d40174085813a106409b8103008a00140428431085a02b450b4085810a040c022800508d2010c69881591c1207845624085808a09d4002804302b238240d18103008a2e2c08a805b05f202145d04103813a106409b810300ed004606980108207011413a4077808a010c6988077154a1174301846f0f621e5c6e28aa880ef) (ReplayFast.packedGroup 6 0x11a4216803d0186010c6b78ab6802f031c00b8bfb02db054c07a4017805e11a402f801704e606dc10785fb1f1e015421680f50a8233543cf87190e1a34640b68d0c841f03d4216845d07ca11ba0dbc00313e9062e23980f4819f3cb427e8cda818f031c5fd800301ea00bc2348419019e2ca40a7843100aa34ec3ec87130e1234342228bff17920fac13982b9057a26820a7c0031429033e00180f508ba11a420c85251ab62d02063c02f01ea28f42168e0d0a8217ec234805f002e09cc7c740c182660122051c0f51c9a1c4c3848a3d085a00bc0eb80551a1a0ae4024408b885a03d4726870f0e221ec438987990e12383482f809111cd017e07a842d1add000e063802f00be08fc1198003028a03d2001c0c7000600bc17a805e80072ca40a780cf018e000c2cd80f508ba2664051870f0e2a1c4461a8c5b0f6230e4621828102f203042fe84710115030622e80f50006031c02f80c1082208d460d40c18a4a3a6421580c1036d033e59480c7029e00bc02f826500b608fc07a845d007233d470a8e170e1e1c440bc8af3186a1ec40678c39176a0a0423885fb16d1053e1fd805e818f03d4001805f05aa2e7a02fc0f500be062c0a9808b88222ed202fcb890116000c07a825b01461c3c02f8bbd186a310c0bc845d1a0e1b3422a80c68117062c001845d01ea096c051870f18621c5c67680cb085600bc023808b0422083c20880f50072000c12d802f1cb62b3c1a38d9f029e2b5a108c00301ea096c301821109d234ac0ae894e8423000c14a80f50072096c56783471ae22b5a045c25b01461c443d88f1f019610ac0238b290a4a1044108825b0146180c29280390e261cac38b8cfb159e2c5402e808a84232b3c87c819b09de0c7c60d418b973e000c07a845d085a00f40218b8882971174216801c8197180c12d8884803b166c234803d0186010c4da400380062eea002cbfb02ae2f82001c02f0196000c617802f04d208fc02380f5000a04bc0a281391652026c2748db3003a35cc63f818b06960d842d9839c8007032c07a814b000608440a881391f362f02108c02f0f8e10ac6df855901ea3e1c2fd849f1b8d000e07a8039005e1f1c2158dbf0ab2000c22e8b61049e127c6f5414b8196000c07a814b02a204e41088f9b17c1084607a813909d2054422e842d02be2f0454190090f61052e06580f5007203d404f870f186a000c0a58bc910422b0c0eec0991f12138c13b825e8197032c4cb80f4819700bc065831d0009032e017831d00062e7c07a842d147a18040ee400381ea032c1088cd7080e03d4065821100060514594802f047e335c856815317f9000e00180cb04223072001c00308220862001c219005e032c11f8003046742b459440038196084404080f508ba2b5402d8c19000600e458d8e1509de05e4683421981ea032c1088cd717fd0846017831d000a08446008cd701e9084601780f519820514594400581ea00144d68b9e800b00140408667085a2b0a104c1531831032e0658bbb063a00ba102c1531b3907ce85b8c6683bf095c5c940cb973e032c5dd814b885a03d4085c6af0629032e5cf810b01ea052c0ef8a75019630620efc0f5085a35bc5eb414b81ea10b40a581dd9ade2f520a5c0f51c82093c4d6803d085a00bc0eb8a750296095c2fd82af18721c7461a87970f5e3354505854109fa287c2e4410b83ba2ca45de8aaf021600ba0eec39f173d058e503863482531a7c28740cf89d2013c132816316e631fc0948553004e033c19f855a83b7026c274834a8373163c30385f0830f36bc369868a830b181c0f9414f82f20e0a08ec0151ecd040e2c88baa81f70a343a0818481b71b2434e90f4818b12441ca402f805e03d2024c42d08ba1c3c38987a10e121e647d08e6320b23e9c66a820d063614bc3238756805f00bc66b804916b501fe0b486b8809300bc22e803b00fe2e7c06280db049e098412e80fb176a05342928eab1dda1c5438885fb18b61ec4236842b0092053a07dc45d08d203ec2928eab09121c443d8846d085606e44e38a29217e076a07dcacf183242fc0ef8c1a81b701fc0178b9f018a03ec5b6811d13ee061c01d80a10e221ec422e8e9908563fe42fd814d005e1c5462d80db009301242928bbb1016123c284868d172a09b46d885c481b711747fc814d007602843878c35188630e41d680911fb2385c38b87890206036c5de4187805e2db40c3845d0076028438887b10692166c74c842b0e1e30d461c8281005e157c6858bbc836f08d45f7411d80fe2ed207dc03b01421c443d880c5005e117423480fb09123a64215811d036e06e44e38a29141a42fc13681db83be28aa0dcc081081e2b5455f8db119bd06de22e8489029a1c3c017834907f6271c515829921f2342c11a89d50b0205e46a9411d805e031401d80fb01421c443d8845d1d3210ac2448525029a0014234811d036e271c51490bf211628aa0dbc34d0346103c25282f302ee25c208ec03b01421c443d8845d1d3210ac24485250e2a316c1a480c10d2228ac4e390a321f2275207dc0a10e221ec438787a108ba11a40db8acf086211bc7d090bf0bf615a460d82990d9a17da062cb29007600bc5da80c504c2047407d8ee7029f016c01782ab08ba1c3c3898711186a1e8438487b11872310c4fb843100ea3e84772846f20da03941e741259d6e)))) (q (q (ReplayFast.packedGroup 6 0x118402980cf045637fc1298de30e2e1c3c389846b19f630d438482c31986120403940cf81462f22065cb2f15320454115825300a60a04631846b1bc102f65318075011a091c03b80bd0146022a05ecbc9045623ea03bc4331add01d604580750a4a2ca4305858f017901d604580c114c601d403b843301462e7a03bc1a30556172c80880c7007611840298f7b1ec21ec43d787b30e2230d43848f6b0172311479380e5075a089c07d40758116298c06080cf086601d414080c708c22c0438e87111d5a2ca203ac08b14c600ec06080cf0866032c051860b1d0210ac5618b3b00a61b5479e814d00ee38540bc817b00ea2c12067caaf16521ff47b040cb88c2031e0518ac2818302344fb808b14c63f6c403817900d23c548558b8915e608ac0a084df023502f63668459096a036c2f886a91b4215cc62740a39a1e10d4009801b0f91023e1128072811b39b4045c011174d02160ba8985107901de13683e305b101d62778e81104a40fa030c0390a31017e08f8f8280930f641e64035904a3a02017c84310ca0af4429401da19e17ca008c003175d001601b8e7d0815000e00880f5018e0184002801d1a7604e407a80c716da2ca48228002800b018400880f5018e001402a84311bae2ca401780490bfa3adc56b402f818e015400280f50862375c594803500be00c401781d708ba01242fd80751bc203bc66c82cb041a03fc118833b0eb901d62cd824f13322abc1f3894a8093031c02a80f50862375c59480490005018607a80c7000a00d45c44049826e1f62008c05f17690016024845d018e10c407a8011003a34ec018800508da069c59481370005012606380f50022007469d8209000600bc6178003005e031c22e80f50862004400e800508de17ec68c804900be01d2008c0610022031c07a8e27165204945ed401180be000c0178559185e00442fd8075991e2f52030c0611776017c001802f0ab230bc1c5801181ea031c0188055086200bc001804f012211741fc8fcd0fb211bc84882250f621ecc12782010e12073c008406180c2017c063800301ea00bc03a8e2716522f6c7438ad480eb38446178bd480c303d4063803100be10c4001802f08ba389c594806100ea095c68c90910e1e17ec3d08ee51f4212ac2b480770362306203bc559011901d65f68c2f17d5018606380f51c4e2ca42e5805f005e000c03b813900ea17ec0309045183101d607a80c7006201542188091005e075c22e83f91f9a11bc74682290f5e1ecc384807501a6087437b4077818e03d47138b2900be000c01787d90bf6018460c816904f901862c782730b85017e07a80c7011e03d4063807702da0184063843108ba03d402a8003005e34ec3ec805f0e1e02147b487a11f4215a456b8c1d013215641688dbe80c303d4063806100ef00d4045406181ea031c04780f5018e01842fd81530fb10186063843108ba03d47578b29000600bc0308ee70e1e1e847728fa1095615a403b808d9b7e163c081808d0b8101de08b8ad480c31064218845d1d5e2ca42ac8ad5032a341c3668455144d000e0018b9e8023004403a404985720abc103871b1871007607a8055086200bc0eb845d0e1e1c4c3888c350e121ec461c8d0d08de0acc05d400581ea3464218802f03ae1174775400381ea031c218802f03ae000c01a801d01ea000c16a814a8007031c21880f5202203d400289ad025e031c018843108ba000c69e80608007031c002807701ea1c440248f4b170203d406384310f2e3e9c2478005135a000c7a2813880ef03d4018802f03ae01dc1114005818e10c407a901100090126063843101ea1e5c66a85410e223d2c12785fb00063ad48044005800a031c07a846900921c447a580a3018e10c407a810b0005012607a802f03ae02f45e080491ea902f622e80f508621ec423787071cc600bc0eb82b90265028e5f682570351001607a80c7006200bc0eb80a30556088c2fd80050f3e1c3469e8e631fee2ca2002c0c70556001409780f5006200bc0eb82230bf60994001843119aa150484080c107ce02f468881c905b208dc1e040c19c4e2ca2051c0f50006057c0638431005e075c23481a9041e04cc15c80a31cc604bc35987070a2e1e5c81b400380062ed200ece410176085c189400381ea000c00e808f82a6005e21880f51a761f6402f808f1c65000e00b8bfb01ea007400182ab0117054c02fc0f5006201542188091005e075c22e8d3b0fb21c3c38987a10e123b947d08d0d00ea083418d80e704621d543f082a5095a189426d813b0ad900760a7801780be2ed2002c0f5005e075c0248e4c8007000c07a8017000a000c5fd80f5003a10c422e8d3b0e1e1e8477284ab0fb2000c0488eaf1652022c218845d0f423b94255860102762ad426c8cf881172b0c08b8c00803b053c001c01701ea1174216803d003a000c045804311b62f040ab8ab68117000c00e801701ea022c06081511781030607a802f03ae077c099408b885a03d422e8157019e080c0c58bc1057213f47318d131f4d000e00e801701ea000c6bc401d81ea10b422e801d01ea3934001802f03ae022c0608a228117022c063c00313ed030605180c0802f000c07a8017018e06dc0a980f5002e031c2cd8469019600d415441b7978e00d450940cb800603d422e8469083227f46ad80ca818f005c2cd80f508ba) (q (ReplayFast.packedGroup 6 0x17741068fb900ae0ec43dc408b8e4a0062041cb7105c62f9a031c037086641ba02fc01114c901260088bbc8077033c1a1809b069500d66e98a2a805f117c5b0401d812a0072016c4e7025100a62198574804f1544081402380822daa010c0a3192500761fb8d928033024c2064015a0722cea008c08b0076004400e8021004629240ea81d70b1e181c0c28f930d5e10ec00a855703ee28e41a183f518aa0cb44348019192a212a011c2691f2500860108011149200ec0ea858f0c0e06147c986af0aae09cc0f881f700450086008803b004236e200ec011030a004452484f5007607540eb858f0b36155c00e802703e207dc2df85bb022e28e462a80191086212c436830f0c8a0b92013cf930021008e08b8a3918aa00640178bc0804300ec2ab81d50b1e3164351878714723f0465680231bd1007601d80110aae07540b486bb1472144a00ac2730b1e400a008c03b002209cc7a04011807602b430380150022163c010843b0076018c013801c804300ec00a804701ea008401d8027808e346a010c03b002a01244c9817701c64134031804703ae10f404481f1119e231c46588df06c6325200ec04707ea35046ee40158c0e005401d80490aae075405c81748033213c425835b10d900562c7803b0092155c0ea808307a200ec00e80490aae005464d858f0022009c00c80210212249c1ba89048043232c463837111c100665e0812b118e237415c88c4802b004401d801d0092155c0ea801905de07d417e8015017235246ef805e802b012400c904d007607ec0fa862d0022020c00e909f005200840638993038a261400a8123006900a60248019007607d43168011003a00b4010d09f007600a437686c714750066008808300760074024855703aa034c010801901720b3a010c021178204ac06640d38076004400e80490aae07544af8bc101722614066c8c3118d00b601680cd06d20d7449440cd920e0d4c484402d919a00b4463405f827e0c3401488cd005b0d4446740299782261439a402799520ca401440219336039c46783631195005604c858f0aae07542798189213200640668127104a017c00a8027004218b464d86ec804307f419883290dd900762c7803b0092155c2ac801103aa07c40f681f703f216fc05c8117130a020c62a80db004235f40168069003a232c4668421020a034c46840218b1e122c07880d11f8212dc180830500421a0c67980ea8173026c05c40f580c610f404384c51e2503be15d83631249039e48490e91231031e46788e106d6231a042c92d12720d544a940838136021202fc0c70d0a0d044b383088093017c0248607007610dc077808300c61094086899302ee12fc46888d911ba235c469846b01cd03be02f80630076011c6d440db8e6a04545e0405f8092181c008858f00be0cbc654802880bf172c2cd803b03ae0044303804900be163c06d81c107c2201c09b86db01dd036e2e5859b0076075c00886070092017c2c781d501b605d40de809b01ea1aa408d40f58c0e3ccc37a86f10c5a1b3c363811d0359036e01d860703aa163c07a86a9024a036a07ac5cb0b3600ec0eb80110c0e012402f86f51f8a04cc26284b680bf264c0bb88d90202017c46e873514022cbc5ea8bd30c0a1cc4402878b0a95012601d8a45026e163c3038011009203d409d811f02ea026c090413b8db60fc44b3824a823f073402440f5809204dc30380110076163c08f813b037e328c36d83e11c5603d209dc1750136163c090c1cb02423dd208fc049026e181c008858f039a071c37286db12ce17d408f8cba809304dc01d899302ee20f435481d50b1e012209bc6070b1e1702099c6f10dea1b3c6af412b92ee08140aa8a8081a7034c5f441258b1e1aa434e84f3018e092208fc09906da163c7ba803b03aa1aa431a84870906134a08dc4f31ee900d6093812b1afa32ec01a4117904a40641a1411592fa25b44b9835512dd042e499895b06aa24fa07dc0fb06ae248207dc91f06c624a207ac967131617d2077c96701d70a7c2fa4029823e00a412540e7880a2fd2014cc2b005100460088bae81c7291401d4011807638440718541002233045318a1d16be2e7a071c37302ea00ec30582690b92038c32b8c9b1f163282071c3730076182c13485c918fa3ad40088e111dae07fc83c80e307ba08f425c81910a39038e4af891681a7034c5064011807600442ab837303aa163c06dc085009100467ed80db06e605cc09f860b007609a475a801101c608f425c86cd0a45038e01d82690c1642942e440118c1600ec13485c901b6004466581a11942038c25c80eb118e039c46a88bb11b2232c25783110c921eec3b6902881b700ec13480da81cf00ec13488c701b6232c1b8835711c2352446640db8c160a5c74083b905b1034e2198be0819f1a241a240cb81fa2d1201dc03b0115031e4129019068903060cb86d50a4100ee303803b012e163c36681b90ae6012435485c10c9a1baa05ecdd3165d02e62798c54807700ec5d740759a323784848870f056608e201dcb5b011a004403a8a1b00760dbc2718023003609dc25a851b17861b4c0b1407594c6022c01d8075011a091c1b7884304562e2203acfdb16be1e4416e8d190e1e30d4063846100a602e40bc87da80772d6c5da803b011a27da01dca630182022c03a80bd0a4a00ec0658077018e) (ReplayFast.packedGroup 6 0x10cc22f86011dc6018c24785410e7602b402f4077818e11a40088003181e059c01b843308be1804771848f101d012600380491652000c21984471749017e2198f690f6a33ec0018b9107fe2d52024c049000e000c2348114809300a400380b10092000c7878aaa8093000c219846900223c6c698804918162f9c52d8b0e8093000c01b843308be180477184971749001e024800700523c3c557400783ba00bc0148077000e031403e805f20a6012c08784690022032c11580eb01ce2aca075c46900220abc41b8ab280fb001c03e40c5800e01dc03e810f08d2004401480c5005e017c05680ca818b08ac12880c515820abc07340cb88662a8c4758dc4818b20dc1288ac080fb00a403cc0370866117c3008f0f222a3b8a003c4690022001c60d8007018a11a400880791e3601f203cc4690022001c0178a64800f031403b8029006e10cc2cd845f0c023da40318ee30f621ed43d988030e1203ac0908f1b000e2d6411580cb00f103160248077005200dc21984690022166c22f86011ed2018c77187b10f6a1ecc401870901d6048407d8123000f075c32383f7164e1da407e8493000e01e415680c4824700a403b80eb172609445ac40fb849e0aac0568d31100e02bc7828cd3037e0bfc17580fb17250486075802f14c103ae075802880ef01240148f0f155e01dc024c4690091043e234812880bf11a402f40eb806e117c219860103d502c60178a6280ef10cc014802f14c6180422f80ad1d9e374c1408d16805f00a4234801100ee0484017810f086600dc68c870f186a1c4c38480eb016200be01b84331ed23c3c01787b1049e095c0c786bb154d04860ee8076821f2acc07bc0370866118407b8f3901ce1ebc1568d4281ef0abc15c861f160103ae81882151e8d02c6234801115ad01de058859b08d201dc09540b1976a10cc0148f690f621c4469d860108be018c01b8ee3005e094c048845f016103162c4844f0bbe1774339852f0c4d02c632383f709f2031201dc16109d209bc0588127021e0ef401d40db8006036a072c02913ed036e82789b680532e24014812307de005c01480db024603943c98003086603dc5d440e59d9e0a44034809906bd036e07280170052048c07580970242000c0998045025e036a099c11f1595048607585cb023e036a072c0170052048c072826f0806153413b86150d5e074c68140e5802e00a409180eb012e03940908045025e2ca400184331c962c32097c4e3196239740f28fdc8243000c0758433023e2ca460881331c962dc40908b0e81cb000c07585cb01ca047c5d440eb9d4a059c87b80af1aba123c127868d1f521e743cb8ced01d603c455990c5156103c60b38d5d21ee1954271809701e20d9a075c03708c203aa072c5fd08be10cc82387af186a1f7402980e700563b1466180e506360a2c1448c3e82572edc094c011177103de234828e8053005c014812b176901f63988b2a80533adc5578bb508d203dc0088017086600a403e8447169101f6234801100063034219904f07e62c6a014cbb501ee005c01b8469002204a4219812f08c200dc02980030866100c2348cff16b61584205802900fa250c3ca822d044e111461a84b519863d244a880e5075a0bea099c4610866151c62b807d0f2a1e6461a87b3191503de5da8129002e03dc56b81330e622a62099c433026638140ac83f3152504ce22f80370866125c77185fd15a904ae2198447165103de00b8129176a03dc2198e59165103de07b803708662eec137812a81ef00dc21980f716b604be133812b85e2371207bc4610866151c62b807d0f2a03dc61a8cc302f23602094c01714c601dc5da4123802e10cc886412182c2368a08fc121023d018613180608243058424684b5211e3b847338e60823f025c25a84e30fb63f741a58ccb078a10a40d083070af1005e5cf80b9002e415c5da411d877600ea084c4351ddd005e5c489f7173e042400b403b868a1a1c01d41098b9602e421a8d0f20fa108a00bcb9f002e412408480171fb602e200bcb9f177a005c0018ba7023710d421384b5084603042b98107030e40f200bc017023a047c09181290236000c0908a7c8253046c2348011150d047600b8aaf023a2d2c0018129023629f2094cb7b00a611845448031029a38540bc82d31639047600b8aaf00060474594811b14f1047608e811b1651047608e8b7b1499047608e8a3e802f36140978aaf177a005c0928ba680db10d46878c6f084601b46324125812e10d421183d918de14dc8384123969611a40088b488243008460e411f88d22b5c0088ad4823b12d4200411b8a4a03f40dd83c71dce1c443d887130e121c3c61a803900a611847a3807308e20a046cb41198bfe419414387fb074e1fe208bc5ff07ad04560088c0e81bf096c10940b58192025406f811903b202d437e40a184b60004050410d986e39c2084c003181d04163008c0e81bb137c0648d9f1a8a141c06e80df07aa0c443c087330cf9040e0018e3880031c5c000870e82030fe406740f58b064212078d0e51aad03ae2198ada800333ec4018c350001039e01b838e81c7030c4e340db80062b1a069c9c31b6a2a7a045c3f70116360a067c08b1041033667f88fc818f000c52f40b980062e9a051c24711d9015e1438dd08003096c2ff8583050e119c4868001189a13c44108e711fea))) (q (q (ReplayFast.packedGroup 6 0x3c7426c81830302082c07f80c9027a161401f874b03a236da010c0f1004103e627190f71f4a2e32074cc431872383c07c8f2681bf10bc232803701fa421c6c387070e0a05f43cb8c350f42102c2048c391df6115c2a1845a81ab096c01b8cff1ba62d6c6ca80de803f00dc7cf87130e121c3c3d08c3504b6014c049801f18863bec142828301d20fdc12d842f18920eac6fb8f2d01aa08bc413400b88ee046c215800b16b5046e0b390d8822b27dc03184431e45043e21c8c7100363ffc7ee84e3069d043686a82cf0695039e2718f7f0a3a1b542f580e703410426308847a820b13bc7d241039c52310a076c949025903761e580ec80b317fc2c1828708ce0f2c12c81170ff23fec3b2876302fe333c61a87790b5a310462680dd09e2150c02c901b1a5a15ba07dc3970e3a3a6a046c08d018d03de12b8eb881eb374c47740dd8b06419a05ac13d01b900fe01f80b481cf0c1465240118c120042011c4970045033e1fc80cf09b2039a079c3f908ce024c26f81411ed6369c3878c350e9a175c58040ef9ba61fca050c0a117fd03b61a681a302f623a44b4891a81d71a3466240e78bfe160c143805b10423f5c38f86bf0f4a3d9428d400180020b32072c00117d1038e0008b4281b7000429340d380022ec2065c00117a1031e0008a10818b00045f840b980022cda058c00117f102960008a2081470004578408380022c4a03ec001161501e600089f280ef00045c2407580022eb2038c0011735018e0008bae80bf0004592405780022eca027c001143100be0008c068057000453b40218002301200bc00113b5001e0008a7e8007128c8714001820627dc000800300562fcc00080170042001c634870f186a00bc0158ac31e1a05e47a38287180212d474a402f805e01a40108001002e001c634871719f600c412d86031d9e438483c85e70bda17bc8488d150d1a1ca2017c0010056300400380310002005c010825b21563d6a015c0b9005e046c015402f88d2000400b80210b36180c8248056800f001c531402b8056013c723802f2092001c000801700422ca402f87b10e2231a4531402f8056075c0038001002e0084301859b08d200bc00380630062298a031caaf176a2ca423080070002005c010860301da298a02bc2ab0c360a8c02b402f88560aac03488071d9e3dc47a68fb3044203cc83a8fe305020aac01788ff190e31d46738329124a23044ac893d192a03f41b280ef1f922932017c07111820cac1998325127a256449282b7192a0d9448a893107122372015c0070002005c010859b0055001e05c802f000d017e00080170042180c2378cef08c22b3a017c1250172018c036805f0002005c01086031586014c1438ec5085600ba031d049000d017e0008c008043008405c402989de0d2a010c0630052008402f4063805228a202fc00113dd00a60148bba80af010c48e40298002005c155802908d200441518007086a1f1c6e9824711de010e557803d850e2ef2014c029177500ae15583df04f6374c05140298002005c155800708d200440844007973e00064fb8001000e00a401e80570086017c031802b01fa2ca2031c097055617ec25e80a480bf017c2198461150e180c23787af186a330c0bc8d271511015e014803d00be23ac7d4848f08c2001c219804321ee015c301846f0f5e30d466181790fb6031a02bc8eb1f52123c87b805f0006015c53d405f80a6118401b843301ee01d202bc8eb1f52123c87b87db02f23c3438e8a870e2203dc68c4043805200f44758433000e000c00080430c06015c6e28ba480af1184219846f0f5e30d46618179096a3a545de404391d63ea424b8c18807b001c234802905561052017cc71084601442b48c4d1c9e015a000c9f7000211a401482ab000e030c01e80790b0610cc01b845f0c023b8c2478f690f62333c017804b089100be000846900520aac003802f018600f403c80031e1e172c08f80d2807b11a415580c31e1e2b52017c433006e117c3008ee3091e11a415580c31e1e00bc03c8ed309b213a41fb83a315cd00be15581e0800300bc4d9800708d2039415580c30c02000c017845f07ee024401e805f0b06010c7cf842b0e2e1c3c4018f2109b2000422f89c31a12176c211405f800e00bc4fc40499ee605ec086402f805e001c234843300523c3c7b482ab0f62030c3888a3319ea2ca2017c00701ca00bc02489b909ea18040d1845f007a018c02f825b0b063e7c4a68d050e2e1c3c4018c3509e21f3c7384063800e11a415580e280933c3c23482ab018628cc7878037086611a415580c308be010c558402f800e0394017804901b6012400380e508d20aac01780030186180422f803d00c601dc82789c280ef02840038f6e80c7001c0218ee3092e2892024c0e5000e117c23482ab018600bc02489b9007a028402fc007145101264d889c9138a03d44dd402f800611a415580c308663c3c0178ac9145e096c2b3402f87ee11a415580c3086600dc7878f690f621c44827802f1f3e34ec5be8ad0805f28c451a83031459001e4fb8469002210cc0148003005e001c0248077165202c402f80631fe606945b8879f01fa08ac7ce406380be02c40038029005e012403b8b29000610cc234801117ce02b45b88083045609440f18fed08d20044001810480bf02c40038029005e012403b8b29006e) (ReplayFast.packedGroup 6 0x245ea403da196300201dc16701b213247694033a1962e0a013c0010a8e0fdc0498ebf091e16ac3fa8e76800300045238bba800f29cc2178a788003001c013800901a601d400086af1ab9000601d816b01ca058401980b300fa0a8c02b800100ee0374051403b82ce2ca2019cea500be01f402b84671e0600cc702816100f2392405140338e3a01ec2428f030076039403c8135014500a60048074804f2d6c1c3800a804310bc010401988ee11ec0b390f71aba13247f0400980c615ac0318cb31712009c01488210e3a1e5c0048f95085610fc4f5802900322e24013800900c63e5421588210e3e1c2402d8768805300240318d6d174d00265dd8b890056009c2c185ff00c21afc08885691216006408c8063001600b400484ef0a3612ac0148b5b1aea2f92014c00b012e00a40138d830e3e1e94384805300323bec5ad8d7502922f8407e8033007a01ca004c019004e0024579403f940232045e4403d80c610fc22a800b0b0211941fc8019055601f404b8093016641c401e836d007e0a8c345851f097e05e462181030e3a1c840f787470086257201ec04d082600f4838403f89da1a041a5401d8c6616644644019803a2ca2007c4ab1df500367298d82801300240068467001e002626f858308ce03ec00c80090e7a39fa007c00f1b3500e607180a507b6020a01ac04f16510076031804900fa32cc0058fa3003a11dc2158039008200dc0d18dc50f2a1e7c61a870d1b063c9c6078035007e0bda020c9d51b8a1e6c62d872d0f2a30c4020849714b602d43a2401d807211dc215801d0ad6126c57f401d807211dc215801d00d6314c78d8bc114b62bea035cb1b14b62c641f58bec803b119c23b842b0b06007401c856b15f5002e0058a62809301ac02440078016001a030c053050e3f5a024c049001629ca024c071196601f47d18039009215ac5e4404988ee10ac0248bff00c22c240678b0280c32ffc26f8ba302022fca024c2ab016602b412382a312ae03d44f7403982b23bfc24a402d8872108a00dcc71003600e2005c0631f46002a00fc02d000618d2005c00b003e2ca2005c06b00162e7a01ec5391b5d002e0058b8900c64044215847c80170124201800b007901260248cf50e1e30d461c84030016303a024ccf50e1e30d47388179009220841438d8308ce33d438b880300c627c4577844309de11d404d80290a3e17ec2c090b480870ac40da401f803e018a01cc42318e242741b3402780fa2ef200fc477087e002c00f842b005600e421c8bf31802009c5fd8ee701e61c3c0828b04804f007c21c8bf3085600e40138139013e1b443874027803e009c01c800b180202845e4843917e611945ff842b005605740218adb17c21c44030404387ce056c253401f804e00ac021842b2022100c0058c1d17ba007c21c8c0e8087010c21590110126119c065828717b610e43ea8bcf0176079c26c9008808710ac8088d6f0806002c60d846701960a1c5ea4027808600ac2158467004e032c14390111711009e0218439087e10ac06a8c53005600e45f98bc91b0603bc49a871f0fde1e947858569004e01fc5f0815101ed0356021843f085600ac6298bfb17923b9c49a87ee808710fc03e842b008640446004043887210fc03e8c0100fa10ac0158bdd0166303c2328043019700e4580857f10121c72060cffd01c902de2ff82c120e62b4a047c385164605ba03ec00b00d7050c031404f809e0f6c03e40459e0e2ca2015c063002332cc4fb400b8022002a010d0d7210d002e5cf8bbb00160084022800b005602dc0108115006e014c0358439096a043c638842701822f5471181071f3e251c81e84d50e2e1c4c63b83270ea61c2471580d480d702dc1f6806b1812007c5ea406b9a3e2e9a015c021022a002c0158045808a35ba015cfa300a640ec6eb8b451a3e2cf2010c115001600840d180b7019600ac0178d6f096a12dc06080e6805702dc0d1803700a6032c03b8075005e3e7c82787db0e1e04e40518179186a30c470f4021806e014c2e5805f01be00846eb80fd19ea00bc24b8e0308560384389854119fe31c416f8709011e38aa010c0530b9601d402f80df1bae00bc2158fdd084607a42f5908e8017008408a802b00163e8c0d1803f174d002e531810900d6002c5da406b81e22f52015c021022a01bc059802b01ae10e4638806b0036108c2b984b51ffe0f642f285e10a42423c4648ccb0c6a044c268864f09a9035e0228e59007e2cf2022c42b1e4500ae022802b0872108c0878b451c963ffc58a85e106b100ae2e5802b01be2ca2022c42f0056043c5da402b981229e459e83fd008a025c08483d90b2a2c345e78cad0e8614445f24021822a008401584b5096e035c82780c101ce028c6b281791d29039e25a842b18e2041c711866b09a9035e25a849700be1c9c20080a280570454010806f1ab600bc72c803e80430084015807501e2001a015c0750166001c25a83fd008a039a010c06f1ab6035c0748021005503a603a803701f2001a06bc06f1ab6014c06b8c35186201d40748b2900563884022807c81d301bc6ad86d081af1c14843805e819710bc00f803f0faa032c05d84e30e221e5c7d28e4d1f4e1c1406b8ce2807f10bc6e287950f423bec25584650f3e1c343cd872d006e014c04983f7186230d424b8fa5188630e46718f2701d2)) (q (ReplayFast.packedGroup 6 0x29ba004c0091fde2cd40024009828a04c452040038042013c7d18003000a00ac69e8008800b00840028a86801300846064003805e0084027801709d2076c7f7800300122e9c00a802d091a010429d909b0af2003400f8cad009a0bfc2868f110d0201743774009834600ac005801709d2000c7f781db0b0200dc02a842f003229bc07e876907960964383870b199e1e143cb87471b16123c287868d0b5a0dec1bc85ff001242ec54440199a7a00aa00bc017002700ac07e8021009e00dc0d1800b147e3e8c53c8ce30e0e01ec009400b8042013c201802b0016374c2b0801b0199005e0158021009e34f400b8fa31619005e0158e4d0e261cac04e80370346004e825848f1c6a064c39b400f80420016031803300260014005800e80273f9c5dd81430ac200440178dd3003603345cf4005800a00ec62e8d3f005e374c00d88ec800b018c009824f0286317463980af1a7e00bc002825516a205940b58b5316422d647d18e5716a90016009824f005e02bc6398b5d08fe05ac002401394c62eec12d802e801f009c00980310052003c00c4013804e005a007c00f12aa004a00dc06f0035004e00989f6801f003c4fb4031888627da014c04713ed009e01489f6803b017c0bb40138052021a007c0290111003629d8e60800b00e4002400b80963e8c639824f21b23f9c0568143004e11ec0248477006a10ac594800b0086142c373803d00b2003c670801d0b321b8c36c80d100a6146c02884ab005e050c23d85fb00260f2c0608be117ca2fbc01b800d0f463dda009c941125224ec0c6893e8017338401384771fce012401a804b08f613d405680130062002c2718e35003a358425d80d10a361a04370859900a600fc02b830b172a021408580db204a1f42018c02708ee131c71a400f8a722952000c00f00620002005c00b0001017e0478000806b00d4086405d801e26ba02dd0f9000101660ce800080af38ec0004053806a376a027c001001e030a026ca9b000101260cc8000808700d41b64041806a356201fc067000100f601a834a8077003c13c402f801e2e22014c05d0001006e0078246803302fc000401798ce000200ac0690001004e0008029001f15ac031400599c2000400a808113ee00cc3c18a47000a11dc23d842b007605c41358c5d002602fc0bc800f007a2bca007c00f15bd00560008a47000a0674019801d01a2005c0b88cb313ee009c019806f048e00640a18561002a02f447e4019828601bc23b842b004e158400c8dd3007d0066000802708ee11ec123819d006623ec00d801918ce004c0338c5d06120e641c983910cd6240c19a84fb099223e200dc001033e263c47281ab11e9006601a88fd069a0a8417f821f0226086c45e80a7036623b447a838d0dd223c48648900802f00045238005004e067401980ab1c16361400989f7017e319c7d981f302f2358c17f811308ee15842158019002e374c45e88c5035e23ea00cc0150036374c47e400580022e5c81d801907ee009c0198b4518322c546048b5b196633fc09880950192315c4fb80050f2a1e6c07e8055005d009e01390d8807700ec000403d8fda2e7a01dc0ab059202ba013c0010066009c0e14039804e000200ec0350c62007201ac099000100ce0008063032a41dc7cc8033078632bc2904033832a43f422640319646066c4c883bf1aaa43f41504029860e01940f9402783362c8c225811d1aa9009612d85ff0b060244018832318d100865238062802f005c5ea401b95be35945964017a1de2f22007cd6516750036667879721be03ac204400580aa0012005c09906cd002619b80ec80032abc00b800b00360aac000807d00120094010800d00a6306c626858302220184045871f0ad21afc26c87a5005a146c0078c08801b0024005800d14450086004800b002e00660a18bfa802f002c014400d8016002465980748017002c00c90cb002e00345f08019000200cc00d80211216432c0068ff316a5008600c8cb3219600344f74019802e003427180e502d634bc0384017801a008400c80171486023200bc01900420034019801b000201f4013841100da425c01a8117002d009e00d8001018e02e4736811701890066010800d0066006c000807d0166432c659801913b2047c08b8a0e8043003400d8033050e00042ff8d830e4633ec3fc80212196006459d40218036000401985ff050e360c3918cfb0ff2017c0068a4300e1003600d8033050e00042ff858308ce138c01382590042360c08880610f5a003438e87230e3e1afc6678cfb10061e9428d85ad095602dc77d88350ed63ee2010c033004e0084031801919662772013c00100c60064659801b006617fc2c1846700722d6c12a890b150a3914013842b0fe205840b58c3503d2208450440398002018c00d80330bfe160c2718ff30072360c08880610e3e15a435f87a5005a146c2558efb17c900e67f98cb3141900ce03e8033007a01f401c403380fa015c03e8019169601f400c80b30066047c000807d01be303a019c07d0fc9008600d80590001006e031856b0082002c0318019165e0104031801b006632cc2718021140100ce02080630066002a017c72d0a89006e021801b0ad600ba00dc04109c6002c03e80b3023e00ec00d404380ee002c020807d0166006408f8bce807302c45218411212e00e2020c0290ad6) (ReplayFast.packedGroup 3 0x6300060014008800f001200045408d3d1f463022000c0050022003c0048143000232047d180068003003c00281a300220024022870f0e261c54618872b18b63e8c69e8023161a016c0004009828600247d18bf28013000c017814314e6291c5ff825b0016068c0548e9308563c8c60080251222002446b400b80062e72004c00300660072001c003000b00cc594400380c6050c015800308ee10ac7d180051d262fca002c1430006003c5394003834600bc001809d00160012001c0210006068c004802f000600347f78145002500360018145028e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24767 : (runProg 6 (evenMask 217) (s24767,get4 s24767 0) p24767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h72 h74 h85 h102 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u10 := (R (R (R (R (R Z7223 u21 21) u52 52) u74 74) u85 85) u116 116)
  have u111 := (R (R (R (R (R Z7623 u21 21) u47 47) u52 52) u85 85) u116 116)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have good : Claims4 f s24767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,(R (R Z6825 u52 52) u116 116),Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7764 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2869⟩,⟨⟨Z183,Z4132,Z183,Z183⟩,⟨Z1148,(R (R Z7023 u52 52) u116 116),Z1148,Z1148⟩,(R u57 Z2076 57),(R u121 Z3142 121)⟩,⟨⟨Z582,(R (R Z4796 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1381 91),Z7347,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2348,Z3339⟩,⟨⟨Z735,Z5159,Z735,Z735⟩,⟨Z1529,(R (R Z7567 u21 21) u85 85),Z1529,Z1529⟩,Z2700,Z3593⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z6861,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1801,(R u57 Z2923 57)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4360,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1196 u85 85),Z7092,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2154 108),(R u128 Z3188 128)⟩,⟨⟨Z648,(R (R Z4827 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1421 91),(R (R Z7398 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R u111 (R Z2433 u103 103) 111) u112 112),Z3386⟩,⟨⟨Z771,Z5454,Z771,Z771⟩,⟨(R u27 Z1558 27),(R (R Z7594 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2764,Z3642⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z3984 u8 8) u72 72),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1029,Z6929,Z1029,Z1029⟩,(R u108 Z1859 108),(R u57 Z2951 57)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4747 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1225 u8 8),Z7126,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u108 Z2257 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z680,(R (R Z4858 u8 8) u72 72),Z680,Z680⟩,⟨Z1489,(R (R Z7464 u52 52) u116 116),Z1489,Z1489⟩,Z2541,Z3465⟩,⟨⟨Z809,Z6736,Z809,Z809⟩,⟨(R u91 Z1596 91),(R (R Z7639 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2800 u102 102),Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4028 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R (R Z6965 u21 21) u85 85),Z1114,Z1114⟩,(R u37 Z1962 37),Z3052⟩,⟨⟨(R u10 Z485 10),(R (R Z4766 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1318,Z7305,Z1318,Z1318⟩,(R u37 Z2294 37),(R u128 Z3299 128)⟩,⟨⟨Z706,Z5090,Z706,Z706⟩,⟨Z1510,Z7501,Z1510,Z1510⟩,(R Z2590 u116 116),Z3542⟩,⟨⟨Z901,Z6794,Z901,Z901⟩,⟨(R u128 Z1642 128),(R (R Z7693 u52 52) u116 116),(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2833,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z6830,Z936,Z936⟩,⟨(R Z1734 u38 38),(R (R Z7783 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2888⟩,⟨⟨(R Z190 u72 72),Z4156,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1167,(R (R Z7032 u52 52) u116 116),Z1167,Z1167⟩,(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨(R u108 Z600 108),(R (R Z4802 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7360,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2355 u38 38),Z3353⟩,⟨⟨Z752,Z5180,Z752,Z752⟩,⟨Z1536,(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),Z1536,Z1536⟩,(R u37 Z2712 37),Z3603⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R (R Z6878 u52 52) u116 116),Z995,Z995⟩,(R Z1817 u103 103),(R u121 Z2931 121)⟩,⟨⟨(R Z294 u72 72),Z4424,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1200 u85 85),(R (R Z7097 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2168 u74 74),(R u128 Z3195 128)⟩,⟨⟨Z668,(R (R Z4838 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1425 91),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3413⟩,⟨⟨Z784,(R Z5492 u112 112),Z784,Z784⟩,⟨(R u27 Z1565 27),(R (R Z7602 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2774 u38 38),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3996 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1039 u116 116),Z6936,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u37 Z1880 37),(R u57 Z2955 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4754 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1231,Z7142,Z1231,Z1231⟩,(R u108 Z2264 108),(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨(R u10 Z684 10),(R (R Z4867 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7483 u52 52) u116 116),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R Z2563 u52 52),Z3475⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z6745,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1618,(R (R Z7648 u52 52) u116 116),Z1618,Z1618⟩,(R Z2805 u102 102),Z3747⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4038 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,(R (R Z6978 u52 52) u116 116),Z1134,Z1134⟩,Z2011,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u27 Z531 27),(R (R Z4770 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1351,(R (R Z7320 u21 21) u85 85),Z1351,Z1351⟩,(R u101 Z2311 101),(R u128 Z3308 128)⟩,⟨⟨Z713,Z5096,Z713,Z713⟩,⟨Z1514,(R (R Z7518 u52 52) u116 116),Z1514,Z1514⟩,Z2594,Z3550⟩,⟨⟨Z909,Z6800,Z909,Z909⟩,⟨(R u128 Z1647 128),(R (R Z7708 u52 52) u116 116),(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2841,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z954 27),Z6840,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1760 u102 102),Z7794,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2895⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4196,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,Z7056,Z1180,Z1180⟩,Z2122,Z3178⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1397 27),(R (R Z7373 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2377 u102 102) u112 112),Z3373⟩,⟨⟨(R u111 Z757 111),Z5192,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1540,(R (R Z7579 u21 21) u85 85),Z1540,Z1540⟩,(R u101 Z2732 101),Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1011 u52 52),Z6895,(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1825,(R u121 Z2940 121)⟩,⟨⟨(R Z298 u102 102),Z4460,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1206,(R (R Z7104 u21 21) u85 85),Z1206,Z1206⟩,(R u111 (R u108 Z2197 108) 111),(R u128 Z3199 128)⟩,⟨⟨(R u10 Z672 10),(R (R Z4845 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1429 91),Z7431,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u57 Z2499 57),Z3420⟩,⟨⟨Z793,Z6713,Z793,Z793⟩,⟨(R u27 Z1572 27),(R (R Z7609 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2779 u38 38),Z3690⟩⟩,⟨⟨⟨Z88,(R (R Z4004 u8 8) u72 72),Z88,Z88⟩,⟨Z1106,(R (R Z6946 u21 21) u85 85),Z1106,Z1106⟩,(R u101 Z1898 101),(R u121 Z2976 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4758 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1242,Z7160,Z1242,Z1242⟩,(R (R u108 Z2271 108) u112 112),(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨(R u10 Z688 10),(R (R Z4877 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1502,(R (R Z7490 u21 21) u85 85),Z1502,Z1502⟩,Z2574,Z3491⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z6767,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R Z1630 u64 64),Z7661,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2811,Z3760⟩⟩,⟨⟨⟨Z161,(R (R Z4048 u8 8) u72 72),Z161,Z161⟩,⟨Z1138,Z6995,Z1138,Z1138⟩,(R (R Z2035 u8 8) u38 38),(R u57 Z3112 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4786 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7324 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u101 Z2320 101),(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R Z720 u74 74),(R Z5120 u112 112),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1518,Z7537,Z1518,Z1518⟩,(R (R Z2619 u52 52) u59 59),Z3570⟩,⟨⟨Z922,(R (R Z6809 u21 21) u85 85),Z922,Z922⟩,⟨(R u128 Z1651 128),Z7733,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R Z2853 u103 103),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z6848,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,(R (R Z7837 u52 52) u116 116),Z1765,Z1765⟩,(R u128 Z2905 128)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4292,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,(R (R Z7078 u52 52) u116 116),Z1184,Z1184⟩,(R u10 Z2137 10),(R Z3182 u64 64)⟩,⟨⟨Z640,(R (R Z4811 u8 8) u72 72),Z640,Z640⟩,⟨(R u27 Z1401 27),Z7386,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u111 Z2427 111),Z3380⟩,⟨⟨Z764,Z5431,Z764,Z764⟩,⟨Z1546,(R (R Z7586 u21 21) u85 85),Z1546,Z1546⟩,(R Z2748 u85 85),Z3635⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3886,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1018,Z6917,Z1018,Z1018⟩,(R u108 Z1849 108),(R u57 Z2947 57)⟩,⟨⟨(R Z322 u8 8),Z4684,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1214,(R (R Z7114 u52 52) u116 116),Z1214,Z1214⟩,(R u111 Z2214 111),Z3203⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7447,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u121 Z2519 121),Z3443⟩,⟨⟨(R Z801 u8 8),(R (R Z6727 u52 52) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1586 91),(R (R Z7621 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2790,Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4016 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,Z6956,Z1110,Z1110⟩,(R u101 Z1903 101),(R u121 Z2980 121)⟩,⟨⟨(R u10 Z475 10),(R (R Z4762 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1251 u72 72),Z7170,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2276,(R u128 Z3292 128)⟩,⟨⟨Z699,(R (R Z4898 u8 8) u72 72),Z699,Z699⟩,⟨Z1506,(R (R Z7495 u21 21) u85 85),Z1506,Z1506⟩,Z2586,Z3510⟩,⟨⟨Z885,Z6783,Z885,Z885⟩,⟨Z1635,Z7676,Z1635,Z1635⟩,Z2824,Z3776⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4112,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1143 u85 85),(R (R Z7005 u52 52) u116 116),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R (R (R Z2060 u72 72) u102 102) u103 103),(R u121 Z3132 121)⟩,⟨⟨(R u10 Z567 10),(R (R Z4790 u8 8) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1371 27),Z7333,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2336,Z3319⟩,⟨⟨Z724,(R Z5131 u112 112),Z724,Z724⟩,⟨Z1524,Z7555,Z1524,Z1524⟩,(R (R Z2642 u116 116) u123 123),Z3578⟩,⟨⟨Z928,(R (R Z6815 u21 21) u85 85),Z928,Z928⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7746,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2858 u103 103),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,Z6826,Z933,Z933⟩,⟨Z1712,Z7766,Z1712,Z1712⟩,Z2875⟩,⟨⟨Z187,Z4136,Z187,Z187⟩,⟨Z1154,Z7024,Z1154,Z1154⟩,(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨⟨(R Z590 u44 44),(R (R Z4797 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1387 91),Z7353,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2351 u38 38),Z3341⟩,⟨⟨Z738,Z5162,Z738,Z738⟩,⟨Z1530,(R (R Z7568 u21 21) u85 85),Z1530,Z1530⟩,(R u37 Z2703 37),Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,(R (R Z6870 u52 52) u116 116),Z985,Z985⟩,(R Z1812 u103 103),(R u57 Z2924 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4368,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z7093,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2155 108),Z3192⟩,⟨⟨Z656,(R (R Z4828 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1422 91),(R (R Z7407 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u111 (R Z2434 u103 103) 111),Z3388⟩,⟨⟨Z777,Z5462,Z777,Z777⟩,⟨(R u27 Z1559 27),(R (R Z7595 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2766,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3986 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z6930,Z1032,Z1032⟩,(R u108 Z1862 108),(R u57 Z2952 57)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4751 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1227 u8 8),(R (R Z7133 u52 52) u116 116),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u108 Z2258 108),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z681,(R (R Z4862 u8 8) u72 72),Z681,Z681⟩,⟨(R (R Z1494 u85 85) u89 89),Z7466,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2547,Z3469⟩,⟨⟨Z815,Z6739,Z815,Z815⟩,⟨(R u91 Z1597 91),Z7640,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2802 u102 102),Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4032 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),Z1115,Z1115⟩,(R u37 Z1970 37),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z512,(R (R Z4767 u8 8) u72 72),Z512,Z512⟩,⟨(R u10 Z1324 10),Z7308,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u111 (R u101 Z2304 101) 111),(R u128 Z3301 128)⟩,⟨⟨Z707,Z5091,Z707,Z707⟩,⟨Z1511,Z7506,Z1511,Z1511⟩,(R Z2591 u116 116),Z3545⟩,⟨⟨Z904,Z6795,Z904,Z904⟩,⟨Z1643,Z7695,Z1643,Z1643⟩,Z2834,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z6833,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1735 u38 38),Z7785,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2889⟩,⟨⟨Z191,Z4160,Z191,Z191⟩,⟨Z1168,Z7034,Z1168,Z1168⟩,(R u121 Z2109 121),Z3155⟩,⟨⟨Z608,(R (R Z4803 u8 8) u72 72),Z608,Z608⟩,⟨Z1394,Z7362,Z1394,Z1394⟩,Z2365,Z3355⟩,⟨⟨Z753,Z5181,Z753,Z753⟩,⟨Z1537,(R (R Z7575 u21 21) u85 85),Z1537,Z1537⟩,(R u37 Z2714 37),Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,(R (R Z6879 u52 52) u116 116),Z1001,Z1001⟩,Z1818,(R u121 Z2932 121)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4428,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1201,(R (R Z7098 u21 21) u85 85),Z1201,Z1201⟩,Z2170,(R u128 Z3196 128)⟩,⟨⟨Z669,(R (R Z4840 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1426 91),(R (R Z7421 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3415⟩,⟨⟨Z787,Z5587,Z787,Z787⟩,⟨(R u27 Z1566 27),(R (R Z7603 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2776 u38 38),Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3998 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1040 u116 116),Z6940,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u37 Z1881 37),(R u121 Z2973 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4755 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1232,Z7143,Z1232,Z1232⟩,(R u108 Z2265 108),(R u128 Z3241 128)⟩,⟨⟨Z685,(R (R (R Z4869 u8 8) u72 72) u112 112),Z685,Z685⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7484 u52 52) u116 116),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R Z2564 u52 52),Z3483⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z6746,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1620,Z7649,Z1620,Z1620⟩,Z2806,Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4040 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,Z6979,Z1135,Z1135⟩,Z2028,(R u128 (R u108 Z3097 108) 128)⟩,⟨⟨(R u91 Z544 91),(R (R Z4781 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7321 u21 21) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u111 (R u101 Z2313 101) 111),(R u128 (R Z3311 u112 112) 128)⟩,⟨⟨Z717,Z5100,Z717,Z717⟩,⟨Z1515,Z7519,Z1515,Z1515⟩,Z2613,Z3551⟩,⟨⟨Z911,(R (R Z6802 u52 52) u116 116),Z911,Z911⟩,⟨(R u128 Z1648 128),(R (R Z7719 u52 52) u116 116),(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2843,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z6842,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1761 u102 102),(R (R Z7804 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u128 Z2899 128)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4200,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,(R (R Z7064 u52 52) u116 116),Z1181,Z1181⟩,(R u10 Z2126 10),(R Z3179 u64 64)⟩,⟨⟨(R Z612 u74 74),(R (R Z4807 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1398 27),Z7375,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2379 u102 102) u112 112),Z3375⟩,⟨⟨Z758,Z5199,Z758,Z758⟩,⟨Z1543,(R (R Z7582 u21 21) u85 85),Z1543,Z1543⟩,(R u101 Z2734 101),Z3620⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3882,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1013 u52 52),(R (R Z6897 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1831,(R u121 Z2942 121)⟩,⟨⟨Z300,Z4472,Z300,Z300⟩,⟨Z1208,(R (R Z7105 u21 21) u85 85),Z1208,Z1208⟩,(R u108 Z2198 108),(R u128 Z3200 128)⟩,⟨⟨Z673,(R (R Z4846 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1430 91),Z7438,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u57 Z2503 57),Z3434⟩,⟨⟨Z796,(R (R Z6718 u21 21) u85 85),Z796,Z796⟩,⟨(R u91 Z1580 91),(R (R Z7610 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2780,Z3691⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4006 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,Z6947,Z1107,Z1107⟩,(R u101 Z1899 101),(R u121 Z2977 121)⟩,⟨⟨(R u10 Z460 10),(R (R Z4759 u8 8) u72 72),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1248 u72 72),Z7161,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R (R u108 Z2272 108) u112 112),(R u111 Z3251 111)⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1503,(R (R Z7491 u21 21) u85 85),Z1503,Z1503⟩,Z2577,Z3495⟩,⟨⟨(R u65 Z859 65),Z6769,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1631 u64 64),(R (R Z7663 u52 52) u116 116),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2813,Z3762⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4068,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1139,(R (R Z6997 u52 52) u116 116),Z1139,Z1139⟩,(R (R Z2037 u8 8) u38 38),(R u57 Z3117 57)⟩,⟨⟨(R u91 Z557 91),(R (R Z4787 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u101 Z2322 101),(R u128 (R Z3315 u112 112) 128)⟩,⟨⟨Z721,Z5125,Z721,Z721⟩,⟨Z1519,(R (R Z7542 u52 52) u116 116),Z1519,Z1519⟩,Z2632,Z3572⟩,⟨⟨Z923,(R (R Z6810 u21 21) u85 85),Z923,Z923⟩,⟨(R u128 Z1652 128),(R (R Z7737 u52 52) u116 116),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R Z2855 u103 103),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),(R (R Z6852 u52 52) u116 116),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,(R (R Z7838 u52 52) u116 116),Z1787,Z1787⟩,(R Z2908 u116 116)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4320,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,Z7080,Z1193,Z1193⟩,(R u108 Z2144 108),(R Z3184 u64 64)⟩,⟨⟨Z642,(R (R Z4815 u8 8) u72 72),Z642,Z642⟩,⟨(R u27 Z1402 27),(R (R Z7392 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R u111 (R Z2429 u103 103) 111) u112 112),Z3382⟩,⟨⟨(R u111 Z765 111),Z5432,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1551,(R (R Z7589 u21 21) u85 85),Z1551,Z1551⟩,Z2753,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3976 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,Z6921,Z1021,Z1021⟩,Z1851,(R u57 Z2948 57)⟩,⟨⟨(R Z323 u8 8),(R (R Z4733 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1216,Z7115,Z1216,Z1216⟩,(R u108 Z2251 108),Z3204⟩,⟨⟨(R u10 Z677 10),(R (R Z4853 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1470 u25 25),(R (R Z7449 u52 52) u116 116),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u121 Z2525 121),Z3446⟩,⟨⟨(R Z803 u8 8),Z6732,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2792,Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4020 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R (R Z6959 u21 21) u85 85),Z1111,Z1111⟩,(R (R (R u101 Z1904 101) u102 102) u103 103),(R u121 Z2981 121)⟩,⟨⟨(R u10 Z480 10),(R (R Z4763 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1252 u72 72),Z7296,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u37 Z2281 37),(R u128 Z3294 128)⟩,⟨⟨Z700,(R (R Z4901 u8 8) u72 72),Z700,Z700⟩,⟨Z1507,(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),Z1507,Z1507⟩,Z2587,Z3512⟩,⟨⟨Z894,Z6785,Z894,Z894⟩,⟨(R u128 Z1636 128),(R (R Z7682 u52 52) u116 116),(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2827,Z3778⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4124,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1144 u85 85),Z7006,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u112 112),(R u121 Z3136 121)⟩,⟨⟨Z570,(R (R (R Z4792 u8 8) u72 72) u112 112),Z570,Z570⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7339 u52 52) u116 116),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2341,Z3322⟩,⟨⟨Z726,Z5132,Z726,Z726⟩,⟨Z1526,(R (R Z7561 u52 52) u116 116),Z1526,Z1526⟩,(R (R Z2644 u116 116) u123 123),Z3579⟩,⟨⟨Z929,(R (R Z6816 u21 21) u85 85),Z929,Z929⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7755 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2859,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,Z6827,Z934,Z934⟩,⟨Z1726,Z7770,Z1726,Z1726⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z188 u72 72),Z4140,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1156,Z7025,Z1156,Z1156⟩,(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨⟨Z596,(R (R Z4800 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1388 91),(R (R Z7358 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2353 u38 38),Z3351⟩,⟨⟨(R Z747 u47 47),Z5163,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1534,(R (R Z7570 u21 21) u85 85),Z1534,Z1534⟩,(R u37 Z2706 37),Z3599⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z6871,Z989,Z989⟩,(R Z1813 u103 103),(R u57 Z2926 57)⟩,⟨⟨(R Z272 u38 38),Z4388,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1198 u85 85),(R (R Z7095 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2157 108),Z3193⟩,⟨⟨Z665,(R (R Z4834 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1423 91),(R (R Z7415 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2450,Z3390⟩,⟨⟨Z778,(R Z5474 u112 112),Z778,Z778⟩,⟨(R u27 Z1560 27),(R (R Z7599 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2768,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3988 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u116 116),(R (R Z6933 u21 21) u85 85),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z1867 u116 116),(R u57 Z2953 57)⟩,⟨⟨(R Z352 u103 103),(R (R Z4752 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1228,Z7134,Z1228,Z1228⟩,(R u108 Z2259 108),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u10 Z682 10),(R (R Z4864 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7475 u52 52) u116 116),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2558,Z3470⟩,⟨⟨(R Z824 u72 72),Z6742,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1598 91),Z7644,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2803 u102 102),Z3743⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4034 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1132,(R (R Z6969 u21 21) u85 85),Z1132,Z1132⟩,(R u37 Z1971 37),(R (R (R Z3074 u52 52) u59 59) u64 64)⟩,⟨⟨(R u27 Z518 27),(R (R Z4768 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1329 u25 25),Z7310,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u101 Z2307 101),(R u128 Z3303 128)⟩,⟨⟨Z711,Z5093,Z711,Z711⟩,⟨Z1512,Z7509,Z1512,Z1512⟩,Z2592,Z3546⟩,⟨⟨Z905,Z6796,Z905,Z905⟩,⟨Z1644,(R (R Z7701 u52 52) u116 116),Z1644,Z1644⟩,Z2837,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3839,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z945 27),(R (R Z6835 u52 52) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1737 u38 38),(R (R Z7791 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u128 Z2893 128)⟩,⟨⟨(R Z192 u72 72),Z4168,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1170 u21 21),Z7054,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2112,Z3158⟩,⟨⟨(R u108 Z609 108),(R (R Z4804 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1395 27),(R (R Z7366 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2374,Z3359⟩,⟨⟨(R u111 Z754 111),Z5182,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1538,(R (R Z7576 u21 21) u85 85),Z1538,Z1538⟩,(R Z2722 u21 21),Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,Z6885,Z1003,Z1003⟩,Z1819,(R u121 Z2933 121)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4448,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1202,(R (R Z7099 u21 21) u85 85),Z1202,Z1202⟩,(R (R (R Z2193 u44 44) u47 47) u59 59),(R u128 Z3197 128)⟩,⟨⟨Z670,(R (R (R Z4842 u8 8) u72 72) u112 112),Z670,Z670⟩,⟨(R u91 Z1427 91),Z7424,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2461 u44 44) u64 64),Z3417⟩,⟨⟨Z789,Z5606,Z789,Z789⟩,⟨(R u27 Z1570 27),(R (R Z7606 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2777 u38 38),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4000 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u116 116),(R (R Z6942 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u37 Z1885 37),(R u121 Z2974 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4756 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1234,(R (R Z7148 u52 52) u116 116),Z1234,Z1234⟩,(R u108 Z2269 108),(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨Z686,(R (R Z4870 u8 8) u72 72),Z686,Z686⟩,⟨Z1500,Z7486,Z1500,Z1500⟩,(R Z2567 u52 52),Z3486⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z6765,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R Z1628 u64 64),Z7650,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2807,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4042 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,Z6986,Z1136,Z1136⟩,(R (R Z2033 u8 8) u38 38),Z3105⟩,⟨⟨(R u91 Z546 91),(R (R Z4784 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1355 u89 89),(R (R Z7322 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u111 (R u101 Z2316 101) 111),(R u128 Z3312 128)⟩,⟨⟨(R Z718 u74 74),Z5115,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1516,(R (R Z7527 u52 52) u116 116),Z1516,Z1516⟩,(R (R Z2616 u52 52) u59 59),Z3564⟩,⟨⟨Z916,(R (R Z6806 u21 21) u85 85),Z916,Z916⟩,⟨Z1649,(R (R Z7727 u52 52) u116 116),Z1649,Z1649⟩,Z2845,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),(R (R Z6844 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,(R (R Z7812 u52 52) u116 116),Z1762,Z1762⟩,(R u128 Z2900 128)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4256,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,Z7065,Z1182,Z1182⟩,Z2134,(R Z3180 u64 64)⟩,⟨⟨Z618,(R (R Z4809 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1399 27),(R (R Z7384 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2380 u102 102),Z3376⟩,⟨⟨(R u111 Z759 111),Z5282,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1544,(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),Z1544,Z1544⟩,(R u101 Z2738 101),Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1014 u52 52),Z6898,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u108 Z1846 108),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z317,Z4532,Z317,Z317⟩,⟨Z1210,Z7108,Z1210,Z1210⟩,(R u111 (R u108 Z2201 108) 111),Z3201⟩,⟨⟨Z674,(R (R Z4847 u8 8) u72 72),Z674,Z674⟩,⟨Z1446,Z7441,Z1446,Z1446⟩,(R u57 Z2506 57),Z3437⟩,⟨⟨(R Z798 u8 8),Z6719,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1584 91),(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2781,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4008 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,Z6953,Z1108,Z1108⟩,(R u101 Z1901 101),(R u121 Z2978 121)⟩,⟨⟨(R u10 Z463 10),(R (R Z4760 u8 8) u72 72),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1249,(R (R Z7167 u52 52) u116 116),Z1249,Z1249⟩,(R (R u108 Z2274 108) u112 112),(R u111 Z3257 111)⟩,⟨⟨(R u10 Z690 10),(R (R Z4891 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1504,(R (R Z7492 u21 21) u85 85),Z1504,Z1504⟩,Z2584,Z3508⟩,⟨⟨(R u65 Z866 65),(R (R Z6775 u52 52) u116 116),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1632 u64 64),(R (R Z7674 u52 52) u116 116),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2815,Z3763⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4076,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1140,Z6998,Z1140,Z1140⟩,(R (R (R Z2058 u102 102) u103 103) u112 112),(R u57 Z3118 57)⟩,⟨⟨Z560,(R (R Z4788 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1363 27),(R (R Z7329 u21 21) u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2329,(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨(R Z722 u74 74),Z5127,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1520,(R (R Z7553 u52 52) u116 116),Z1520,Z1520⟩,Z2639,Z3575⟩,⟨⟨Z924,(R (R Z6812 u21 21) u85 85),Z924,Z924⟩,⟨Z1653,(R (R Z7744 u52 52) u116 116),Z1653,Z1653⟩,(R Z2856 u103 103),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z6854,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,(R (R Z7849 u52 52) u116 116),Z1788,Z1788⟩,(R u57 Z2915 57)⟩,⟨⟨Z247,Z4324,Z247,Z247⟩,⟨Z1194,Z7085,Z1194,Z1194⟩,(R u108 Z2145 108),(R u128 Z3186 128)⟩,⟨⟨Z643,(R (R Z4822 u8 8) u72 72),Z643,Z643⟩,⟨(R u27 Z1403 27),(R (R Z7393 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R u111 (R Z2430 u103 103) 111) u112 112),Z3384⟩,⟨⟨(R u111 Z768 111),Z5441,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1552,(R (R Z7591 u21 21) u85 85),Z1552,Z1552⟩,Z2754,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3978 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1026,Z6926,Z1026,Z1026⟩,(R u108 Z1853 108),(R u57 Z2949 57)⟩,⟨⟨(R Z324 u8 8),(R (R Z4735 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1219,Z7116,Z1219,Z1219⟩,(R u108 Z2252 108),Z3209⟩,⟨⟨(R u10 Z678 10),(R (R Z4855 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z7457 u52 52) u116 116),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R u121 Z2529 121),Z3449⟩,⟨⟨Z804,Z6734,Z804,Z804⟩,⟨(R u91 Z1591 91),(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2794,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,(R (R Z6960 u21 21) u85 85),Z1112,Z1112⟩,(R u37 Z1959 37),(R u121 Z2982 121)⟩,⟨⟨(R u10 Z481 10),(R (R Z4764 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1253 u72 72),Z7301,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u37 Z2284 37),(R u128 Z3295 128)⟩,⟨⟨Z701,Z4977,Z701,Z701⟩,⟨Z1508,(R (R Z7498 u21 21) u85 85),Z1508,Z1508⟩,(R Z2588 u116 116),Z3514⟩,⟨⟨Z896,(R (R Z6789 u52 52) u116 116),Z896,Z896⟩,⟨Z1640,(R (R Z7683 u52 52) u116 116),Z1640,Z1640⟩,Z2829,Z3780⟩⟩,⟨⟨⟨Z175,Z4128,Z175,Z175⟩,⟨(R Z1145 u85 85),Z7007,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R (R (R Z2062 u72 72) u103 103) u112 112),(R u121 Z3137 121)⟩,⟨⟨(R u10 Z576 10),(R (R Z4793 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1379 91),Z7340,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2342,Z3327⟩,⟨⟨Z729,Z5136,Z729,Z729⟩,⟨Z1527,(R (R Z7562 u52 52) u116 116),Z1527,Z1527⟩,(R (R Z2645 u116 116) u123 123),Z3589⟩,⟨⟨Z930,Z6819,Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7756,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2862,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,Z6829,Z935,Z935⟩,⟨(R Z1733 u38 38),(R (R Z7772 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u128 Z2887 128)⟩,⟨⟨(R Z189 u72 72),Z4148,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1158,(R (R Z7031 u52 52) u116 116),Z1158,Z1158⟩,(R u121 Z2102 121),(R u121 Z3149 121)⟩,⟨⟨(R u108 Z598 108),(R (R Z4801 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1390 91),Z7359,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2354 u38 38),Z3352⟩,⟨⟨Z751,(R Z5176 u112 112),Z751,Z751⟩,⟨Z1535,(R (R Z7572 u21 21) u85 85),Z1535,Z1535⟩,(R u37 Z2708 37),Z3602⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z6872,Z992,Z992⟩,(R Z1814 u103 103),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z290,(R Z4396 u112 112),Z290,Z290⟩,⟨Z1199,(R (R Z7096 u21 21) u85 85),Z1199,Z1199⟩,Z2160,Z3194⟩,⟨⟨Z666,(R (R Z4836 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1424 91),(R (R Z7417 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3412⟩,⟨⟨Z781,Z5479,Z781,Z781⟩,⟨(R u27 Z1564 27),(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2771,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3992 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u116 116),Z6935,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u37 Z1879 37),(R u57 Z2954 57)⟩,⟨⟨Z406,(R (R Z4753 u8 8) u72 72),Z406,Z406⟩,⟨Z1229,(R (R Z7141 u52 52) u116 116),Z1229,Z1229⟩,(R u108 Z2263 108),(R u128 Z3239 128)⟩,⟨⟨(R u10 Z683 10),(R (R Z4866 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1496 u89 89),Z7477,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2560,Z3472⟩,⟨⟨(R (R Z825 u72 72) u112 112),(R (R Z6744 u52 52) u116 116),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1606,Z7646,Z1606,Z1606⟩,(R Z2804 u102 102),Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4036 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z6976,Z1133,Z1133⟩,(R u37 Z1974 37),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R u27 Z522 27),(R (R Z4769 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1344,(R (R Z7316 u52 52) u116 116),Z1344,Z1344⟩,(R u101 Z2310 101),(R u128 Z3305 128)⟩,⟨⟨Z712,(R Z5095 u112 112),Z712,Z712⟩,⟨Z1513,Z7510,Z1513,Z1513⟩,(R Z2593 u116 116),Z3547⟩,⟨⟨Z906,Z6798,Z906,Z906⟩,⟨Z1646,Z7703,Z1646,Z1646⟩,Z2839,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z951 27),Z6839,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1759 u102 102),(R (R Z7792 u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u128 Z2894 128)⟩,⟨⟨(R Z193 u72 72),Z4188,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1174 u21 21),(R (R Z7055 u21 21) u85 85),(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2117,Z3167⟩,⟨⟨(R u108 Z610 108),(R (R Z4805 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1396 27),Z7368,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2376 u102 102) u112 112),Z3372⟩,⟨⟨Z755,Z5190,Z755,Z755⟩,⟨Z1539,(R (R Z7578 u21 21) u85 85),Z1539,Z1539⟩,(R u101 Z2729 101),Z3616⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1006,Z6892,Z1006,Z1006⟩,Z1822,(R u121 Z2939 121)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4456,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1205,(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),Z1205,Z1205⟩,(R (R (R Z2195 u44 44) u47 47) u59 59),(R u128 Z3198 128)⟩,⟨⟨Z671,(R (R Z4843 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1428 91),(R (R Z7430 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u57 Z2490 57),Z3418⟩,⟨⟨Z790,Z5677,Z790,Z790⟩,⟨(R u27 Z1571 27),(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2778 u38 38),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4002 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z6944,Z1095,Z1095⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2975 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4757 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1240,(R (R Z7159 u52 52) u116 116),Z1240,Z1240⟩,(R (R u108 Z2270 108) u112 112),(R u128 Z3246 128)⟩,⟨⟨Z687,(R (R Z4874 u8 8) u72 72),Z687,Z687⟩,⟨Z1501,(R (R Z7489 u21 21) u85 85),Z1501,Z1501⟩,Z2573,Z3489⟩,⟨⟨Z830,(R (R Z6766 u21 21) u85 85),Z830,Z830⟩,⟨(R Z1629 u64 64),(R (R Z7656 u52 52) u116 116),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2810,Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4044 u8 8) u72 72),Z141,Z141⟩,⟨Z1137,(R (R Z6988 u52 52) u116 116),Z1137,Z1137⟩,(R (R Z2034 u8 8) u38 38),(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),(R (R Z4785 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7323 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u111 (R u101 Z2317 101) 111),(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨(R Z719 u74 74),Z5116,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1517,(R (R Z7535 u52 52) u116 116),Z1517,Z1517⟩,(R (R Z2618 u52 52) u59 59),Z3568⟩,⟨⟨Z920,(R (R Z6808 u21 21) u85 85),Z920,Z920⟩,⟨(R u128 Z1650 128),(R (R Z7728 u52 52) u116 116),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2850,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z6845,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1763 u102 102),(R (R Z7813 u52 52) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2901⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4264,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1183,Z7066,Z1183,Z1183⟩,(R u10 Z2135 10),(R Z3181 u64 64)⟩,⟨⟨Z621,(R (R Z4810 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1400 27),Z7385,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2381 u102 102) u112 112),Z3378⟩,⟨⟨(R u111 Z760 111),Z5354,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1545,(R (R Z7585 u21 21) u85 85),Z1545,Z1545⟩,(R u101 Z2740 101),Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,Z6899,Z1016,Z1016⟩,Z1848,Z2946⟩,⟨⟨(R Z321 u8 8),Z4544,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1212,Z7112,Z1212,Z1212⟩,(R u111 (R u108 Z2203 108) 111),Z3202⟩,⟨⟨Z675,(R (R Z4849 u8 8) u72 72),Z675,Z675⟩,⟨Z1447,Z7445,Z1447,Z1447⟩,(R u121 Z2516 121),Z3441⟩,⟨⟨(R Z799 u8 8),Z6722,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1585 91),(R (R Z7620 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2784,Z3696⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4012 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1109,(R (R Z6955 u52 52) u116 116),Z1109,Z1109⟩,(R u101 Z1902 101),(R u121 Z2979 121)⟩,⟨⟨(R u10 Z472 10),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1250 u72 72),(R (R Z7168 u52 52) u116 116),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R (R u108 Z2275 108) u112 112),(R u128 Z3291 128)⟩,⟨⟨Z691,(R (R Z4892 u8 8) u72 72),Z691,Z691⟩,⟨Z1505,(R (R Z7493 u21 21) u85 85),Z1505,Z1505⟩,Z2585,Z3509⟩,⟨⟨Z883,Z6777,Z883,Z883⟩,⟨Z1634,Z7675,Z1634,Z1634⟩,Z2819,Z3775⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4080,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1141,Z7001,Z1141,Z1141⟩,(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),(R u57 Z3123 57)⟩,⟨⟨Z565,(R (R Z4789 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1364 27),(R (R Z7330 u21 21) u85 85),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2332,Z3317⟩,⟨⟨(R Z723 u74 74),Z5129,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1521,Z7554,Z1521,Z1521⟩,(R (R Z2641 u116 116) u123 123),Z3577⟩,⟨⟨Z927,(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),Z927,Z927⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7745,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2857 u103 103),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),(R (R Z6859 u52 52) u116 116),(R u91 Z979 91),(R u91 Z979 91)⟩,Z1791,(R u57 Z2916 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4348,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1195 u85 85),Z7086,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2148,(R u128 Z3187 128)⟩,⟨⟨Z647,(R (R Z4826 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1404 27),Z7395,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R u111 (R Z2432 u103 103) 111) u112 112),Z3385⟩,⟨⟨(R u111 Z770 111),Z5443,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2755,Z3641⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z3980 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1027,(R (R Z6928 u52 52) u116 116),Z1027,Z1027⟩,(R u108 Z1855 108),(R u57 Z2950 57)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4741 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1224 u8 8),(R (R Z7124 u52 52) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u108 Z2253 108),Z3211⟩,⟨⟨Z679,(R (R Z4856 u8 8) u72 72),Z679,Z679⟩,⟨Z1483,Z7459,Z1483,Z1483⟩,Z2537,Z3463⟩,⟨⟨Z806,(R (R Z6735 u21 21) u85 85),Z806,Z806⟩,⟨(R u91 Z1592 91),(R (R Z7630 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2797,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,(R (R Z6962 u21 21) u85 85),Z1113,Z1113⟩,(R u37 Z1961 37),Z2998⟩,⟨⟨(R u10 Z484 10),(R (R Z4765 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1307,(R (R Z7303 u52 52) u116 116),Z1307,Z1307⟩,(R u37 Z2285 37),(R u128 Z3297 128)⟩,⟨⟨Z705,Z5089,Z705,Z705⟩,⟨Z1509,(R (R Z7499 u21 21) u85 85),Z1509,Z1509⟩,(R Z2589 u116 116),Z3539⟩,⟨⟨Z898,(R (R Z6793 u21 21) u85 85),Z898,Z898⟩,⟨(R u128 Z1641 128),Z7688,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2830,Z3783⟩⟩,⟨⟨⟨Z182,Z4130,Z182,Z182⟩,⟨Z1147,(R (R Z7012 u52 52) u116 116),Z1147,Z1147⟩,(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨⟨(R u10 Z579 10),(R (R Z4795 u8 8) u72 72),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1380 91),Z7341,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2345,Z3337⟩,⟨⟨Z732,Z5146,Z732,Z732⟩,⟨Z1528,Z7564,Z1528,Z1528⟩,(R Z2646 u123 123),Z3591⟩,⟨⟨Z931,Z6823,Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7763 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2863,Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24767 ok24767)
