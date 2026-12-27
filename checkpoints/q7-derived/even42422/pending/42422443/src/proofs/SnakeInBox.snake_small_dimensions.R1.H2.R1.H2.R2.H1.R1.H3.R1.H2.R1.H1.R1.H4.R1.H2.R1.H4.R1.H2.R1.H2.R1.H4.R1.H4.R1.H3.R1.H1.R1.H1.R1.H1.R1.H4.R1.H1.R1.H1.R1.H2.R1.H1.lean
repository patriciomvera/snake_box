import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s30630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358772929) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 1008913531397734458) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197728433) (lf 1116994973712973882) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274597) (lf 9445453618654073847820) (lf 7047274597) (lf 7047274597))) (node (node (lf 918828892453707908) (lf 3244331) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693858444) (lf 92369446043676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 9298240002412830916708) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856897071) (lf 7674584206371291693076) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 828750302635278484) (lf 3260781) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 134702322458773) (lf 138550948364346) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794259) (lf 11006828580) (lf 1794259) (lf 1794259)) (node (lf 8389599349) (lf 8191291207615796346916) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326799) (lf 783709902542848024) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187757) (lf 9150539907251877609496) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313297) (lf 936825693675814920) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768221) (lf 129757136912476) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 1026937276360065108) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 1144046258291196016) (lf 1728707) (lf 1728707)) (node (lf 7584161833) (lf 140746884644876) (lf 7584161833) (lf 7584161833))) (node (node (lf 1220755) (lf 3408183) (lf 1220755) (lf 1220755)) (node (lf 91277957943850287122137102) (lf 105563719991326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820693) (lf 135803645329416) (lf 6241820693) (lf 6241820693)) (node (lf 62129856913489) (lf 8191345242015231868948) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888187405) (lf 3375481) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466535) (lf 131956428636256) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 12013387818) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547829) (lf 999913472794427434) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528777241) (lf 1134992876326379548) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971869) (lf 837764099160358940) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345375905) (lf 10737680392) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445872513900345131196) (lf 8560289163674697580624) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074117765) (lf 3211535) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826474012186542088) (lf 1117015865977405536) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7047094281) (lf 8855392024062220468288) (lf 7047094281) (lf 7047094281)) (node (lf 1117024664621449384) (lf 90169483231246) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 99516339658901) (lf 3195211) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124835161333678120) (lf 139649252048936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1108007568553853078) (lf 720654013691068430) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507057856721) (lf 120957017227296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10537312397) (lf 3441023) (lf 10537312397) (lf 10537312397)) (node (lf 8120639529) (lf 774704908015468568) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 16577691740) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956185273) (lf 8117504237917893689392) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863938201) (lf 98967589773364) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341855) (lf 7822176178857304195102) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520101) (lf 12616957960) (lf 59930162520101) (lf 59930162520101)) (lf 2105473))) (node (node (node (lf 2751537159) (lf 3244321) (lf 2751537159) (lf 2751537159)) (node (lf 10994736874783047434250) (lf 1135043458626453624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906513101) (lf 9298167936022699835476) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639781) (lf 120955809267726) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429659287) (lf 3277151) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 126455514972206) (lf 483379) (lf 483379)) (node (lf 8120868889) (lf 12013699092) (lf 8120868889) (lf 8120868889)) (node (lf 2023669) (lf 936838887815594020) (lf 2023669) (lf 2023669))) (node (node (lf 8117414157133615890572) (lf 12885450816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16845873339) (lf 954857689203769368) (lf 16845873339) (lf 16845873339)) (node (lf 1144037465621446814) (lf 108863664537670) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114816731) (lf 990895279497248828) (lf 17114816731) (lf 17114816731))) (node (node (lf 1017911383462019235) (lf 1080971124630487086) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862567473) (lf 8412670153098246389800) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260004) (lf 1153035862406725640) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926889394241)))) (node (node (node (node (lf 90119) (lf 141304224686305) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 954870336271843392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197630113) (lf 1135012670757371968) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454243881) (lf 76973196263436) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9961593105863866925062) (lf 3440943) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 102265050841116) (lf 1433647) (lf 1433647)) (node (lf 131956429430988) (lf 9372063014101892137072) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438291503) (lf 8560136008302017871892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101165808427158) (lf 3211631) (lf 101165808427158) (lf 101165808427158)) (node (lf 9002839869819446395028) (lf 131954281152576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057749) (lf 98417297440804) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566565) (lf 999895880608120874) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819095695) (lf 963877532842246168) (lf 12819095695) (lf 12819095695)) (node (lf 139100906021045) (lf 8855401009271242670104) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 1152998479010824200) (lf 6510223393) (lf 6510223393)) (node (lf 139105067049149) (lf 129757271130206) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 1144030866671910996) (lf 15503515783) (lf 15503515783)) (node (lf 126458200121538) (lf 8486529190285791756334) (lf 126458200121538) (lf 126458200121538)) (node (lf 136905372803303) (lf 8191345237617185357836) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1220629) (lf 3359035) (lf 1220629) (lf 1220629)) (node (lf 104465417232550) (lf 136350046027806) (lf 104465417232550) (lf 104465417232550)) (node (lf 120960574963860) (lf 135805256138760) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129856716849) (lf 6936714450018637217824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51129505521677) (lf 3473785) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023615) (lf 126459138850916) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 135801498091568) (lf 139103322218653) (lf 139103322218653)) (node (lf 1040503) (lf 1153049056546455594) (lf 1040503) (lf 1040503))) (node (node (lf 10625756950164884652056) (lf 878304193193394216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 1080958479038808092) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9445746397716005126304) (lf 792723697592205320) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445872510601273245884) (lf 9445732885811436437596) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1006706695) (lf 3326223) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289447) (lf 1035953271707844708) (lf 128104984289447) (lf 128104984289447)) (node (lf 745539) (lf 9150593972437638709312) (lf 745539) (lf 745539)) (node (lf 7449960491) (lf 936826793187688462) (lf 7449960491) (lf 7449960491))) (node (node (lf 117110136316053) (lf 3178833) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 12886310976) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885333) (lf 98415820488718) (lf 8120885333) (lf 8120885333)) (node (lf 132507057660081) (lf 10738319392) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832345229) (lf 3309953) (lf 14832345229) (lf 14832345229)) (node (lf 12416622745) (lf 7822122132363240767512) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 15570722920) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1121531563521933496) (lf 990888682427482160) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1008894837821505688) (lf 123158389948512) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114341567) (lf 783720904437121064) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 103361475477512) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023841345))) (node (node (node (lf 122891) (lf 3391779) (lf 122891) (lf 122891)) (node (lf 103915728511141) (lf 92369177608216) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480269) (lf 9372081013107238862932) (lf 15906480269) (lf 15906480269)) (node (lf 132507057823917) (lf 9530359822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429708439) (lf 3514795) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 139649654702126) (lf 1466531) (lf 1466531)) (node (lf 991257) (lf 12013797408) (lf 991257) (lf 991257)) (node (lf 2007219) (lf 8191147092427720228900) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121423) (lf 14362894422) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026781) (lf 1135001674298916888) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051153) (lf 1044957171353976926) (lf 53332690051153) (lf 53332690051153)) (node (lf 9372081034554964132026) (lf 127556637229126) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10773348921001831055364) (lf 878304193998700596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 96716463925156082222497824) (lf 8855473075661373751336) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108203214782563847118798886) (lf 122053173428232) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 70926084087873)))) (node (node (node (node (lf 155659) (lf 141303956250817) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 1117009267364134996) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66528037642341) (lf 846753703142064140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10604372102) (lf 3326257) (lf 10604372102) (lf 10604372102)) (node (lf 61027123601455) (lf 123155772080156) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698586323) (lf 98417296834568) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332567638062) (lf 122055723565076) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14698143901) (lf 3342703) (lf 14698143901) (lf 14698143901)) (node (lf 516135) (lf 123159530176596) (lf 516135) (lf 516135)) (node (lf 12839492374438441861204) (lf 1466410) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980582645) (lf 14764703786) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365592719) (lf 1116999920173121560) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138605) (lf 9372026936926361485336) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490653) (lf 9529573384) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224653533) (lf 15570157672) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1089541) (lf 3293449) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 1080981571400237142) (lf 26940786663433) (lf 26940786663433)) (node (lf 663623) (lf 9298239972726016966702) (lf 663623) (lf 663623)) (node (lf 132506789388457) (lf 1152998479011627020) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83417800140907063963435012) (lf 3326269) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465350049934) (lf 98967321215016) (lf 104465350049934) (lf 104465350049934)) (node (lf 1761367) (lf 12013633548) (lf 1761367) (lf 1761367)) (node (lf 70926084186193) (lf 7305703374689027883040) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 51131384569877) (lf 3375485) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 103366106398780) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023655) (lf 114361021104176) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516209176) (lf 1008913530189774888) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 96760244813832) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634616894) (lf 1044957166723465310) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 2617368583) (lf 2617368583)) (node (lf 128105521225897) (lf 1144039662764933220) (lf 128105521225897) (lf 128105521225897)) (node (lf 1679555) (lf 9298239982621621616704) (lf 1679555) (lf 1679555)) (node (lf 1941613) (lf 96766553096206) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 3178845) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607917) (lf 16107536496) (lf 132504104607917) (lf 132504104607917)) (node (lf 991319) (lf 9529876494) (lf 991319) (lf 991319)) (node (lf 141303419117745) (lf 8191291205416773091360) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 121506840682645) (lf 13087506460) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 9150287705672744402968) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 16577822828) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615675) (lf 114361826410556) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008911880453062808) (lf 131954482970736) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819226783) (lf 1035922483570327592) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 14898937864) (lf 130307497681061) (lf 130307497681061)) (lf 70927023743073))) (node (node (node (lf 147335430619140) (lf 3309861) (lf 147335430619140) (lf 147335430619140)) (node (lf 130304812916909) (lf 105563317338136) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 9150666047623862812768) (lf 6375989319) (lf 6375989319)) (node (lf 139104127393965) (lf 9445777878926756741134) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 18143619768329) (lf 3539301) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661720085) (lf 123157382692916) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087635) (lf 936847139521822752) (lf 6376087635) (lf 6376087635)) (node (lf 2056419) (lf 114360215797796) (lf 2056419) (lf 2056419))) (node (node (lf 10551960982613844549654) (lf 15436636262) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 68723570860061) (lf 8264925054926368129048) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 135805256188008) (lf 8657838175) (lf 8657838175)) (node (lf 70926889492573) (lf 120960238452816) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 99517413499043) (lf 1008913530995081268) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268019740704) (lf 1116988376643207214) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1108013067185963206) (lf 6051171644292049518604) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 141304359002361)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9482770506747171700928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 1144021520621748288) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 1035953270164340836) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 122055186694156) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1204243) (lf 3473717) (lf 1204243) (lf 1204243)) (node (lf 61027123585067) (lf 139648446742556) (lf 61027123585067) (lf 61027123585067)) (node (lf 8043744303020015894674) (lf 974856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084202605) (lf 140747421515796) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 119859250970780) (lf 3424627) (lf 119859250970780) (lf 119859250970780)) (node (lf 1515687) (lf 139652204838996) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 114357195898922) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549861) (lf 901162) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793629) (lf 810733699330375708) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472877) (lf 7084306414808068325404) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490593) (lf 9932275720) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104664527037) (lf 17180917870) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 1026943873429831776) (lf 57727112224777) (lf 57727112224777)) (node (lf 581641) (lf 8855301948771138011194) (lf 581641) (lf 581641)) (node (lf 9150666052579048063144) (lf 87970459942926) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83418980840616371656237060) (lf 3440961) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62126769446959) (lf 126455112319016) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976533143) (lf 1044933529236733964) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084153393) (lf 8560136014899087638560) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10805813397) (lf 3539325) (lf 10805813397) (lf 10805813397)) (node (lf 8120639541) (lf 139654083887216) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 13960110160) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 113643749955258445950943288) (lf 129754184122416) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 106113677910169) (lf 1116999921246863400) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 9150593952646429409308) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 127550328487944) (lf 15772442787) (lf 15772442787)) (node (lf 1153061709118619838) (lf 1153049056546504808) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468516) (lf 1117024662070427760) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925315) (lf 9372081002112122585152) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517284) (lf 792711607125147662) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1237015) (lf 3293533) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880044) (lf 98967723868206) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120967253) (lf 1044933529370951694) (lf 8120967253) (lf 8120967253)) (node (lf 9445818463007429755056) (lf 990879886334459936) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 103914386137229) (lf 11677491246) (lf 103914386137229) (lf 103914386137229)) (node (lf 1531963) (lf 783720903363379224) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 17181892736) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599019) (lf 129754989428796) (lf 16980599019) (lf 16980599019))) (node (node (lf 6644129827) (lf 878307492130979886) (lf 6644129827) (lf 6644129827)) (node (lf 1581121) (lf 8412499016312405999656) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611234) (lf 17180917768) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70926889590881))) (node (node (node (lf 94568470126724) (lf 3457321) (lf 94568470126724) (lf 94568470126724)) (node (lf 130303739076749) (lf 131951596797976) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 9372063005305799114848) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368015970476) (lf 8707583860102396117012) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1677893641) (lf 3457383) (lf 1677893641) (lf 1677893641)) (node (lf 103916265447589) (lf 116560715481146) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810651) (lf 135800424349728) (lf 1810651) (lf 1810651)) (node (lf 1859763) (lf 129753378816036) (lf 1859763) (lf 1859763))) (node (node (lf 12819112095) (lf 16644595832) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810909) (lf 7896161310237346398232) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329633) (lf 1153051258992459884) (lf 70925010329633) (lf 70925010329633)) (node (lf 68726792364093) (lf 13959544912) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125905692598437) (lf 1135014320561684532) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 1116991675178090548) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108012517094375590) (lf 7674512144379207122956) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 141304358969569))))) (node (node (node (node (node (lf 155653) (lf 141304224751857) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 1080971125435793466) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728417) (lf 1135009372222488634) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273498665) (lf 6936714439023520940044) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3260715) (lf 1171471) (lf 1171471)) (node (lf 1062952877965025420) (lf 11544002588) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131956429430988) (lf 9150666050922397696102) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826572574767) (lf 9932455956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87971199107220) (lf 3309933) (lf 87971199107220) (lf 87971199107220)) (node (lf 6936804533563976614036) (lf 116561118134336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056411) (lf 16577232932) (lf 2056411) (lf 2056411)) (node (lf 8121131109) (lf 999889284612472868) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365609119) (lf 878307490654584856) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187741) (lf 9298113859841822457880) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555735073) (lf 999876089398525960) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224768189) (lf 14764851292) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1080980471888609364) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 1135043457082949752) (lf 1859779) (lf 1859779)) (node (lf 8121032745) (lf 7674737324360576057356) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161191059) (lf 3424567) (lf 14161191059) (lf 14161191059)) (node (lf 97318524477583) (lf 117658348077086) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785941) (lf 120958292295688) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856913457) (lf 8560280123490093989908) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 33537319477269) (lf 3408249) (lf 33537319477269) (lf 33537319477269)) (node (lf 1466519) (lf 136354475212896) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 12013928496) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443416757) (lf 1153035862406725674) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293661) (lf 107213927809064) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905906333) (lf 864785696924631068) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564942032) (lf 936836688792256520) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345000124) (lf 9445732879214366670928) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826477860678565896) (lf 1135030264486920288) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 860169) (lf 9298113881832055013440) (lf 860169) (lf 860169)) (node (lf 1925227) (lf 8191093037137563779086) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369155863667154984) (lf 11678351406) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9076798001593970114710) (lf 1112477078420455438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856689) (lf 122056528871456) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (node (lf 8120639513) (lf 6420169582758764707864) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 14899634270) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153058410315284712) (lf 8191291214212866113584) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123708011454621) (lf 107214464712756) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 8264898036627138740254) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971941) (lf 891816085010481160) (lf 59930430971941) (lf 59930430971941)) (lf 70927023841401))) (node (node (node (lf 2751668233) (lf 3277089) (lf 2751668233) (lf 2751668233)) (node (lf 10994736881380318601226) (lf 1144050657881211000) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14027432077) (lf 9150666041026793046100) (lf 14027432077) (lf 14027432077)) (node (lf 130307900350637) (lf 122055320911886) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10671546515) (lf 3293535) (lf 10671546515) (lf 10671546515)) (node (lf 417827) (lf 131953073193006) (lf 417827) (lf 417827)) (node (lf 991329) (lf 16577101844) (lf 991329) (lf 991329)) (node (lf 2056437) (lf 1062939679261016100) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 1126004373065261234) (lf 1008900884732313624) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915530088606) (lf 1044949474772582480) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816699) (lf 114362497499206) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 1116999921649516590) (lf 1351717) (lf 1351717)) (node (lf 70922862567457) (lf 8486529186987256873000) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008067021611172) (lf 120953661784072) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 70926621089889)))) (node (node (node (node (lf 155655) (lf 141304224686273) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 963877535526600768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7121298999747529801888) (lf 1144019870012129344) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032807) (lf 96766418878476) (lf 8121032807) (lf 8121032807))) (node (node (lf 9961593105864873598986) (lf 3178801) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189349391) (lf 105563585773596) (lf 26941189349391) (lf 26941189349391)) (node (lf 16107962577) (lf 9372081028500401651824) (lf 16107962577) (lf 16107962577)) (node (lf 110621361578709332567834702) (lf 108861583835156) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 101165808427156) (lf 3260783) (lf 101165808427156) (lf 101165808427156)) (node (lf 9002857884217955877012) (lf 136352327729216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332555767837) (lf 1153019921904435236) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566549) (lf 12616957994) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966579343) (lf 1008913529116033048) (lf 14966579343) (lf 14966579343)) (node (lf 103916399599773) (lf 9150548914451132366872) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838113) (lf 738668406630367240) (lf 8657838113) (lf 8657838113)) (node (lf 141304224719085) (lf 14899069022) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1008923977362178134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117661100425350) (lf 9150611976940543574062) (lf 117661100425350) (lf 117661100425350)) (node (lf 132506789404841) (lf 8560280119092047478796) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004497941) (lf 3440955) (lf 29139004497941) (lf 29139004497941)) (node (lf 96768768655502) (lf 139648580960286) (lf 96768768655502) (lf 96768768655502)) (node (lf 134154714497172) (lf 129754385448968) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084186217) (lf 90170691190816) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 51131384602653) (lf 3539321) (lf 51131384602653) (lf 51131384602653)) (node (lf 1368215) (lf 131956697071716) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 12617932860) (lf 139103053717661) (lf 139103053717661)) (node (lf 974951) (lf 140746079191082) (lf 974951) (lf 974951))) (node (node (lf 87046201075363972919820312) (lf 878307491728326696) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298023808194401632412) (lf 1116987276057837596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564843680) (lf 846766893925957640) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2089087) (lf 1044956067211837532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3178773) (lf 1543577607) (lf 1543577607)) (node (lf 101716705222821) (lf 1080989267981631588) (lf 101716705222821) (lf 101716705222821)) (node (lf 876611) (lf 9298167925027583557696) (lf 876611) (lf 876611)) (node (lf 15906726115) (lf 999877188910399502) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136348821) (lf 3211601) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849705) (lf 14228488276) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167513) (lf 78073311870990) (lf 5839167513) (lf 5839167513)) (node (lf 141303419314385) (lf 140748226822176) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14832607389) (lf 1597451) (lf 14832607389) (lf 14832607389)) (node (lf 16711622837) (lf 7895909108658213191704) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 15570231400) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315186360) (lf 999895881682239536) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8265006124671624773784) (lf 125357413204068) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 954857690277511208) (lf 12819325103) (lf 12819325103)) (node (lf 13134604255219359170596) (lf 13288128520) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 70927023808625))) (node (node (node (lf 352267) (lf 3195173) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 11543969816) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 9150593984532266614870) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091565) (lf 140747018862606) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642887) (lf 3375461) (lf 14429642887) (lf 14429642887)) (node (lf 1466515) (lf 102266661453876) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 10738393120) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 103365099356196) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165839) (lf 15033172035) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311931) (lf 1144008873553674264) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 122057804071006) (lf 70925010329693) (lf 70925010329693)) (node (lf 2072701) (lf 129755660517446) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927598900822020) (lf 878307492533633076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 96718788228421268288241712) (lf 9150620980841263448104) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108203214755541699262988326) (lf 1153043558988234760) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 116061638510497148659695712)))) (node (node (node (node (lf 286739) (lf 141303956119745) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 1080971125838446656) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933327044768) (lf 1080987067414872160) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7584161893) (lf 108861046964236) (lf 7584161893) (lf 7584161893))) (node (node (lf 11678113926) (lf 3375413) (lf 11678113926) (lf 11678113926)) (node (lf 61026184060943) (lf 131951865233436) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 12012830728) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332299202606) (lf 127553281785876) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12550643859) (lf 3482023) (lf 12550643859) (lf 12550643859)) (node (lf 93696104730989123072213014) (lf 131955623329876) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 974890) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114405) (lf 14898937898) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 1135014318682636312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557138589) (lf 774706007795548188) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025212065) (lf 1044913185854963720) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224653501) (lf 140753058660456) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 872488965) (lf 3178765) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1117010368419266646) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047094343) (lf 8855301945472603127860) (lf 7047094343) (lf 7047094343)) (node (lf 136904835899561) (lf 81373390077966) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 105564391079976) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 16577036300) (lf 6376054855) (lf 6376054855)) (node (lf 70926084186161) (lf 7674638256163890004000) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51131384569869) (lf 3391869) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543157) (lf 139653412798566) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344028) (lf 13289021510) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023639) (lf 120958090969136) (lf 2023639) (lf 2023639))) (node (node (lf 88521357631641) (lf 1026927928699289640) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592315) (lf 7822203199355556839452) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 103358119886856) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985951) (lf 9445777922907221852254) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4764852231) (lf 3293461) (lf 4764852231) (lf 4764852231)) (node (lf 828759099802173604) (lf 1080990367493259366) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794253) (lf 9372026958916594040896) (lf 1794253) (lf 1794253)) (node (lf 68727060930661) (lf 7674638246268285353998) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230218758660702340) (lf 3195229) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607913) (lf 16644407416) (lf 132504104607913) (lf 132504104607913)) (node (lf 712729) (lf 12013649934) (lf 712729) (lf 712729)) (node (lf 1153054011597586608) (lf 8560226086891635212320) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 103914654638221) (lf 13087522846) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416524441) (lf 774706007527112728) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 1466478) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833435) (lf 120958896275516) (lf 8523833435) (lf 8523833435))) (node (node (lf 1335331) (lf 136352529481848) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 1116987276863143976) (lf 17114325167) (lf 17114325167)) (node (lf 134706081112293) (lf 15570108424) (lf 134706081112293) (lf 134706081112293)) (lf 70927023743041))) (node (node (node (lf 147336437276682) (lf 3326245) (lf 147336437276682) (lf 147336437276682)) (node (lf 130304007577741) (lf 116558433779736) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 9298240000213807661152) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368016167116) (lf 87970862596116) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1677910025) (lf 3359079) (lf 1677910025) (lf 1677910025)) (node (lf 93089501971846011145191444) (lf 131953475846196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14967087323) (lf 1112511164489383968) (lf 14967087323) (lf 14967087323)) (node (lf 2056403) (lf 120957285662756) (lf 2056403) (lf 2056403))) (node (node (lf 10551960982613777367054) (lf 16107044931) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738221977629) (lf 8855220865286147522584) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338081) (lf 1153049059969204328) (lf 6510338081) (lf 6510338081)) (node (lf 70926889492541) (lf 122059750096976) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125906229436579) (lf 1035935128759353396) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228420168508112928) (lf 837768498280611892) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1108013067185963174) (lf 78074720927756) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 141304359002353)))) (node (node (node (node (lf 1106053) (lf 9482770506746634698944) (lf 1106053) (lf 1106053)) (node (lf 11745435815) (lf 963886881576763476) (lf 11745435815) (lf 11745435815)) (node (lf 680003) (lf 1117018063457157220) (lf 680003) (lf 680003)) (node (lf 7047258153) (lf 127552744914956) (lf 7047258153) (lf 7047258153))) (node (node (lf 1543675923) (lf 3506485) (lf 1543675923) (lf 1543675923)) (node (lf 61026049810447) (lf 92369580261406) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 2023432) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 7674737328758622568468) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119859250954386) (lf 3473779) (lf 119859250954386) (lf 119859250954386)) (node (lf 1515671) (lf 123159664394326) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 120958292295722) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549845) (lf 17180917802) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749209) (lf 878307490923020316) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472861) (lf 8855193845887406506012) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474257) (lf 936830091722391560) (lf 141302345474257) (lf 141302345474257)) (node (lf 139104664395965) (lf 9445777909713082318918) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 1035951072684589152) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047012361) (lf 8412670162993851039802) (lf 7047012361) (lf 7047012361)) (node (lf 1080992019110461608) (lf 738668407033200654) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 99516071190675) (lf 3522881) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 131952670539816) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951430) (lf 1062947927746248716) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129454063665) (lf 846764698258341920) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805813389) (lf 3359103) (lf 10805813389) (lf 10805813389)) (node (lf 4362543145) (lf 138555109113976) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 13959618640) (lf 1826911) (lf 1826911)) (node (lf 141303956283625) (lf 11812061232) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 123705863954585) (lf 1135014319756378152) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 9371954881531346681884) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 11811553288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9445881521099733975230))) (node (node (node (lf 13355901063) (lf 3440927) (lf 13355901063) (lf 13355901063)) (node (lf 1044936280432255142) (lf 1135039060579942512) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1925339) (lf 8265105231896812109908) (lf 1925339) (lf 1925339)) (node (lf 1639378441600868452) (lf 103363622961166) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10268893331) (lf 3342685) (lf 10268893331) (lf 10268893331)) (node (lf 1080969475564880040) (lf 105564793733166) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510256153) (lf 1062947927880466446) (lf 6510256153) (lf 6510256153)) (node (lf 1007733) (lf 9445723845626832846880) (lf 1007733) (lf 1007733))) (node (node (lf 121506572181645) (lf 13087653934) (lf 121506572181645) (lf 121506572181645)) (node (lf 67624059232299) (lf 810742501127651352) (lf 67624059232299) (lf 67624059232299)) (node (lf 1144037465621479638) (lf 936857586157355078) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980599003) (lf 12617367612) (lf 16980599003) (lf 16980599003))) (node (node (lf 87650737709102135901454371) (lf 954858784151855150) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738356162593) (lf 7822257249148155150376) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041039229092) (lf 936857579513495560) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926889590849))) (node (node (node (lf 112160656171140) (lf 3522857) (lf 112160656171140) (lf 112160656171140)) (node (lf 130304812884109) (lf 136349643374616) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 8855473108646722584676) (lf 7449731087) (lf 7449731087)) (node (lf 9298226494919463764140) (lf 720657311621971988) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2214797321) (lf 3539303) (lf 2214797321) (lf 2214797321)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070931) (lf 792723702357032996) (lf 14967070931) (lf 14967070931)) (node (lf 1728691) (lf 11006754852) (lf 1728691) (lf 1728691))) (node (node (lf 14966595743) (lf 16913031292) (lf 14966595743) (lf 14966595743)) (node (lf 11658900736126696767516) (lf 8265096191712208519192) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6510321745) (lf 140749501890670) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672658419772) (lf 140751448047696) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125906229469349) (lf 1144021519816441908) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557171377) (lf 1135006073687605300) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841)) (lf 141304358969537))))) (node (node (node (node (node (lf 286725) (lf 141304224751841) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 1135014320964337722) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288670369) (lf 963875884916981824) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642343) (lf 90169349013516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9961448981879698046982) (lf 3309867) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1062952877763625100) (lf 95667980976156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034097868) (lf 9372026979807314968678) (lf 15034097868) (lf 15034097868)) (node (lf 69826438324327) (lf 96766955749396) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 828750302635278484) (lf 3342701) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759972) (lf 117660629778496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 990890335318802468) (lf 1810525) (lf 1810525)) (node (lf 8121131093) (lf 11811553322) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546511) (lf 954846689523949592) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472891) (lf 9371900836136794882072) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313249) (lf 1062926485121237000) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180253) (lf 140752253354076) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 1117009268907638868) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 1144050656337707128) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 8117504218126684389388) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237139) (lf 3473719) (lf 1237139) (lf 1237139)) (node (lf 105015240155279) (lf 123155906297886) (lf 105015240155279) (lf 105015240155279)) (node (lf 134705007206549) (lf 122057803939848) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084202577) (lf 990873289264693268) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 51129505521685) (lf 3424633) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564839) (lf 138553498501216) (lf 1564839) (lf 1564839)) (node (lf 139103322218701) (lf 16577331248) (lf 139103322218701) (lf 139103322218701)) (node (lf 9298276040562678857908) (lf 120953661784106) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53330676293657) (lf 878297596123529256) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 954857689472204828) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1013431976714698912) (lf 1062937480237678600) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445872513899808129212) (lf 9445777915210640457808) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 90169886736517) (lf 3260687) (lf 90169886736517) (lf 90169886736517)) (node (lf 97318121824421) (lf 1144037459110920259) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 9371900858127027437632) (lf 745551) (lf 745551)) (node (lf 7449976939) (lf 846754799298101262) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 3293515) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 12081004596) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272597) (lf 806234502782550030) (lf 6510272597) (lf 6510272597)) (node (lf 141303419347153) (lf 127554087092256) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832345237) (lf 3211649) (lf 14832345237) (lf 14832345237)) (node (lf 12953526453) (lf 6641530511643681980440) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 16577708126) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445854497302812360888) (lf 936845486898937904) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454617) (lf 107215270019136) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 9150539910550412492830) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918501) (lf 990895278289027080) (lf 64328745918501) (lf 64328745918501)) (lf 70927023841393))) (node (node (node (lf 9740061028098481635332) (lf 3293473) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10994736881380117200906) (lf 1144052856904466556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906611405) (lf 9298239993616737894484) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 127552879132686) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642899) (lf 3318163) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 136351119769646) (lf 1482931) (lf 1482931)) (node (lf 794649) (lf 806234503990509600) (lf 794649) (lf 794649)) (node (lf 2007267) (lf 96768029491236) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 14227767363) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 1080958478770372632) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1062963873282097232) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 120959567364166) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894308389) (lf 1135014320159031342) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953509409) (lf 8855464068462118993960) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 1044957166320730120) (lf 1892455) (lf 1892455)) (lf 70926621089857)))) (node (node (node (node (lf 286727) (lf 141304224555201) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 1008911876090257472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 1008922876307046484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500754985) (lf 103363488743436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044522893318) (lf 3211569) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026184060971) (lf 116558702215196) (lf 61026184060971) (lf 61026184060971)) (node (lf 5839167571) (lf 9372081032898448162936) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834670) (lf 114359142055956) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671595667) (lf 3285391) (lf 10671595667) (lf 10671595667)) (node (lf 516153) (lf 138551351017536) (lf 516153) (lf 516153)) (node (lf 68725987057693) (lf 98418102239274) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566517) (lf 13288128554) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966841503) (lf 1035935126880305176) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021037) (lf 9150593950447406153752) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010214945) (lf 78068144259080) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224719069) (lf 140752387571806) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597603) (lf 3211529) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 1026938375871692886) (lf 1384489) (lf 1384489)) (node (lf 126457193447558) (lf 9150620984139798331438) (lf 126457193447558) (lf 126457193447558)) (node (lf 136904835915945) (lf 999876090472939532) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465417232526) (lf 11544100904) (lf 104465417232526) (lf 104465417232526)) (node (lf 1098999269653364884) (lf 12013387784) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722695761) (lf 10737762336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 33537050976269) (lf 3187075) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023591) (lf 136354743648356) (lf 2023591) (lf 2023591)) (node (lf 139103053652125) (lf 16577429564) (lf 139103053652125) (lf 139103053652125)) (node (lf 2040055) (lf 103365904662576) (lf 2040055) (lf 2040055))) (node (node (lf 10625756967207516225564) (lf 954870334661230632) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 1135001674567352348) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040483) (lf 11006148616) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726687) (lf 1062970465721352284) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 1117018065000661092) (lf 128104984289445) (lf 128104984289445)) (node (lf 876635) (lf 9371954901322555981888) (lf 876635) (lf 876635)) (node (lf 16846266603) (lf 1044913185855193102) (lf 16846266603) (lf 16846266603))) (node (node (lf 6641530511650192507012) (lf 3293521) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 15033794656) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967255) (lf 135799215833102) (lf 8120967255) (lf 8120967255)) (node (lf 141303419314353) (lf 891800694532128800) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88521223348365) (lf 13087473688) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526441) (lf 8264843990133075312664) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 16577790056) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056315) (lf 1044931877956026416) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079196) (lf 126456924831846) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 1008900885806055464) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 13959299080) (lf 130307766132963) (lf 130307766132963)) (lf 70927023808609))) (node (node (node (lf 1155085) (lf 3227941) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 95667712540696) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 9372026971011221946454) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590605) (lf 8560289127390813863950) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 3391845) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 16577200160) (lf 6376104027) (lf 6376104027)) (node (lf 2023635) (lf 8117414159328276348964) (lf 2023635) (lf 2023635))) (node (node (lf 52231030448159) (lf 15033983072) (lf 52231030448159) (lf 52231030448159)) (node (lf 33539064504349) (lf 7084333434206809341976) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051105) (lf 1062977067421630568) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889607277) (lf 13288456262) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 95119098552483) (lf 954870335466537012) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228421268288241696) (lf 9150666016837537234984) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608643271) (lf 1153049056546455560) (lf 128108608643271) (lf 128108608643271)) (lf 116061638510497148122693696)))) (node (node (node (node (lf 548883) (lf 141303419248833) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 1116999922857476160) (lf 6912548903) (lf 6912548903)) (node (lf 9445602263833815416992) (lf 1117015864433901664) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129454227497) (lf 114358605185036) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11678236815) (lf 3391797) (lf 11678236815) (lf 11678236815)) (node (lf 25841409253391) (lf 136349911810076) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 417800) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385))) (node (node (lf 102265185861778) (lf 3359091) (lf 102265185861778) (lf 102265185861778)) (node (lf 1515699) (lf 136353669906516) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861148) (lf 2023466) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114389) (lf 15570108458) (lf 16712114389) (lf 16712114389))) (node (node (lf 1318945) (lf 1144021517937393688) (lf 1318945) (lf 1318945)) (node (lf 139101174472885) (lf 774711505353768988) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490641) (lf 738671705165299720) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224522429) (lf 15838593132) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 1135024766928781398) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436399625) (lf 8412670159695316156468) (lf 5436399625) (lf 5436399625)) (node (lf 136905372803241) (lf 6051252710184853962766) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83418980840616371656237074) (lf 3375425) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737416622121) (lf 123156577386536) (lf 35737416622121) (lf 35737416622121)) (node (lf 47834326425623) (lf 891811141905858572) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129722499121) (lf 8191147090228696973344) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478020867438799912972) (lf 3416479) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 3825639465) (lf 136355548954736) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811278492) (lf 16577511494) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2039929) (lf 122057602613296) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910173) (lf 1035935127954047016) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 8855220867485170778140) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 344072) (lf 15772475619) (lf 15772475619)) (node (lf 141304358756543) (lf 1062971565232980062) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10134610055) (lf 3326229) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 1117019164512288870) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925325) (lf 9298276011418640646208) (lf 1925325) (lf 1925325)) (node (lf 1639371844329750628) (lf 8191147080333092323342) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7822230220957683957892) (lf 3244381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320616) (lf 16912842876) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120885273) (lf 9530433550) (lf 8120885273) (lf 8120885273)) (node (lf 1153054011597390000) (lf 9445669802431304302624) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 121506840682637) (lf 13087604776) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622825) (lf 7822176175558769311768) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 2023534) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833403) (lf 122058407919676) (lf 8523833403) (lf 8523833403))) (node (node (lf 2885984291) (lf 138551552737404) (lf 2885984291) (lf 2885984291)) (node (lf 17114325151) (lf 1144008874627416104) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132901) (lf 15838576648) (lf 130307766132901) (lf 130307766132901)) (lf 70927023611969))) (node (node (node (lf 1206980094170578948) (lf 3375401) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 117657945423896) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 9372026976508780085344) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368016167084) (lf 7674566191972782178324) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 18143619751945) (lf 3408231) (lf 18143619751945) (lf 18143619751945)) (node (lf 93091568025198314593337380) (lf 138550545711156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 1062947929088426016) (lf 14832853203) (lf 14832853203)) (node (lf 2056371) (lf 122056797306916) (lf 2056371) (lf 2056371))) (node (node (lf 10805829783) (lf 16107724912) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311925) (lf 7822284261949826400280) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 129754385465452) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889361469) (lf 127557308317776) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99517413531813) (lf 1080971125033140276) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421857) (lf 864790096044884020) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076843046387410583718) (lf 639588120282644492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304359002337)))) (node (node (node (node (lf 1204357) (lf 9482770504547611443392) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 1008922871206674499) (lf 11342766215) (lf 11342766215)) (node (lf 811075) (lf 1144039661221429348) (lf 811075) (lf 811075)) (node (lf 8121098345) (lf 129751768203276) (lf 8121098345) (lf 8121098345))) (node (node (lf 5570207763) (lf 3522869) (lf 5570207763) (lf 5570207763)) (node (lf 61026049777679) (lf 11544018974) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995624981) (lf 108863664209928) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129856946225) (lf 8117504222524730900500) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119859250970770) (lf 3539315) (lf 119859250970770) (lf 119859250970770)) (node (lf 2023609) (lf 138552827412566) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 122057803939882) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549813) (lf 990900775847247914) (lf 16980549813) (lf 16980549813))) (node (node (lf 53330676293663) (lf 954848888547205148) (lf 53330676293663) (lf 53330676293663)) (node (lf 103915996946589) (lf 783720903631814684) (lf 103915996946589) (lf 103915996946589)) (node (lf 123709890896033) (lf 1062930883167813640) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104127525053) (lf 8191345275000580702288) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483200005) (lf 3326221) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 1080987063388209219) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 860241) (lf 8486457139288823463994) (lf 860241) (lf 860241)) (node (lf 1117020816129425576) (lf 6493992582353198022670) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117108257235091) (lf 3547567) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369155862660497448) (lf 136350717116456) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1108007568553951382) (lf 98415686828044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926083956785) (lf 108862389141536) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (node (lf 4362543129) (lf 139654620758136) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 16577593424) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956283577) (lf 140749300564016) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 123708011454623) (lf 1144021519011135528) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 9298239962830412316700) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 936845484885409800) (lf 1876069) (lf 1876069)) (lf 1153061708849987774))) (node (node (node (lf 13356032135) (lf 3178785) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432255140) (lf 1144046255204073539) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128657491853506) (lf 9150548947436481200212) (lf 128657491853506) (lf 128657491853506)) (node (lf 139104396091627) (lf 108861181181966) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671562903) (lf 3162463) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564863656) (lf 116559910174766) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 991317) (lf 98415821045774) (lf 991317) (lf 991317)) (node (lf 1007715) (lf 9445732852826087604256) (lf 1007715) (lf 1007715))) (node (node (lf 121508719730837) (lf 13087703092) (lf 121508719730837) (lf 121508719730837)) (node (lf 11585104751533025091634) (lf 837764098891923480) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1008928926708973726) (lf 1044943977214443590) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980598971) (lf 140750105870396) (lf 16980598971) (lf 16980598971))) (node (node (lf 11208532131) (lf 1008913530592428078) (lf 11208532131) (lf 11208532131)) (node (lf 70922862583857) (lf 8265006128515753967656) (lf 70922862583857) (lf 70922862583857)) (node (lf 1062977070778040484) (lf 999913472794427400) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 70926889525345))) (node (node (node (lf 112161729912964) (lf 3162411) (lf 112161729912964) (lf 112161729912964)) (node (lf 846773498580074636) (lf 138548666662936) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 9445453623052120358932) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520954929301) (lf 3178861) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 131953878499386) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 11006271524) (lf 16846151899) (lf 16846151899)) (node (lf 9224480056518695862450) (lf 140748495257636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357582479) (lf 17047249022) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900736126696718364) (lf 8412670144302153367576) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8657838173) (lf 792710503452475400) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658288700) (lf 122060555403356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905424130181) (lf 878307492936286266) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557171361) (lf 1144013272942362676) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129454243941) (lf 9445399575458545303564) (lf 62129454243941) (lf 62129454243941)) (lf 141304358904033))))) (node (node (node (node (node (lf 548869) (lf 141304224751809) (lf 548869) (lf 548869)) (node (lf 8412526040113757855906) (lf 1144021520219095098) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695665) (lf 1116998272247857216) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584161895) (lf 9395585036) (lf 7584161895) (lf 7584161895))) (node (node (lf 9961593097067773902854) (lf 3326251) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8707709976289488437388) (lf 98966515908636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16107839692) (lf 9298276037806919712880) (lf 16107839692) (lf 16107839692)) (node (lf 69826438291535) (lf 103364025614356) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 101165338640532) (lf 3162479) (lf 101165338640532) (lf 101165338640532)) (node (lf 9002857885867424759956) (lf 123158187999296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057755) (lf 1062947929356861476) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121131061) (lf 936845484885409834) (lf 8121131061) (lf 8121131061))) (node (node (lf 14966579351) (lf 954870333587488792) (lf 14966579351) (lf 14966579351)) (node (lf 103916399665325) (lf 8265105198911463276568) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838161) (lf 76973196017672) (lf 8657838161) (lf 8657838161)) (node (lf 139105067180221) (lf 127558247841886) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 1135023667417153620) (lf 15503581351) (lf 15503581351)) (node (lf 6912925767) (lf 1144052855360962684) (lf 6912925767) (lf 6912925767)) (node (lf 128108608659625) (lf 8191291194421656813580) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1728659) (lf 3522871) (lf 1728659) (lf 1728659)) (node (lf 855780697969049742) (lf 131951999451166) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134155184283858) (lf 127555362160648) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084202545) (lf 999880488519450644) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 33537319477261) (lf 3449251) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564823) (lf 139653010145376) (lf 1564823) (lf 1564823)) (node (lf 123709890863261) (lf 98418102747184) (lf 123709890863261) (lf 123709890863261)) (node (lf 991351) (lf 122053173428266) (lf 991351) (lf 991351))) (node (node (lf 10625612834976808796184) (lf 878300894658461736) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 1008900885000749084) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1153045214564941984) (lf 1153009474127265800) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9335178535360133824700) (lf 999920070938050652) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 1144037463741677664) (lf 128104447402149) (lf 128104447402149)) (node (lf 876623) (lf 8855446067257749012544) (lf 876623) (lf 876623)) (node (lf 7315742763) (lf 9529802766) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108257235077) (lf 3342667) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 12483657786) (lf 132503030849709) (lf 132503030849709)) (node (lf 712789) (lf 78068748468238) (lf 712789) (lf 712789)) (node (lf 141303419347121) (lf 129753110380576) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12684861581) (lf 3277185) (lf 12684861581) (lf 12684861581)) (node (lf 12416622761) (lf 7084252369413516525592) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 15570108467) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315284664) (lf 8191345257408394657840) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 864779649745649816) (lf 123156845822019) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575583) (lf 8412724190796216795166) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418583777378) (lf 1044938474622779400) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70927023841377))) (node (node (node (lf 106507) (lf 3326241) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 85772107743256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738445) (lf 9372026969911710318676) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091621) (lf 129751902421006) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546503) (lf 3342687) (lf 10671546503) (lf 10671546503)) (node (lf 1532083) (lf 138550143057966) (lf 1532083) (lf 1532083)) (node (lf 8120967193) (lf 10737836064) (lf 8120967193) (lf 8120967193)) (node (lf 2007251) (lf 7674638258362913259556) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165847) (lf 14228676692) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026805) (lf 1116987275789402136) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 120958292443228) (lf 6510338141) (lf 6510338141)) (node (lf 16846119099) (lf 122059079008326) (lf 16846119099) (lf 16846119099))) (node (node (lf 10773132748219717271556) (lf 1144021519413788718) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 70922862469153) (lf 9150611973642008690728) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029942616135) (lf 1062971565098647560) (lf 61029942616135) (lf 61029942616135)) (lf 70926620958785)))) (node (node (node (node (lf 548871) (lf 141303956250849) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 1008913531800387648) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595545760) (lf 1080980470345105492) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274537) (lf 8560136003903971360780) (lf 7047274537) (lf 7047274537))) (node (node (lf 96217938911367) (lf 3309873) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060967) (lf 117658213859356) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 98417028366344) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 120956211920916) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12550660253) (lf 3309935) (lf 12550660253) (lf 12550660253)) (node (lf 466983) (lf 139650862661696) (lf 466983) (lf 466983)) (node (lf 68725718556701) (lf 417834) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 13959299114) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218043535) (lf 1080971123154092056) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021021) (lf 9150666008041444212760) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025212113) (lf 846754799297871880) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224719037) (lf 129757942218856) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 1035945575126450262) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 9150666020136072118318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 1044912086746726412) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801187861) (lf 3309885) (lf 46732801187861) (lf 46732801187861)) (node (lf 855780697969049742) (lf 95668786282536) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134155184283796) (lf 98415686270988) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129722695729) (lf 96767761055776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 51129237020685) (lf 3219847) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076653869361316282518) (lf 131956831289446) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344076) (lf 1044938479656304700) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089207) (lf 108863462883376) (lf 2089207) (lf 2089207))) (node (node (lf 10625756967207516225560) (lf 963877533915988008) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808193998979228) (lf 1144008873822109724) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778806307) (lf 936838887815544840) (lf 6778806307) (lf 6778806307)) (node (lf 115457138711704186634747966) (lf 1153042459476738140) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1543626759) (lf 3227925) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160357) (lf 1135032463510175844) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328519692063621130) (lf 9150666030031676768320) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 137454793089250) (lf 1152999578522697742) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 7822122132367603810436) (lf 3342673) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 15302230116) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510272537) (lf 806241099852414990) (lf 6510272537) (lf 6510272537)) (node (lf 132506789224625) (lf 8117504229121800667168) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 103914654638229) (lf 10469531676) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526425) (lf 8855139800492854706200) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 15839158380) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523849851) (lf 108864268189756) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008911880453079192) (lf 131952938975299) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325179) (lf 1026915284315570216) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425509) (lf 14764703752) (lf 128108474425509) (lf 128108474425509)) (lf 70927023808577))) (node (node (node (lf 1206980094170578948) (lf 3260709) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915728511117) (lf 98966247473176) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465167) (lf 8855464099248444571744) (lf 5436465167) (lf 5436465167)) (node (lf 139104127590573) (lf 999877189984567310) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13745439023113) (lf 3457381) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638464533) (lf 116560312827956) (lf 31339638464533) (lf 31339638464533)) (node (lf 8255152219) (lf 1112497970349654048) (lf 8255152219) (lf 8255152219)) (node (lf 2023603) (lf 108862657576996) (lf 2023603) (lf 2023603))) (node (node (lf 52228882882575) (lf 15302418532) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860085) (lf 7822203197156533583896) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 127555362209896) (lf 6510338129) (lf 6510338129)) (node (lf 68727732019293) (lf 140750776959046) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 125905424130211) (lf 963877534721294388) (lf 125905424130211) (lf 125905424130211)) (node (lf 96718788228421268288176160) (lf 1035923583350390830) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108608413863) (lf 129749754937352) (lf 128108608413863) (lf 128108608413863)) (lf 116061638510494949099438144)))) (node (node (node (node (lf 548899) (lf 9482770506747171700960) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 1135014321366990912) (lf 6912598055) (lf 6912598055)) (node (lf 1597507) (lf 1144037462198173792) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 120955675049996) (lf 8121032805) (lf 8121032805))) (node (node (lf 95668115988614) (lf 3424565) (lf 95668115988614) (lf 95668115988614)) (node (lf 34637770743823) (lf 138548935098396) (lf 34637770743823) (lf 34637770743823)) (node (lf 14430134419) (lf 1466376) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 9933013012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119857371906194) (lf 3391859) (lf 119857371906194) (lf 119857371906194)) (node (lf 1564857) (lf 138552693194836) (lf 1564857) (lf 1564857)) (node (lf 12839492372788973043740) (lf 108863664209962) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114357) (lf 15838576682) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342749213) (lf 94568469520412) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557073053) (lf 6420223628153316507676) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025113761) (lf 792714901499052040) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104664527069) (lf 140753327095916) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 1144031961552699403) (lf 31338833158153) (lf 31338833158153)) (node (lf 860231) (lf 9298113875234985246772) (lf 860231) (lf 860231)) (node (lf 1117024664621465828) (lf 720654008523685902) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 83418980840616371454885892) (lf 3408193) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695688745) (lf 125355600674856) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 999897532962947084) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084153425) (lf 103364830920736) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10478164998020239958036) (lf 3441021) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 3825639449) (lf 138554572243056) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 13959299123) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8658034793) (lf 127555160834096) (lf 8658034793) (lf 8658034793))) (node (node (lf 123705863954589) (lf 1080971124227833896) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592287) (lf 8855301932278463594524) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 114354578341896) (lf 15504007331) (lf 15504007331)) (node (lf 1153061709118619870) (lf 1153043558988365918) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 11208351879) (lf 11208351879)) (node (lf 1044931881915957412) (lf 1135033563021803622) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1794243) (lf 9372062987713613070400) (lf 1794243) (lf 1794243)) (node (lf 1639378441600868458) (lf 8560081961807954444302) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7822230220957885309060) (lf 3277149) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080961229026328744) (lf 17047060606) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 794709) (lf 999877190588547086) (lf 794709) (lf 794709)) (node (lf 1153054011328954544) (lf 8191345248612301635616) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 121508719763613) (lf 1597612) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622809) (lf 8412471985918548705304) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 17181335680) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114833147) (lf 127555966140476) (lf 17114833147) (lf 17114833147))) (node (node (lf 2886000675) (lf 139651064365182) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588751483038) (lf 7822203205952626606120) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134706081079461) (lf 901128) (lf 134706081079461) (lf 134706081079461)) (lf 70926889590897))) (node (node (node (lf 112711552966797) (lf 3424553) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884133) (lf 123155503644696) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 9298276029010826690656) (lf 7449862223) (lf 7449862223)) (node (lf 8855504637150434525356) (lf 8117288049742616723476) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214797333) (lf 3424615) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 105565599039546) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846135515) (lf 1112518861070893088) (lf 16846135515) (lf 16846135515)) (node (lf 1859795) (lf 127554355527716) (lf 1859795) (lf 1859795))) (node (node (lf 10805829775) (lf 16643981379) (lf 10805829775) (lf 10805829775)) (node (lf 68723839311901) (lf 8855301930079440338968) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332689952801) (lf 135805524623468) (lf 53332689952801) (lf 53332689952801)) (node (lf 68727329366109) (lf 129756331606096) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 95119098552453) (lf 1116999922052169780) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691323553) (lf 1008905284121002036) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108013067185733798) (lf 81373255860236) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 141304358969585)))) (node (node (node (node (lf 1335429) (lf 9482761497348356702400) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 1008922877850550356) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 1117019162968784998) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 9396142092) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570224147) (lf 3359031) (lf 5570224147) (lf 5570224147)) (node (lf 61027123585039) (lf 95668115193886) (lf 61027123585039) (lf 61027123585039)) (node (lf 7852499029) (lf 114361222430728) (lf 7852499029) (lf 7852499029)) (node (lf 70926084202601) (lf 8191291198819703324692) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 139652339056726) (lf 1564851) (lf 1564851)) (node (lf 139103053766813) (lf 127555362160682) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443547861) (lf 990906273405468714) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342732825) (lf 1080949679992627228) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971885) (lf 810742501396086812) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345474209) (lf 81371242594312) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345131228) (lf 9445723872015111913552) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 10000375941) (lf 10000375941)) (node (lf 89464347790445215167578120) (lf 1080987068958376032) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 663561) (lf 9150539925943575281722) (lf 663561) (lf 663561)) (node (lf 1117024664621465768) (lf 6936714440123032567822) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 99516339626131) (lf 3162443) (lf 99516339626131) (lf 99516339626131)) (node (lf 1369155863667154990) (lf 138549740404776) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108003719927611542) (lf 1153019920293822476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347177) (lf 114359947362336) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14832378013) (lf 3408255) (lf 14832378013) (lf 14832378013)) (node (lf 8120705081) (lf 139654889193596) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 14765416540) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905641238713) (lf 7674737344151785357360) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 106113677893785) (lf 107214062059566) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 9372062967922403770396) (lf 8523341871) (lf 8523341871)) (node (lf 59930430972003) (lf 999895880608120840) (lf 59930430972003) (lf 59930430972003)) (lf 1148555360443547838))) (node (node (node (lf 891803995751956615) (lf 3211553) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 10994520702000933650442) (lf 1144046259834699888) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832771277) (lf 9150593983432754987092) (lf 14832771277) (lf 14832771277)) (node (lf 132507057873069) (lf 114358739402766) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268893319) (lf 3211615) (lf 10268893319) (lf 10268893319)) (node (lf 434227) (lf 123156980039726) (lf 434227) (lf 434227)) (node (lf 696345) (lf 1153019920428040206) (lf 696345) (lf 696345)) (node (lf 111830139851395718072385586) (lf 11006197796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121508719730829) (lf 13087752250) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819341499) (lf 864785696656195608) (lf 12819341499) (lf 12819341499)) (node (lf 1144037465621479582) (lf 1062958375723958342) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816747) (lf 8560280145480326545468) (lf 17114816747) (lf 17114816747))) (node (node (lf 15235063971) (lf 1080959575597277230) (lf 15235063971) (lf 15235063971)) (node (lf 35738221944865) (lf 8855301938875533361192) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099005867797004452) (lf 114356591919112) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 70926889525313))) (node (node (node (lf 112161730035853) (lf 3195179) (lf 112161730035853) (lf 112161730035853)) (node (lf 1062952877965025444) (lf 139648178307096) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1513271053890756686) (lf 9150666049822886068324) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 69826572574823) (lf 90169885884436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101715631349909) (lf 3195245) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 136351925076026) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827035) (lf 12013830180) (lf 1827035) (lf 1827035)) (node (lf 2007157) (lf 8117504231320823922724) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 878294296514854936) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187765) (lf 8855392002071987912728) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321697) (lf 9395339272) (lf 6510321697) (lf 6510321697)) (node (lf 141304224768237) (lf 127558113624156) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125906229502117) (lf 954870335869190202) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557105825) (lf 864793394579767354) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500755045) (lf 87970325725196) (lf 66527500755045) (lf 66527500755045)) (lf 141304358904001))))))
set_option maxRecDepth 524288 in
private def p30630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc64154512f87be0afa47bc92711ed22464598890a25b123c37e512b8e820cba48bc9170dbd44a601f814101420352893c0250411449607d8a70a2470a240b18094a2431d7408d511f8b7a195288ec463090d446e2b9911981f606a288bc0f7006a02ca88ac02708b943360c590cc91ff23fc49788caa22720b4426c92f10994446193840a880f0374203510f9072218c0d8510d8b1e117c242491f81ee02ca25fc73301d212fa427c91f109d442e10d82a8a2130b9c1b150e588ce4392433c8b310cd41ee399907aa20f052429a510587be06b2881c13f0a69440610590ff85fa0cba87ec01d02f6432a872c15521c943ee015845ca1f3117c87bc59d0909147e28f845ca1eb1d741b150f388461bf2876c13b21d943c62b58514a1df3ff447e50ed80f6114c08b50eb8b421222874c463027601ea873c28315a1439603d807f008209fa871c18b012143862318091003601ea41ec8b31079218e4868862a1bf223415f487d90fa24b444550dd925e234a86dc4fb21b31ccc25f50d7a192006c04850d589e6157a869c71b0f4143460958514a19f028481250cd8142432e27f8116a193119c0aa807aa18f00cc03850c5911e2332861c7330e5e158a860c7330e5e156a85fc3210df217ca3c1c7830f1e1bf285ec235200542ee8588070a1731de409986571fb201ca85bc657216b240c46c50b385d60ba401750b19fb2195a857c23303cd42b62bd85891dad42ae019823b2001223e472888ea15306042ae50a7a14e42a42b7857b1f5142a68538f9f0ace3e8a853c5710b0e15f47ce50a5803a428e234808080df019c01c812100dd42860be817f065d427e10a81f6a13b00e403a8fd90ca9240e4728902a1370d4c084509988b615722a7c7610e5e1ff42a787b6a07f039425e47bb8e5e0f3c81f43058e5e1eea0f8c2e7070e0c1c182804303e2028401750978e9e1ca43e286830f5d425617280c106920c1a41fc83f125a20aa849c6cb0911231e463844ea12320f445988cea11f0f2420647478e5a1d1a82ec03900e120be48f882e8e971cb43a5493ba0ba24ea846c92f11fd3fc63968ff0a083410417b508b86ae3fc2844c6352101421e1e487ff08250d76170835ca10b0d941f55083916a24f649e893aa1031cb41aa8744a0ff0c9c209507d8386104283dc48f097d22ee45d88bd1271225e4938896a0f302b417b48a9927a22a283bc62b20eb087c2fa50738b9a1bf2838c0ad1d2541be82782f6a0731cb41aa9038a0db1cb43198744a0d71cb481c50698e32199c3cf5067878e104a832c72d06aa1c4431a8744a0c718d448a50518e324142808c34d07920b4c2064fe9819214c243ac3131fd221d20b8c1710626404442d489d82663a22413c82711390bde16f82f6a0c31cbc3ab87b6a0bf0b941ca83450e3a0c1a82ec93d124121e64898878a0b719ac3d2505991722496493892486170b9418550578eae1e8282ac2e5068a0c1a829c66b0505414633387a0a09f2254491504d8352412e41a9049925e217a823c71d0f45411641388ba91f3244c47c50438e5a1c4c82183190e892456396871706961d12414c829122a1b7a821c5b10be9410645b8895926a225281fc7630f75227e414889f062540f645c8877924e21da479c93d11e540ee11385f6a0731c443a250378dea0cba81ac72f07a61ef2819c2e70e5e1d8c37e503185ca0c12184c2e5061140be79c87711e6540b63238656855b1d5c3dc42ab85560c9415640db81b6041a815cb6709b22d82814c0e1020d08ae0ee822a90a324344285027891e12aa812c4f9022d1ea60bc817502360b9c1b186eb065d0c0e17283028f4b1ea437187a4a0131ccc070848f0979178e1898fe9116917763969008882b1cc411185b70be5042e2ee86e50bc5040e085831b0205104620a83170821408e6268c750fca31e2810c317064a0962643cc4f190e1f24644501f8142045a80ec109020e05360a6901b807e01ea203c34f037204221fcc40707f20cba80cc27908d2010403e5017869a096c80ac3250819404e233803f02b601ea444c3510e950a8615083131112404649388a2885b107c21644af8e5a0d543a544a989521b9c257500f8dc61bcc2534b8d84d601f212ec21f0bed095e12b831904b92e2e1aa8748970f2e1c5c08b8b098a2e32806c0c90955402e1ab874aa0130d5c3a44b8796f22e1c2648b7a96f3133426c8b78a00f089c2d885f2a00b1c4c3a150038076400603882bd1fff20d4497888c84c301ac1304ffd925a21f246bc839110b243446b4825904a22127fdc6c9091121c6472887090ff24bc43f4ff9852602227fbc0891fb73f6c43f4ff589fe11727eac03b1faa01c603380709fe7192414682609fe31c443a3408980d202227f7c935122d3fb634e86549fd7191c32a4fe9927a227a7f3c0f503513f9643e892d10653f8e02980889f9f0f543ab8fce9fc301ac044844704c13f7e4198fdd925a20fa7edc92f10813f6648188e510753f5e231807c9fab07a441b886d923e21b27e9c5c30ca93f46284870b0ef93f3e39785570fea1eea7e6c731043e0cba7e5c34f037e04120cec3b7033a0fc27e4c72f1f8f089c2fc4fc59f8a320c30a8bea9f8b17f43018bec9f87087c2f94fc18bfa16b42e44fbf81c212f27dec25104920cba7ddc33306ce0faa0fbc5ad0bd107b60f681f7005d) (ReplayFast.packedGroup 6 0x211a908c049242148de03282ed045a08122dbc2230b6e078291ac163203d48ce07484c09fdb19147f6523188ee22828c0c0912302024a917c349060d215642a88daa45b140c915c3cb221148a625191eea3030f448c051b38ada46ca913c145244b028408d52238312488622e811b0eca442290fc0a3096e126290ec1f3005d486e3248260a2df06248b752199292047290bc9490ac54856012820a923f128448f52139fb6022a26bc4d709be06a2908c16b0ae6483e903920d8352482e4318844a4130174197520788f205ac0435205879a44228e4d1c9010d480e2328797094a14da900c537023647fe1e688bca3fb0d2408451fb8ad614427f0c28b03aa3f828fcc46904f2010404051f788d209cc03f51f590a220e28efc71723bd47ce0668723019d47c62cf8534a3df19348f6c64b0df9461639b9184a3d71c8418551e98f2219e28c6c64903aa4632463c0670c92431c41e88c6a3cf45ac37e864d08b9479645288dea3c711e484b51e1a32620fe41f80648b77077c2f685baa3bf0d2c3a3517b8052082206bd17b060d034606b801d01a147760bb8096a3b7140437e515f8f2e1e148b5915f0df947660bb9190a3af0f2c45e4927907620cc4128fdd124d47560068088a3a700ec0ea80751fcb3f9439c51bfa37e21048e8c83500e5473e1a38723060d47363df881aa3971a5433951bb83aa46ea8e4cfdf00e9471e40f881d0eae1efa8e2c3cf0ec61efa839c5d320e5470e35190aaa38316c42f951bf85163f8a8dec47b0536425a189c8f9062546ee03a91b99fca09828dbc09100aa0cba8dac48f0979464e23d9192a36713b4289519d89da46728d8c83d00e946be36185d50ced46b6020826b00f146ae144826081c7038c073802ea3533f7404351a7845a0b6a8d2c1790236468e88488bd0de61b8c8d0c4ab0a6d02360468fdb04c1467e0ea8260a33b159c28940ef81de01928cdc7710d66195a8ccc28b23322104044519990fe01a4323828b114a005c130519785163fdc7dd519584c2221c463519380923fe28c8c139203d463e37990d88dbf1b7c11b88a6a31b0a6c130518b854a44228c3c0590512025a8a6c1dd005d4506097803900e943d60219186a17f00cc03a509f8092021a84ec0fd01fe0cba84bc0490111422e00b88c6a0ef22ec3be500d80b2025a7f9c071000202227ddc6470516098a5bcc55f12931d8c1e79108928f0a4c7f149358c8a0a4c34849338bca10b2497c059012124b602488331fba0222493c089001a098248ec2e72281246e033909c92331cac84f49178e464032489c4e716f1097e035825e84cb01ac13241f78e5607da2f5c72b0bd517a639585e884cf01ac133426380d6098a39cc06b1fe51c9e39387388f631ca43d847af8e521eba045c06901150bce16f82f285eb0b7c17a408580d20212046c0690119021e034808691d30ecc7dd407380ce01ca03ac06700e9230609c914c917b0b9c87a48ad917a22b243dc8bd10f5216645e88589167249c4604869924e21a2458c8b31161221e459888690e722cc439485591662152424c8b31091229649788a4803324bc00c486b925e21aa42bc8e910ad23be48988ee921b24d448b41db926a076a483c935126523b649a88ec91cb23944a448af91ca22ba46ec90d128d228649688a0904324b441048c5925a241a461c92d11b91b7e48e86de9183246436f48bf92361b7a227c8c3089d2296460844e9147231422748a1917e113a189c8a5062521a645183129047228418941db90d2076a00cc8230031208641080189fc711d40348fe2a0eb1cb4845506d877e425a821c73120e940fe3989076892f125c81f42ad8e5e0ab281dc35520d94046398903a8c4b189482147ff8ffe4042805c72d20154016396900491131cb44444b8b8e5a2e2a803c731200d0976398825c8853107c21447b78e5e1eda3dfc72f0f7d1ee639787b88933108424c47498e5a1d223a2c72d0e891d0e39687428f7b1cbc3de430785ca0c1a2fac7310be93f1e3988fc68bf31cc42fc45f18e6217c27e1c7311f8517ce39885f28bef1cc42fb442f883e10ba215c41f085516ee21185ba83c30ba40f04fbf8e663efa25dc7330975130e39984c2897b1ccc25e44c18e661302377c6ef217d41964019064a3131a442a5890b9216238648688e0a30f0cbc07f82fd019946163d68c88a2d713dc8b551838e6e2cd28c0c2a3065d243e472890ea2ff019c323909ca2fb1eb434850a989e6164c854517b808608228bcc6450d2145de22f859b091145d63bc8514a2e703ec2bf81b09fdf0c4c36f8fef1141083e127832e840f083c00f8206a2e31c643d3516f830a0cba8b6c467029201ea8b5c4f50df9229e18988bd114d45a61a6840aa09306c4469d04911a5459e320863f0b6217e28b2c85f036143f687e807aa2a313fc0c59150906b24bc41a51638b2e12128b0c3e70ee22c328afc42108b945767a987711eb9456e365848aa2b3283c50c87cd1429455e279853086c70b9c2818362a2ab006c8a9c1770121454608b914f804602428a6c177219d452e3bc8656a29300cc11d80711ffe0b0a8a3c4a1016545162cb848aa2870d3c8888108a28343d429a5133878e44cc0c9513fa222040289ec9a3138a0ad44df513b8ef22c3289cc463091144de5878b070f9a2c2a89ac5850a2944ce18d840aa263)) (q (ReplayFast.packedGroup 6 0x12c42a44b559f024e6479c8ef90466118c242814d1d2a12a407c84a10872110c7b58f8f00b224bc21681bb0c562d5280ec353203a0cac12953afa4ea4eb621c8f6aa7570d2418153a9a7323ce434a93a5057a08cc77c53a7823e06a488280f51eb2056474a53a5a7323ce434a8275225e3d629d1c0f703514e860f0802ea73f19240ea868f110e09829bac059119a4dd4487844d0d154e5e9cb8088a7334e649a0539d89422b729cdc12900e54e666ea86cf2719449e00d9126a72f211c4878690a72b009420a842c9223188c55c4887910e24429c9c5b10be14e4623e9340a6533dac9948f8ea71f10d47b542a1876a0a829c6c4431f1d4e2e0a9826f00f14e260528175022d4e1e1a38302a70b04ac882538385fe08129c0cf8926ff050c866537d91ae01ca9bdc28b01114de62eb85d10df94626048809302c60a248c45377a5d245029bac8cd1192243c461854b0a8e058c2588097085e0a242f28692a6e715a49b8c46b08fd4dbe236846b1f154a9e22992a6a6db1de432290b0a6d70d240648106a6d308549b3c5ad0bd54d96236869b08fd43ee281836121f54d8e3608461090d4d864a087b0a6bf11a413d807e971b118c5c6535d825615b42769174a6b7049c03a53598d6a191c23f88ff0ca94d5e1f39342a6ab123c9a9c0e909794d462ea8674a69f05dc497534d8a2a46c68d888daa69713fc25b80a709314d262308595268f1b142415275830224ba1fdc3fb04960b722c8c4f30b2249d297fd2ff00e5482602d9208a54705249514fef831604721adc35b1fdd2e7e1788b9ea68b212423f404d809a227a606cc1509c230329a1c58b03614d066ea933f887e3dda99ec41f08b92d161788b44a67703d40d8533982463a5299bc05908554cd61a7840ea667038486c5331864e0c5c08450fba1f6046a90ac01b2429481608d9205022d4cbe014820aa65b03dc539532b94ce2a1c0568a8ca65318ac216532788ce055403f53258aae4c5e1ea87bc97ff119c0af8080818f031c05e802e97eb12f44894bf395e62c241b38afc97432e845f98b9f06ce2e8a5f9cba106d20db45fa4ba197422fcc1b98bfe98070b9c172931697f74c946048bfb06ce300a992d32517fe0dbc5fa532586d60dd45f95323887e10e47b1532188723da298fc46f01114c766a48441192d4c6e55b861f16553316662804919214c660ab87950a654c5e0ab84030f2a0ea298ac2f11c6545ae2e6916a81cb0394017408580920212967c74f259e1df4483893ea62711bc045524b88763d8a6edc707249531ae41389388c3b22a449846078c0e18743108bea98bb016c2164c5b808603325c3c437087a110c6ed4913970e244c62d84cf0996317a62dcc5d09b631aa489c4e11226135462d5311a6224c4c310861317cd4c4e9888bed0c3631fa988c61d0c46185c5f2530f9ed610ec6ea530d89424c02985c64508da2282984c6b508fd46a602491a910654c1e0b184b10a994c1634e8656a607058c2ae5301825e450497fc8d70a25495e276846b114914e603592568a6714cc2298538a5fb0f4415452fb88c601ea97cc56503514bde3d6854aa5eb057c137807ea5e7209413150b1a16201d2978c3ff05b14bbe09f9024a5db12848ce52eb8f5a2eea974d09108fd46968d28116a5cf191c132524188d24902972c205041218bc48a467d8f7a1edc18b86e30e8d19d633a84550cf94b8e11385f2a5c313fc08c50b3805e42cc110832ea07b40f41f847598eb21d6c22e52df86ae04221dfc3bf0f5d4b7600d802504194b6e1468262a5b3119c0aa8530a5af207440d8711171549b601d85c324d94b5622f859d09114b4e385850f0ef94b4602c8092a59f1d3c3d752cd9d821dc476347f38fe60f4c15652cb8f924b261dc83eca58f0edc1f652c587424252961c75706094b0636092bf88c2120a878c4ed21e14af6279845ca57700ec03852b984d6020295bc3d50f7d4ad60bb901ea567190c3b58678a5630d6413152af829201fa5c6c04117194ab684c855b07aa1ee2955c8791131490e921901ea55313cc2ae52a788b619da952c13f254713e429852a18e4e41641f5529f8132409294ec03f02b6020294dc4ff2533050480f529780664a560948074a52705548fb529189f2046a947c44f251b2214288528b827205ec80f52898e5a18e28f6c67d0cee1d648f65287849a09b416e5285862e22f2941c181012148f68ce84ed24794a063c8859f0a6a116c339527f8dee193a93ecfdf237900660ea8018a4f703e4059527988120b72424c849119d49de32385c30caa49cc439c873120949d63c8852ea4e707540f45271a12201d2937c03324db19547ec8070a4d73f74445526985163f747fe8ff924cf00349294fbb80923eec1458825108e021292cc72124b14996884876508b9498e8f28548817f00bc05f820c831f063c04852618016019292fc9031145497632388a0a4b700fc0a0807aa4b307fc818521181f6484292bc64711494956149808aa4a7191c1305251823647fc08b524f802609827fcc47b1ff149363b885850a31492e19c8726a4930cac1545223a4464092923c5350a621c6c3ac86fca4571d9491552458ec60f3c3dc5243879a046a7fbcff723194906139807c83570f640d5523f82d615b4907523d910a113a91dd1b3240e212446d4fe3a31a3f6c7f15239921e) (ReplayFast.packedGroup 6 0x60e2cc8182a64300cc9ad528788864c82925c441249545de3689176a35f1b0c94342e384da46ba0edc2e303b516e62dc9432a7bf11a4a1053d38bfa4faa9e4c33927bd4da61dc93d2877b0ef49e453198c064da297ac59f26314b7e23392f4a53b118c03f40e181c24b7a48cc603123143de233929ca0ab119c87b4393872641529eec39527b9511e4029074a58b1c74962544581c241ea24bc733092d40ee389903aa8870b8417182658c920992a20cb3d161e1f6c59f53c188ca4f0206bc0d7040d50fe06e8192a87b165c7fd510389f2440aa1dc3e7057d50e61e282aea86f1e74a1354358d3a1a3a2a4c4ed0a9150ce3b2864ea8631a0c2a552f78ad64bdaa16c0432859189e2d886271f854e0e0219382a85f160423f542d85fe453484e8c5a8a27160c289542b81ea02c2867c145219d50a63678486a15f0b8c16f90aea84f13e40a58536a84b04f41af81790229508e0bd84ff027a045aa10c27b00f9247622f858f1239507e2b984b308e21522a0ec4610d92121aa0dc45f090d50662ea8208a82f0d5c3a35415a65242449cd54138b124e8a933c8c91fba232c43f828b24ce4dea7fdc4611ff5504605d802ea81f147422e50ffa29a43faa06c049240d502e1e69220a81313b428a44f189e220a4498877ca80f1174879c42121e550160a484f908c64bec911c01d0042488a900c46702b6028427c92012531500e0a090cca8031c543a153ff883213b423888a0a317140c04a918b27dd4a2e27f928aa547119c95153fd90fe494a7f0c11d01420582416c03f010120ae4158fdd105a21fc7f053fb824248429fcc58f09054fde367848aa7eb13b491853f38c8a1a5c32a520f82d6483a9f8c38d23ad413e9ef904f1bb54fbe0508114a29b107c02e914ca7db1d443be522f8e121d44329877a85ef1c3c17b40c98e46032491753eb842e1a040fb53e98e0618649f3c3410e4d4a8619d861f0e0e1f9495053e587960a9a9f1c70d05ed4f8631a84aea7bf1c1c17a53dd868a4f6e38e9030a7b3201c1a88ff0a7af030408253d58e221d0a9e9c7c927a31d3c3d851a988de46a485f53cf927a1eba909c47b242646329cbc47b272d4f363ca8534a7931d543d8503d8e2e4f22028c04f00a221a214ac295067640f411e53cb86960c1a9e4c34b0e914f1e1a5871720614f161cf8536a4fb49f485f50558e46032c82a53c38de217629e0c79d0cf14efe0078088a76f107c2109332a75f25b4017508f86a21fec847513f869e06fc89f50ed82ee453c876404d809a37527ffc2bf1ffe01d29d6c4530909177638a85dc83071ed40c1855e92171a4c4858546a74f0e5c20853a58ade11fa935d26b057d4e661f087750fd94e362508e94a67f0af419d82bea1ef057c95a48e3829202023cdc1d50e7108ae12385ef0455013699f93991e7201349d68f16809b4e6479c804d1f1e08ec471869505790b063cd86fc833713cc160404d8d963e5c026845f27323ce40cd83e721ee3b1a0cdc19b1e2d4c3e11982c28337238c9d7404d91c64e6479c804d1eb24cfc0cd8f8f0d963e5c1f093b683371a549cc8f390336387486388331fba3e548c98e67261e42ac99dc0591fcf0a24049404d833638747c093991e72013474a914110663f747f38e6723263e52845c58126ed3f9e9c693991e72066c70e91411072218c0978fe70046016402b8f6b086a3ddc3658f97211605dc09e8115012a0d7c1544fe7a682066c70e91411072218c3658f970122058c0bb8ec70b0a3f9a845cec70b0a0f9c99d404d833638747c093991e72431c4198fdd1e2e0134845538180b210b2845cf8902864e0427f8e67203e0a2c0b18084809b066c70e93991e72431c41d8825107a019c2768f950e72192423b908a8097012c026538fa71e3dda473c04b00c9238e44688350336431c70e42c18b1e157a0cdd33f277e3b1c4718e6700924e6479c846303363be40208f9523260a4c4238843108a223c4178863274a020408f81490282051c7c08e951eb200d407a83df00ca06c411d85851f1e1b2c7cb419b9f2a00dc9cc8f3904664efc76388e31cce012434a91930526211c4218845111e20bc43182c100ca069407a819b274e3a5401f88e6a77f4e6479c88e31cce1a5409d933f25f6010477c82331f2a4ef68c9829327714eee145937b277349ac15e52b580824ad29d4c46302994ca62c1847e91cf4e6479c88e31cce118c0408f9505264ea2471d3991e724ca476388e3023e239c2b28141028e3a547ac80f507be06c4432888f276f4ebc78b53b5808209d403e53b3820629c2994c13b11c74ca476388e311ce167499f5329a766238c23393991e72065477c823300f6406c00d8e9501ea040c21c8443265229a2471c8e32767010497d933ea2e70f7c0959172a56b09d40404fe7824a3f9a5aac0570551239e5aa804111ce118c7bb92b500f2119c7c08acd0b0604ec76352b588ce3e042318f7708a609d403b8f5922a23e242b48a91026204ac74a92b51d8d4b6e32492daa75f4e6479c8695057e4eb61468f9496ab238c23388e7890a4cfa471cb551d8e3e049c88f7708c612149d6856527323ce402c92d1125e10ac1448163096215547ca8f8908ee13b42a488e311ce223c43393a9274e01fa5aacf810d2a4ebc7c484ed16aa3ddc2b4846b26e62324461938f27630164497842b02c6))) (q (q (ReplayFast.packedGroup 6 0x4f0aac9c32b06320412a3fc26d28fd42ce05384aa844b42cc112832ea8ff1b0c12685d528fe518aac8c2d52b1b0c64ac65547840e45ec9539546ab1f1b0c33a867705ba0b5c32593d91f8e18e2ac6c3170561562e38887a2ab13028409c811a8f531ea408b558786b20992ac2c35928a1560e3ba90f0ab031594960557f88b614daa05c41f0142489c0a284f92815103e1e2840ea817502c86751578b1e455aabec0a102720332abdc5d527d555e63bf86fcaaef1e74232867aaaeb1bb42535573851208b416a5571879a064aa40d4811ea155be0a1901eaadb1654245463f8e621cb431f556b85ca0ba410255698802554aab3c12702523712ab2c0a70df9558e7f887470e2a14da880c043297e009402a9100a3ff433c91391ff29354fe622f93f8a9f70b94a7d555d8d9a5572ab0d04b00e9557e40291deaabb100416a504f8f86413aaadc40105b155663b983e306f9555e3d591370f9e1f5459152d7827a071a5c5d1c725ae2e2c37187beaaab140c8848114aaa7093436682dcaaa3102436882d8a1eb04e487a554f8ee65322a29c26928a555363b894c8aa9709a416a444f889e5526442851687af05e41eb4ca98f5a4e5a653cca9194e0cba751c12d1ebd227644e8ea2aa8f0e2408d55458052007c06a55438d3255063b88b36a47348e48be553f88a6121aa9ec699166d43d605090f4aa771a649b655398d321914a9a5537a3be082aa9ac773025a42c2a99c87f04c1532634c94c8aa631bcc255552f825a01d2a2cc4f9271251629f5c26927d551660a8804309f246440509458aa2f0ffca8b552d8e5a1cbc40e552b83a203740e655298da25472a3cc26928f1549e1ba8ac4aa4b1b34a8e55238c8a1a6c32b55218c8a1a6c32a551f8536249e4938070a3b7476c08e551d8b42122a8eac071107620cc4128fdd23aa494aa8dc3190561546608f81630399545e13482dca6db04cc9b645b18c8218fc2d885e0aa2b1144244513582521dc489a468b8e521cac345551389f2052c29a549385fe524a849c45f0b36424aa4dc1452935544698c93690d1950262b69408aa1f05148665427a84e1e542d5548f827e523aa86c403027a072aa85c3c3070a22f2a84c13f09f23b62a83c12f0ee242c2a82d16f2019540e1f381b0aa03108c0ef802ea8771acca1d54ff8e321782a7ec93b0f5d53ee1a2832ea9f301642169155a5a2089c97e50eda2aa43b2a7bc0a3094d53d60b1892e8a9312c40b18548a9e71bcca78d0d90ac553be146864903aa465292ec06b24b953b60bb92eea9d70324183871d0a6553a62b78b20a9cf125c21754e5878a1032a71c3c50551538632293f4a9bf0f8476a48d38ef2234aa6ec163219d536e2478fbf0199536634e94c6a09315b49ae812b2091535e32284731141535632284731149534e40a8410a9a303dca4c54cf87921ef287fc04321fd48c60359230a99b0f7ca6354cb845a082aa5ec04129791fb61f387ad0fd90dee1ac837aa993191432b54c7851a0afa912c1412449507e276941ea98b0e741055249864e4922a61cffd24a553061ba904ea97f0b94174820aa97b09d4a5c54bb8d5225d2a5cc15900f152de17282e90dd21be42ec820aa96b0d6413354b3894a1bf2a58c143023552be06e832ea95b191c8cf54ab87960aa2a45c6492915461e15f8163230d43fe0a290cf014203540c2818921fd52a60c5914fa29e0472a53c64724e621cc32c48d38362234c28c54a5851a1a429e2c8b112094806894814108ce13e487b93c52401238e23388e2a9474ffc123c8d126b9083e123820ea943029408e549f88ce52760a4949b89f214daa4cc123036142de9ae8779216d525e846888ca92b02840a080cea92702840a18c5aa9230524a47c4f90231498e276856d24c5523602c842d0bde4bf2a28c4ff28a14bf649792fd25a1522e146868ea91304ac2b6935d11a64412a43c8c511f9521609381aca44f13e4913548387c606b2a40c127025a39d290ec203243951fe103905f05b945ee00e917aa8fb0b94174820c965b092c17e82069657518408d80a723dd2ca65948b2b0c0a2cb2a3dc12702663b3a0c7c055031d51e617f814f28ef0ffc1d7547588a6116c33c547380ae4602a38c2a5012951be02c892f02fa4602944c7310e6601642174ed982ee0462128c26d0d8617541269289040e0b941284ebb9d7604cc76c546d891e129aa35c3ff08123d72128d46b05460a94850840504a20b72a35c093012a0b5c02a817f1f7951a6138879d0ce93b762b485811db9519e13893c0a437075490d51e788ca479a8d9c12923655196232867308b614ba165c20725ba0b2c049523189da192491854638d864d42a29c24b28a50eb617282e70759518617582e702353ea62bb858d1f51517e04881852301517609f8177229e409291ac1432469516e050814300860bfc06a51db8a06476a9b8c57726e151660bc914d21e9515e9748074a8ab060404a545385f2081aa28c0a1023946de3909030a14342848db544f8b5614d2a26c73301d20cba378c6e30de2177a944c7312511512e0a7909d038d45f623b917c990b179c34f87ad1909512638c85dea8671a7c3d68b38a843037408253eb85fe081a950c2bb25413fce2378ff2a4270a6c909528188ca4a0249ac69d126942e603390b8a15f00dc857504f8672413a9adc46321d5) (ReplayFast.packedGroup 6 0x252b23c6450d3a452ab22c69d225d590e38a8748ac83062c2af55418d665502b1fd39b107620e448188852336113489a4555925e12142aa93368b2311942c8563d826e215c44d54c1902218bc3a252ab8fb65302120c2f525560902abac6290e861d2c37283190be531e6317900498af1b84aba4c4d989a315c62487d318f1315e3e887e918ad31363f287e30f963132b1dc04305fe083206fc0dd01be0242b1cc7c3161958deaab8b26a7fb4ff442056358ee242eab19c09307a20242b18d38d1f01540e2c29502a573010495c562f8e2a1d1ab16cabb15660ae4557562babf234e2b14c2a90125589e2f2948aac4b04ec8fb5623800a1ce2b10c46f212d587e17382e507fe09c41d2561d84da09342ea8206ac3711a40a6561982a64d7aaf8c13f2be1585e2598968ac2b0b9c172826f2c293576302861f157110ce2198c9d08823572b0ac3ff0749584e39c828d10fb21f415e4cdd99ba0a341498cc8ac2335ac1468d1cac1f359c1468d1aac1b12ac297560b8f7e205a219c4331a91337666e828b1a415826024937a940727d41b38a02ac0f0f7c4b15605846633fab01c0fb14d12bde17382e515db2bb457b836f161958062268516875b05741d655ff8536192449355fd82c651421d6c79d075957ee21a8d32abf310fc64b54a989fe52a2686c29b1a1957de0a595f095e303ec5374a8995f62bc41b38b06950f0b9c1728a89150e0d9c54555f582120332af9c27b214557c627c9460abdb033c1a480d4abb309c412685d528c60e8410351ed88ca47b43cb8674a743016420f9337085a125c2f793a0ab7309a43ce9462aacf174c8f35521849a09b42ea9463040e19043cb93ca858b57341629008a6173f64a905009a646372a1c3c43f25f10b161628387201235fc21f838680130024007930aa013402421f950f2b72232c41a937f2ace01ca804c43f2bb256e44658835257640246d655d9887e56e4465883500e6049c6e04387ab9a0e1c7b1555d90c6446a1c3c3871b9952c6050836129610e1e1c38e14aab304acaec5009a926516c8049336a9031a5c85c4387858a0e1c7b8939581f64a5c094857f1072218c87f526da7ea20ca8e3c81f10361d043da832e870f543c1c350ffa9ea06a21c3c059083e19140508145219e489c0c290ff266e10b49ca84bd005e1b9c37b84a300863f0c2f98319054604240689031070e0dfc16a869524d943fe0198645219e06140a28651266e43fc25e86950d9a128c2d585330ed642ea87fd0cf030a489c173818925123ef40a28059266e10b425e85ef0dce128c8e390ff0b6203841a580d0a727126ca2d526d9eea49b4778527f8de649fa2dac5b50be53e7e7cf856d1f454be621e8dd28f13110474942c5858a1a6c23692f91afe1e246cc52f9887e0b122dbc1251c2d0b166e682c508863dd2162d5cd1ec6373470a82c5008a01642db8e8d1ee256cc8718f728b6f16dc74680f50242040c0a58a66a06f058c88d45b78066107c02c8f51290201d441b884f1d1a3bc407a80b1013200bc2db842c858b373470a803300e220dc427883b104a240c1628269049a4be481b8e8d1ee203d4aa68f7b2aba0a247879253228f004c8a352f99d1a048474680f504d2052c0818b40858b0b146e651c7a2de0cbc1528096858b3d449918059251224bc96890e302c6061470a8e8d1a7200cca40932101ea517caac88390d9a471c3a082c510c64be28b5c16306ce069a20ac5d322d5097612e9393082a0822a5cc03f297155ee126957aab1f09342ea958ea347119c0a4916d09f2007408b811b079a468a8e3c24d2bd90b1615282c5238d53ae1a494ea9b0310e46c055ef8316025aaf6c6cd2aa60b5c15183f8abd713fc0c5855cabd31b1caf255e78b064ddaab4c2692ad151963c89464ab5b1194ad655e58f2219d2ae6d5e3086a5732af1c4311b9957862c686a508fd577e27f818b022d57760c59450a4470284a58521b96724c94553484b88ce45b427c814924450d6e137814725390a66144921b1b6907ae17881d500d600f4429884b10e2209441081eb03ce52b4132809d013617042e2822f046e0a641ad55db868208f2aecc7790a31575e2508a72abab1a64ae9c7ad1721574638e830a969312845a455cf88723682ae6c4391b99572e21292872b9310dc6e955c7a3de55daa5bd56b04da52daae2d34f1ed921ce4398654ab6704bc8a095b31071153623987ad0ae212cc2a655c3807601d2ae0cf7508623da260cc5c31831270e4e181e5139556a62e195a8816300f409182f1016155667468f512a723dea9e2d3c52ab156fe2188e12ab7b075413255bb8b5631d2adcc58926c91e262c48788ab6f10c475e55b5807600e473f54b984de52e2ad9c88525d951263d68c6ca5af108c22884590cf2512433b4d778706058408b491386a2244a60ccc19179e183460d4d759aea35dc1974cf782ee4b5a67accf519ee0cbaaadc2710d8e556aad8c11d022e04f488455af8dee17caad6c79d2a2556ae2aa84bcab53191434b891aab4f1e54a894789a5d201ba160c78905810e0e08e811707060e2c16e4fa98b063ea2ad2c5851f3940de09081291d391bae3759036ab471b9432755a1a5d201c2acfc34f020956760a782ff0749566e25180a3019d51660a89458ab330e74069559782f6165c0e655958496091419753c38dc6)) (q (ReplayFast.packedGroup 6 0x244439087170dc201e41728b1b091647f41fb8b2917c70e1c7ba4b299f7a190258dc1c523f92a969f78306922347f41a48613860e407c84a81b927dd15165938b1b0a8a2a92303c72d0e5e205a12ec5d50c8107ce0f9915d1eb107ce3ba87731f0101e62fd903d00f103065f186070c16188c5f4407981822ca44888beb00f217ec309873106921c84183820303e62f9416896cf04b92fae1fb93309223182c488449989321da437e461397ca184c88a4be78e5e0f24a7d4be597ca01e459482d70c2607fc98d80c097cb030459482cd17ca2f9c30f8b2f8c1a2cba5f3cd5d15752f961e28731044e53ea598c60916612f8e3038c830c1e2fb2060c0c115a52f460e2810881832ca403c81ff01812ca68fe807903f60b4c309834905ca0fdc7e68b288c270d241728bd105a647f41fb8fcd0c252f4630d861715792f3e0968e8e81830b44988407980f203025d5cbab0c02186c30b8bea97572eac305860f17cd2eae5f1862318f92e9659486138c02184c30b8c82818317ec060834904b103061a493c7236e4c4416880c11836188c5e740c18c362ab203cd3ab018a03041a491b7278e02ec064901f27ba3f14b58822317ca0b4403c83252d8a2e945d585ff0c322f425d5cc2317560dc46004ba585a22e940e284091eba36ac7ac86c91ea2161c5e68619182936ae2e184431b552e9616885fb266a205436385331eb2170c7548eed1c0604a45d256c597ca44561688ace8447088cb624fc588ae046a5f2cbe51f8a31fc88a8c7cad9f0d24172841f24125042b62c22928214a66287850d1621407e8fe81b9037e5b141e1901f08ae4a62b66c3c322115b2e02b8090ad93015c1518096ad8f02ec06280c928224ebc4b393b7098a25a2b62c34907860c1c3719108ad875b04548850915195b0654b8b170a162c92b5fcbad1e761a6c7984bad8d6a1a747bc4ba5974e2eb42848ba4a8230314a0856b1843a5ac2b5ec04125f55aee33287a4a133116c2b1909907a616543dc522ba95248ac04a54318b2a1b4a981c16b09da11bc2c188411196237c0459431265143c63b890f0a533114c94c408780d23f74450808709d64c0ab5cc743200a1c44339510fa52e04a4887526788de499c98456b790fe14e4146801724a55ad60b58c64ad6707d41f74a8f951e133454856b1843200ba05ec0bd01b55abe38186110e4d5ab63af87b68b9b1afc2e656ab88da1a8499456a98bca4e02b53c92f01220154260557986a2558a2e6c5cd23de1e2c2e986748b9b19dc33c85d30b9a55e2b52c03700c95a8e2e18f7ead43118c92d4eb98da2121a754ceb90b863aa2b4bd6971d895a7e1a88748ad3b1b44a03569baa922402b4cc6f70dca129a88ac60917cd31ee88a809297cb5a6463d8be50bfe2fa263dc6190c1a31eab4cc61f0c0a18445f156979d8e170c75556958c5a410ab49d2871ba55a4630d968783ca3bdaab8c4632851501e2ca9138905b05644165299a21202842819220a4cb0c9418b8252831b13fc94c9225031a4ed4932465d8f0a19743cb9406a45f165c0c0818f012a48bcb4390d8aabb557441c542da84a50b202dd0cf244e051402d9570848f13b4a6b8246ad1f0f1c206541382c6504ab46c16b27455a2e2319162ad13124c248811a905b11a413d882cad0f1bcc27d96670abd48be2ae856109fa599a45dc7df06d60fac45d922ead0b1d443bd861d8c3a0d721f9c61903ca4aaa1f7c34727b50c361f9830d07dd41be383906f1bb55a0e1f590591bb55a0618c832b02112126903884926e1371e6e3967f846608ec77b4dc79b8e08d46d54c558f5631528f8c46523e13b762c18edc87f709a41fd546fa51251ba49ac47b126953061a894c0ac2b054cb0a52438142490a90fc4fb243d51b638a946ca8c709b4a314cf1abf233c26b2d5f91ac9462623b9188a85b053ca16491d89e624728cac06b2329242e23b890aa6eb11dc9ba40bf808602fa923c45b248d59f6992903501294bfe2bf92feacf7058c08b567982c64a62b3bcfdf252d59d623c80691fba22840079206ace716547aa54358c8a11dca1a54d78832535ab13d6272701559e2e69566ac6b191492f8fecac271a8cb095343966a12bc55d53058d963d7292ac3e71eb942f6322930498d31a8c14990bc98cf1a64322963498cb11ec92a40a587ce03ec9a1405b80b6029421580e92049318e2148c5d23693116365951c98872dfc2748c62988331046218c450fbe31a2621c7c50fa6310a620cc6518821f24633567185762ab2355c6ab1f1e3e5c35c8f388d5759c479b86ab1e7959c635986af1f2559be28c88db107a4502b36c3d1232159ae09995c2acd33a142508f32a98b5314104566787a61ee2ad4c12f2b515996b1982a8991b385c2508df699170f141e881ce990f322c6468c86acc73154a204c8d9916323262acc55190e322cb314c558f961f4c3e28c54991b1f7c6464c8b8fca1f3c64556638f961f0c6284c8b8fb6322ab30c3230df612f2b2fc2c9069a5392b2ec04d0b8638129dcd3b901114e8e2b993a2a47f049491f565b844e16d291dd1b3025248ec46d8001107a4a52a58c503296147c63c891f0acb30f8c0d8565786b24b6a8eac28b23a959560448001024a002c48f4fe19fc24b82b29cfdb04cd594644782beac9f051c8a8564d82b2406ab25d0e3031652a4b24c0572956) (q (ReplayFast.packedGroup 6 0x55aa02fc085088e17ec190831f055e58ac374831500be2aa430b8cda9553017c04284470bf60c8418f82af2c561a54374831506462aa411d80490d0e35d430bc6c50e8a18ac30b4aa980be021422385fb06420c7c157962b0dd20c546568cab05261b143a2861680bf111c34a805f19a6325c11d80490d0e32f466e90aa911b431c7ec8fec80bf111c2fd865100be0c8418f82af0df21ba444685d915e922362fd869515ee334c44685c31a123314343488d8ca217ec37486f90bb62bdc66e8bd8810b334c64b831f2c561bbc36586c100be0c841578695010a354a223c05f2c561a54190831f062a0c8c44686cb0d8a35bc66c8ca71ada0a4c23d919300924ee4420884715ee20d4846888f057e431c65c8af5008216f468f956b0cb6465c13a836b1a5d021602482930d0e021415f8233088d22366698cdd192e017c190831f055e58ac34a8d490d82021415f82bd0466354c223d1931082211c41a908d121e431c2238d0b1a0e0f9caa6893519ca34143ea859d15bd111e2238645126a223465f911f15e922363e494c8888f35e465d83e100823d6413a956a810b012418f86f50f720c8418a8323111a222c8468fdd232602140448d751af6058c2238479233635ac0cd8d668ea70a04561468b842a0902315ccdd1a4e343466746178c2e18043058bf10cd230aa30bcbef185a19a430b8c2880bf017c18a832104b5017e116962b0d2a1bd4374831f062a18c436586c10d16017c6938d7b195a18ac20687a1155234c2315cd270c5632f4863883b111e337415e462b808209d4a3e41ed88c64ed202fcd230d2a58ac31586350d961b0402f842d008e08b4190831f055e07b2343c29308f64ee20f6c31f0dea1ee466e82bd15ca2b84574888d0d0e42349dc8cdb19be33243e1902c80bf1a2c190831f055e0c8c175805f1a4633744ad81ed15851a2e190831504a518ae31586ee80a319ac3e18a16801311b432288fd118a1a2c48288911fba0a4c49a8ff901160afc99f83b90012150c028875326c12f162d688f511da172a5e1d605192d2f066a9828d1a212efe32386451a412ee601c90b0965f3f6c98f4b01911a21fc8cf4affa63a34e257dc60b14992bdeb3f8321063e0c541918ca7046a324257ac041297d2b2e64b95fb1a712aae57a836716012aa61f08af6954b2c8c59287c3164d2a3e5978b3493ff3a5470e81211d8d24c621184590bbe178435f861c915b1da4879485989fe488a341c7c31581187622886790bc1186658d93c08b6f0f1416684128abf1c842f0453387920c121ddc3bb1bfe16dc6fb4079a6d601e224ccb872b810eee1dd8e8f02423b021ddc129025e39ca064c039019101e603c839107762b4c26e8aca87771c5c03c83490e8e100c084437188c60202111c7c3259d0876196947284332aacb6141b988c2121209bc45108b219ea064c12f228247d405c40bb851a400a03cc07906921264192840b038a02ec0838219043a5b1a05dc34900f21264192840b037e06e480f80bb27de417a05dc34900f21264192840b037e06e480f80bb0e2e2a9205dc0c90176407c57f834900f21264192840b038a407c26c8afa817703241a4807909320c9420581c5017610343e081b90446143c38583710ea21a0c49b8931127224944548859026e0c1c39083bb0a6613645e193e9178d14ce03c834909320c9420581b915510eee1dd835c826f0654054813684470d2403c8499064a102c0e28b250abe03260648b17069201e424c8325081606fc0e280c90a662c4405d834900f21264192840d0f82102c0df81b9203e03242868223178a30fc1dd83710ea20d7445693ef12720c1c37f8682844702ec286834900f21264192840d0f82102c0dc901f01921c0430e8a8f0c32183411183711e5a08ec6e2422381920d244ff8c3b187a1c84111830695f315041e093d0951f1f04286870127ce248c4838af90d070dc49f6461d97822f6c1dd83710ea218749f640bb817601e424c8349064a102c0df81c501922a3c54840bb869201e424c8325081a102c0df901f01921c5c9e3908f1022201c183903d017618ec92c8a8281770774196822901750efe34183be8c27184c60a8bb8951f2a3c5464b1f952e2a643e18a9495472f5430c8c1c951f136454a46138fb21f1c5df44998c260f1c80f83490932116c54744998c260f1c80f83490932114c547ca8f023112661a48499151f06fc9eb453f8bf617d45d5449980f214fc24c81c529a5126680f8613078e04549f792e1092e0d24183871709322a3c54a453fa03e184c1e3811506924fbc1838721003a417c24c80790ce601ec1418a828933184c1e3901f0692047c29f81c527de0412062c56f215902ee18080bb018a0b94a08950108ae11649db84988a7f047c30983c717ce407c064834915460c1c82f94eb0dce2aac08a811925c20074229807b1f7e14fc7aa8e29025a3a82555c11f25325b02551d01f0c260f1c58f455f89b22cea2a2c4530abd14fe2a2853f155614f45514c7d9eba3d542ba8f50963f047c9f7453f8a7e150458f4613869201e420594fb0dc2184a60ac7c317753006368848897db0774104407980f20b448fe81c50812477c56984e315992fae23d86452a3d2fa65f48f51086a3d3a5f4d5cd1b852f967448e0f025e3d7a594c12f1d0d2c6e22a957e92232b541b88ac680f3) (ReplayFast.packedGroup 6 0x17ac2e48c8f0c8a11cc8bc94870cad345e27985349a2311ac9d24d0da41210ba685c233009211bc9dd4d0986a21d1a683c3450722103203cc0fd00f134167c096a31de533be35f95e499cb0a2c8ea8647000a00041308fdb26f5337eb2e8e1a99bb3cdc1458f1499b70a2c1498f1898173ccc78891bf1cc130266048c0a995b115c6564cd990764aea667c21b155118663ce86189993074ca654cc584ee571a5fccbf9163518669e08bf90c31330e23795a098e731c463987db188d32fe2cf93cc882b47c435f8414997b2c9459187db160d32ee97492ba997315bc65bc07121224c2220ac415250132d67ee86451142003c7fc4cad995a19ca114c5f7202208a404944298e661cc42144c2780e23f7c7fc4c258f261afc33a4c2386360c5c0c9466d86924f5a330c6610cda1172604cc2318121f0c6034c238f9e1f246114c0b984e302c3ed8c24995f56640674cad89ea559a0acc159256932ae1a2834d0415329e3c38277026d0ce619c906e8f171c6c253477f8efe1e2c87947878f0e1e648794ca589da1dc48fd4b0196020af2651d26522d10c1e38e8306993b11a492d47598eb2434a649c325062e096a2acc55926a5084e10982b72bb507de10b868903ed32461e38192991f084c15a823c99070f8415f4c7b89da11dc9474c3fa1ba22949598514987b44347aa4c3b85363f8a61bc64508de0a6c493800500022cbc9294c2d9fda23f44828fdd107a3fe400080709857557c12e4c29828a13e486792430325307e7968bd584662f5260ec1770272476491693ee983747640bb8139231530661a6821b04a516d68a685b497fb028c5fe4c1599864a246774bfd8086057417f84a301a913ee27d845c97f3116c901922897e31a8c11d93bc8d2711e414987ad0d252fbe146939e97cf09e487b4bdb8d7e47a243ec87d0f352f66946890097ab1a749de400985261ad447e8905120600244628891119a24d415f87d526c92f1e323914a977f006c2154babac4601c257fc77926992bde136958e95eb2a0454982bb15152ba6020807a8a4b1494a074ae5867e065c9634ae186a21d12565c351102658ba286c1a30a1a41dc9654aa987a252ba551c70d06ea0bd238bc715282d0c2638b93ca81d71c5c1a5830881cb03ac0724a8791de226251ec715204d1beeb5690610cf11ba623686a5285d0c160af935e85d358ac51e8d4f1a461bd437486fb05ca0ba465896a1171a58546708cff1a560bc41828d3f095a1e9c3bc84a1186d0c1602f92d485d3017c96a805f060a34fc1748d2b0266325c0198a3d1a9e01d441c88850ef213b42b3851485d3017c1748305a28a350a174cd2307fe017c17382eb0a760ba42448453027a046a174cd3f147a353c02f86f50dd20c7c18a85a10e8e355c182879f05d128f66918a3d027a587a51ecaa319c234ac51e8cb11a4657e469c82e705d657c409c8d3f022a04cc54381bd1ff52a8e6918a3d196257e469c943d1a8657c4ad98d3e947b589469146f98a42129a377c24d040d14fe14d852d8076249a28fc2e705d613fc7f742e98ee20ba2223c0fb14f510ee51e88a4886718144ba42e998aa321c62c42cd8d3242ea042c1bd0121017e02f80852bf20ba41668d650d86358c9258085059a359402f853f0d86111a166c53f00be1b3c377843327020b32219c05f0d9e02143648d6d2bf210ec17442cd810a57e402f8d5b0d92357a163c033217509662c9818121a9021602f80850d9e2b2c02f853f010a1b3432886f90dea1ba417382e5083e4b4416682c70c9e09641d383a50f3e14b428f42598ca21bd437482e705ca1e845fd8d2a810b352402f825908660c5437486d10e8a0b3c37786510df2021402f8259058e14fc049801b059e52da219c53f00be096416392d10866358c5518d5a886714fc02f8259058e4b44219425984b22bfa551c43b193d096632886f90dd2176418a86e900be1b443a2853f0dde0c8417282cb04b22aa45518d731832342a554cc1b17a62fe460f86032d0d2a8e02f853f06420c5417282cb04b20c7c37a86d10f722aa460e8bfd17aa2a8cb434aa980be14fc190831505ca0b2c12c86e90da21d143778d530f5a2eac17394a91ad124b68c68fdb2379185e14485db925a431a29fc53f1aa6325c6588cd3218e20cc7ee91bd1a2114feafc805f0a7e1b3c69c453f80be1be43748321062a1bbc69c8d490d921b445c685d90e8a09645d542e9993e1b2465540858bb62eaa02fc0852c560ba436086ef2702017a042d62b05d2017c18a83210d82096c37486c50e8a185c04286f90dd20c842ef853f1a91185e190831f003658a2042c085297d0ba6174804c888f1bbc9c042e98c2e0c8402f92fd177e111c17382e91926345c6578d1b218e019ca54883327fe3472174c05f1a46111cb15831f06420aa497e80950c2e05dc049801b0df217e434a86f505ce0ba465e8cb5051a52a457087bf196e179c57487ad19721b2c65f42e980d60c8497e8bbf05ce0ba46568ca3191e3274a54939b083249b465242e980d60c8497e8bbf063e0aa417390c7107620cc481888f1fd616f4174960f051a52a46b093ff2c210ba617482e515860af4a6582808c2f017c18f8321055258ac37a86f90c9e117c27c8c7a888f58ac02f86f90dea0c8418f84630552193c049809518f6006c08892fa80bf017c69140858cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x46fc7df802d00420954206839b072a0e64af987070d2a017c3338787041a34946aa8d03196602ec68a47078bea114488a8787090e58aa2fac45908a218d4319867684ab46fc01383c507920f1c04b825527b23efc192c97512f21f2c4be42d385e227c212ac423083e19ac81f89cd13ae26fc3448d72844f3efc12a8227064a1c1c1ec8351069a0b4c2fa89ba8e0f3efc8fd92e5136e26ac3ef89ba864b089c12a8609237e3cdc6a48d4d1f7e1e1c7ab83e1064a0b4e4db834d1425089e30491bf1e6e35246a68fbf05a6089c3c3866b1eae0f844e2422785a6089c09b870720764aca383cfbf12f62714198c7db12f1089e169825506620c6c1138609237e3cdc3288fbf083e19a43ff8355068e0d4c8fe872514c2285c52789f913261c1c1f085ad0b8e23c44139079144e135483d8a348e4b095416986690ffe0d547df8725133628543ec8a0e93371f6c3f08a408e4b3efc16982550cd21ffc1aa83470c1246fc79b8ca7084610841f08775142a27ac7bf87c306f20dbc50c899b13fa148c3929032994f0b4c33487ff0c1246fc7ab827704ad1ffe12a8331044e18248df8f370ca23efc4da9203135626ec4d9891506ae0f842d68709134e25fc2e3940111e226b4413907885a709541a6895484ab089c30491bf1e6e35246a68fbf04aa1e1c7ab83e105a619ac4d189c5139a597c3ff8f91137e1a244eb42d39f7e18248df8f371a9235343c38f5707c20b4c50983258d4e3e42169d1bf08ae00ac98e4255844e18248df8f371f7e116422882d3245a19e433991d523f6329c192825519b9329e8df84570056104c0e18c09837a045a1b0c02701250b4e4aa8609237e3cdc6a48d4d1f7e0b4c99a83611ade0f847ab8277194e4a046045335a37e095a1b0c609237e115c0158361263b10341e383c302390d866a48d4d08b2115c2108ca726f20d843b44d6f9f7e286450b87c30e962852169c6091f2246fc79b8fbf263635bc76282d307ce4cd44ec4d6fa37e4c6c3048f911e6e4c746b75335851a3c5298ec02b0ffe508ca67531b87a6442a6b7c0271ade0a4c98d4d6f9f7e1d2c9634cdd936a009c1e283c9078e26944de80970d1235ba2fac7d71371089e211841f208617d411389a50c1246fc0138cdd2637024c732501586324052304c60925d317ec4b892d38846107c2f852b593761f244de508f8aa612ea308ca550c22292280fc38115f70e5c08d46099f7e46fc30486b9256909560fc82548c133efc57d908f0c121cdc52c460da03e183452c46098bf648b49728351142618244d5508f95f617ec22c84512d722bec84785ff0bfa2962847c3d9237e3efc969908ea5cb0d54916508f8bf6108452c91fb149a1ae4875866f1a46349484752d38e6e3efa946c72f240b1d5c8794aa386662a8a57dd205251a18063008afaa51b4f8494692058cd248142fd92b30c1e4b4a96bc0ad1cfd4b4e7df873713714b3e4bd89790fb6258a902d03b0cd2179490252c79a7e276295ac41f1e76179c7975203a40626ea83bd07712a94ace211802d00424b9494cc7130bbd4a36300860f13654a060168021122a492e81d82048c1b18344db49e593c2278c3eb89e4a45b1164228906b0e8a1c4c33951fda3fa295a902c9d30c162732901c9ab0fb626e28feca550fb6284288ac72f222910d66d08ebd086a3afa8fdd0d314b629643ed8a12a3ab47545208a430fae28fa8f4c4311b9547568ea8a5b0fc629828eac7dd0fb229628dfd41d233546867b88f65086a373a8cdc41f23174c8c8b8d5e31b9545a68758a5f0f9e296288fc9f10faa27ea88ac9d713a21f2c4e950eba1d61f4c3f28a62a20b44143e987df14c9441652f87c914b543ae50c87cb142943560318992a1a7434c50b87d71429434e3f287df14c142b63f28a40a15725e43eb897aa123115c015811f0235423e96b875726f1421e0b591c888eb11d4672507f8842107c4bc84e7099a25349998968a0ef18344bc506f8056115c08e505988623dea820cce51e3540ae41a9320a03f181430489b8843f087c2fc500192e219fc4be4fef8e3a082a7f1c4570056266c1bc9251142d3f7e21f8dd89fb725741b3895e9c1f115c3718e0e9f9b10f47c94fc5883e12627e0c6bb0d523ee27dfc41f1ebf3dbc21c8dd89ddb287c51289878842107c27384cd130e4ccc50d4ea988a21212750c451090d3a2618d907e9c5304f40bd92e09c1f119437987852341029e05392049c07482c8824dc581a253dc0664dc388c21b1487540a785d6029c9bc417582ea52826d5d5b31f0935ee35b8f3c9af3201c5704d75888637326b9cf3b1adf336c7344d6d8a3a14a49284d6bace22b426b4cad1155a0adc5614caf81a632bc9e34d6788f213b48cc46878d3a1a1c14980012001359633588030f49333e1a98cce9ac71d5c38887f10f410b4e1a682d3210d35863e1874f25a5357e1748ce886230aec11e831107e135761ec8695057658b26adc75d0f4d304681584db09ce304269fc9e50fb6278a69cc4ff2c81124624884a698330f1c1e28094861b410418642c985923062543c2f5150e3f02698c0e92b552c063238b009a5f14a4404905a9a4f19bc8b84d21873e5aca68fc1f5270d34761a283910815346e19f83f120b25aba48cd03b0ce917ae38994c08b930cec2d6821503ca1c3c17a8893113223cc47788791232) (ReplayFast.packedGroup 6 0x26fa169c0ad06a246fc22b802b263a00ac05682430bd61164228867b0702115c57d42ad85560c944ad4243815a116422882430ce6174c684845908a2090c33985d30baa02b405d91bf1f7e108418782ad05a60cb483942d3863e0b4a156c051237e0ab2196c329065a34546aa82a9051a279218fc45908a219e41c0839707223efc8ea84570042108401587690792104c0e280cd1c1e12b48558a59131e1384511430f88b2114433c80ad237e0c7418a90f305a60e5c87d42d39f7e475422b802b082241f4604424392ae02b49ec91bf015a0e6480a8051045a19bc211841f0bf218e211fc02d00425062113c423083e3f1a056c0ad12c50366121830f047d02ee8df8609017502b630491bf015a02ee79b80bb26c63cc205dc41f08623cba056c0bb1f7e02b44bd87c912f902b602882bb12ea1eac056805105763efc1f080bb0c12089c314862f01b21f8452b8a4f0b92477c4fc40d9817625ec05680510176089c31786291f7e0f7415a833b0c121944210841f05a6277451d8a392cce1cac10a87090b5a1d343b185c7140223ac17088f3113e20a498c80d9096a436451542d380a20ad48df9325004e0244155895a844f3efc198897a815b3efc1f38051056a02ec1ec8609237e3b1411380ad258e47ec1e987bd0dae165c153c99b14c21f9c52140ad922a402c4ae891528021824010802b01a63a4c4b380ad1299089e3048fbf07c23d5c02882bb01760084015910505a61a2448a82270f9227eca00900b01a628a48388994844f27544fc866904ee5a1c52740bb8c1246fc7df80bb1a9a352479b878707c23d5a05dc051237e3efc1cd80bb05ca1c7411382a721e61d5c1ec872485a71f3c16989d6854f34941f08d2c844f0b941ec822d073e1e1c194832d1a4a0aa489e40bb80a208b48df822701760ab43c38d25193608cc68140bb80a208b411391bf1f7e02ec1538051045a089c1cd91bf1f7e11642288423139a0f846928ee522be3ccc210857d063e1e2c01084210056107c06980d5266607045208eed07df1324515431f9e6612a418f8e848737014411691bf1f7e1164228842300421084015872d0e223fc48ef9075062a089c3c3915f094e034c15383e11e663a14772831f89420bc44f642ad9786348a153cf2d1b8208cc7754227805a00842ea820a8177348c1f08d2a80a3014405d87110e5a0e6c22c845108460084210802b1fe2477c83a831506aa25fc3c3915f134e0c7c25389a9135a034c1b380ad1d0d02ee02882ad044e108c20f82a701761fcc7e48636826f04dc51140bb9f7e0e6c15380bb21d60fbc028866b13a61f3c4eb43ef88b2114433b82d314b10a9e1cd805101763efc333916900a2089c1cd82ad237e3efc210841f0e5e0f4c3ab92c320e60c84691962b054e0f9c9178ce8873702ec11389ab073617d450a8421083e13a44c193330ffd0e6e05d89ab00a23efc3358a1307361c1c875439b817601444d5866b14260ab47df83d325860e6c3838a14873710843f18a0f0aa6282c2648a09026f1c6c37c4051855a02ec1138fbf07de04dc1cd862b142a014450b90350fb2283c2a987ff89a2282a315cfbf0176089c1f7839b21a604dc31582d30d13298c3e48a608c5746fc156931b07df0ab405d8fbf135626ec90192b50fc226c4b3390350dc6154ca0b89af09a625fa156c0bb237e3efc01382ad1356269431589bb256a1f844d8932507dd18ae7df91bf01760ab44d5862b0e5a26943888689136e1f4c15c89bd1a464812344c2ad0cd6268a315c9a51356009c90189b90fce1f3c4d889bd1f9e0fbe04b8324863f1cb422c845108461d748af958a80a328548758a1900a2284a169c7db0f9e29943358a5e855b02ec1138fbf05a60fbc4ec82ad07364b1a156cfbf0c56279c3978787063e0ab2315c7d30f9e278431a89e287df0b4c05d91bf1f7e0fbc31586890e5a1e1c5e08d228c5746fc013872f07aa1e1c04b862a8d13108c20f90eb0e4a284c50c805f207e1e1c50886891aa91c9687587250f9e296433589d28e4b297c33589d687ab0f5415643ef8176089c8df8fbf004e0e6c192809707de1c9453087e70f9e290c9928a648e4b3efc4cd87db0f924c9453143ef9f7e285c50a87c30fb228649928a0e85a702ec11391bf1f7e0b4c1cd92c706c20c921cdc45908a218d43198672864b35cc1928cdb05363c12192ce47051a3942169d1bf064a0b4c93288bc85a70c947df91bf044e02ec1cd8451004241bc03e83ef237e3efc335872512c627341f08ee505a61fa450142d388a2008403d814d036e0b4c74247259e5a258c4ba8fbf0fca0ae44f1870786aa3fc21cdc457005609f42fa8137138a274c3f387cf1392275c4a48fcf02390c9605d82270e0e17547df845908a20e6c4a482e71f7e11642288423005a008445e875d0652457c87990470e22083433583248e0f089c05d91bf1f7e1c1c2ea845908a21c9433b96b30ffd27f64e68f2d07ce3ada4e6c3e107c63aba3ffc96312ea256c4af895d05720d9c79647258cd6255a383c5d508b211441cdc6730c6a4b3a05dc227237e116422b84510842107c4aa834d017604dc1cd840d06520c7c1e483c30ed241cc33986c124ca07d45f4897b12be0dbc4ae439b844e255405d8137072b115c015901e84ab0e0408d413788b2114433c8631026d02ee4aa834d044e)) (q (ReplayFast.packedGroup 6 0x108c389862f0bb1036606c8427040a25440288fbf01d614a46b183610fd21f4c52340eb85a6014c0f1842712a201447df8423005a008420f91df01d6082c19687130c4a1f7c2ec941714a627d44c789b70bf6085419983750e1a018c12042d3a3be3efc9f08427045a0bd48828053040a2544075832d0fbe1f842e440d9884e3efc06c833105a64f848824331884e3efc4a880d900a6477c075832d0fbe0d940f18051084600b4010841f298a1c4c31285d9282e17ec198898f13ea26dc5298063067a1c3434542d380a625442a984271f7e254406c805323be03ac19687e10fbe172410240eb805a0084925820c80a708144a8805305a64f1c0ae80ea85a7014c2138085840a25440288fbf12f21f6c4bd8fbf0a520e8438e90570729014e213820512a202b40288fbf05a6014c04291fb009a17d453089f70ee6274c0a58eeb03ca17ac90145f5810a3efc2e3c4270fb625ea042c053084e08144a88fbf0a5202142df90ad147d16fe3f487e714b102167df842700a625441028529072a1cbc29582d300a2108c210805f058216fc3f389f70b8e079404289d30bd70b3c143815513f9171e2288eeb07c64a9475545bf943e290427084c913164edc515448d87c23cda1cac395148e1f3c52043958fce1f54531408593621f9c4dc4053884e08144a880511f7e014c2948711010a03646b182f5211226c43ea89bc85eb25441028529084e3efc38382f486c3297c3ea8a3e85eb26dc3f489b081b31cb4102842308420b0418a8ff0810b014c3888951040a14a416985bd084e01447df80850dea33fc3d083a313850216388872d0846108416090f31ac61d7488f81e51dd60d9c50087d5140d014e16985bd084e08144a880511f7e03644fc83330e1e0e544dd808503ca186c77c80530c52295c10a85ad0b9623c4413887b05ea0f8411e4053883e26ec0f28eef0b7a108c013910514b618ec3f486b11f92290c4ea8ef10126148c1b0859d0b1e39040768eab1dea014c9074395884e08144a88fbf091a148c51393e1220a155c1ca448d9f7e115c2288a430a5e1fa438a908914b503661698427040a25440288fbf0b8e03647df8051009a1dcc169820512a225740f2814b1dd5036638487e10fbe107c88289f5147e155c16f837503ca148c5188ef91a023bbc7758aa3144612343b68157112622644148eab10f216fc1f3843901b1171e2138fbf0fc21f7c10289510b8e44142e4ca3f0aae148c51884c71445171e2138fbf0fc208144a893e113624ad42918557135a131c4d742d3884e08144a880511f7e171c211852905a653fc18fca390fce2932169c42308421cb418f8a390fd21f5452582d314a1171e213820512a23efc2e38a4f0fc21f2451c8a510a46155c51084c71459171e028831f12f23efc02884270846178438f85b78fb613745134553866212ba25ac4dd141108161028427815a258a198c02d004218bc31a94c4840b3efc25a87df12ea25447df8051096a07cc102839d0662109c134902f07ce4b340a782750b6e1f7c0168021004e01343b88f111c2e3a3c605917f012616f410583550c6a086c12d433186623efa213cfbf00a217242db87e10fbe1dac211841f063e154c8828a3f149627d42ab8a3103ca26dc2e39043084d172677c87711de5171e3168427884e294a2dbc41f1ed61dc47b245578842107c847455380a20c7c7df87c90fc21dac210841f009a1dc47b28ef327c2154c68286290aae079495a89b1136a109c84789ae8aaf108420f89f113f627cc213908f13dd154e20f8f65084228e452889b30aa618a45248427211e28b22a9cf7f0472373a102cfbf0fbe01441028553063e155c4e8804d0c6a1dc477996a31395155e4e880511f7e01343b88ef300a20c7c4d191df138508167df87db0aae274c01680210409155e7df87df005a00842a9903b041a418c4e845539f7e1f6c4e944b592a225ec02887a507bb0e8c4ab439b8e2a289c210841f26660e562638a3486c3264c010802b144e32bc96b431f88460c7a196c0511f7e108c210832d03fe40ec38989f913761764317910514b640cc15d8a0506ce505c86a8dc104d236ea196c02d0042293c8ef89f904160d541968a432c5e289c1b084df13250d86387833303c63efc210841f0382402c31a824d0c5a4ccc52d89cd14ae28d454384270d663cba196cfbf0fd24f8452d4205a3be081218fc7130bc10c3e38887570f3d0b4e02f82c11ac50b4638d84aa84ab338416040ad84aa02b44ba42ad805a008438c8fee84ab01447df8255015a3a8212ac2550d621a647bc42559eee1a947ca423f8ca6272a056c23f015a104422b802b12ae4e9c12a424385a2104211fc95705a20e540288451004208fc75481c300f60a0a11fc2d100a21b5205dc5570f7502b61688956810b26ec527969113f101460428051017618247c880ad1cca0a4c4ad40ad804e024c028c609010a02b405d8051237e0f1415490151ba659fc13b8956810b02148df82ac810b08fc1698243015a46fc0428361078a44c42db40859f7e0c3c042831f065a291c3e18a42865b1f343ec8a64863f298453187c7148102160138084861f009c94194ce847f0b4c121805f015a014411691bf0846107c3358667047e4f744e18d030f0e40542fc863c85a7090c02f80ad237e1cb41a882d30cd61e1ca728361064a) (ReplayFast.packedGroup 6 0x25ec0fb8423083e40fc21080510bea13842cd85950976014440785f90c0225e4028881500a21f0426884dd141628bc50d860b010212a44f780a906ea0ce2300c41f131a264430596928bf313a42698a3289c33aa42fa44db9dda17e427084db148117e64c585591321133e2fc84cf1456139c51945f99316264426689888987108420f80e90985133e26a84cf148117d60fb8fc4834b00b401080270056258c9d781a5129907de31a81f700a2178640a85bf805a0084013802b0bd507de2e3802703ee024cb19910a83ef258c2f080510d7e1f0431886350bf6108c20f903f0b8e00b40108027005625ec4b8897912de16fc19f8727124223cc155895b03ee25f43fe85eba0fe4eba25fc421083e12fa2f0c6350bf6255c0fa896312f625740f192ab12f116ee22c8451084616ec38981f90cf2176211fc9d5047e27422e7c5a12a29171e02884510b8e1b342e4c4872335171e20f849908a23ae22dfc4230dfe1c2438085e1149916ee211929886ff56e41bf45b788b64ab2042c3c90109156626c89868aa7055c65f44fb884213ea287c33b191d084e30f82128a170d3c5e842f587b20bd225ac0392a7112563e38af8891b173c2dd4475874634ba22ac3572051109e22f9156845700fca4a405d80ba08aa1e1c7111af10e8624a8558873754b48e3439589ea513a1c4c06b29dd0dfe361952086d300e4a9a43618072541a198c05722010cb622a9246863f18fc8b342f598aa321a169c125123d0b3e01a942a858b11b4af042c1832a0b12156d5f128b10a9e20c94d484ab116c59542178846107cb4a413588421c5425640d9842e256a056c3c3068a0dfc206408588b2115c19483c311590206210891680a7024415540519f7e0144029811f0102021415380ad01b20b3c2139105009a04d453287711d1e12a412a413580a202047df808501b2109c88280eb009a014c08f80ad054e115c015841f0f920ee44fc8a4f06660dcc1568993033e02ac7398e8b05ee226c44a8857116e0fa408b8177026a38cc23a8e82855b020406c839b282d036606c80810e221cb4029811f08ae11440159563062a448487940d981021c44029811f00a2116422887a521f61e7a056c2a70102014c08f8021005602b2042c2a70102014c08f802100560214056c0d50e2e0332042c0ad055a03644f58a170102014c08f80511f7e108c21082cf03e60ea481987151412143c04242ad8102014c08f805108ae11443888757251a1e7c18a956281b30204029811f00a23efc22b8451004200ac15382ad0e2e14dc06a80d90fbe0b040268f810a1e288a06cc053023e0084153802b01020ab438b80d508a2115c29b89f9144e02bc747850b01b2290a156c2ad00a6047c04082a7004200ac06682cf00a23efc3ef82c1009a3a544fa80ab131d0b3e22b8451084214dc38a84aa85833efc3b8805306ee0a9c08f80ad00a2457416783af07763b0413783e7205d0ab6029811f054e008401580cd015a264c4fc819f01560dcc7438e7305820ea2153d1df010109061ca915881033efc04080ad259d036622b802b023602ec08b408180a6047c0288457005603641208053023e02b47df80210056107c04080d5019a1c6ca2282a70a420ab43f387e5072a28fc168c72f0eae017c87942ad9416133450742a780a6047c010802b01aa081638d8421094d0206056808113d6081425484b4840b3efc0568053055a047c1538a190f9a283c2908a09015e08147f18e86855b047c22b9460854f1d5c397811f08ae114401590f30e360a9c29840819f7e10843e782d1055a0202167c053023e115c015811b0583508c3dd408180a21e94029811f08ae1144010802b02360d7c1c680810776508c96189d6855b014c08f8fbf08ae114429882c1055a3a1c1f1837306d239cc4fd89e90b261eea156c11f08ae00ac15642c188ae114408f853100560814156c255054f3f3c08b4255945202bc4fd420588461084671825481b3014c08f80ad1f7e108c01084210056285406c82050a42289415689f701aa0dcc0578ce319c20a9a156c053023e014422b802b0483090408d42a785823a1a120c71d0eba0e243d0420580a21e940299091071a274a06cc11f08ae1144010802b072a290439787570b7e017c879871b0e3a14c406a8a2513ee142c042c0af1d1d014e0288fbf08ae108c016802108422544102842700a603640428241054e14a429583950e5e1d5c1678a410b7e017c16090f320a20ab4106824d05a50b3e7df8951040a109c06c82a70a5214ac3f384dd143d0a9e15385230b6e25e2120c08501b2014c0f18427015a01447df8423048217643718719059e27dc530868906662a8c9699667113247f469f887905ea480c0fc89d285eb183c64742cf80a23efc12084230bb21c642e34241810a03640298427040a254405680511f7e108c0168021083e082c106904304821f6c17a91fb054e47f452782cf0bfe1b6479b859d07ce3b1217ac7e50fce108c20f90430a520e8c18f8a3f14760b3c2ff848d1ead09060428053005a0084106820b01b2109c102895100a23efc22b82410a5214ac1d18a410b7e0b3c169c9fd25b20a0a120c423083e014c0108085005a082c82180d914aa29342d689f70e1e078c2138a611546226447786010b950216213808501b3014c028802d00420b4c06c953701d7))) (q (q (ReplayFast.packedGroup 6 0xac0108027275e02143d88943208a250443b895505b60cec30a819d07e208f44a981a504222aa209bc36711d23d447ac88b50d364f3a061c08112c602041218fbf078a54b4a8a813700a6255c1d180c31e5a3d444ba86b51eb257e43bf40c380a604dc4ab808104863efc1e2952d0186065410282870efe0c4402983a312be25d43ae810f1ab6349c4a9871112de0edc68d89788623014c4af897527e20ae44ad428785ce257a102c08104863efc1e2952d00a60d9c10282870efe0b944ae4287878a014c09b895707461e9c3ab89750486014c09b895707460a1c0f18367018606540168021004e00ac9d7897d010a25741de92c51a420e9c4a08943129a25544b78877208a0cf430a8310878b090c7df8053100616fa121c081078a258c121896c878b014c388824086830e8c82d40c387de030c120c2d112d9030e09b805307ba3efc06180530482200c4bc4241aa2a0d0412089568683020469195f919e2581c7a8424181023efca9680530efe0a0a061c3ef00a609047df80c3082e0d04211842119da1e0a1a0c95707de09047df80c3082e020439a8053251a414c40e42418e6a02040298241078a4a343f187e70681030e029813701020694061855912d90fbe029871107de25e44b68fbf01021f9c4b143ef80a61c74388871b026e0084015878f02c2034c77693b707de29042628a3287df13641f7420580a61c744ae413780a6081409b871b0e22136a09bc081040a06940e8841700a6115c946896d12fa04dc04290c119e504de2118421026e1bf220bc05f2a2a33c21f9c08112c50f160408a0f00a60904520928d0fca017c51f43778e0617fc393434180be284a168c08112c6014c3f487d512ea0b444be42438fce25e211fc02d0056008401393af00a6115c2118421251a1bf44be90c1010a3d52102c053005a0084013802b275e4edc1028969098a259a09bc4570056448209ac421026d030e0618134844f202c12141358e36108429584ac81d71c444bc40cb899225e2042c3c5047d0206029802d0042009c0158051101a201c2f5405380a2134425d80850102171c0168021004e00ac3e0895512f6141c4ad8227101e1fdc40880eb275e25f44b1896f06761c24065837706d6014c4a840cb826a24fc48388950e9e14340658950826b1254270936881971df47e8850512ce04d405480cb27c62572113c085010225544bd84590f8200b40108027005625e41a087010e4e24ac822853d12c6089c4a8837715ca254c25f89690bd60ddc3e087010e4e24ac8228923120e10843fe897d0e9e3584964877d09aa259c092894d0672245c4ae42278102255425d8459010a25ec283895b0a7a258c4bc85c7004e41fc113836b00a7257c0878052844f25b43fe897d0a0e256c11389710f821c041a08727124224f43a783b90f5e1a149b4895712564114491890712961a5420b92c90efa1dec9fa88fd11923fb49b883f312ba0e747a886cb1ead14f62f080848a0f00b4010802700560ad44b18815102217aa270c3c512a511662688423083e17ec22c85f112e1134604280510d7e1b147e244c38a0e228225dc0850b8e108c20f805123361b2c36285f112e23cdc22cc08112aa0214301907701d625ba1e2c53b0a7a130c4b443a783fe1162164c95512ba07944b7423f8a82254a0fcc95512ea0aec4b1408588a21722040c08112f60b24042895703f21382042c085059219442e3823f050e255a11fc085059219442e38451004209fc03e4085847e02142e383c5221508fe25d823f074e0b2432885f489770b2432885c70b76255a11fc081059208fc25d839d0ca207d42e384510042155a22cc4230abd08fe22c8423047e07ec390861c89770b2432885c708a207d468f925b050d0b26042808100a20b2422c845109a219cc25d881907a6171c885450987665a12268c2c909a214242e7834712ae17d62e385bb0502051c1d445cf810a086c2e384d104a516ee22880210716155e03d82808a1313442e3827f12ad0b2604282c909a313440fc895689a3116404084510ce613442e38f391f2a52ec7bb44d181023a821a1c34309a22962270c96f0ca625d2268c34314a617fc52543438c2217f43028a4c83ef53f46ed4085810207dc10b85c712f625f44ad897512e201443e2906d128223dc49293d312de12ec40c881712f21c0430287271bb60d0c4ae894d05ca07ec39081c51262021468e44bb8c6616ea0fbc05103ee20043fd85be876b0ed4149828d1c910ed62708e52842f108c20f821e83ef25ec02880810b8e00b401080270056258c4ad8975057212ec0fb83b5042e1fe44b89515275e1a047a285771e950ed64ad897505720ed44bc833f0e0201443e091c512be0dac45d83eb12de22e4313892512e2181439341f7810201440fb919a8977171c4ad8963010225d415c8d2312f601443978423084212ec3d986fd09a2166475744d192c602044ba82b900a2171c22b8451005a0084013802b103e4ebc10b871512e214bc4b386810a123d2225dc95b12c602044ba82b900a2009c2e3845708a200b4010802b0aae173c25d881f275e085c4b891c50d02257c7a28f4b06d615a479685531e9112ee0288421083e1fe425d897909a225a22abc0810b8e107c7588eb50bea54542ab96168beb171c759841f08623ac2270c29b1e0d07de2ca95148103) (ReplayFast.packedGroup 6 0x4f4a3b4297852e119409f84f90db219ca36ec57929050bae17582e506460c54afa46db90c64e8a36cc7970f0a559492846d7807254ba344c4310d111ac607284c08d5b05dc11f468ba7363afa344c4391b791a162188e8c8d0310c46c0467f82a647da2e3c5c726f519ee09492fe8cd7028401746698fea4b0a30fca8f0c3e2cc2330cdc71e59194e7a8843329be3aca069c0430142034a31fc023022918f6126954a8c7333946da4635839a074466782d88c6720d443f8baa8397055c1fa81ca8c633dfc0998f568c5f22740978ea28c5b04a40938f608c5759940494629826604bc7aa928b1d0d189e23294368c4b1294914461d97fa516ca5894b28c371f042d5429784ee55da14ac2970529185600e932e8a4b193429246118c925292307c16323b5183627b83c48c17168c590460984e24bc2300d18d1b69038e07181928bff0bc409680028bfb167ca7445f9906a21fc5d58ede8beb423486e8779229604c4b0045f1887e35fa2f5c1332b0517a601d86bd0b02330a0b8c09b02e11786864801d08ce4b7c27c91a48bbf4ce47ac45cf829213e423395ad0a6a199485292508b93423481645c7908e0a2cb2845bf827646b22ddc4a11519157e6d685c31ba9006601e80188ab31e4430384148aaf333420a8e4e8a7b4e2487a452589fa0f12287c1f31f0914369bf95dd09fe062c90b450790ce45ca277c47d0931138613b8c24805b13bc01644db83a652d2268c2871c0d133ea1392a2898b0f7ca68443388663cf41f18f2c897f1f2459c44bb8cca2fe224ac88722f90b4e04c82d288bb1174229925a877f0efc994445d828202849288a9688b30cec43a850e88af1de4868445181420fae92183ea88970a34929443387be4952211c47f119621fc3cd8e0688431ac42c0945680430084330441f80421d6220bc0210a49038e01080e2844b008411240e5804203920c6c02103190fce010921c87e300848f340c78042031a1f7c02125790fae0109220817f008405f43dd80423fd21e2c02108b900be010802e874f191ca5690ef074d0efe47f8bc6877b3b7476d43b984ee4d421dbc26d0baa518c8bd92a724a10e9e3568fd286f34634877952286ef15d4641836da18a11fa0f4c017089621cc0f4435d9212522a1a1c8d5067f213c001431b84de2ffa188c92d1d590b9e07c8e7285a31dc43f542c9826645d2143c29b165e4632121c28d046621f2120c209040e077c39186fc847f04e49f7423d8bca1eb435384b11215085e246827c84270e7c9ed421185364c4a0f8ce971d06463471940e78e3e44b2066c15b21ee13e405cc021014200fc91281172486064c61180dd01ce47cc0f880cc816b1f243e78b3a800702e400180b4840b11948ff879d293507e693882c483ef4fbc8c885032d9906961bc8ad4833b2bf4549836d15e504de1a381fb236d00b61ba802c826b1a5c7ab40eb8806207a06cc6af2291032e9338f1880f71c0403d40c39d561e6c75640858252421a040c77d18d64f8a03dc33f0e4e24ec9b4405386364442028c31d06521032016c70d154631ac3bd402b86320d1c18f40278ea20ecc1ae402180a200840408053084610843e08809100a1fd41f980270bca00b419f807b05ca1c7401580c312ea25f480083b9010a0fac1b280cb0efe1bf43a687af128224944ab83770349032e18e8d291ae24f6c126955303fe18e2061c5e5084617ec306834303f6177a042c8b5127a22e449283f3077200b419f802700a6008440487c10e4e1b6c38287af0cfe04d2015c07b00a600844048081005501ee01080530fea25f401680270bca0fcc01080530fea20243e083b900f6255c188875512ea2574800860503ed01ee016802700a6008440487c100f625740428941124a10cc6ed408587e60ee401680270bca008402987f510121f044ba900112be18143d78ddb0dba248447989570bd24fc406c407b87e60ee401680270bca0084029880510121f044ae833f08460d9c4749683117217ec1a188970e32177c0f193c8805b0084029880512f1009e0108053100a25e40138053004220244ba4027a5d225c43988027042e0fcc01080530fea1f04211842112fa25744aa83b91bb64a844948fdb10f2255c173875d27e21bf44ad87190592084a015c1f91a42255a013c02100a61fd4398871d0846108417286fd0e9a1f0420f8027124224f44be83bf1f8e256a013c0530e621c74211842105ca1bf43c083f3067e1f043938705201e259a010c08112c600b4010802700564ebc03d805305a21f9c075407b80f6014c09b852b12ce108c2108fbf0f1a1e04042895d01860d9c4af82e70dfa1ccc39680cb12d1030e029807b0f021e343ca80c2826f01ec029845708a22544298871b04823efc3ca8781010a25741b980c39a5608fa042c05300f61e043c687950846108417286fd0e660c743968307099e115c22892c51fd101ee029802108a2021403e807b074600b4013802b275e030c6b2907e818754548cd40858102014c211842101860acc4b185bf0e5a1c441208fbf10061fc4a8a897512fa58ac1dc86fd0efe1e0c3a6875d12be04dc4ae834b2062067416e8085034b0e9c4b7419d849a3f12042c42100a616fc38882411f7e1cb421182b310065454b1587830efe1fc44be808112c625d437e874d07721d744af813712ba0d2c81881e3005a)) (q (ReplayFast.packedGroup 6 0x2b602e81f5015907f654a8a930f962a620fac3c320c207da056c05d20c209b405681efa072564483541799eea1a7c7bc40ada14e168c397405d8496124c056946304963cf41dc8f5d0baa07f423286730c9a116c9a882ab00ba05e4b6681ef1f3207d43548f7a83eb2b8c0ff828d05260e4c2ab417988b6080412781f50eaa442409f81790f521d6406d81c6849702b42ea81fd08ca19ccb56864d08b6518c1dc824a879b1a24797424b84965b340f783cd06ea2cdc59c87c30f8e2cd45658b20879b3cb479d83cd0d4a3cc21e6cb37167207fc3e191df1669092e25f8375097e3cc43528f3a83fb02b40fe946305560ee4125836f9e7a3dec1b1cf9906c62b8c14682931c9d092e125836f06eb1af43538f7886df533c59b8b390f8e182a125cf2d05560c94799877515cd07f6056935128c60aac1dc824b1eba3cf410081f503fa3dec1b1c6a91f310806b1682011aba1f42125c78f0cfa429c3f4420196120ad457141fb881a0f1ca4740e588ca116c27b84f526f219ca056c1fb015a0394a6788890ed24054a1c90170d062f8c3118621064a30ba0f7c52f038614da072c49904da02b433a85d107ee1014214920901ca092a056c7690f1e07bc05681fb122a119480286730c9a1c943aa9109079a324c30a92ee83df02b4232826d0df61f740f741ff95fa2cdc1b78af283ef168c30e40ad815a12620d2c69f0d723d1209bc6bd0d761a947a640ada03207ec09b8889015a09b480b81f7034a4c420fbd4cf07b207dc79e8fb31f4a3ee47388f291bda11ac35480490b8d07de30e8535163e06f40fb862e834b02b4136813703f6405c80a8889299e07fc10091c10ed218743418535163e071430f957d0c5d02b621486750ba204dc0fd80ad202e0fdc07240ad83f604dc44494cf06c64054a1c8d691e7a3cb429a87d9015a06921b1c6750ba204dc20283f72412092e21692e305ad080e1b183c4826f04dc257820283fb07f459b4137826e09b415581fb04960dd43c793111e7a3e947dc8e710d520a4c571437584da168c1ba87bd0f6e0c5c371874486eb24543b487f30eda1e2c2c0424b8496080e3c7876883fb2c241ba8af2826f07f433a81fb0f62080c09b87a0840719d42eb82030e861e3a101c1fd1e7a0aac6b441fd8cea175c0fd81fd210204dc3b49663238a2fec63e85a30efd07f633a85d70ba20b5481a92e304060c5c3a2966303f9080e33a82d5206a175c10181ee83fb03047c941fb83f6124c0fe82770cea175c57094cf0fed14d60e1870683fb09dc0fd86750bae07f418b87450f1e124e82c8f6e83fb1ef40fe424b8bae1d0a101d51b0e8907ee21482770cea175ca3a824b08ca4f040ab8b1b0df647bc32685350926500410182ab03f60fd40de95b083f70ebcb3181fb1ad23cf2101c27702ae4f0458d867528ee080c2da8c6283fb09dc33a85d703f9092e13b86750bae092c57094cf214e168c5528768849709dc33a85d70e86429c2d187d683fb1d0c0f7d6630ed103960f7824b1f8656540fe80e51a19187630e87db166a1f3459c461d964e2c8c3e58b208c334a24a8245e1abee1872284c13b0bc10066035801883ef04e40fb434b86d61422015c34b00550eb61d686188c5b18b475d47dda00a1ffa3b6c7dd0ed90c862328bda81cf1ccc073407b8f9e01ea10ec3210439089e1cc82268cbb01a465a405f80be197230cc15d0c310c36199830c83e71f040f946938d4e1a4a10ec32b0439204693a922e8fd3168c3f947d1856e2b6a0dbc3090c2a2fcc08d811d036e2a243f487d1161d20368ef8ff1049e081a402c1332699200e0c094f08f1731f41f0878b18a21eec3e38c528fef2b4c56a87c315ad1e2e1f0878a8feb30345b143bd877a1fd43fb95a51da12006379900f17e91f5e3bf87688f1f1e3c3eb87df0fca2cea3ebcb0b0fae2c323ffc915095e081a1dec3bd1f3e3b523fdd1372aae58dc3f38b3c8fef15e42b58ece8feb163476e85751dad1f8e48a9081040d16063f1856b0b023d0a3f1cf470aea3d02383c7e30e0d1fce5838b210fa62c9a3f1c7db16721f1c59b47db8fc61f4459e47078e0e2c923ecc91115051ece5848afd06d62cda25fcb09097e2cda0d2ca83034a2b123d8cf511e5a3d7435e8ad08e63168c39847578eae1ebe3d787e50fa62cf23a6c74d1ea11ebe59a87cf16711e86564952715a91e3e59b8b350fb62c2208ac61502291e2e61c8c3306de3142317c62f17c91e1e79981331c1518be3178dfb026238aa3c1c5810aea3df21b6cf511e5a3d54161846b06d91e063c08bb717360ad45da47818f020ae415b8b988f032e5c15d8bb08eff31cc3bf8c770fca312a3bfc7df0fba1f5c624476d8fd21f4462c47699f9a3dea3b1c3871aea2f8a05ad441016a58e458541c983925a3c0e84683957e1a0c55e475981421ea2309c613152d1d5e5848b0b0f962c3a392c7251ea11d565768aab06d60dd4575474d8e9a38940988df88e9b04cc0968e9c8e6b4c445f14731a14e2b32397cc4d204631c43e78c468e4b1c946e043f387e60c1c33a43bd9f520ef2392c4411ead1c8601f814121451c7e2208e648e2f110c77b4367958a2b1c1b38ac88e1f05ac09386dc8e0f2c843eb8b228e0b11342a347038962151a37fc43f1b950216024808483c35a640f046f987be521235dc6bb1af51bd613e86748db3) (q (ReplayFast.packedGroup 6 0x2324170c1f726ea230c15cc2890bca4034983842e852f3b246aa8dd70066515c09381211eb63a5c13883ac841f1a940db41df814e092c10782970f5a15d43e081df1ca23abc590816b2435077e3d6846508d615d405387c10572077c23f88cb119e20d4433806f05c2396c719812729ba1b72170c7ad0f821c3c7439227248a56ea0efc46b08fe232c41a92bb03be3aaa15cc7ad08ca15d405387c1054709c437d95ba852f15d47648e6910920004661424f8b5656b2107c6a50d6e092c05395f90f823b247348f3b1f2205ac1278f5b024e083a127cd5508ca1e74a3394690c9a41cc0a583948497029c3e085a9036e15d410bc6a51641083e8d48dd683ff0a340ba41fba1ba25120fac6331211029e0fa80a7269e4c8c6e641f780b21a942ba84770f5a23344649375121e230c2f2917d085e113438141f5887e029c9a7917083bf09b437d8c20834b182415282a307f642820b7c4171959029e0b780a71ee505d632481750f35029e0ef80a70d4e11dc3d6816f0f8258ac72f8051034a3bc2053c0a702de3cc20efcf7902df029c3e095f900a205bc7c581df1cc61a9477a8dd104664ef20efcee91caa36fc02482871e1107261558ae282df05bc3e095f900a215d423581c90d4a58640ef81f503ee0f84352847f119a223ca638e3b058608cc6c641f79c7e363c1218e4483eb58643d686a508d615d414981f508fe2334447890f0d2219246418db283eb4d148c941df814e394405387c12bf201440e486a51dca3c14324829b092a46320e4c16f014e3cec35e846b2c323d6c192837682df05bc70c80a70f8257e402881c902de077c79a81f51c864aec41d88250f36392a0fac46d0d4a1f041498ef5257632ec41d888f19060afc63e87e10f3a0aac61841df9e963c0c7168e6f0d7a161c0fa416f8f8257e402880a703be05bc0fd81f683fb31d4a678c4683f715d423586a51976108a0fbc16f014e1f04afc805103be1eb42358e510d4a05e4782416f814e1f04afc805103be1eb43528575032a3b940fb816f1be107de352846b0aea11fc46586331c7611ac352857508fe23247ee88cb106a0a4c7f941df88d615d477d81df0aea3cec35e8e1f03eb00ec661416f96422ce43de91c5299e418481a93250762499457e8b090f662b8c5538abb04020b8419d83e9053a05bc67d85e283bf39646fa86bd197507263e095f900a2029c3c1936f03921a9423f88cb106a077c70c92bb1de9077e3c180a70f8257e402881c90d4a4dbc23f88cb106a233448781df014e0c948be86492576381a0efcee50bf238120e4cf3b1c3e39a47c185e91df5029eb1280a71c2a029c0e48e1f1be635fc02484d08393029c3e082b305d2014470240ada3ea17fa053c7c105660ba402880a7015906960bc8f0e814f1f0415982e900a206943e082b305d201442ba936f036e1a9405341b7887e375a0d2ce631f163bd495d883b104a4634789419d9bae11047c841798c920a6c8c68175910e1a420a8c775100904de3f584c90a8d045614d8e06814f11fc465883511923f7495d80a6815b37347788e5f1ef224b478740a79dbe3bec72091bd1b59014680c8050814730443fa4079989a1cbc03c87e70faa322203cc72f189a314c3e68c4e80bb04dc0bc4051815a0aac1b78115014e010c0a8805d0f2e1e743c280ad055641840ba81b70baa0694a8580a300a247bc37e848d03be0dd46558be9033a105c03c81c8834b06943ab41b780861e5c3ce8785036e0f0c0518051202e4de439a4175822a029c021805d0f2e1e743c280ad03ea05d4051805123de1bf424683cc82eb017408a80a703ea1754830875702ea20320fac79720c206dca859226836f1d0c3ab40a7815a0aac053836e81830a2c79540a780ba045483080a72a164f640ff40a78182029c02e80ad055641843ab8175034b08041278ff082eb017483080ad0eae1cb433285d5022a1e741e68217052d030605385d500ba04543ce80ad20c207d482f950b040e093c0fd40a780ba04543ce80ad0556418405386650cde030479e8f7b1eba3f040ba905f2a1604fc0ce41758402348464988bd17e503063ce906101820f0c80b8734818311941b140a78f3a029c79e8d6915a22b0c80b82b91591029e3cb879d014e1f8c3ab905f202e081a053c79d014e05d41e19015202e47046b480c11e6d05d63ab9039122a35a41b38f2c822b02b402e873104ee0454155836f20c207dc38887a30eba1d6cac4411580ba1cc413b81a50baa02b4155836f20c205d430e87af0eae15940e181bd20be542c0fe874d022a08b40db86bd033a0db20dbc7871e5905d615590610e221e8c3ae875b27b21cb40ba83d7041e08040db41f5901a1d5a0d2c0ad00ba07d40d282772d7619c4830824b06c60f0ca85861d038606f49f74363ad721d5a0fac0ad00ba069413b866f0556418412581f50eae1c4481c87a304021d743ad81b7836e3cb20d2c0ad034a0172125c2ab06dd06961559061034a092c1e181f706c506961558f751ef606941928ae284970aac125836386c63cf2125d0610fba1d5a051c1512b36028c251807901a902b602e826d015a1754126880d04b907be0198dcc815b1da402e81ef0786542c056906103ff18740de948e83df0174136906103de1d5a053c79d0f0a22f409f84f90652029a056c0ad0ed107d62d183c30c39) (ReplayFast.packedGroup 6 0x74413f40bd81b617c410a80db017a031416494f9086211acadb8dcb0aee0ef2164c6b505921ad4216846b15a20a0421785771c72339475642c99bfe35fc1fb8df2817b036c06282c906ee055c27c81771db253b41ac80bd1bb23c6c710864708623dbc863900d10760a2497940bd8b3e4bd4075950d0bba1d0405e43778592036c10a83771bb2388421890c71ede20ec02c890f270217947cc8fe728690dde062859f01b61ad41bb82148593036c06282150d6a11ac2fe8e21208239aa027c88f121e3f7402740db842a03147bd80db1b9a3854863883b104a243c48188331a6e34ec28282c906ca3c3c7bc8bad08ee522c96d8fed217a25cc92e85ad0ea21c2427842c99d7e373470a8f5107be049c1418a831592051489f8e8d01ea29aa06dc59f059204fc46084f902ee3b64a768e8d01b638547a8812d050625245c98ba70a822eba06dc0eb2a1a0d5c06d4471a51234d2217c36f085e11c21b7c14b09f20dba238cdf324ce381a217c46b261223247ee88cb106a32dc82e80011ce6481c719442d8d6a439a1fdc0a12a021782071c0e3219d0fde024884887a31b6c422436f86de433a0c9d16d0082064a1b7d243287e524a071c4f90086051492180e28327119c8b68149003a01fc94890251846064c195825304fe0e049f282008327064c648926507a2080213ac15508ce167c27c92a322061e3492880a1216507beb0491970b8e21041b585c8818b03149a041dfab663a52065c0011ff1031610a81ef07ee1ad406580c51e220fec8768e6081970fdc0ef836f042a0fdc0f790ed0d6a4dcc465908d09da11ac0658e470a722f1c4e782751cb5108e6da84411e290dbe1fb81df042a13b41fb85690d6a11ac0f7843126e6232c46688c9211a21ac43f888f1186108c1b793b11b2239047238037046607545e3902d05864b9c0f38e5b0ed60f641ac82ed02a60ea21b7c36f1e19108e1fb80cb0429105e21f8db481971ad49b988c909da11ac32e856901950fee2b7926687ef07bc10a8f7107f6105c8768ebf0ada3c3c3238bad216e3d4413a83f6882f37347788f0f1ef22eb412143fb9b9a3dc410a8e5f0092359c78743f78b4a304a1e0c81f0792205a0f7c21503de0f04adf846b08623d946e5856907790f060f782151ee238547b1847109da10640338f790c8a535c4518833104a2eac78741ef83de1ad410a846b0782385c276937311960dbc70343c1842a07bc23583c11b9e00cc65c43c18d6a11ac2b484ed26e632dc4658007006614e46da435d878219720f7c21503de38546e682c91de201641198bad1fce400a0f7c21503de0b244978e151ee2373475f81630d1604a4aae41ef842a07bc164ce151cbe11e46728f0e83df085402c8e151ee207bc03884ed107222142b395b305923a347a8804305fe053c06a842f0bca3de45d6835d1e1d0fa66ce80f71b490f5e07c8e788787016497e915529ce4532042c033010902063868080878324d42a18c64877b00cc65b43b1a66e15248064395a48614f21c9d2332d4d0dde2b7828318250dbe4b9853886db131401c956086bb11dcb5b835c81ab125ca6d80d486cf04cc9be82c881d7167c3ca80ea86c705aca44433b8c8a49b2189c3df20910ae627685670ef21442151c12316890a5e276867a83a3167c0ab84030f2a54ac0e8881f06ae041a10fc637043e1902125c5f51081085e7c385c31de908561b18f7283bf1ad4062c5a5018a2c82027c69d0c8a0a4c23d8c2d0d0e3fe449a894718ca4cfc34782152632013c1e08312816f02dc42a8516814f077c0538f7283fb0a3431990de814f0a8c05387c10572163412586a503fa16ac14b41fd83fa085a125c1df05460ae410b80a70f823d2c35e83e7049607f605381fc85470cec23282a3049d0d8e21f8dd0849f077c7b981df05720cec3e080a7049e3d541f1858d1c323e2c09382c503f2233c01c88671d225374a42433b83be3dcc10bc1df014e1f041de85a9042e3e2a15cc0a703be3b0a0fec61b2b59077e3e080a70b56077c19d87c10af207f47bc87ad08ca083c59341fd8676077c1b38f5107c6029c3e085a90af23de41b687ad03fa0d8c234827305710d9e05387c10b520cec0ef836706db15e43e08f311ef21a9c1f387ad03f90d9e05387c10b520cec2bc81df04e20d9c1b687ad1ef10db63e081fd18ea0f6483090350efe246416a436784e2029c3e085a9067615e40ef8f791ee21eb41b18469105a1bec7468125028e2eea1b1cf710f8216a47878e150252019c2768f7908ee1eb42bc87c10c9237340f79297269a20cc3ef88a1148a533c506433b83be029c75f42b98df6305a125c4111611083eb5687b70ec20f120efc0a703be1af410741df814e077c107c7c10b56092a0efc20f03be1a9415c42e181ea526215cc4651c3e3cec151c273255d083e05387c10b52083c1254297882210cc623424b8aea2c82107c0a70f8216a40ef86a508d615d43e08e1f1f063b2479d846904e613b49208dd700fe1bec78c803f023e1fcc0358e9712d630fc1ec80f522c907de02c87ad08d615d419d41df841e077c125846b0aea07dc79d87ad086211fc79788c900b20b820fbc46b0aea029c3e082970f5a57341b1847f1196232441a88c305460d9c02c81f705724dd21b3cf4f2642372a151c46505450d8e3d6846b0aea56dc02c847f0677)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x926aa2963a836f04941a19558835b55cc032419388fa58ac0c981b7087e06b4876819308fa58ac0db843f035a36d46c8829b0b7e04ec6d691f71baa0de41d3876b0ee21de46e98dd91b8251ac366826f07560b6416e835f04920ac20d6c1ad08fa57346e592d1051224bc02c8db50c9236842c18c9b08da1414871945f1ba213b41338dd504e611a4390901900fe36646d6811f028e04440ea8dc1078a0bc48cf864d1106465495b8885138e270428a85a9278e0d143b586c71031099e2768db50c9211b434d8267216e3702133cdb504de051ca5c91ad1b3236b40928422835b36d46d08d9106123754139829b0c9201a42c18c9d1b3204941a58dc1077e3744276816b260659d492b90dd10fe217400b9409035a0dac13343bf9b320c246ea846904e610c46e58c9b0a0a0efc35286a11bb2374c2e684a926950efe14d846d2652232c464884d1fba59521a5c3091baa11a414d86490b06051c9da90a51b5a075408d8dd109da05ac981967521ba21fc42e88c92812144c13381ad058a1c2c1a5411b8536192427f90cb0236058c1ac965304210c2614d86490b0611b49b283bf119623246e0887f1fba0c240a38089042237440068163296a4b82211c1d5132e46521dfc46d0d360efa210c87f2969105e73391f91c810c26276967485fb01648714193832617c212ec92d1e2506961af909c8327064c21f8dad034a36446eb81f9807601c441d88250c0106962188dcb1bae4aec41d882505324b420c9c19308fa58ac0d285f1087e370409981f91b2211bc20b8da11bae0bf46ea8309058a5aac9948dd91ba61a541269463235e201c12e4417887e07e46e081330086375c17e8dd504da0c24374843d1bb2374c20486c7049a175416a92a717da59b41584309a3a2232a17ec6450d3642e20fcc431087e372c021847d00b24d3c6d08dd708da0b046ea826d1b6a19249cd941510761a844128dd3049a58742ea866b05fa2fb40e991ab0c3106962f88193036e10fc6cc8dc1228200e441a88cb0dd2376497c86cd034a3754126825d061258720d2c69b26d9064e0c9847d2c56069421081f91afe381c6f980491c3e0a6c98f8fdd11920b14b558e212ad2386a0fcc1a5036e07e46da82952af64be20fcc46d0252160c94b8033106607e4a2b84411fba105c34d9621237a0a2478b955b1e35108623e962b032606940db82c108fa0e1cabd9340834b09a40d284231bfd069621084c31b423ab471c8ec9186e3b1cabd81a4898709a4211c3ff2b3a10c4282847d2012010ca2d80a129260d7c8a68c572139108621884211b424d3c6e5442185fe09a4019842108460694abd86ef1d8e16f4985807088470bfc134850528f20ffcace875d269e13bc12695690dde41a4a8b44218862571476441a588823b120c9c5f10a0a064c0ca83bb08fa06dc0d28d991d0600cc28881f908820b0474c8e930aae3a520d2c46d0a0a06541dd80392bce07e4350869b0349105e73295691cd5069621f8dd51bb2155c6e9419dabb216020c9c5f108fa58ac0d2843104d2067420b8193027a4d3c745812f1505105e20b843f052b364461b8dd4833b064c0ce812f1d2d067621895c508fa58ac0d28417027a0ffc0ce8e97049a17ec13481e31cd211bc8a088331fba00e47ca8dd71cd21084b108ba3052a2e520d2c5050aea06941dd8568834b11b409e81a50b02108c09787891b31108e21184c30a21160613494630d86175412695468987450441a88cb0dd220cc7ee864908da019c2c08dd91ba61b1c3c986a126ee267c2618bbc8b0346f438f45758862375c7648e971eda0ffc8a0934f106639a47ee9621051211047c886c30c7915a66d090bf106a232c37484411d963b142abc79328c51446719927d1b310696218826908e2069434a86c70a2251bc17c94530cce1b622a4c7670789150e34e964705262414448912e8a7b04ac2b6853c8a8313fc7f0453d82d6380cb5a45398ef220ec41c8903110a58048a54537904a336229ac77917b2452a288c4311d16422c7b7404f809e01c227ac28b05263822248d1f30922033a0ffc7ad03fd013e41d804f1065134611a9276895f4a2c7424499807204b47ff44958e6e170c63f41c9864a0722249c4b3289112362ba930888ff04bc3b8914106c220e4226954888d715f41b0844d261910be92e88fd205910b63d294b10f3d0ff614582931e490fd61fe83f5065d0fde20183bd82f60dde09e81cc85c31e4488140cb852611ec3248633124e210406542c985922f3c7a942c982662ca213fc3c12c15074606d8f30817b074405e80da83a302f479840db887e36ea062c69726d902f69a080c5042a02f40e880db1fbe1e5482a846b08ce544c2b29309119621fc21f8db51b5a1e6c6eb4193887e368206dc1d101b602f40628193042907be1ef82e08327064c21f84310d6a36846e08dcb26e22334447933b225d074606280bd01b637340e890551de23c3cb5f82431ef10746b5f81491d7e119c57481491ea2404c13f8e8d02462ea206dc0c5017a119c0aa80db0d6a07bc57481d11bb23bf411984311ede4b441448b011e35074680981d121c907be06d86b5018a02f423384f903de41542a98efd1e3637646858e6a83df036c35a821508d60b246ec8e6b1eba01240f78f1a8593031413a80bc81b7031405e815508ce3dec5749013264e) (ReplayFast.packedGroup 6 0x38e20b7c42908ce1b0416292c102de4cf21eac3d50aee3abc84986870d21107e2c78427083e345a348c3d509a63aba344ce390aee424c1ea86891d5e1a44343d0551d961a9c343469188ce083c26986c1020636847658e731d8603e435395d28d13424c2c793f925821a5475784d320aa1a1e1498da11d96464c4fe926a89a73aac6d08bd51d8d0f56ab88576852b109c68b871b204e0f5213ad5cf1d7909462bd86a121f2094431a918b252611ec13a804903a20a4c8c9884710862114487882f11c205548fc862f2c5616dc20a8295006e08cc31b821500ca1a9c2b887ad22fa134c382427588f605548fc92930d0e1a242e385a3082a0a5414985cd0d22199a128d3410c6a13cc12896bf03a20a4c8c98847111e2f542db90550cfa0afc1f082750c6d1a8687c85748d37194c6bf4509a75214221aec35d0b591a4635387ad02ea17fa1eac3d50ab91a3e14986451951194e21c8e128013002432943b580120ed2345c00928f51a260048c9e8d0f0024650467d80123d4233dc0091f3919c60048e268cdf00247d146678012377232ec0091a6d18f60048d3a8c6f00247bd46358012397a319c0091d1918be0048d3c8c47002474f46218012366a30fc0091ce918760048f788c3700246ef461980123d0a30ac0091d65182e0048ed48c0700247d0460180123b4a2ffc0091b6d17f60048f1e8bf3002479045f580123c8a2f8c0091a3117a60048e9a8bc7002471145d380123cfa2e6c0091bc117260048da28b8f00246de45b780123bc22dac0091e0116b60048ee68b4700246d7459380123b822c6c0091dfd16260048e808af715ec7bf857b0aad161e34f91828af715ec28945839c3616062218d7e8af743e43b1457780123afa2bac0091c2915be3ee85698d3e46122adcf7f0aaf110c6e745498da24d6a29fc0091ee1144e6d084431d89017e27c805f220514460048f0e87ab0f542ad44f380123732277d021171513862ea84e089873ccc74784c51ea512ee0b19584891f0e9c756448d881249e4a96863488db119c27c9106887f44bc934888a86bb463478241f7891a381a0face41262a396a0dbc1212d1905f625082f101ee06da06dd39b124e00148dc4009887e47a421f81f501b61ad46eb846d001237440be8d9106ba34420bec059087e00246e88dd703ea13cc06d81f71bb210ac25d8da10b3e05f46bf856f087e375c23681f509e6326c06d86b5196e32ec01c8dad055a36620bed0d702fa0e8425e848f25b112ee21f80091ba215dc0fa80db1bae11b435a9371084a130a004c43f1bae13cc27785650a26144425d846702aa345c3b5843f1b22036c64a800903e9144621f851109dd14b611686148a2713bc21f92750a2316246d044f3887e373c2bd84ef887e10946eb843f03ea11b49b284c391962334846887f111e243c2618db486bb2334464890f1fba0d72261c1f501b61ad414693590f36522c15e860303ad1236846887f121e075e7f5902d0e12112ca4581d7178a4d9a218c0472d4907de23686b503ee12320fac4310dfe10fc0fa8dd488df596c1e243879ba60a1e11a83871b6907d6261901903ea10fc06d8d911bae36b46da86a908de2fbc2108286898707d421f84bb81b636446bf8dd7096f032c6da41f583ea4e421c3c1d52c2507d621f81f52032036c6eb86a908da36b41c38db483eb10fc06d8d7f1bae36d40fa84b686fb03ec1be44b788da1aa4b13447d856659fc12b8aba8843011c49940098012548a1c3d6a917dd0a5623284f3078a192c29281550b2647c42db90c105290df607c8e7a865b461c0d341a5834a08fa190c4f9028a1142028c6c328c61e4402842b185620c9c0838c8a858b056c25d90f68237596c9c040db8236036a14ac4b70659093e08f815f086606c2108cee5125a3c120c9c10314d5046e0c9843f1b9e093c08d92df1095046e1c3843f1b22064c6e7824f193611f46eb82511b42046c6e8816b052a375413986c3014e37643c8832119de518c32185d31b5a36d40ea829b0422052412a842110810a566c882511b4237440b5857726ca23247ee82111b69046e21f8d910326373c1278dd7052a3754139811b1b5a0104471411b9b6a09cc0ea8149214a046a14ac2951b5a0a66020826b11c50a561288da10b124d94465887f0c010946233814d0a11093e21f91e9087e064c6e7847d2c560e1c6eb8d7f049e0a546ea82991b5a0944b0e94632b723684176876b0f2237046ec83e3024e0b141be88b1119d0a661278d7f098636649a78da100de048441d8839104a218c14c94132019130e6bf8db5007601c441d88252b7a11061ac9226852b375c127847d05824d3c6d0424f88da35fc6c8824f1b3200e4aff8db4849f35fc6c8846d193611f414a84650d8636d4324829b0a5a36b413682e30baa47b467786251bb2487c1274295852a36d21d5c6490755006694f8018887b4ff40444423806e00d473f431186223aaa1f5c92d1e2102b686380f50159064e0c980da87af0f2c10142d9a8460b621dfc497097a140408b43bd87fe0ef21d5c29b22f90b4e0c582d321950e9e324853e811b191414d81d5232a003c04643799fba0a6c9df923086971d942a4434381f60f5a19fd2e32701080e884876504050c2627f83ea84cf0bc413342d983020244011818f09fe52a4ad889490de6200a133c33f1101)) (q (ReplayFast.packedGroup 6 0x12321b0c4a101f20c363bc81310a2e234446a88a1109e005405942d188f61a1a108c04f027a123c7554175a862121209ecdff009f1bf409e804f042205d412ec0cb052611ec2ed8db483731794349417583723814622829308f6386471086a70f5a05d47034211827a08420dcc25d0421013e09e86fd0b2e06e4168830d052611ec1b0803b0bb64b0402743619b5a00cc96086d8861b38146bf8bd525823872168c1b90dfa04f437f82d0842308446dd42d1a28a31149b18f3d1c161a5479c8f330c8a0d8425741b9837209762c186a1052611ec63485db1ba507c62309162837304f437e86ff037107a66dd84431e6d06e62cb8e0b03723b947998597228a1a54369804d00764db41fb8f2c826f04dc65240078d4608d423d80690b8658d400381e8827b1bf437f8581027a0b441f593630d9e125405481f104ba159c25a892d1e2e13b401d82b308f601a432290c718ce0d9c2ed883b106651ac144887127ea0b6c00b8961045a3f540f385c5061912d62b3847b1baa4fdc2d087231bb1125625495b5092a56cc74a93f718ce168474c44959ba23a4409784a101f22a3453981c127ed0fae77983eb1b9d0b4609e81798d9e451209ec13d02f25074168425d84ba3742168c1f105a2374c4968f1485a312542b384b505a201347cb8dd50d3e1cdc11c934285a3159c32285c30d2e4fcc93789011bb2237439b87ad05a112d6085847b0b42102436884ef05b60a242ed8dd50abe1a5c63744959f1219142e1869724de37420f8c47b1b5a3b7c14d85da827b4a2c397941d02f212a40859529027a1cc40f887450e621a7c24a8e9508861c9224ac771092a170c9ea8c8083e31a5402686452a9a0d8447e8ffd03e104f623d80691dfa3bd477c8e7f0afa1dc425a84ed0c8a04bc250928f1dd604f44ce47459d261cd6ad98f8682f354a4779847b1efe3df47c2869f0f5a05e4788472faa521cbc8a247318e6a3e5a397c72f0b2e50f4ada84a90d2a1cc43a2804d0c8a4db41b083bd1d0d1d1602687359f2656a474c47319dee3bf40268e7f0afa1cdc3b884a118c24f5462f472fa87a54a47c28ef31f021a6432296a31d1e246c08f82c907fe565a392c4a12b66379c6f5869908fd1c8e3d687232a991c7e21c8dec8b031bf4a0e82eb0b02387438f847b0c8a54a470d93f70aca386471086990f5a1dc432b872389da23f448088c3110a151c2638ca48e3f165c9fb85828e3b4d8c70d470ba5160852383c4431c351966322803708f601a42e18697047219640f4925e89cb012403284df09ca1462027cdbb192a32640278dd48dff1bfc87c86fc870f0e1c6dd46fd89e61bf42db47058b3a4b02381c0f906351bfe1888da0874f16dc1d386fd925a14421d3c5b708f60e9c2ff45938c8a11eca8f85928ddf3abc7638ceb19ce013a374ca9109c62a5236ccd0119fa3b940278ef8891f11ec24746bb8b3a4fda35cc45f28510ed634a8482854716747fd419b9a8e013c7c74199a1f22f8a045c1490cfa1b64151401982b60bac0b78467032a022c0a484f9003243dc06692252486163c68b838d1239006604586a9032a040c0cd8199009203ec18d8e850556052423d8f05064a484c044898102c60064420419981161aa40ca8103033606641da82ab052605246cc8db501ee484c5ac8b4302c6065ca48838116d90ed60ca810302921b646cc86b91b8106660a48d9701ee36c414d82ab1686484c0b581990dd236fa0cdc4f908ce1aec1da80491dca0a4c8c98847108a243c43184391dde4cf484986431dfa0f9c353858b22fa4e5c0d7819b1de90ed635d8da905560ed2374c58f16e10ed61498a6c863700dc024823323c1022e809819502061af404582ab0769022e0a486e906360074812929102c60d642db851108f6192414d81d52ca6022a374c1950206052433e85b70db21ae431946d988ce0c2c38e872329390ed61da8a6c8d7b03ec07b862086d72da45af836b16b91aee07d80f71b291ae607b82a282df05bc35ac6b51cca1adc35ac763171a1ad482a8dd31e6e3d5c8c983df108e223c0a491f91e2a53647c746b58ec62e3482a8467029247e415583250d761ae4a0586b48d771a8c2218dc11baa10fe21f8db48d6b06540818f2d1b763a1407d812316851a465c682ab064a29b2143c14923f105be0b786b71cc905be35a8763050e3bdc79b816f0d2236e4233921302d61af46f246919ba62f547c742878d221aec22182868d7b163c2e783ee8d77110c6dd46b9886e3cba1e8c16b07a25ad235bc4431b211ad63b186a9a5be1a96b5091a28d433bdc348c4431b590bae1758e168d0f0a6c7fb42eb82b60bac2ba456f8df615ba175c57b05d50f562b986a30d0d0bae6f9845f05d644342c1848721261a541ea80490d1f382c70e8e190d1e38821eacd851afa360c6c48645052648e4b5a419b8f56058c0cd42eb8d36117c0ca82eb0b061b3c8498d7f01f6387470c8e210d321eb41ea805b02050cae19585f318b91a262cd95a68d0f0f9c39b87ad0fdd15ee9b18582884f03dc1eac20f17210bae2c186cf27f10b162c78d1682df01248c980fb006e08cc41f415b82b63b042bd815b02de14fc1628e6105d6010487442eb9de64d8c7998dcf17aa3e02162c57b02b605bcab8853e84a310e47b2416f9c2e056e2bd82511bfe09d42bb8689007e056c175816f07aa) (ReplayFast.packedGroup 6 0x243cb15862f027e105431b86a707561442028c195010601b40438007009e58ac0288762811b4b047c34007811a065404180cb00da118c9d4815b000e375474a938d01f243a409d804100fe3be418d8f3904de3c5c7ac918d0262099a003c083032a032c036815b0a0a02349d4808708f612a40039571016e07b4155832501fe4e7409a40ff8a0a12a46e88dbb1b3236b46da84ed0942276c1c440b781060654036815b2752021c23d8069016e012407f84ed0ace0544b5e811f05560c941068f2d23323c2a0a8c64508f601a4211813506c2066a09ace7f17aa3a1207fcf551e6a3a4434e91930942092a05bc6451ba237046dd8d9909da159c34e8134800f020c0ca80cb00da056c282808d275212a404380b701fe07b412b82ab064a001c1ae8ee52cd23cdc11c8bd6800f37446e98dbb1b5a13b400340ff81060654036815b2752021c034815102a613b42b380ff2d7a047c1558325041a3d5c5f88f2c841b13b428284a90c8a1de428a88d911a2240c9fa96472cd2276a07fc0ff0337307c77541539f0e2fc479a41518c8a37446e98dc11b76366427685670d4604d62508534816f032c0468b8d021602dc07ec15304de4a7205bcb8d01060654036815b2752021c03480b701fa13b42a480ff1dd63d5c7ae87710cb103fe211864508f601a43bc83611cfe196474940fd8a0a12a477a8f551d22085c25080f905e22df49d58c34816f19146e88dc11b3236b43bc80b6819704d470e80fd1e72032c78b40fd832a020c09a8e1d1baa00cc02680871f12013c046847b029a3e04276856701fa0934a8b84091eb205447cb40fd832a020c09a80871f123874046814d1f0256cc74a80a10272013c0218d4f1aa201347c784371ed645341ca84530922122407e80ff213a142c2d0874b284a3e5c3d2820f2cc504d609a819b08f608340198beb1e0a0b3614985da841b11ec31c8dba826b066c09a8645032a020c046808708f601a40ad8e191afe382c27685670092464c34e868f10821684365843a833704d40ca8083009e0234043847b049a1b3ca8b819b041a1414166803308121e9425784ed0ace0d9caa18f5c895f3d54a9d8f8c859b021c6e89525092908360cd808d032a020c0278135049a1b3ca8b864508f6083401984090d763e1428782cc8813102430b82da841b1b3c96a8dce833702340ca8083009e04d412686cf2a2e056c70685050ef254a471087a52a7904d609a858303d600cc0cd8beb1e0907ae25b8dba826b07ac28281950106013c04680870b0604d41ff8269041a1f7425784ef00662facad98e83029e51e417f959d04931d743cf871b0e320922277c56709da191423d80691ba6376434b87710f5a1cdc3f5894512ee2292257cdd1061b110c7c3420d84d20acc17485a10da255441f59517029e083209ac583011a07ac043830d09da159c09a849500662fac1b38f0a892b37646e085eb216a553a09ac4ed0b421b44590836702690c363228f8729023d520f5c08d21f2156a0bdc4a10619053602692d4811b020c0ca817b00da056c043808d042a4d0427981d10092359c288408d82f613cc9a0849501060654036815b010e085427681eb029a114c2889679011907ae041819500da056c043821509da07ac33e8153271609bc00e807f0a22114cb3d808c892b16fc2db40b78ace13b42508131007a0bc463d8015016d05ee9a0857509e600cc5f58510810f021cb45817a86bb59fc557425d8c661c0c2db417b84ba13cc8c9884110fe021c0bd813b25c20d6496d851084bb0974043961b06ba19fc0e8435d8cfa021c12e84f301060654036815b0c6612840bd84ff0276045c8fb91f901321124429882506b91126098849484bb021cb45825c861b591c3bc969a84bb09740418195010e01b40ad853b09e64d048c98841108e4234447890f2c8e0a4c322869d126a195c99f82bf2596420c9b4425d810e5a2c12e81d1010e4e2c00e942284bb13cc0e8867d010e16fc9a085b7251607ae01b86450cba18f40248083032a01b40ad847b00d218cc250813101f20bc41868003089207ac28841798b8600dc11c94a6810f0654041817904ba021a24cc4431e290b8624c83e105c237620cdc0330886352c0cd4087810606541088179010e12bc2cb847b01064fdc6dd84e3864a176a25ac0cb0a2105c60b88632895f0654041817909e60cd6019833500e1075e34e81d680bf119402f408d88f6023216cc2fd05b10de623d83788173050405c4495806a49ea247c03b18cd0fa61a183e8884b15e421241f78b3e07da22ac53b014d087618c821c848352fc12044258d4e1fb21cac139072907de35f8558810f07dc3b181e9251650f42cb850508f612a42128dd31d263e3c02484a101f219148a08b1112ca29cc2718833010e115458a4425a87a110c28284a91baa366434b803909424db423f8dc11bb209a43688c0e866b20cc7ee91bd0a2107de3b181f7221a155a16fc29b0a2107de8868f7e82f308440bc85830d3615d42cb92c1084a17ec0f1847b1afe38748c9869d108207dc42341798b06382c0bc8574841b091410642b18e3e3e6a106d58d0561082610491cf041905c6019804908f6128409780f92b6645048e480c9106620dc16f8fdd105e213c8de909700ca02cc2f8829d053e0cd40b8448d8c4256cc33341cd827207321f5c5a10da2))) (q (q (ReplayFast.packedGroup 6 0x3c44138929703f220cc41b83d91fba20bc0d69096810b01a404483a7033611ec04282110c9224b414d80db1de5084678b8f111e163c4c0fc83e326923c6a0f4c0690336022407d8033009201b4159847b0ca200040f48edf1a1e344c78880710bb61b3c09481f9091e20dc144829d053e47241ec882f02ca0194116823705aa21a414288b921090836044819b01f601a4019804908f64a5c0fc8833106e0f647ee882f212e46f403282891dc608b413882d483f303ec2bf910e83d301a40448001033603ec019804908f6176c2fe8593051215fc94b910f091e20dc1ec85f5105e1b348d38064810b021490881271ea506e629f810303d106767ec93f2800b09b49a0400188f60a6c5f58005000210f20cdc06903f236b2073c5b70a2200ec909918d02c6209441d90cf00ea0484319408980d201b40418211000e02242bb86c901ce3b14126813dac3a518c61592c081cf110c043408980d2001c04380331d8e2fac7564087800e3682034c069011209cc390808900d211a404392b9171a09cc04180e70ec50456250863281cf093436185d52c3a518caec912722f60fcc82f9590810f01a40448087016f1b2488e408780d20224139808701ce03ec003820d0a0a327408184a9016e18ca044c08701ce03ec0348049000e11ec04182eb0aea14142bf84610d92066c702826d022a0224420884d10fe06e412685d52c3a0674171912705da38341db86431c0e04f409580bf09b6085a122c5010a064de4953421781f648440a895fd1c31066e043847b00921a1c703413d991a37dc1dd800281cf001c04380690106056c0cd80e72d421414254810304e639cc07c80b789422d82034c087000e02dc09e8b8d2d42040c0348343042e141411cd38d095229ca10bc08300323e02034c007010e02dc09e96a102062e34024806901f6085c28284a914e6128473f82d11d05085e04380b7027a2e34024808300323bcc1688f1080d319140038087016e04f423d80690106056c10b835b000e3ada10bd6a10a0a12a40818b8d08460d943bc8e7301f212841b08b8309da1e9436894071d8504f69a080b7010e012423d8645027a0504288829b05a202242db8841257221fc22992b12449083604180190a7d04f604380e701f6001c081813d0a0a07a625495d70c6504f605b80830a7e0a6400c40e7800e15da05bce1d027a020c1758505010e11ec3228cb10aea066c07d857f0372093436781e901ce381c14d80b700920224420887f21ba381c706812b26ba098c0a884bb1c31039e04182eb0afe03ec00385750a0a040c64683bb09522dfc5bd92110d32039a0f4c653010d06e638380868337001c6ff415389fe2de4a28413d810e012409e4151a41a427a09ece0505a2381a073ce210b2a386205bc26928b652c49f593832d32039c012842a811b59cc7ae4087810e13ccb508d7e810f021c04684f2810f001c0278505020612a46d08d9900bf1284996404f810600646e74007800e020c02f847b064a176c0274051896a0742027c05f03d6001e003815108c21b2404381950106017c036804f04da4d8ca9486fb0fba02dc02182b305d20144282813d07fe51e417f814f0c12545cace87570f32371412283cb1ab2427209ec00700a20654041805f00da013c0a8813d26c654a401980870d9209b43ee815308c21bec0cd8075106620e41bc88851e3617ac785419b8a0a04cc31885691eb905c68d8919c82a73e1c2c38f8c82a3017c09e8033016e0acc1748195010601b4027805108f60b7c3179097108220d40508075087204cc804942d0cf904f600381950106017c036804f04da021c27984610d924d8ca9487dd01ff1bec6e98dd90ad2374205bc007032a020c02f806d009e09b404380b701fe118436493632a521bec02f8051010e0c34ad98e9328663a6207fc0b700a2017c0ca8170816f021c003805f032a020c036804f04da13cc23086c926c654a437d8dd100be014423d80691b6a36646e98dd90c92128409787ad0d3e297491e405f800e017c05b815301fe40647058bf10e3903fe05b805f00a21414003819508f6020c09e93a92c320aac25480ff09da04ec0a8829315ba25642508e7f07123a0a0a8c50509523cb4b3482ab064a05447424153800e054c80c8d7e82a702dc02f8051000e0654041813d27525864155813b1b6a0a6c28284a91b823664250815182622eca07fc05f0106065409e80b7010e4ea4028850509520aac7488325273902de00380ff09e6017c2ba80072c3609740e8405f800e02dc02f8b8d0af504d621c8e8a81ff40642ba40b7800e58942ba408d971a35fa02fc007032a020cb12813c80a3001c0289363032a020c0ad805f0ab6020c0ca806d009e023421c84431a9a0ab47b4408d81060654036804f1936374c21b82ad1b95017e02881950106056c036804f000e021c04680b7064a017c36085d501fe373c7998e8f009200cc8f180f9108e210c487882f258201942d0822d1f0a06e431d40ff8e0a001a02fc083000e06540ad806d009e021c028808d016e0c9423081e90ab6167407f84431a9a017c95f40ff9b32374c35182e12b5a3702065cdd3086e372a05bc46104da1b24a3f82a32a523dfc2b78f84811b014400380871efa37442ce8443011901460ca808302b614fc279805103a2001c2218be3010e085416f91e3108e) (ReplayFast.packedGroup 6 0x3cec0d680870d52001209ec5730b1619ba043c13d000205947d681652682059404396a102060fa411c408782ca021c70e416580023e0c0b281ad2d4212a40db41b989423a420dbc10300023a5c0a995d6835b021c0c6c0011c3d05d62218e2e82cb021c2ba84f301f606e429f94b90cfa04ac3bc845c810f021c0008f94810f021c00280011d2e048403780e710723e2c4428165221a3e0a0b2ce970a0a15fc250924d09522c442ca8f9882b34134039415386fa03dc6cf415188be0c82043c087027b000479d4087800a00046eb808701ff110c7c840878066000404186cf027a3e0c038808701fd04f607d80010afe04a494b81f9242220e47c5886309fe06a40b1956f02a63d6c2ca83e31f3103fe02488331fba481c21c8f6727f23d92071cdd708723db2046cf910886375a043d3f900b5013e8b5811c8033074c33540058c3a00060028001010d001e06684670319001604180ff00da001c002850502a1001e000804f01c603fc04680050a0a01b4041801920aa36640b784631b82048c1e88dd10292424c20f4005811a0a4c0278001000a001c041815901ee04f46e74159809e00046cc4151850e006209ec505094212a456e8a73020b564c1578327062e0412028c0a10611013e046804f00a204f40418293000200140038dd3070e1a8c6d682ab03921b145618dd904ee0f9c2088ada827b01449b1804e80a3013c041805100da04f429f8be7003104f6046804f00a220b433e853d042a050494d91f90a22058c90985b6809f00046ea80e301fe118c0468001009e056434e8293087e3702027c13d01fe01b4000804e827b038c07f8463011a00042a1813d02b2370209ec69d08f636b46da8c3b05a22fbc2108dca81ff000400281eb1afd038e00084f280a30014028857481b70aac3a9408d800a36ec000c005000e020c000808d02b61414757829301b6040c73984a901f212841558b6e81b7036c003808d000237fc071814123f1038e003808d0621036e003808d000a3abc8c98841211a036c0008dff08c6020c0ad8ec709a6591c9da8eb6811b03ec06d80050106110c07f813d23262114431815101c6010413c808d0e4205d49ef816482eb47e435a90932582159412741659efe5604261408d82a203fc0718279008204f48c9884510c603ec06d8049000e45cc390810327be0232071c151027a464c422886301f60c6c07f8001000e038c77991731dd6051c41681031cfe12a40928b4882a3036c07f846302a24ed400380db01f603fc09e9193108e223c0a88165035a040c1498005010605d435a814905562d0c2ef869d287644bc9828b72835b0a4c231815902ea066e231832082eb3e04b228f5282cb054409e9193108a218c423890f108221fc84680fb0636036c07f8463088610e4024800708f645cc0b28103276a023628284a90afe3a1c092923f0942540c0468b7a82cb05647ac81d71e15054609e9193108e243c420887f211a03ec18d8443087211ec77c81d71dbd04f606d8443000a3cdc9b180db000a03fc23180fb000e020c09e81511e660594081869082cb41541904151800a3ce409e80db08c603ec003847b0a0a15fc9da8f2d02561de490881511e6a058c94d8103095259a45c18b7b0b2a1e9209ec049000a3b941688f0481ff110c21c80fb01b60004002847b1c16160c8c9831b26c621044238e1d211a21fc48781d71c0d038e04185050031036e003857701f60014003800103a215d414991930636211c2db888f20324d04b5f912f0cfa4154a5e81b88003000406d8334800300cc0248c27000101a602684868003000419a80050106001c88684391e5e3cd4908812100b63a12000c00100d2036e00280070066110c37793631d8900062218069000a000406d929710663f749b191931e6d036e9b18f7e800300140718f390002036a071c0330092309a06dc0051e090226365956c810b05d42434069800a001c23d8069059a1852034c00503a214fcb3b9192800b038c2fd808901b6117c002808500d245dc6da80011baa09b436487dd27f203fa073c12100de05ac36d883881b700142794089800a01a4044847b1b9e36d4324829b01b5038e00280e31ba6001427993631ba9038e0348005000236d2002c08500d202240038049006603ec0b28649237a0a6c5f588411086211441a887f105e218c221929700ca08b409e800508be038c7c7826d0d92120c8bb93f90aca3e4c3ee86fb1f0e1c3c0b58f57035e1e7417a40e380da020c36793f901c60dfc07340e381c6136c913400597c64d0400285d50d8651fcadc91af2bd20b5c596840e827b14fc7c08f7f0d9e04f20b2c08900d2001c0b284431e2a14443678511010610e49fc8f0d1e264844090805b1d050596221808901f601a40198049010a078c23d8f111a1e344c094857f252e07e40a88833106e05a40b28fdd105e425c032829d08b1039e7c489ff242102160cd8085093224b438b408580d2066c044808501ce1b3c0d681e9041a24b48de8d031df2211413895ad10c60eb42c78e7f036e3bd2106cd151e2e09c4ad683ad0b1e3a0c9fd8f1283d301a404480e7033607a449691bd1dd640ac42041e99e16049c90893f91e2506b60738033000201c441993f91fba5034789408580d2066c044847b03d20e9c3678085035a24b41068ef2835b03ec01980491e2e)) (q (ReplayFast.packedGroup 6 0x144405c870a81ff187407f8149a1da15d207fc67d0a22052407f91a12cd620ec412879b079905262c685ad0b4604cc05c803300e616d441d88372516209442785890e7203e48a340ff8cfa14fc02c86492cd620ec412919f05124772071c69d2c8e525ca6640b9806611dc27688c700e2005c7f2408d87ce0f7c3bd40839bb258fc6d04051a2763d72024c26d04890016359847e8003000405c808d01c60014024805101060c942ed84791f16165c96080fe81c700046eb408d800a014404693a90319023604685050952000404180b91d2e039c0a440b9800a5074024408d8002038c7c1404980a2000404180490c3a3e549d48e97011a3e0c25480e701720526155832515b902e630e93a91d2e375c07c8b8d01fa3bec7ad813105e2000c42788d502ea5a2c7c5408d80020124028861d27523a5c6eb80f902aa5af477d850901723cea024c051000202343b5818d01c63e546eb8f8302923cec0c38e9700924a2c7c54049809200046b38f18830f431c41c8885106e20bc0198001025e039c2728517088a11342ed82b7217505260c68001011a038c6eb8f830c3a014422195291f223e643d286cf07fe45147c590612b661d5c74b87110859038e02890f900090236002808d031a013434a800102923e0c6eb90c7088620ec7c889030d963e643b8902d1e3102ee0738ea4811b02342458004811b023400080e2811b0144000861d0b2e000404180bb0c3a023470f8f8b1bae11e4271408d80021b3c04640bb817600040288187000a167479d8f831f2a55047cc40bb800a01442ce80010336061c2b2848708a6387c7c18f951f163e646eb84ed0ee200cc9a683672b66047c7ad8e972b1246441ff81bb0176477c0ef41e9ab663e2a0efc0d10e2a51b45df8dc48337165c30e41878b421872034c46300d105d625082b882d71a5435980bc82d304bc250966e82cb1a042f141598886180a0a9cf8903be3e020a4d0f900a300040288ec8823310e476641059b4e03e473e40cd894239ca060c4f9078902e60f48f1880a3014400080051bae110c9b18f90810f13e41e286250409014e41c886309be06c2028c005020a118c0608149028201440028105029200fc0a08371010e05641ef80530002020c08c80cd017213ac0a98def030e3ed20a9c00106c6115c6f4850711b505260008e9700023e540ac808700a600040b28f82819b00046f181871f4d014e002810508c6030404380010292014c162841f0336054c081816907be03345a381231d2d033640593f880a704140608005010e0acc0008083019a054c081815907be014c0918ea7030e367a029c149168e104402991330b360efc2368b4d16964f642668b5082b300040608f5a820b021c060800102ea06340b483df020a3eb40fc8dee820b021c00280c102ea06340b483df000218b4039883910c605ac0ac858b0afe3ebc6f184430209056631680731072218c41d88af0362521407d816302b2378a0b5c001023206c4a4280fb02d637a20bac005221a05d404380050182082c09383df000201cc41c8863042e15942b9858b1bd23edc221915b1f61085e09394850362058c8678152841700046e490c710663f74a068c3c82eb021c15980c1000a00046c38e1101f60f7c0c38e2d0b1e082c2c58e31212605d2105cb07228629da0c3c0fb0ae605aca06920b035d05a60008f5a82b31de41bd8540820b02247d540db82520562060c0050182118cb268168818305a40a180c1010e0414a4982b301060a0406d8a8309ea04a41fe410582d2050ca5880a10182001404382b30002020c9989681055e041442c90cb06b2058c0c384070212426c10082fb06ae085c0218223046e0f7432785b90b66082a11bc57f09021ba409484f515bd088e7d68de31f763c9210bc2b30502036c56482b515590416041808705664cc4b4082af02d2050c0608001287e0414a2d849b042e0a2c27a83fd24763c9a10bc001153e2a140b581971f4e38b40fc8de8820b0acc041828101b6041454e416980023a5c060810301ee000425480e714e504662b9857f1f4d0416145816b1e4d039e2508f828183001406080e708be057c80d40e7800a046400282110182057c04382b30106039c7448c91292240941c0801d17fd039e0438001000a054c10881030566020c155800119b62db41f38f988183039c0ae800508be021c1598083244e433c10880c1070a419c1628c228183039c002922702ba117c060858f058a0e345418acd03462b22060c0870566020c07382ab02ba13e492180050422433c22f800106de30a4a1f8c23050203a4ab180c1020a0f9c0cf8f2b05162e72082cc0509aa301a060c2b301060aac5af8b5907ce0302073c0e7000a117c04382b3000213e40a582111d1255e4acf8119020a03dc74b41198422052c27c845f042d0416744814b09f214141b28083299e324408c8381070a2d9c5a98b6916d61c040b4822281cf001422f8087000213e40a58e97020a0f9c1088e3101ce3edc10bc58f0529084622f8688820b021c07b821102420acc0418a71020a13d456d421182962a2a0b2c12b0afe03dc2508164841b10e478e41e9809207a20f5c4632c9907a6119882b2d49075e5388b0509962c0a0e4caa715360aec55040bb816a02ec65e41b78b4a29dc2b9857f0cf506b621c8f6682cb0f7c46940878002) (q (ReplayFast.packedGroup 6 0xae492090130a2219f49a0853f00d6191ca51900900b2050405081852bda460203bc0490aea0a8ca0186330aee13cc07a807703250ae6151892f231509b617e918a80ef0a8c024857522a213fc0c5814700ee48ac1e24263809215d20d2c65102d501261c384f305460124131857680931444279861d04da4d0415c80490b6e0a8cae6900900b2069410a80330c92075403a883310723ff44318261051240dc04b42b98252049c29f86270cf9069630e82a30316066c2bb95cd2012403428882890c92069408f8121219a18ca0d2c4f3006606948dd85b684db01b415182c10aee0a8c131d34f264506960249341034a074403682a3058218720ddc059264501260d281d109e6144415c8637009208542c8826680931b1c85f8837109e20bc41d882505461874ae6900900b21924136862f2c5601241658163012e0a241308263001a004c0e98359023a007405081bb0c650b2eaae90be857313cc15183a70cfa42fc41c88632b9a402415c821529ea1b7215cc4f3054606941d3867d217e20e443181d12b9a4024317962b057218cc90f826704da11941f7852523de4de418082cb23d90ae61f182b8874f0a8c0d281d12b9a4024317962b074e099c11f9381043a17ca1d3d5b904cd0e5630e828d0a2102fe15980be834b0acc1c340bf8c3a5afca6681a5017d0e1e27982a308724024a4687628003000435b41f5800207d21c2c001082d0a8600082a086ff000460a437b8002335a0b9c00102e50de60008cd486e30004669436f8002395a1b6c0011c8d0d9e0008cc686c700046654361800238f21afc0011c810d760008e3a8687000471f43358002362a193c0011be50c6e0008e328623000472d430d800239aa184c0011cd10bd60008d9085d7000472642e3800238da170c0011c950b7e0008e6c85b300046c942d7800239c216ac0011cc90b4e0008e3485a3000466042cd80023342162c57306d90ae62c594d0856f16dc8e9861c83ff11dc35381fe855f132c2648a7a855b1abc268407b8002141403d42a3800218d2095d2971072218c095429f8f2609ec33a429d9886137426f8b8e8537083c6364299800238e214ac0011cc50a4e0008e5c85170004733428780023942074c6d100b258cc497821d266e03a425e944d07f23ef437386f30e820b7440c85b104d21e9a138c8df12121534891816484cf000403d425d80023982127c6cb0e821902126c19502b5092e020916c848b173c060423f8dee1b942e88cc480a3194415981950a0a1e94208843322c2014211cc5a7091508de27e875f0789088e37b864f09f5085e20c8dca83f707ec9cc420b8b2a0816368848a82cb19140b241e18ef22f1c21788fd002e530a0efc9a12ba226620ddc035036f03d491b82ce835b04ec87e41a988b611420d2c2ff0cf9067627692f682cb1a648be41158bee321201dc03b022904e60998afe822b170c0ce807480f718d403d853e817b05dcb648c1b02720ffc0d281c680f701ec05e918b02ca06542bf81a90d7a040c17e811483530874497928900b258ac01f80a122de050433595ed235a07820b2d0ed0aed02f603d80bd231504562d284a9022a2dea05ec57509e64e5405e8576825715fc88c40bd817a4d3c0cd8165091a04ac0d6419ba8aa4a0c152802305b104ae21c95b30bd102f6b158c1b07fe05dc11f835f2d9218bca25407b80f614fa059c5e5286901ee0e880bd016604ac08184a926822eb42bb81150afe1af45bf8b7b0ec61b5440a88090ffa203c2d285fb16ea2e0c5c28b810a7601ea0c3c69d057e4da48bc40bf80e6061c41d40b3816604ac2bb9341175a187427980bf297a05520a4c38b295104ae2bb812b02061af4b2581b6825715dc059882d017f15d42bf812909e603ec94b883910c610e40d494f5201102ce0e8867d016615dc9a0851101c61872059c1d10aee02fc33e812b0d7a0f7c2bf81b110be13cc319861d0a2200d425080b2817f18742bb81490aea13cc33e917310be21fc221932300b22f8c288879b0e7216dc0e991f904f2175405f40b38c920a34059414980da05240b0819b0c2a3a1401c806f2b6620dc30c884f05a5066e33e81490d1601cc41c8863033610d42bf84c50d0a17a20cdc67d0d1601cc41c88630aee15fca7a9384831b03e430f414983a2063433e868b00e620ec41288330292186c6e584190bfe4b6c91883592bba199a0c6c67d0d1601cc41c8863029217242bf892f02c61be20a4c03300ea20e443181490c2a15fc21c80fb21fe174a0a4c03300ea20e443191730aed02f629f80bd0291061e146869d1206223c4128fed057a1ce42de8cc882d300fc2ba41558b6e090c28840ff904a595a05ec61d017a074427980330a22192414680b900e220ec412826306b238a410a40bd81fe14fc0a4861d0cfa04cc05e81550b8e3a1479c84a10dae1de441b88392b6605a442788850c32159422485170302026427592191a71055605e867d026605546ea86210c8a1de434e8bb882ab431c41d89032c8e4d0205ec67d02aa171c79c803326da1a5434c928b0179055633e81551baa05d6322869d2171055633e90c71076240cb238175271d03fe07f901902aa15d2059c84d10fe493c05941558a7e187433e815509e60744863883b106e18cc2888825109e128439c8013089105560aa84f282eb3074968415583a2) (ReplayFast.packedGroup 6 0x373c0948dd1016202dc6e78d7f1b4215940718dc107be4e6c029829681c70ee46da91d31b5902fe1ef81fd1b6902de6d0800b1ba2326c64b84610b36021c6ec8d9902061a9c3d6842681633684245800a815b08a42f38b328137118c0c594a92c9e0f5c04a404f8f7206440274099a3ca151a045d39b11ae5022024c01521da000a017c08f0c560434110802e807b00f402483050cf9012600a803d060a501201ec07b007a0124325801501160cfc968408bab963d3a03dd36304cd01de95b87bf009f0f4c04a404984ce00f47a9936308d200f480c941d04ae198402484890d8a3d7402784111d6e10cc2c28bdc809f43b400a4049802a00f4a0e90ed08d200541e2953f0d8a3d742a790190cc2095c2d3855101220254b65801b05524bec7eb831708ea1d2c341403d828e4d7a00ac015061100d6b3f8bcc802b005405b82f5006a1c841559019050e00d400a846306360c941af823301f22f2480e8b58806b0a1c01a8019007a04ec1c2403d802a00d4b458015006a370c00a803d0d82000416b82eb03fe0b7a01ed11d002900d6155827904f6005401a82d306c20d0c1ae833507be0a3456d8ca3155e4d8cb3f403584f60c441438015006a08d4119936305b100d619282ab04f209ec5578ca315b60f7c14c401580f6005200cc00700f6001c00ac06d049a000a003c035000e1a7400c82f4802300f411980f524c2445a003c2872d420c6c1ad8311002a001c01a82f501ea04941788011052a5a7418693c52a9900469ae88d111aa004442780b0806b00d41af8b8d050d00d601a8311002a001c071836c806f000416a403588c64ed41af40158532001c2318645275243a409d81ad008200d407e8015052a0c440fa836d08ee13b43bc813100d6077c250844e806b43a4020803108c606b4003835f052a13b423b82870d3a0aac1b68325055a0e240ff82d513be1b2c1864015a7520c6a003c2f500da056c00a825d02de001c01a835e800f03ec849828720aa0c441ef819508224ecc0ca8006806b005417a82870d3a0066121836c802b0974036815b2ae205ba008c01500225382009c3110c5214e2005c1950007099c00585b70006092c2ba40038aee006409084f30c3a00d424d82a3217e20ec41b8825109e445c04c8013000614fc14b821509fe062c08e8359009d000e27985770032048485f883701ea00d424d884f222e000c00980991072218c41d88250c3a13e401b867d0092013e132851080930d64027403782961444ac39290803313cc8638633003219f4279800b0b6e15dc01b80430c5e0a8c094853f03760fea01bc049006e0742024c83b111e002c2db80190cfa15dc0248a8302ba099a024c04304ee4d0405f8510806f006433e857700da187400585b7006a0a8c317962b05824d0413384a3094a08fc1f84019801616dc021857709e6187401a849b0546049cae6900900b214443249321107620e4412886300320a2401b95ef0a7e0a5c10a40198032098201bc2a3219e543c0b1911b0429002e0f185770a22002c0e880370c6601242ba8121056d012601b86330092002c0e8803d09e6144430e879b110221b40f1823302aa49cc34a8375175a16f431b829f268100de01b901304cd00de2888049006a15dc2ba849b05464dfc10a82970a7e489c1ac853700ed002e288804909e600dc00588251076022c31994b900e215d2045c00b104a20ec27980490aee02b42ba8121217d002e1518049006a126c2bb800b0c6652e49bf8575042a0a5c045853e801713cc01b82b303aa012401a849b0aee18f432e80f5015a15d40908075106e20e4417884f10c6445c00180990016026c1778065045e043c29f814b204a4a440b18359034e56f4150825e821f02a428284a8815b06a42bb404984ce13cc33e8035093615dc0248575264220ec41280ad0c661444045c44100ef56f430e404989e6078c2bb90130c6603d4081808a806b15dc279807702d218cc01a80f5032619f408781d1009216dc11982f102d6079c006801300ca444c058416b81ea21bc4388851106202c400596a4809301242ba867d09e603d410a81d107be048c01a80410a2205ac13c83950c3a238c324853f0ada06c442f8861109a21fc4178261001a004c0e981b682d701242ba81d109e603d410a867d07be048c9a0816b062614fc951949f0aca1dac6b681b10132217c432908d109a223c32d82cf058616f4176852c821f15dc0248575032619f40b4863300ee0854087827304d64d042db817d0a7e4a8ca4f916d003a35b20bec56d02f9043e2bb80490aea0ae40b182a30a2205a431981930cfa048c27980f500ee0854317962b03120614109853f0ada08ac087826f0b6e4064aca93410c8e4d7485b88db0d2a219c0d582dc84df19f40f182f104de2d6cae88303068a0daa137d4210cda0d4c1a78bf705ba2fec40485a8845719f431991ad168216dc9d58b9e8427119c95741a9a5be14fc092826f028e2a0a0c9c077032616942bb81690c66064c29f812500ee08542b680490aea051c5484193809215d403b8467099d05a62bb8077032613cc0e8804902d215d40a09129014257b411593410c3a11a441690a323f206a492c821323960552115c0490aea08ac07692010a7e13cc0e88215034a0c4c33e945b02aa18720c9c577009205a403b82150aea18bcb1582a32972))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0588327004a0a1c282826708ee13b42b380cb107620cc41c88e511862214007808b061a1dc434c87ad026d022e27680330ace04e41889529053256cc8d993930635003e0338645019620cc9fa841b001e107441c8885106e20bc41d8903059a0de4282826700660d7caa6830d2a520a6409480fb025646cc045806502da059c24f876f045e1b7a065c4ed0066159c09c83110c8a0dc4282826708ee14ec32892970532032c071835f014252c41b694250f7e03a4a94830c81d311dc27687710d321eb40bc842f05aa1b3c52e40e3829e0ffc13482ff2b3a51e41f582488197159c033850509520c6c09784a101f248f44ce8a1d03822612062c0b906d901ee03d828a817f10e4012407b806e141403d40b382c604aa058c3090033005400c828a815b110c01240998d660da2043c17706ed020e356915302ee5922039c6e32b4501be18c834d063d01ae367848b251224bc99b80e91a621bcc03b4013840606241e58094800b00140f8806e800b020c0358287010601cc035928b01320c9c002808700260c6c355846b0619004e002808700d60264193928b00de165c039853b06360b548a084a10d5e0fdc009400580d60264193800505150266b45806e800b01cc945806b06361284002830d011201ba043c06b0515020e012806f0b2e4fdc037806b01065a2c193408380d601bca1e803300e6020c16a831105160314184408380de165c1de407380d60974886806f854601ae037806b102101be93a826700de42a4035818f231e013a037c25904cd01ae0379275031e436c0c1819b28aa0604035406f80e601bc94140738b3206042ae845325523004133406f8b3206042b087b516aa5152036c06d1cfa049c6fe406d824604b4700405381f60412018c041171a0f0a012cdd709e60bd40298d7f013613cc0298d7f08c601bc0188dcf004a36ec6e880731baa191434e90b701c63682029c06f0062373c0128dbb09e601b409980831baa021c34a86a30d4e374c6ec8dc31b4202646e8808b0ed6014a04cc4f3010637540128dbb010e1a9c6ec8dc30d2a16540584087804a36ec0378087017e3682043c0831baa01bc0188dcf004a36ec27982f51b8637640438dd10bd615ac3d681fa810f370c40840838062373c037802502ea36ea037c06f00e713cc23082f526c6121c36280731ba2155406540739bb213cc17a84850aca00c46e780251b7614ec27687ad041e01cc9689381266e0a2411e40739ba60bd40568dca80df00c46e784f305ea37540378dd1010635fc0338087275a01cc6d08099106645048ec8d98813300c46e78645004a36ec17a88c527fe372c9689381051202ca039c0670ada01ca043c0670062373c6e884ed08ee191417a8565013236849cd883311864ffc9d88dca810700c46e78dc100de37442768477004a36ec27982f503da36b46da94f9042e0e22037c4f305ea01bc04d8d7e80df375401282f500de00c46e780251b7613cc2cb8595010501ce9cd896b067501bea54818b1a720f3c04a806bad960aa2018c4f305ea00c46bf80251b76026c8b694051ba201041088dad1b6a07fc6ec403185ea517427982f508be03046d08c9b00d620ec037807300e24aec6cc8127006236b48678dc129260bfc0c283fb0bc2426c2d9921480d7021c6ea80251b761a746d0888f00d636d2043c0251b763684279845f1936325c0438d991b6a048401c80751076223c03586950d4e37642cd80b080d700946dd828d09e60afca6683e71b8208446ec402589e601ac10282f5004a01ac07ad4a9248a34e2035c2f509e6009405b818f0b2e163c2ca8da11b9e52a417e84ff031649142b1907b21b21bcc884937f1b3200ee081805e804b13cc01d8eb901fa04340358dcb05ea0094048821d030a36d432480930512058c01d8dd12cfa37643d6810f09820454259854d0536237c34c887f1baa2bdc07a41159b9604546e9410f81fa04340358dcb09e61b3cae4410d89e600ec2424025807613cc75c810d1baa376434c8dd11bb21eb417a80591b96009400d803b09e61ac4259843705361b3c6e9410da83a13ca07ec4f301fa50746ea40fd807613cc071c485013319146e8847709e60bd42b285a10b3a59f46ec8dcf0f5a1a6427691890036009402c86b11b9610642598a37013100ee6e884f305ea118c230845f1afe37546e7806709da00ec0718dcb054e03f42d082711bb103f627984611baa374422f8dcf09da118c6bf806708ee00ec0718dcb29ae234415388df01fa376424a819d21e20ffca8c40fd89e654a401d40e3a69e0bd201dcdd109e6117c6e784ed08c2375432284631afe11dc17a8da1025215b407180fd1b96016496893f7051236d46e98697007646240f08dad0f5a37041348dd90da2304a07ec0e309e6117c6e78dd11b4215b42318d7f025213b403384611baa114c23b82f5054e091ca6b88df1b82234489a94091bb21dac368840110361eac8e2854b02c6453a071c4f308be373c2318d7f1b4204a46e884ed00ce11846ea845300d6372c153824729ae237c6e088d125da507c91a8d9880d7374423b8da100160bd42b292d1125e0a240b18db500d61924071845f1b9e4cdc27684b12762498c46f80172a65038e6d0800b05ea50a496880e31d72169a07ad19f1b59038e17a811b018102de0c8947080a735fc0588da1016e) (ReplayFast.packedGroup 6 0x5074081909b02120d3c16d82dd00be117c06090cf244e023c2dc93f1018e526a02fc00d000e012c3de807b00b7001c02a848708a6117c02d85a702120d5c1a7807880b700048a9817723b2008c08b81071f9607041ab8078801b506c04d805f283a001c02587bd00b6003411c8001063a507420280bd19ee12a43d296311881003600080070136017c18e941d00961ef4006805b011608e420280bd19ee12a43d28c4101ce3a5a045c0070116169c9fb408b80021a64322800701160c74a0e802502ee101405e81c719ee12a408f87a51882323401981f32161026ea0d807a8117000487685a7227101ee0008025000e122c2d38061a69e10e47b7405f80025074003804b0f7a016c02a821d065e35640008055043a5074003804b0f7a016c197872d0dda1b84375805f00c24b548a981770f3e129c011966317ea0ffc0e195552b6101863998cf506fe33cc67c86990925017e02f8055800201540c2809080bf0004a0e800700961ef402d821d065e001ca0e802501f6351400087331aa211c46aa869909662e2202dc02505660c8c18a82e91abe354c0848d4f1a86355c07d95d4801b506c000805b00be012c00387bd043a24bc2fb84870002001c048848b0b4e0254011892f0096114c08e81172b6200340e186e30e862e94b3182b080bf000402d80910916008c003941d0096121c229845f0b4e4f0cad8405b8002001c0bb941b0471012e00082a50312025201bc13300664d32015c00108c6155200cc0fb05cd005653c8a71057629a2007c007001d004e0668ec0801f592c000400d871e475a003c00104da0004009800d00aa015c02c801b004613fc0c590c30a3e001405b809b012a089400386cf1f7a003c6bb838326c60c7c015850d050a0384a3680d2800f00040c584ff001a008c08e805500b2082c92294f30002003402a80590316025400a90d90dee507437385d9000e404407a874309022e94b494015800213fc0c595eb0ac6165402740078002062c27f8023023a015402c83c50696001c86c909880270004a54915102260004aef814b031613fc08e80131292149c2a2400f800213fc0c590c3001a015c02a851f016e0cbc02c8fbd04ce1b3c16e8351063d00368718000800f1bcc1114001854600049b180368003001c0068001050e0a8c35c82d4800f0034003800f20260c9a007c00105aa0a2c159800d05460094863883b121e00540ca800f21260c24186832502c900560128007054610e4149910d00b50036006825c800f0054003825c802b005400281030636005429d80070952017c0074015800e0974003806106360c2414a856709da00649808326800f001c0258298800f001c03d831b051600541938121052a022c16a80f7013a022c16a82a3283a0c2400a832702420a1c16286a30622052c15583251769027614582a30d921b141848287061a4d5c1ea88e510c9022e15186c1002a0c9c09086b901ee0a1c16283110f3a08441dc830d06be4d5c82595c2800f0c6c03d82950546000416a80f70d720a1c0038327024200e403882c510720c44431821126ae0c32003c2a3000e0c2203dd10d0545018612e84a10635012e87c82a2804f1bdc37284aa801f0a640028294801b02b42828267001e012c14a800d004e55b4186404b861201ec34c87710c8a009405882c7064d009e0138f3d0d9e0b5a013c6d10d960dba006c00f061201ec32280b1064e009401990c70d3a42e485d883b106e1ddc3b787711206223c438882f109e19540868027215e4c3c11985c1057a0a441bc804b03ce003403280fb218e20ec447869d261e08cc41b882f0066019419e82bd0522191443890af021a42ec3b890b907da22e40798868809700cc199804b025203a444f80f11126243417b849d013a445a025c33307da22e445a889705ee012c1bd800505a1012e434804b01dd009e03d83090d3a02c41938645004a431c41d89030caa20944878061004e16bc225836c80c31ca4395868d051a0d8a013c3090162003c193802500f61a7401381fd03f203e2013c0b1064e01ec01290c706121914065800f0d3a42e441d88250116223c0868837105e00cc85d8651018a04a41ed83e5004e018415a80e910d2216c0b9809f825204aa030c41b0d3a431c41d888f021a19144818655121e00cc85d883300ce0af403080fd01c623d447d81db013e229a07ec41b127e25040ed8869013f027c410402785660a3496d82ab15862a14141839d15b22a8c44988a9004d031603d83090d3a02c41938645004a431c41d89030caa00cc85d877701fa03144768104821b0a3c11882bc820b0a348e185ca81fb003c07cc2e3000a0b82062c00f061201ec322869d01620c9c01290b9218e20ec4818655104a243c447803321761dc449f88f5116e038c14680c481970c24058800f064e009403d86450d3a42e4863883b104a022c4818655106e20bc487888f006642ec3b78777105222cc45f890d116a23ac4a088ab11f2032c0718291051e03e401980fd2292172a07ec2b501e103e6058832700f60094863883b104a223c184869d0066191485d87712172003c062c0c505c503c61f2882301d303c447340e38d3a19140c382bf057a11cca8840cba5b6009c0fe40c5832a0014170828d25b607f499f83b307d9022ea218366801f0c2400780b1064e0314012400f8612)) (q (ReplayFast.packedGroup 6 0x3fc418b8203007d008e00780a6803f1e5c0048035003e14a4295802302f6014410390950145008e01a80090082024a00fc009006a01043cb87850046024c0bd810f0212014410380d722f60c1c00f81dd01ce033cacd83290481014610d80bc8083015c96e9127068e02f201fc31d04a9008e96a80830cfa008c5d08307068e05ec8938092806b1e5c01a92d5010619f4185813f1742008e8eb8113004604aa01ac79108ca083c00480b3008201e401f8137006a59fc028852b034d01463c88f5d254e119433b853100a22e8417293db2ba20c7431240518f223d7409b91d7032605440368780808311943c884870b5500fe03c84890b9900269b1846500121e44007803f0b3e0f040358816807f003c00487910cfa020c0248465007e19e433985d5018d00fe326864b022a01dc10f88190baa47ac331806f02aa038a004c465011600141f780e10012192c08a8ac90cc6087a01cc15501a500c60aa8182805f009421c81151a6500a657780ab14e5007604e80bc802f43e4002801b01064d042ba82630a2213cc86381791076240c7f585bd005e005c0658113003a00a410440178a0a191c06284f3000a05e40c580392176431c41d89031fd61c24412890f0cba18f410a83650c3a0a3422584770c2245f400b81d9118e1d3c278402f8036098c04184a88037001c07b8002800f009407b8463005e006c01f80410126049c0bd81650062001c02780d300aa0404062805104663aaa028cac114d22acc02987cf0f922af47f88abe800f00c4003802501ee00bc01f80c5022a01a484986cb09520464009869d162500c6003802501ee00bc01f80550036024c0bd8101024e059408a803121261b2ca0384a9227205d406280fb002a29cc53a8813055d00c601280c501ee00bc01f80550036024c0bd8101024e059402080d3224a0f9c0298a6904663bf2017d2fb028e01a40038025018a00bc01880f700aa4bec231807d00a201cc04a804f01c205a458480bb01f6162c5388b0702120d5c23a80b48177001c018802f00d24bec02880731e35025634e86b31e5501ce012811521260832028c0c5028e0142017d2fb028e03dc003802525f600bc018809500e60314034805180a21b2c88e4095818a404c849815f020603840b48a7115b60a341be4073a5f6050403480f7000e009497d8463005e00c4062809502220f14039927f095a05bc365810301f629e4539869d017505be231802f012a4bec07b8031028e04441e2927f00e612b406280e102d22b6c581828d017500c605f80f7022a3af2017c11501ee09d423192fb223a121400386cb005e015c0b7817b00aa045407b8031010b003c2d3403188c6121488e86cb202644340af8523020205d40b481d6805f00bc97d4007804a00c41258031202603dc05980c52cfe042c08180072d2e0b9c5ab40078166001c062403181ee00c40cd8025018a59fc059808501f612a408580132d2e2f82042c10314d100c6012808500624a1a017c02f01210216231808481c7038c8848bfa8353011409141a797a613645e541a5869e04220bdc319062e039a0b0c13102f505260a4816080df0d4403741a388be107a0cec47d0189013e027820e83375a84041419388d209120a8c151010502b605681ca83231fc4187417982f203120c7c1eb01050636002866680bb1f0402e418b810618ca0c4c0830c45061e11d80c4830b0f240c1c34d01a50606039927f0955012e041804a809f08dc027417d88be05f20bfd317206a02520bec59b090903160128115018903be0b180f0818b10e406240db8afe4a5c06d883702c620bc21880908107000c0778266800f59fcb0140018002001c0414087810e0002017c007005e000203bc0770001013e027800082f3001c0d24177800e18ac0004031806200020bac393000102160038084829305240004173865a00020b7c00729c505b61d8800082d7001c37a405d800e0172004c007001105a6003843282cf001c4fe4165800e442a0aec0071d11056e0038d0682ab3064000414fa2a6000209dd6a7000104e6b658000826f001c79e4133800e59a206fc0df000104ae8ee8000824f58cc0004125800e52aa091d3a1000104869bf8000823b5424000411b99ee000208bc3310001045600394f90001044ea768000821f001c924410da1420002082d00d000103f6870800081f3476400040f7a1da000207ad2d1000103ce00393a681e324bc00040ef91820002074d1510001025e04b800080af015c00040e7800e0aa2071c00708150386003841081a7001c20940cd800e1032065c0070505031e003827c818b001c79740bd800e096a05bc00704a502ce0038256812b0254000409181220002049c093000102c60bb8000815b05fc000405980b2000204ec00100ae086c049409b800e0a02047c58b2cb1022e053863680f7000499b938125a224bc1d0846e80d71efc3af860c800f001c133800128ba001c0014061a7020002025c6bd031900365338a77034629c2003c00d000e0154a0e804b000245dc10e93372702598425e806b2b5d012e000800d0da20154025821d004a10e494384711a663ef4895831e801b009400686cf250e000400686cf000e015410e8061097a017a030c0010dee17cc9c0405fa66e000202dc12901650036000800700961ef4006805b004a0184000800d00aa) (ReplayFast.packedGroup 6 0x21400187c1007204cc00983e70ff62a2c5839075034229c201cc00309522c6458187d51621009e00187c1004e169c018c031161e2c343e38b06806300c459f87e1164d00c63e487d51649009e00480e8804300643e080f302aa038401c803102b60e641a8834f0042003c01380030f82169c01280c50d062a94119858b1d55009e01380a118b500a613d801a804f000c25487c10b4e184c55282190b16004c0148e768043003c0018039069e0d440ae85a7100214ca00cc03f15ae006456487d30f921f543e78ad115aa2b345699065288e008200cc0190f8200e40188026807f1f0402780190f82012401f8ac88093000c00b804915a2120456684610fce1f8402540498006005c230804915921f943ef804b95a6064456a404980321f0401fc1850072009e1a7802194d6012c55640198f82001400c817f15ad0066001800500322b342be8f7d0f5a3e0a00cc01915a61f3c56481c509d229aa00cc01915a200143e091df27c231e45628207155a2b3c0f28ef50f5a3bea00cc7c50f961f4c56a8ad327b22b2200bc00304cd0036058863f029d002600180050291000e006814b0042009407d8003001a047c004803f002e006470e40178042005c8098103004d006607d80c5001e38347108e19011e1dcc43288e5084a387a001c021004a0314006811f0006002400c90bf1072218c22180a51f1e424c7cb4019801a052c0068145018a0094863883910c60084006811f0006006405284431d32424c7494019804a0064024800308be030432180c50132009421c84431ede424c7b4404988723d3a00cc00d002e00940018019018a431c41c88630042047c02480a508863d748498f568093000c22f80c5004a431c41c88631076223c010800d023e0f7c0f781730aca0ed2020c01b1bfd00d62f68060801b000c22f8017001a040c1908035001a005c06f810906a60d2418c81a5074a03145648aad056a04945614035801a005c0819013001200d404d80170006037c0848353062e0c6418e810308be05dc08b80c10b66178201ac00d002e040c809800901950036006802501f60082006c00d0043005c08a8274801b008401280c50006117c00b8505007e009c1b2800d14ee163c1078a7f006a29c41f383e5009229f43a7804123be29ec380877d126e24942218726808300fc001845f001a29dc2c7820f14fe012453e874f004a031400b8021004e00d453883e507ce0d94533850514de02040578a730a3601041e24049804a031400b8003004200fc013845f001a29dc2c7820f14fe00d453883e714ce0e7c2908a6f01a229cc0578e98808300fc001845f001a29dc2c7820f14fe29f43a78025018a005c0108027006a29c41f283e706ca00242828a6f010202a40c0403586ca0314018803906a20e441cc8a6914f629bc53e81870466413a006c017007e009c010800308be1594244800d044e544a010c02114d5009e070816914e100860138017006a2b145418021007e038456483731d6d00d600180410b36424c566903d0069010600b800308be002401080e10346477c564820f15a62b5c3e78eca804f009400b800308be29ac0108027008201240258aad013a02dc00e82ff2126477c018805315a62b243e7804f15ad012e03180248093005c17c8eaa808303140f18233155a02741a380b6804f009400b800314d603145418365158a02ac01f802703c608cc556809d006202dc0598ac9075e0c5c1aa85fb15a60ce427387cf159a2b5c2c78668807f05f4001403589ce2b4a013ca6b1506008456280ab0a0a0d9419b963d05e5008607d80248007000c00bc009002e0024010814d26810086004801b004a0314002802725aa16dc2ba826302f20082013c025018a001434a90f90b6e15d41318021846602fc804900300b20a2404b935500bd007e06e81088013009408a801f00121b04943401f804a008400f4023888610e403d8f688043009401080830206002402586bf004616ac53b813d1d8615c43054023804a008404181030012012c23283ef0cbe29aa010c023004a008400486c12645008600480230d820014010805f04c64d540784023800a00840cc90f90106098c5c3805f236a009c195402180920c14352401f822a4a1a004c465090e000c002808b00121e74232801f00060014075815725ea154c601859f03ee177427b881b015a1efa00fc0090806000a004c009003e002a004c0090042002496a93f91d850086024867d0042003c7614021818a00140c6867103123e2c2fc8033025a01d441d80ff02390026004801f88ca121a004c0090a76029c31b859f0aed002600f80090916020c024826309e628f402f9322803f122c22a853b003e18dc01080230dc6175c13f94650e7a590a011c08308ca008c01a969f04fd00d637984f72c19008e303808308ca207c40d8749062a0c5c07287bf2a6214ba010c04902d61bc413f87130e920c5c1a891cc803f1e44010801f27b2038400480050c6e11540ac818c803f008400f87910f0a008c0048ff102f61e440108785003e008c0048ff106aa080406240238cfa4f5431b80c507c2017403c8c47189e1edc2c58737000a1802010c48b003f1e44232851d0a52003c0118f5d01164b541e2802101c2199400f955f1fe24a145d04023801e147429487970f22119401192d5078a00840708665003e))) (q (q (ReplayFast.packedGroup 6 0x1e00480171f2e0134003951d1d8d001e0018001000e07e47c04007802e001c70e40018002002c01280030002003c06283df002a38347a9809f0872058c0788f4e802b00f4003400f800600840078001031e009c01280c5007e02ccb3f80150d2a1b140858ab719be341494b883b111e0af414480f5250d0056013803f016603140078001032a0f6401d8029002a00ca014c009004e009401f80b307b20314100819d2cfe0d9400780a9005200b419c86052622401c55c4029804e00fc05980c5001e063c01b8025018a009c01f967f016600041f283650042003c05486510f2600a455f87f90e1a4f8c56088270e9e24e4046403f80824d8c01f401585f60e7457a8197033e072400f8014806700cc0624041801217ec0008025004e0d94010800f0152027405b874105f60d4c020833915e101060128027013a02dc1a98447000100fe01380210d960314007818f006d00ee6b580c4806f026c6b54027801e063c0138025006b0454329403395620aec579402d818a2af415d8b34804f00940018027022a0942013c001004e016c0784027a50e00040078021006610e401380891ecd009e094939302e100860048001001e05a40c78e210006002409b800100423bf47c2802501f608cc06d4021801e00040b482ff008604840a180d500be00247af401180123e4a007c003006e00840008025004e03141ef803b007e003c02080111ea6138421c80451eca00d409140118006002401d80250066000494a8839110a20dc427882f006e00fc0ca8027004203141ef800f00824b042b280fb077610e402384a1261a0324008802d0a31011e7438e8b09c200d40d440418006054a01fc001004a009c01b86cb007600fc02080610bca011c01980711076243c0ca800f013e040c0b18105051201240f48e968093000c25480c50d3a50d40dc8b7e808f000c020803700be00d421480c500760004012803300e220e401f886307be065401083bb004e1b2c0178f531f061a74254810316fe2d3c5b2829d001e135c1c5873b092e183a020c025026a000c01282510076009421c800f2b663d9a01fc02501f6000201dc0010042000c6fb8e17032a12a401d4037804a110c0108e1b00063dfc749800f0e6900a623093468043000406283df0041009e004803700060024000802702d2051c7c28e992b663882013c009000205a40138e2108c600a403f40278012009c01bc00f1f19009e0048e99000600246d540018012009c020803700023a6201bc03f004e010400180091f0a001401b4041804a009c00b85a107b2010405881cc8083000c01380170b4200fc1ec80b1010e073c1648003002e009c01f8dc3217e20dc41788330066019c00280ed008206cc0788091008e01940c38c451f1e3e1c7bf8f6909da535c7c8404181be01045408353020d0106001803f004e005c062894f0066370c033800507b208b40c38af500ea1b2c02688331f223e1ca708f7e807f009c07b80270d3600e605880f0806f56cc7c640278aee009c1b28037004237fa01bc025018a009c1ec90c7107620cc481890f104a230c2898275000600247658ec100be01842f285ef1d9200dc76390bd0ed600e4761856708ee50d4144816c80731b2c017859509720e6a01bc0091d9613840614027818a000c13380030012009c75b8ec11d963b242ca8ec309da00dc23180391d8e058492d8e728073002401b8ecb0d8a447201bc00900063b040138ecb0b2a3b0c76480251bfe02e47564027804e00c60048eca804f009424580030d8a3b0475b8ec71d92591c482883d218e0102010c03d003500665bb806317bd004e00185a6801b000c7884009800600643e08009000a004c0aa8021095200341cb81b5037e070c066813b122500360098009001a005c23180fd037a1212006c003004212a40098009000a009c0068c8d151a000c6fb8e17005e04c40a780551c1a015c1fa400d800600240028021004e12a4009801900623df47478571006e003416440378f8205540ad8037069e4caa01bc003000a3df40aa802f0f82043409c817f1f0606f49754031800600842548009000a00c4748812f0b7500c62be800900260064ad98031001b0e04006403189da00847438775006e0092013c0031a8a350465995b319c50086000800880270024010845301f2000c00b8021004e1204004801308c611840628005095200c43598b3703e600143e0878f162612fc8ef84df0f760ea40e08a788063000c0a98e1c804f00243e08005002605fc01840218026002400287c1041e02d400480170026008424380030e2a1f040028017004e1d2caba86c100c201340ba80390ee23d9421c8dce80732c742638b16804f1cfc011802480431f0400b80190e86008424380170d82006c06540218f821d1c1ab811b0011004e00b80090f82004c83a93d526c6000c08d87a48027000c3e080090032004c1a0905b071a0032009c7c1000a41843ab400980320084004800f0006005c23180290f82169c10780270061002600180210f82002400785a70026059c58340278006416c95f87a4802715f4001858b0ae23b5a004c0210032002409080090026000c3e085a70ff600c4388907523be0e8c1c680d12d12129a009c0090f82083c3dd84532445002600987c1004e00240bf402780261f04074817e8027000c3e080270746) (ReplayFast.packedGroup 3 0x15fc07d80ef00510006003869d00c217bc02f8015218e223441d85bd111e0084013822d05120124082801f005e0f1c0004003800e194400d8002801b00540164003818a001c00190c71076223c019802b0019006600386510035001e003803d007e008a000c0010031013600080d880570004a6c40178056005a025cc45002d01261278016808f00040fc40458112005a021d51d002d00be017944c8083121400b403fa6c6005a01ec461002d00ee2318016806f000458340038006385a019c0031f0500260048f6e805b121c00b4029800206ba013c001057d008600082c2802b1b2c00b400f80123882005c5a1002d)) (q (ReplayFast.packedGroup 2 0x3c0018007030e013400c8dff000a002c70c8567156a00dc1a6801c801f001c3288011009a006c0074013801a01640a78030801b001c00f885f106a431c328800d00361c1a006c007003e217c41a90c710ca243c0ca800d00c2003c07a85e5008a0a2470f94351c31003601d8017001a004c020401f8006) (q (ReplayFast.packedGroup 1 0x4a1c00a80190002000c0218275008e00d2000c0c5000e194400680050036002c6ff8ec9000200c2005c0050096004a002c005001a00e47624005801a) (ReplayFast.packedGroup 0 0x128001000610e400440038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30630 : (runProg 6 (evenMask 217) (s30630,get4 s30630 0) p30630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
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
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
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
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h68 h72 h77 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s30630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3300,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,Z4488,Z928,Z928⟩,⟨Z1647,(R Z5451 u22 22),Z1647,Z1647⟩,⟨(R u36 Z2650 36),Z6945,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R Z298 u69 69),Z3521,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1144 u85 85),(R (R Z4752 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2051,Z5858,Z2051,Z2051⟩,⟨Z2813,Z7207,Z2813,Z2813⟩⟩,⟨⟨(R Z612 u68 68),Z3814,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1353,(R (R Z4847 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R Z6363 u34 34) u98 98),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u57 Z2947 57),Z7541,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z759,Z4067,Z759,Z759⟩,⟨Z1528,Z5026,Z1528,Z1528⟩,⟨Z2449,(R Z6723 u68 68),Z2449,Z2449⟩,⟨Z3187,(R (R Z7756 u34 34) u98 98),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z4600,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5505 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2666 36),(R (R Z7000 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3574,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1173,(R (R Z4773 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u44 Z2130 44),(R Z6000 u68 68),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2865,Z7278,Z2865,Z2865⟩⟩,⟨⟨Z682,Z3858,Z682,Z682⟩,⟨(R u91 Z1384 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,(R (R Z6442 u85 85) u119 119),Z2367,Z2367⟩,⟨(R u121 Z2981 121),(R Z7607 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z790,Z4183,Z790,Z790⟩,⟨Z1545,(R Z5090 u22 22),Z1545,Z1545⟩,⟨Z2481,(R (R (R Z6783 u34 34) u68 68) u98 98),Z2481,Z2481⟩,⟨Z3206,Z7808,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1013,Z4664,Z1013,Z1013⟩,⟨(R u36 Z1837 36),Z5721,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2699 u100 100),(R (R Z7085 u34 34) u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z497,Z3663,Z497,Z497⟩,⟨(R Z1226 u8 8),(R (R Z4798 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2221 u108 108),Z6111,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2897,(R (R Z7447 u34 34) u98 98),Z2897,Z2897⟩⟩,⟨⟨(R u77 Z702 77),Z3883,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u27 Z1403 27),(R Z4906 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R (R Z6548 u34 34) u98 98),Z2392,Z2392⟩,⟨Z3096,Z7661,Z3096,Z3096⟩⟩,⟨⟨Z816,(R Z4319 u22 22),Z816,Z816⟩,⟨(R u27 Z1572 27),Z5199,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2548,(R (R (R Z6829 u34 34) u68 68) u98 98),Z2548,Z2548⟩,Z3264⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3471,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R Z1065 u22 22),Z4724,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1934 101),Z5800,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2784,(R (R Z7131 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z548 91),Z3754,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4821 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2239 44),(R (R Z6194 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2930 121),(R Z7493 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z723,(R (R Z4007 u8 8) u72 72),Z723,Z723⟩,⟨(R u77 Z1483 77),(R Z4957 u22 22),(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R Z2433 u103 103),(R Z6594 u119 119),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3143 121),(R Z7721 u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4408,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1621,Z5384,Z1621,Z1621⟩,⟨(R Z2592 u98 98),(R Z6862 u68 68),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3304,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z932,Z4520,Z932,Z932⟩,⟨Z1652,(R Z5462 u22 22),Z1652,Z1652⟩,⟨Z2654,(R (R Z6969 u85 85) u119 119),Z2654,Z2654⟩⟩,⟨⟨(R Z323 u8 8),Z3539,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,(R (R Z4756 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2061 u72 72) u103 103),Z5870,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2824,Z7244,Z2824,Z2824⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3820,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1357,(R (R Z4855 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2341,(R Z6394 u119 119),Z2341,Z2341⟩,⟨(R u57 Z2951 57),(R Z7573 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u77 Z764 77),Z4092,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1533,Z5032,Z1533,Z1533⟩,⟨(R u44 Z2453 44),(R Z6730 u68 68),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3194,(R (R Z7760 u34 34) u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4620,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5572,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2678,Z7022,Z2678,Z2678⟩⟩,⟨⟨Z459,Z3589,Z459,Z459⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z4781 u8 8) u72 72),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6016 u68 68),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2869,Z7400,Z2869,Z2869⟩⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,⟨(R u91 Z1389 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,(R Z6488 u119 119),Z2371,Z2371⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7629 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4268,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,(R Z5098 u22 22),Z1549,Z1549⟩,⟨Z2485,(R Z6794 u68 68),Z2485,Z2485⟩,⟨Z3210,Z7836,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3390,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1022,Z4676,Z1022,Z1022⟩,⟨(R u37 Z1882 37),Z5735,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2716 37),(R Z7099 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z501,Z3689,Z501,Z501⟩,⟨Z1232,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1232,Z1232⟩,⟨(R u44 Z2226 44),(R Z6118 u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2901,(R (R (R Z7451 u34 34) u98 98) u119 119),Z2901,Z2901⟩⟩,⟨⟨(R u77 Z706 77),Z3891,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1423 91),Z4912,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,(R (R Z6554 u34 34) u98 98),Z2404,Z2404⟩,⟨(R Z3102 u108 108),(R Z7676 u119 119),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4344 u22 22),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1586 91),(R Z5313 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2563,(R (R Z6837 u68 68) u119 119),Z2563,Z2563⟩,Z3268⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3479,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1132,(R (R Z4735 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1941 101),Z5816,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2792,(R (R (R Z7135 u34 34) u98 98) u119 119),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z557 91),Z3763,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4825 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6310 u34 34) u98 98),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2934 121),Z7507,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z732,(R (R Z4020 u8 8) u72 72),Z732,Z732⟩,⟨Z1503,(R Z4964 u22 22),Z1503,Z1503⟩,⟨Z2437,Z6674,Z2437,Z2437⟩,⟨Z3155,(R (R Z7737 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R Z906 u22 22),Z4424,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1627,Z5408,Z1627,Z1627⟩,⟨Z2616,(R (R Z6876 u68 68) u119 119),Z2616,Z2616⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3308,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨Z1656,(R Z5478 u22 22),Z1656,Z1656⟩,⟨Z2658,(R Z6990 u119 119),Z2658,Z2658⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3551,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1157,(R (R Z4761 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u121 Z2096 121),(R Z5974 u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2830,(R (R Z7252 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u77 Z648 77),Z3825,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u27 Z1371 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2350 u38 38),(R (R (R Z6410 u34 34) u85 85) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2973 121),(R (R (R Z7591 u34 34) u85 85) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z770,Z4112,Z770,Z770⟩,⟨Z1537,Z5053,Z1537,Z1537⟩,⟨Z2464,(R (R (R Z6738 u34 34) u68 68) u98 98),Z2464,Z2464⟩,⟨Z3198,(R (R (R Z7764 u34 34) u98 98) u119 119),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z35,Z35⟩,⟨Z995,Z4636,Z995,Z995⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5582,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2686,(R Z7036 u119 119),Z2686,Z2686⟩⟩,⟨⟨Z480,Z3604,Z480,Z480⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z4786 u8 8) u72 72),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2170,(R (R Z6062 u34 34) u98 98),Z2170,Z2170⟩,⟨Z2873,Z7425,Z2873,Z2873⟩⟩,⟨⟨Z690,Z3873,Z690,Z690⟩,⟨Z1394,(R (R Z4895 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2377,(R Z6526 u119 119),Z2377,Z2377⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7644 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4288,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,Z5104,Z1553,Z1553⟩,⟨(R u121 Z2516 121),(R (R Z6806 u68 68) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3234,(R Z7844 u119 119),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1033,Z4692,Z1033,Z1033⟩,⟨(R u101 Z1890 101),Z5748,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2753,(R (R Z7108 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z508,Z3742,Z508,Z508⟩,⟨Z1242,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1242,Z1242⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6129 u34 34) u98 98),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2905,Z7463,Z2905,Z2905⟩⟩,⟨⟨Z710,(R (R Z3980 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1427 91),Z4918,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2412,(R (R Z6560 u34 34) u98 98),Z2412,Z2412⟩,⟨(R u57 Z3112 57),(R (R Z7689 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z829 u72 72),(R Z4356 u22 22),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1596 91),(R Z5322 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,(R (R (R Z6843 u34 34) u68 68) u98 98),Z2574,Z2574⟩,Z3272⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3495,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1136,(R (R Z4740 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1969 37),Z5847,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2799,Z7169,Z2799,Z2799⟩⟩,⟨⟨Z570,Z3783,Z570,Z570⟩,⟨Z1324,(R (R Z4831 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u37 Z2287 37),Z6318,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2939 121),(R (R Z7523 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z747 u13 13),(R (R Z4032 u8 8) u72 72),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1510,Z4972,Z1510,Z1510⟩,⟨(R u44 Z2441 44),(R Z6696 u119 119),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3172,(R (R Z7742 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z914,Z4444,Z914,Z914⟩,⟨Z1631,(R Z5428 u22 22),Z1631,Z1631⟩,⟨(R Z2641 u119 119),Z6887,(R Z2641 u119 119),(R Z2641 u119 119)⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3312,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z964 91),Z4552,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5494 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2662,(R (R Z6996 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨Z406,Z3568,Z406,Z406⟩,⟨Z1163,(R (R Z4767 u8 8) u72 72),Z1163,Z1163⟩,⟨Z2112,(R (R (R Z5991 u34 34) u68 68) u98 98),Z2112,Z2112⟩,⟨Z2861,(R (R Z7256 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z3837,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1380 91),(R (R Z4875 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),(R Z6419 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2977 121),(R (R (R (R Z7595 u34 34) u85 85) u98 98) u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z781,Z4139,Z781,Z781⟩,⟨Z1541,Z5077,Z1541,Z1541⟩,⟨Z2471,(R (R (R Z6754 u34 34) u68 68) u98 98),Z2471,Z2471⟩,⟨Z3202,(R (R (R Z7768 u34 34) u98 98) u119 119),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z4652,Z1005,Z1005⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5659,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2695,(R (R Z7072 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z485,Z3616,Z485,Z485⟩,⟨Z1210,(R (R Z4794 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2214,Z6086,Z2214,Z2214⟩,⟨Z2877,Z7440,Z2877,Z2877⟩⟩,⟨⟨(R u77 Z698 77),Z3879,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1398 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,(R (R Z6538 u34 34) u98 98),Z2381,Z2381⟩,⟨Z3074,(R (R Z7649 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z809,Z4304,Z809,Z809⟩,⟨(R u27 Z1560 27),Z5175,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),(R (R Z6814 u68 68) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R Z3259 u119 119),(R Z7851 u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1039 u68 68),Z4712,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1899 101),Z5752,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7116 u119 119),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z512,Z3747,Z512,Z512⟩,⟨(R Z1251 u72 72),(R (R Z4813 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2235 44),Z6154,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2911,(R Z7477 u119 119),Z2911,Z2911⟩⟩,⟨⟨Z714,(R (R Z3995 u8 8) u72 72),Z714,Z714⟩,⟨Z1447,(R Z4952 u22 22),Z1447,Z1447⟩,⟨Z2421,(R (R Z6568 u34 34) u98 98),Z2421,Z2421⟩,⟨(R u121 Z3136 121),(R (R Z7694 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u1 Z849 1),Z4380,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1606,Z5334,Z1606,Z1606⟩,⟨(R Z2588 u98 98),(R (R (R Z6847 u34 34) u68 68) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3276⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3512,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1140,(R (R Z4747 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1973 37),Z5851,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2803,Z7199,Z2803,Z2803⟩⟩,⟨⟨(R u44 Z580 44),Z3789,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1344,(R (R Z4840 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u101 (R u77 Z2311 77) 101),(R Z6344 u119 119),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u121 Z2943 121),(R (R Z7528 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 Z753 77),(R (R Z4040 u8 8) u72 72),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1519,Z5021,Z1519,Z1519⟩,⟨Z2445,Z6706,Z2445,Z2445⟩,⟨Z3178,(R (R (R Z7746 u34 34) u98 98) u119 119),Z3178,Z3178⟩⟩,⟨⟨Z922,Z4464,Z922,Z922⟩,⟨Z1641,(R Z5440 u22 22),Z1641,Z1641⟩,⟨(R Z2646 u119 119),Z6909,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3301,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,Z4500,Z929,Z929⟩,⟨Z1648,(R Z5452 u22 22),Z1648,Z1648⟩,⟨Z2651,Z6948,Z2651,Z2651⟩⟩,⟨⟨Z300,Z3522,Z300,Z300⟩,⟨(R Z1145 u85 85),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2058 u100 100) u103 103),Z5863,(R (R Z2058 u100 100) u103 103),(R (R Z2058 u100 100) u103 103)⟩,⟨Z2815,(R (R (R Z7217 u34 34) u85 85) u98 98),Z2815,Z2815⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3816,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1354,(R (R Z4850 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R Z6364 u34 34) u98 98),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u57 Z2948 57),(R Z7559 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z760,Z4080,Z760,Z760⟩,⟨Z1529,Z5027,Z1529,Z1529⟩,⟨Z2450,(R Z6726 u68 68),Z2450,Z2450⟩,⟨Z3188,(R (R (R Z7757 u34 34) u98 98) u119 119),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4608,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5506 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u36 Z2667 36),Z7001,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3575,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1180,(R (R Z4776 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2150,(R Z6006 u68 68),Z2150,Z2150⟩,⟨Z2866,Z7279,Z2866,Z2866⟩⟩,⟨⟨Z683,Z3859,Z683,Z683⟩,⟨(R u91 Z1385 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,(R (R Z6454 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u121 Z2982 121),(R Z7611 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z793,(R Z4256 u22 22),Z793,Z793⟩,⟨Z1546,(R Z5091 u22 22),Z1546,Z1546⟩,⟨(R Z2482 u108 108),(R Z6785 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3207,Z7811,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1015,Z4668,Z1015,Z1015⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5723,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2700,Z7090,Z2700,Z2700⟩⟩,⟨⟨Z498,Z3666,Z498,Z498⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R Z4799 u8 8) u22 22) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2222,Z6112,Z2222,Z2222⟩,⟨Z2898,(R (R Z7448 u34 34) u98 98),Z2898,Z2898⟩⟩,⟨⟨(R u77 Z703 77),Z3886,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u27 Z1404 27),Z4907,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,(R (R Z6550 u34 34) u98 98),Z2398,Z2398⟩,⟨(R Z3099 u108 108),Z7662,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z819,(R Z4320 u22 22),Z819,Z819⟩,⟨(R u91 Z1580 91),Z5201,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2554,(R Z6830 u68 68),Z2554,Z2554⟩,Z3265⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3472,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1066 u22 22),Z4728,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1935 101),Z5811,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2786,(R (R Z7132 u34 34) u98 98),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z550 91),Z3755,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4822 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6196 u34 34) u98 98),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2931 121),(R Z7498 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z724,(R (R Z4008 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1495 u85 85),(R Z4959 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2434 u103 103),Z6614,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3144 121),(R (R Z7733 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z883,Z4412,Z883,Z883⟩,⟨Z1622,Z5403,Z1622,Z1622⟩,⟨(R Z2593 u98 98),(R (R Z6872 u68 68) u119 119),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3281⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3305,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,Z4524,Z933,Z933⟩,⟨Z1653,(R Z5463 u22 22),Z1653,Z1653⟩,⟨(R u36 Z2655 36),(R (R Z6972 u34 34) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z324 u8 8),Z3545,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1151,(R (R Z4757 u8 8) u72 72),Z1151,Z1151⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),Z5871,(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,⟨Z2827,(R (R Z7248 u34 34) u98 98),Z2827,Z2827⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3822,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1358,(R (R Z4856 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2342,Z6398,Z2342,Z2342⟩,⟨(R u57 Z2952 57),(R (R (R Z7578 u34 34) u85 85) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 Z765 77),Z4096,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1534,Z5033,Z1534,Z1534⟩,⟨(R u44 Z2454 44),(R Z6734 u68 68),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3195,(R (R (R Z7761 u34 34) u98 98) u119 119),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4624,Z985,Z985⟩,⟨(R (R Z1813 u100 100) u103 103),Z5574,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2680,Z7023,Z2680,Z2680⟩⟩,⟨⟨Z471,Z3593,Z471,Z471⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z4783 u8 8) u72 72),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6018 u68 68),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2870,(R (R Z7401 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z687,Z3864,Z687,Z687⟩,⟨(R u91 Z1390 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,(R (R Z6494 u34 34) u98 98),Z2374,Z2374⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7632 u85 85) u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z800,Z4272,Z800,Z800⟩,⟨Z1550,(R Z5099 u22 22),Z1550,Z1550⟩,⟨(R Z2486 u108 108),(R Z6795 u68 68),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3211,(R Z7838 u119 119),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1026,Z4680,Z1026,Z1026⟩,⟨(R u37 Z1883 37),Z5736,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2732 101),(R Z7102 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z504,Z3690,Z504,Z504⟩,⟨Z1234,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1234,Z1234⟩,⟨(R u44 Z2227 44),(R Z6119 u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2902,(R (R Z7452 u34 34) u98 98),Z2902,Z2902⟩⟩,⟨⟨(R u77 Z707 77),(R (R Z3894 u8 8) u72 72),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u91 Z1424 91),Z4913,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,(R (R Z6555 u34 34) u98 98),Z2406,Z2406⟩,⟨(R Z3103 u108 108),(R Z7680 u119 119),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z826,(R Z4348 u22 22),Z826,Z826⟩,⟨(R u91 Z1590 91),(R Z5318 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2565 u34 34),(R (R (R Z6839 u34 34) u68 68) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3269⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3489,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1133,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1960 37),Z5820,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2794,(R (R Z7136 u34 34) u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z558 91),Z3775,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4826 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,(R (R Z6311 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u121 Z2935 121),(R (R Z7512 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z733,(R (R Z4023 u8 8) u72 72),Z733,Z733⟩,⟨Z1504,(R Z4965 u22 22),Z1504,Z1504⟩,⟨Z2438,(R Z6682 u119 119),Z2438,Z2438⟩,⟨Z3158,(R (R Z7738 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z908 u22 22),Z4428,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1628,Z5409,Z1628,Z1628⟩,⟨Z2618,(R Z6877 u68 68),Z2618,Z2618⟩,Z3285⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3309,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z4540,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1657,(R Z5490 u22 22),Z1657,Z1657⟩,⟨(R u36 Z2659 36),(R (R Z6992 u34 34) u98 98),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3563,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1158,(R (R Z4764 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u121 Z2100 121),(R (R Z5978 u68 68) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2831,(R (R Z7253 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u77 Z650 77),Z3830,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u27 Z1377 27),(R (R Z4872 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),(R (R (R Z6411 u34 34) u85 85) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2974 121),(R (R (R Z7592 u34 34) u85 85) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,Z4116,Z775,Z775⟩,⟨Z1538,(R Z5058 u22 22),Z1538,Z1538⟩,⟨Z2465,(R Z6744 u68 68),Z2465,Z2465⟩,⟨Z3199,(R (R Z7765 u34 34) u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z4640,Z1001,Z1001⟩,⟨(R u36 Z1824 36),Z5604,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2688,(R (R Z7043 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z481,Z3613,Z481,Z481⟩,⟨Z1201,(R (R Z4788 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u44 Z2175 44),(R (R Z6064 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2874,Z7426,Z2874,Z2874⟩⟩,⟨⟨Z691,Z3874,Z691,Z691⟩,⟨(R u27 Z1395 27),(R (R Z4897 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2378,(R (R Z6534 u34 34) u98 98),Z2378,Z2378⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7646 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z804,Z4292,Z804,Z804⟩,⟨(R u27 Z1554 27),Z5106,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),(R (R Z6807 u68 68) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3240,Z7845,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3418,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1036 u68 68),Z4696,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1891 101),Z5749,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2764,Z7110,Z2764,Z2764⟩⟩,⟨⟨Z509,Z3743,Z509,Z509⟩,⟨Z1245,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1245,Z1245⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6130 u34 34) u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R Z2907 u119 119),Z7464,(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z711,(R (R Z3984 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1428 91),(R Z4922 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,(R (R (R Z6562 u34 34) u98 98) u119 119),Z2414,Z2414⟩,⟨(R u57 Z3117 57),(R (R Z7691 u34 34) u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z830,(R Z4360 u22 22),Z830,Z830⟩,⟨(R u91 Z1597 91),(R Z5324 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2578,(R (R (R Z6844 u34 34) u68 68) u98 98),Z2578,Z2578⟩,Z3273⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3496,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1137,(R (R Z4742 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1970 37),Z5848,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2800,(R (R Z7192 u34 34) u98 98),Z2800,Z2800⟩⟩,⟨⟨(R u44 Z574 44),Z3784,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1328,(R (R Z4834 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u101 Z2304 101),Z6332,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2940 121),(R (R Z7525 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4035 u8 8) u72 72),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1512,Z4975,Z1512,Z1512⟩,⟨(R u44 Z2442 44),Z6698,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3173,(R (R Z7743 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z918,Z4452,Z918,Z918⟩,⟨Z1632,(R Z5431 u22 22),Z1632,Z1632⟩,⟨(R Z2642 u119 119),(R (R Z6891 u34 34) u98 98),(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3314,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z4592,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5496 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u36 Z2663 36),(R (R Z6997 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u1 Z408 1),Z3569,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1164,(R (R Z4768 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2117,(R (R (R Z5992 u34 34) u68 68) u98 98),Z2117,Z2117⟩,⟨Z2862,Z7257,Z2862,Z2862⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z3839,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u91 Z1381 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,(R Z6426 u85 85),Z2356,Z2356⟩,⟨(R u121 Z2978 121),(R (R (R Z7596 u34 34) u85 85) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z783,Z4148,Z783,Z783⟩,⟨Z1542,Z5084,Z1542,Z1542⟩,⟨Z2475,(R Z6756 u68 68),Z2475,Z2475⟩,⟨Z3203,Z7793,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,Z4656,Z1008,Z1008⟩,⟨(R u36 Z1828 36),Z5674,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2696 u100 100),(R Z7082 u85 85),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z488,Z3619,Z488,Z488⟩,⟨Z1219,(R (R Z4795 u8 8) u72 72),Z1219,Z1219⟩,⟨(R Z2217 u108 108),Z6090,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2878,(R Z7442 u119 119),Z2878,Z2878⟩⟩,⟨⟨(R u77 Z699 77),Z3880,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u27 Z1399 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R (R Z6539 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3089,(R (R (R Z7650 u34 34) u98 98) u119 119),Z3089,Z3089⟩⟩,⟨⟨Z810,Z4308,Z810,Z810⟩,⟨(R u27 Z1565 27),Z5177,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,(R (R (R Z6819 u34 34) u68 68) u98 98),Z2537,Z2537⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1040 u68 68),Z4716,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1901 101),Z5789,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7118 u34 34) u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3749,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1252 u72 72),(R (R Z4815 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2236 44),Z6158,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2915 57),Z7478,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z715,(R (R Z3996 u8 8) u72 72),Z715,Z715⟩,⟨Z1456,(R Z4953 u22 22),Z1456,Z1456⟩,⟨(R Z2429 u103 103),Z6570,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3137 121),(R (R (R Z7695 u34 34) u98 98) u119 119),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z852,Z4387,Z852,Z852⟩,⟨Z1614,Z5354,Z1614,Z1614⟩,⟨Z2589,(R Z6848 u68 68),Z2589,Z2589⟩,Z3277⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3515,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1141,(R (R Z4748 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1974 37),Z5853,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2804,(R Z7200 u119 119),Z2804,Z2804⟩⟩,⟨⟨(R u44 Z583 44),Z3792,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1345,(R (R Z4842 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u101 Z2313 101),Z6355,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2944 121),(R (R (R Z7529 u34 34) u98 98) u119 119),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 Z754 77),(R (R Z4044 u8 8) u72 72),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R Z1524 u22 22),Z5022,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u44 Z2446 44),(R Z6710 u119 119),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3180,(R (R Z7747 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z924,Z4468,Z924,Z924⟩,⟨Z1643,(R Z5441 u22 22),Z1643,Z1643⟩,⟨Z2647,Z6913,Z2647,Z2647⟩,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3302,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z930,Z4508,Z930,Z930⟩,⟨Z1649,(R Z5456 u22 22),Z1649,Z1649⟩,⟨Z2652,(R (R Z6949 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R Z321 u8 8),Z3524,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1146 u85 85),(R (R Z4754 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),Z5865,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨Z2817,(R (R Z7228 u34 34) u98 98),Z2817,Z2817⟩⟩,⟨⟨(R Z614 u108 108),Z3817,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1355,(R (R Z4851 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2329,Z6378,Z2329,Z2329⟩,⟨(R u57 Z2949 57),(R (R (R Z7568 u34 34) u85 85) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 Z761 77),Z4087,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1530,Z5028,Z1530,Z1530⟩,⟨Z2451,(R Z6728 u68 68),Z2451,Z2451⟩,⟨Z3192,(R (R Z7758 u34 34) u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4612,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,(R Z5507 u22 22),Z1765,Z1765⟩,⟨Z2675,Z7010,Z2675,Z2675⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3577,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1182,(R (R Z4777 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2162,(R Z6010 u68 68),Z2162,Z2162⟩,⟨Z2867,(R Z7281 u119 119),Z2867,Z2867⟩⟩,⟨⟨Z684,Z3860,Z684,Z684⟩,⟨(R u91 Z1387 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2369,(R (R Z6456 u34 34) u98 98),Z2369,Z2369⟩,⟨Z2998,(R (R Z7621 u85 85) u119 119),Z2998,Z2998⟩⟩,⟨⟨Z796,Z4260,Z796,Z796⟩,⟨Z1547,(R Z5093 u22 22),Z1547,Z1547⟩,⟨(R Z2483 u108 108),(R Z6790 u68 68),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3208,Z7814,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3386,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1016,Z4671,Z1016,Z1016⟩,⟨(R u37 Z1879 37),Z5724,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2703 37),(R Z7096 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z499,Z3668,Z499,Z499⟩,⟨Z1229,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1229,Z1229⟩,⟨(R u44 Z2224 44),Z6114,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2899,(R (R Z7449 u34 34) u98 98),Z2899,Z2899⟩⟩,⟨⟨(R u77 Z704 77),Z3888,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1421 91),Z4908,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R (R Z6552 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3100,(R Z7665 u119 119),Z3100,Z3100⟩⟩,⟨⟨Z822,(R Z4328 u22 22),Z822,Z822⟩,⟨(R u91 Z1584 91),Z5282,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2559,(R Z6833 u68 68),Z2559,Z2559⟩,Z3266⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3473,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1067 u22 22),Z4732,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1939 101),Z5812,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2788,(R (R Z7133 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z554 91),Z3756,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4823 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6294,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2932 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z729,(R (R Z4015 u8 8) u72 72),Z729,Z729⟩,⟨Z1500,(R Z4962 u22 22),Z1500,Z1500⟩,⟨Z2435,Z6618,Z2435,Z2435⟩,⟨(R u121 Z3149 121),(R (R Z7735 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z898,Z4416,Z898,Z898⟩,⟨Z1623,Z5404,Z1623,Z1623⟩,⟨Z2594,(R Z6874 u68 68),Z2594,Z2594⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3306,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z934,Z4527,Z934,Z934⟩,⟨Z1654,(R Z5474 u22 22),Z1654,Z1654⟩,⟨Z2656,(R (R Z6982 u34 34) u98 98),Z2656,Z2656⟩⟩,⟨⟨Z326,Z3546,Z326,Z326⟩,⟨Z1152,(R (R Z4759 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u57 Z2067 57),Z5872,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2828,(R (R Z7249 u34 34) u98 98),Z2828,Z2828⟩⟩,⟨⟨(R u77 Z645 77),Z3823,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u27 Z1363 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2345,(R Z6402 u85 85),Z2345,Z2345⟩,⟨(R u57 Z2953 57),(R (R (R Z7588 u34 34) u85 85) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z766 77),Z4104,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1535,Z5039,Z1535,Z1535⟩,⟨Z2455,(R (R Z6735 u68 68) u85 85),Z2455,Z2455⟩,⟨Z3196,(R (R Z7762 u34 34) u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4628,Z989,Z989⟩,⟨(R (R Z1814 u100 100) u103 103),Z5578,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2682,(R Z7029 u119 119),Z2682,Z2682⟩⟩,⟨⟨Z475,Z3596,Z475,Z475⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2168 u98 98),(R (R Z6022 u68 68) u119 119),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2871,(R (R (R Z7413 u34 34) u85 85) u98 98),Z2871,Z2871⟩⟩,⟨⟨Z688,Z3866,Z688,Z688⟩,⟨(R u91 Z1391 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2375,(R (R Z6496 u34 34) u98 98),Z2375,Z2375⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7633 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4280,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,(R Z5100 u22 22),Z1551,Z1551⟩,⟨(R u57 Z2490 57),(R (R (R Z6796 u34 34) u68 68) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3219,(R Z7840 u119 119),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,Z4684,Z1028,Z1028⟩,⟨(R u37 Z1885 37),Z5737,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2734 101),(R Z7103 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z506,Z3694,Z506,Z506⟩,⟨Z1236,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1236,Z1236⟩,⟨(R u44 Z2229 44),(R Z6120 u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2903,(R Z7459 u119 119),Z2903,Z2903⟩⟩,⟨⟨Z708,(R (R Z3976 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1425 91),Z4914,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,(R (R Z6556 u34 34) u98 98),Z2407,Z2407⟩,⟨Z3105,(R Z7683 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R Z827 u72 72),(R Z4352 u22 22),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1591 91),(R Z5320 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,(R (R (R Z6840 u34 34) u68 68) u98 98),Z2568,Z2568⟩,Z3270⟩⟩,⟨⟨⟨Z247,Z3491,Z247,Z247⟩,⟨Z1134,(R (R Z4737 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1961 37),Z5834,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2796,Z7163,Z2796,Z2796⟩⟩,⟨⟨Z565,Z3776,Z565,Z565⟩,⟨Z1307,(R (R Z4827 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u37 Z2278 37),(R (R Z6312 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2937 121),Z7516,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z734,(R (R Z4024 u8 8) u72 72),Z734,Z734⟩,⟨Z1506,Z4968,Z1506,Z1506⟩,⟨Z2439,Z6690,Z2439,Z2439⟩,⟨Z3160,(R (R (R Z7739 u34 34) u98 98) u119 119),Z3160,Z3160⟩⟩,⟨⟨Z910,Z4436,Z910,Z910⟩,⟨Z1629,Z5412,Z1629,Z1629⟩,⟨Z2623,(R Z6880 u68 68),Z2623,Z2623⟩,Z3288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3310,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z4544,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1658,(R Z5491 u22 22),Z1658,Z1658⟩,⟨Z2660,(R (R Z6993 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3564,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1160,(R (R Z4765 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u121 Z2102 121),(R (R (R Z5989 u34 34) u68 68) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2859,(R (R Z7254 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z3833,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1378 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2353 u38 38),(R (R (R Z6412 u34 34) u85 85) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2975 121),(R (R (R Z7593 u34 34) u85 85) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z777,Z4120,Z777,Z777⟩,⟨Z1539,(R Z5073 u22 22),Z1539,Z1539⟩,⟨Z2469,(R Z6750 u68 68),Z2469,Z2469⟩,⟨Z3200,(R (R (R Z7766 u34 34) u98 98) u119 119),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z4644,Z1002,Z1002⟩,⟨(R u36 Z1825 36),Z5619,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2691,Z7068,Z2691,Z2691⟩⟩,⟨⟨Z482,Z3614,Z482,Z482⟩,⟨Z1206,(R (R Z4792 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2185,Z6066,Z2185,Z2185⟩,⟨Z2875,Z7429,Z2875,Z2875⟩⟩,⟨⟨(R Z692 u13 13),Z3875,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u27 Z1396 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2379,(R (R Z6536 u34 34) u98 98),Z2379,Z2379⟩,⟨Z3052,(R (R Z7647 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z806,Z4296,Z806,Z806⟩,⟨(R u27 Z1558 27),Z5111,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),(R (R (R (R Z6808 u34 34) u68 68) u85 85) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3247,(R Z7846 u119 119),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3420,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1037,Z4700,Z1037,Z1037⟩,⟨(R u101 Z1892 101),Z5750,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7113,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z510,Z3745,Z510,Z510⟩,⟨Z1249,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1249,Z1249⟩,⟨(R u44 Z2233 44),(R (R Z6131 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2909 u119 119),Z7467,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨Z712,(R (R Z3988 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1429 91),Z4943,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,(R (R (R Z6564 u34 34) u98 98) u119 119),Z2415,Z2415⟩,⟨(R u57 Z3118 57),(R (R Z7692 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u1 Z836 1),(R Z4364 u22 22),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1598 91),(R Z5326 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2580,(R (R (R Z6845 u34 34) u68 68) u98 98),Z2580,Z2580⟩,Z3274⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z3508,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1138,(R (R Z4743 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1971 37),Z5849,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2801,Z7194,Z2801,Z2801⟩⟩,⟨⟨Z576,Z3786,Z576,Z576⟩,⟨Z1329,(R (R Z4836 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u101 Z2307 101),Z6338,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2941 121),(R (R Z7526 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z751 77),(R (R Z4036 u8 8) u72 72),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1513,Z5003,Z1513,Z1513⟩,⟨Z2443,(R Z6702 u119 119),Z2443,Z2443⟩,⟨Z3174,(R (R Z7744 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z920,Z4456,Z920,Z920⟩,⟨Z1635,(R Z5432 u22 22),Z1635,Z1635⟩,⟨Z2644,(R Z6899 u119 119),Z2644,Z2644⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3315,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z4595,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5498 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u36 Z2664 36),(R (R Z6998 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3570,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1167,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1167,Z1167⟩,⟨Z2124,(R Z5994 u68 68),Z2124,Z2124⟩,⟨Z2863,Z7266,Z2863,Z2863⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z3841,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u91 Z1382 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,(R Z6430 u85 85),Z2358,Z2358⟩,⟨(R u121 Z2979 121),(R Z7599 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z787,Z4155,Z787,Z787⟩,⟨Z1543,(R Z5088 u22 22),Z1543,Z1543⟩,⟨Z2476,(R Z6761 u68 68),Z2476,Z2476⟩,⟨Z3204,Z7803,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3380,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1011,Z4659,Z1011,Z1011⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5675,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2697 u100 100),Z7083,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z489,Z3620,Z489,Z489⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4796 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2219 u108 108),(R Z6094 u119 119),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2879,(R (R Z7444 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨(R u77 Z700 77),Z3881,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u27 Z1400 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R (R Z6540 u34 34) u98 98),Z2388,Z2388⟩,⟨Z3091,(R (R Z7651 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨Z813,Z4312,Z813,Z813⟩,⟨(R u27 Z1566 27),Z5188,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,(R Z6821 u68 68),Z2541,Z2541⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3469,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u68 68),Z4719,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5793,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2781,(R (R Z7128 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z544 91),Z3750,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u72 72),(R (R Z4817 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6162 u119 119),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 Z2923 57),Z7482,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z716,(R (R Z4000 u8 8) u72 72),Z716,Z716⟩,⟨(R Z1470 u13 13),(R Z4954 u22 22),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2430 u103 103),Z6586,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3138 121),(R (R Z7696 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4396,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1615,Z5366,Z1615,Z1615⟩,⟨(R Z2590 u98 98),(R Z6858 u68 68),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3278⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3517,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1142 u85 85),(R (R Z4749 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2011,Z5854,Z2011,Z2011⟩,⟨Z2805,Z7201,Z2805,Z2805⟩⟩,⟨⟨Z592,Z3810,Z592,Z592⟩,⟨Z1347,(R (R Z4845 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u101 Z2316 101),(R (R Z6361 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2945 121),(R (R Z7530 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z755,(R (R Z4048 u8 8) u72 72),Z755,Z755⟩,⟨(R Z1526 u22 22),Z5023,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u44 Z2447 44),(R Z6719 u68 68),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3181,(R (R Z7754 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z925,Z4472,Z925,Z925⟩,⟨Z1644,(R Z5442 u22 22),Z1644,Z1644⟩,⟨Z2648,Z6916,Z2648,Z2648⟩,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3303,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z931,Z4512,Z931,Z931⟩,⟨Z1650,(R Z5461 u22 22),Z1650,Z1650⟩,⟨(R u36 Z2653 36),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R Z322 u8 8),Z3525,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1147,(R (R Z4755 u8 8) u72 72),Z1147,Z1147⟩,⟨(R (R (R Z2060 u72 72) u100 100) u103 103),Z5869,(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R (R Z2060 u72 72) u100 100) u103 103)⟩,⟨Z2823,(R (R Z7238 u34 34) u98 98),Z2823,Z2823⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3818,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1356,(R (R Z4852 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2332,Z6390,Z2332,Z2332⟩,⟨(R u57 Z2950 57),(R Z7570 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u77 Z763 77),Z4088,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1531,Z5029,Z1531,Z1531⟩,⟨(R u44 Z2452 44),(R (R Z6729 u68 68) u119 119),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3193,(R (R Z7759 u34 34) u98 98),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4616,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1773 36),(R Z5508 u22 22),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2677,Z7011,Z2677,Z2677⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3579,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R Z1195 u85 85),(R (R Z4780 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6014 u68 68),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2868,(R Z7285 u119 119),Z2868,Z2868⟩⟩,⟨⟨Z685,Z3861,Z685,Z685⟩,⟨(R u91 Z1388 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2370,(R Z6486 u119 119),Z2370,Z2370⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7625 u85 85) u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4264,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,(R Z5095 u22 22),Z1548,Z1548⟩,⟨(R Z2484 u108 108),(R Z6792 u68 68),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3209,(R Z7835 u119 119),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨Z1019,Z4672,Z1019,Z1019⟩,⟨(R u37 Z1880 37),Z5734,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2710 37),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z500,Z3670,Z500,Z500⟩,⟨Z1231,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1231,Z1231⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6117 u85 85),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2900,(R (R Z7450 u34 34) u98 98),Z2900,Z2900⟩⟩,⟨⟨(R u77 Z705 77),Z3890,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u91 Z1422 91),Z4910,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,(R (R Z6553 u34 34) u98 98),Z2403,Z2403⟩,⟨(R Z3101 u108 108),Z7673,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z824 u72 72),(R Z4343 u22 22),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1585 91),Z5292,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u34 34),(R Z6835 u68 68),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3267⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3475,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1068,(R (R Z4733 u8 8) u72 72),Z1068,Z1068⟩,⟨(R u101 Z1940 101),Z5813,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2790,(R (R Z7134 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z555 91),Z3757,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4824 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2242 44),(R (R Z6309 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2933 121),Z7504,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z731,(R (R Z4016 u8 8) u72 72),Z731,Z731⟩,⟨Z1501,(R Z4963 u22 22),Z1501,Z1501⟩,⟨(R u44 Z2436 44),(R Z6666 u119 119),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3150 121),(R (R Z7736 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z904 u22 22),Z4420,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1626,Z5405,Z1626,Z1626⟩,⟨Z2600,(R Z6875 u68 68),Z2600,Z2600⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3307,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,Z4528,Z935,Z935⟩,⟨Z1655,(R Z5477 u22 22),Z1655,Z1655⟩,⟨(R u36 Z2657 36),Z6988,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z343,Z3550,Z343,Z343⟩,⟨Z1155,(R (R Z4760 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u121 Z2093 121),(R Z5970 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2829,(R (R Z7251 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u77 Z647 77),Z3824,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u27 Z1364 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2348,(R (R (R Z6409 u34 34) u85 85) u98 98),Z2348,Z2348⟩,⟨(R u57 Z2955 57),(R (R (R Z7589 u34 34) u85 85) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z768,Z4108,Z768,Z768⟩,⟨Z1536,Z5051,Z1536,Z1536⟩,⟨Z2463,(R Z6737 u68 68),Z2463,Z2463⟩,⟨Z3197,(R (R Z7763 u34 34) u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,Z4632,Z992,Z992⟩,⟨(R Z1815 u100 100),Z5581,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,(R Z7032 u119 119),Z2684,Z2684⟩⟩,⟨⟨Z478,Z3603,Z478,Z478⟩,⟨(R Z1199 u119 119),(R (R Z4785 u8 8) u72 72),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6050 u85 85),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2872,(R (R Z7424 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z689,Z3868,Z689,Z689⟩,⟨(R u91 Z1393 91),(R (R Z4894 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2376,Z6518,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7643 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4284,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1552,(R Z5101 u22 22),Z1552,Z1552⟩,⟨(R u57 Z2497 57),(R Z6798 u68 68),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3233,(R Z7842 u119 119),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3415,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1030,Z4688,Z1030,Z1030⟩,⟨(R (R u37 Z1888 37) u38 38),Z5747,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2748 u85 85) u119 119),(R Z7106 u85 85),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z507,Z3696,Z507,Z507⟩,⟨Z1240,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1240,Z1240⟩,⟨(R u44 Z2230 44),Z6122,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2904,Z7462,Z2904,Z2904⟩⟩,⟨⟨Z709,(R (R Z3979 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1426 91),Z4917,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,(R (R Z6558 u34 34) u98 98),Z2411,Z2411⟩,⟨(R u57 Z3106 57),(R (R Z7688 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4355 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1592 91),(R Z5321 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2571,(R (R (R Z6842 u34 34) u68 68) u98 98),Z2571,Z2571⟩,Z3271⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3493,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1135,(R (R Z4738 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1962 37),Z5839,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2797,(R Z7165 u119 119),Z2797,Z2797⟩⟩,⟨⟨Z567,Z3780,Z567,Z567⟩,⟨Z1321,(R (R Z4829 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u37 Z2284 37),Z6316,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2938 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z742,(R (R Z4028 u8 8) u72 72),Z742,Z742⟩,⟨Z1507,Z4970,Z1507,Z1507⟩,⟨(R u44 Z2440 44),(R Z6694 u119 119),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3166,(R (R Z7740 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z913,Z4440,Z913,Z913⟩,⟨Z1630,(R Z5426 u22 22),Z1630,Z1630⟩,⟨Z2630,(R (R Z6881 u68 68) u119 119),Z2630,Z2630⟩,Z3289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3311,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z954 27),Z4548,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1659,(R Z5493 u22 22),Z1659,Z1659⟩,⟨(R u36 Z2661 36),(R (R Z6995 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3566,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1162,(R (R Z4766 u8 8) u72 72),Z1162,Z1162⟩,⟨(R u121 Z2106 121),(R (R (R Z5990 u34 34) u68 68) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2860,(R (R (R Z7255 u34 34) u98 98) u119 119),Z2860,Z2860⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z3835,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1379 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2354 u38 38),(R Z6414 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2976 121),(R (R (R Z7594 u34 34) u85 85) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z780,(R Z4131 u22 22),Z780,Z780⟩,⟨Z1540,Z5074,Z1540,Z1540⟩,⟨Z2470,(R Z6752 u68 68),Z2470,Z2470⟩,⟨Z3201,(R (R Z7767 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,Z4645,Z1003,Z1003⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5623,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2694 u100 100),(R Z7069 u85 85),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z484,Z3615,Z484,Z484⟩,⟨Z1208,(R (R Z4793 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2207,Z6082,Z2207,Z2207⟩,⟨Z2876,(R (R Z7434 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨(R Z694 u13 13),Z3876,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u27 Z1397 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,(R (R Z6537 u34 34) u98 98),Z2380,Z2380⟩,⟨(R u44 Z3069 44),(R (R Z7648 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z807,Z4300,Z807,Z807⟩,⟨(R u27 Z1559 27),Z5144,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R (R Z6810 u68 68) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3258 u119 119),(R Z7848 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u68 68),Z4704,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1898 101),Z5751,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7114,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z511,Z3746,Z511,Z511⟩,⟨(R Z1250 u72 72),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6151,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R Z2910 u119 119),Z7474,(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨Z713,(R (R (R Z3992 u8 8) u22 22) u72 72),Z713,Z713⟩,⟨(R u91 Z1430 91),Z4946,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,(R (R Z6566 u34 34) u98 98),Z2418,Z2418⟩,⟨(R u121 Z3132 121),(R (R Z7693 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u1 Z842 1),(R Z4368 u22 22),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1603,Z5331,Z1603,Z1603⟩,⟨Z2585,(R (R (R (R Z6846 u34 34) u68 68) u98 98) u119 119),Z2585,Z2585⟩,Z3275⟩⟩,⟨⟨⟨Z293,Z3510,Z293,Z293⟩,⟨Z1139,(R (R Z4744 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1972 37),Z5850,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2802,Z7196,Z2802,Z2802⟩⟩,⟨⟨(R u44 Z578 44),Z3787,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1330,(R (R Z4838 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u101 Z2310 101),Z6340,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2942 121),(R (R Z7527 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z752 77),(R (R Z4039 u8 8) u72 72),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1516,Z5008,Z1516,Z1516⟩,⟨Z2444,(R Z6704 u119 119),Z2444,Z2444⟩,⟨Z3175,(R (R Z7745 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z921,Z4460,Z921,Z921⟩,⟨Z1640,(R Z5436 u22 22),Z1640,Z1640⟩,⟨(R Z2645 u119 119),(R (R Z6907 u34 34) u98 98),(R Z2645 u119 119),(R Z2645 u119 119)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3316,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z4596,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5500 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2665,(R (R (R Z6999 u34 34) u98 98) u119 119),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z421 1),Z3572,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1168,(R (R Z4770 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u44 Z2129 44),(R Z5998 u68 68),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2864,Z7267,Z2864,Z2864⟩⟩,⟨⟨Z671,Z3854,Z671,Z671⟩,⟨(R u91 Z1383 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2365,(R Z6434 u85 85),Z2365,Z2365⟩,⟨(R u121 Z2980 121),(R Z7606 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z789,Z4175,Z789,Z789⟩,⟨Z1544,(R Z5089 u22 22),Z1544,Z1544⟩,⟨Z2477,(R (R Z6762 u68 68) u119 119),Z2477,Z2477⟩,⟨Z3205,Z7807,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1012,Z4660,Z1012,Z1012⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5677,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2698 u100 100),Z7084,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z491,Z3661,Z491,Z491⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4797 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2220 u108 108),Z6098,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2896,(R (R Z7445 u34 34) u98 98),Z2896,Z2896⟩⟩,⟨⟨(R u77 Z701 77),Z3882,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u27 Z1401 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R (R Z6546 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3093,Z7652,Z3093,Z3093⟩⟩,⟨⟨Z815,(R Z4316 u22 22),Z815,Z815⟩,⟨(R u27 Z1571 27),Z5191,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2542,(R Z6824 u68 68),Z2542,Z2542⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3470,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1063 u22 22),Z4720,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1933 101),Z5799,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2783,(R (R Z7129 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u91 Z546 91),Z3752,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4819 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6166,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z2929 57),(R (R (R Z7491 u34 34) u85 85) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z717,(R (R Z4004 u8 8) u72 72),Z717,Z717⟩,⟨(R u77 Z1476 77),(R Z4955 u22 22),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2432 u103 103),Z6590,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3142 121),Z7719,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4407,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1620,Z5369,Z1620,Z1620⟩,⟨(R Z2591 u98 98),(R (R Z6861 u68 68) u119 119),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3279⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3519,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1143 u85 85),(R (R Z4750 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5857,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2811,(R (R Z7205 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z603,Z3811,Z603,Z603⟩,⟨Z1350,(R (R Z4846 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R Z6362 u34 34) u98 98),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨Z2946,Z7540,Z2946,Z2946⟩⟩,⟨⟨Z758,Z4060,Z758,Z758⟩,⟨Z1527,Z5025,Z1527,Z1527⟩,⟨(R u44 Z2448 44),(R (R (R Z6721 u34 34) u68 68) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3186,(R (R Z7755 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z927,Z4480,Z927,Z927⟩,⟨Z1646,(R Z5443 u22 22),Z1646,Z1646⟩,⟨Z2649,(R (R Z6936 u34 34) u98 98),Z2649,Z2649⟩,Z3299⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30630 ok30630)
