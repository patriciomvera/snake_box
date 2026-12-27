import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s38906 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445881521099734106302) (lf 14765097052) (lf 155653)) (node (lf 810742502202294404) (lf 774704907143184412) (lf 130853695766576) (lf 810742502202294404)) (node (lf 35738356260913) (lf 136353804124246) (lf 35738356260913) (lf 35738356260913)) (node (lf 134705812644037) (lf 2023450) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1155211) (lf 3244315) (lf 108861181181966) (lf 1155211)) (node (lf 15906218125) (lf 963864887586111532) (lf 990900775847329862) (lf 15906218125)) (node (lf 5436383241) (lf 7896071240443822080028) (lf 5436383241) (lf 5436383241)) (node (lf 68726792478821) (lf 974928) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671546503) (lf 3211601) (lf 8707854076080038838292) (lf 10671546503)) (node (lf 16443220149) (lf 1135023667417153620) (lf 9445795942803289505896) (lf 16443220149)) (node (lf 47834326425623) (lf 1117024660526923820) (lf 47834326425623) (lf 47834326425623)) (node (lf 958547) (lf 792708306576998408) (lf 958547) (lf 958547))) (node (node (lf 86441664369572614550798358) (lf 3539325) (lf 103364830920736) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 95668115193886) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 98415418146824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849851) (lf 1153002877863591956) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597575) (lf 141304359002361) (lf 666610811921399822) (lf 1597575)) (node (lf 11745419399) (lf 1116978478823964700) (lf 8191246184813662093372) (lf 11745419399)) (node (lf 141300197744817) (lf 139654889193596) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777095) (lf 882803945067020336) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3457321) (lf 130851414065166) (lf 1204243)) (node (lf 131403384938639) (lf 131953073414190) (lf 9445723866517553774662) (lf 131403384938639)) (node (lf 1794187) (lf 9371954881531346681884) (lf 1794187) (lf 1794187)) (node (lf 139104127590605) (lf 16577708126) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 720660063086346376) (lf 3162463) (lf 1044931877552914458) (lf 720660063086346376)) (node (lf 2023615) (lf 1144037459983581280) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 1080969475765305396) (lf 6241869851) (lf 6241869851)) (node (lf 1859763) (lf 9445615746041636225032) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749213) (lf 11275427880) (lf 8707755003485306273824) (lf 35736342749213)) (node (lf 95509714830349899516968988) (lf 126455112319016) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051153) (lf 98418102992944) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889558109) (lf 882793497290637344) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1155205) (lf 141303956250849) (lf 6493974567954688507918) (lf 1155205)) (node (lf 128104447402121) (lf 1026927928028200990) (lf 8117459212916736180292) (lf 128104447402121)) (node (lf 9445602264933327044768) (lf 8264898035527627112476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047274537) (lf 1044938479656304700) (lf 7047274537) (lf 7047274537))) (node (node (lf 83418980840616371454885892) (lf 3473717) (lf 7305631310497920057364) (lf 83418980840616371454885892)) (node (lf 1369129474381414440) (lf 864793392365174842) (lf 1044956066809086032) (lf 1369129474381414440)) (node (lf 7449862223) (lf 8264916051025648255006) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 846753704886894600) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 51129237069845) (lf 3457383) (lf 990900775847247898) (lf 51129237069845)) (node (lf 12416622761) (lf 139654084452478) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 9150593972437638709312) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114389) (lf 122054918258696) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954585) (lf 15033524320) (lf 8781641058972081029152) (lf 123705863954585)) (node (lf 103915996946589) (lf 105564793733166) (lf 103915996946589) (lf 103915996946589)) (node (lf 140752589668572) (lf 120958292688988) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719085) (lf 1044931879969292336) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 8191147080333092323342) (lf 11208351879)) (node (lf 1342130966965370924) (lf 954870334661230632) (lf 130855037943876) (lf 1342130966965370924)) (node (lf 8412670172895966150788) (lf 9297933718055750565916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992019110461608) (lf 135802974240838) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 891794095449096212) (lf 7822122132367603810436)) (node (lf 434227) (lf 1026927930309902400) (lf 130856648556636) (lf 434227)) (node (lf 12544308438262509879364) (lf 7822203208151649861676) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107185) (lf 81372987424776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121508719730829) (lf 3391859) (lf 15972810778) (lf 121508719730829)) (node (lf 8254873627) (lf 86871887822876) (lf 8254873627) (lf 8254873627)) (node (lf 139103053717661) (lf 9372081019704308629600) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023639) (lf 882783601685987342) (lf 2023639) (lf 2023639))) (node (node (lf 1859747) (lf 711652313336627224) (lf 8707746005082144538672) (lf 1859747)) (node (lf 4228341791) (lf 126456320278586) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971973) (lf 1112510063769780238) (lf 59930430971973) (lf 59930430971973)) (node (lf 2089087) (lf 1153029266142658628) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548871) (lf 2105473) (lf 15973056622) (lf 548871)) (node (lf 1026919682631024772) (lf 837755301926486044) (lf 8781641067768174051376) (lf 1026919682631024772)) (node (lf 70922862567473) (lf 136354475212896) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443613413) (lf 882803943993278496) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3490077) (lf 8781541969884674048014) (lf 918828891447050372)) (node (lf 3288719375) (lf 131954482970668) (lf 1071965570347958342) (lf 3288719375)) (node (lf 876623) (lf 9298023790048298139676) (lf 876623) (lf 876623)) (node (lf 1639378441399517228) (lf 120954265763920) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1253401) (lf 3342673) (lf 891800691847462938) (lf 1253401)) (node (lf 516153) (lf 131955758227542) (lf 516153) (lf 516153)) (node (lf 122609976631495) (lf 9372062976718496792620) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 7305757404690416893960) (lf 2023669) (lf 2023669))) (node (node (lf 105014166282383) (lf 3441023) (lf 8781496943784004911136) (lf 105014166282383)) (node (lf 35738221977645) (lf 116558836432926) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025162911) (lf 9127780360) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114833147) (lf 107761535320090) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335443) (lf 141304358969585) (lf 8559955861018387841038) (lf 1335443)) (node (lf 1384489) (lf 1144000076588236828) (lf 9445624781828193304636) (lf 1384489)) (node (lf 141300197728441) (lf 1080956279746527256) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407143297191) (lf 12013928496) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3260715) (lf 8781641049076476379150) (lf 14161191059)) (node (lf 1071953480082833550) (lf 1144009972192886830) (lf 8781695123058330501190) (lf 1071953480082833550)) (node (lf 15906480325) (lf 9298185919634883772444) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 15972810803) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 828750302635262088) (lf 3375457) (lf 990895278289027098) (lf 828750302635262088)) (node (lf 9076653869361316282518) (lf 1117018065000661092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255135771) (lf 1144046258828066868) (lf 8255135771) (lf 8255135771)) (node (lf 8389599349) (lf 8191246156226359771144) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342732825) (lf 13087637548) (lf 990879885126402080) (lf 35736342732825)) (node (lf 139101174472891) (lf 139649252048936) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332689952801) (lf 107764153155652) (lf 53332689952801) (lf 53332689952801)) (node (lf 68727329366109) (lf 990879888347725856) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1613957) (lf 9482770506747171700960) (lf 720654011073822734) (lf 1613957)) (node (lf 12416524425) (lf 1134993976845107230) (lf 8781541999571487998020) (lf 12416524425)) (node (lf 581699) (lf 9150341751067296202780) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 107764152664132) (lf 8121032745) (lf 8121032745))) (node (node (lf 117108257235091) (lf 3408183) (lf 96766955749396) (lf 117108257235091)) (node (lf 132504104607919) (lf 1026927929907249210) (lf 1044957166320730192) (lf 132504104607919)) (node (lf 184724396580942) (lf 7822257249148155150376) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192058031) (lf 999876092217769992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51131384602653) (lf 3244397) (lf 1071965570347876378) (lf 51131384602653)) (node (lf 12953526425) (lf 1144050657881211000) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 1117024661869101120) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549813) (lf 140746616209416) (lf 16980549813) (lf 16980549813))) (node (node (lf 123708011454621) (lf 15302418532) (lf 9445732852826087604256) (lf 123708011454621)) (node (lf 7084401006900703232156) (lf 136351119769646) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140752589652128) (lf 135805256433768) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224653501) (lf 12617613372) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7305658333200028598407) (lf 3326223) (lf 103363622961166) (lf 7305658333200028598407)) (node (lf 4094042157) (lf 1026927928699289640) (lf 8707854102468317904964) (lf 4094042157)) (node (lf 127008023044231) (lf 9297942725255005323292) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 990900777659367494) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309060) (lf 3547567) (lf 8707754996888236507156) (lf 7822230220957885309060)) (node (lf 1482931) (lf 1116998270033264704) (lf 129757942218856) (lf 1482931)) (node (lf 117112149942421) (lf 9297969755648862617644) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419347177) (lf 891787497707880456) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 990895282853224588) (lf 3408249) (lf 1062970465587003418) (lf 990895282853224588)) (node (lf 1126004373065261234) (lf 98966515908636) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811278492) (lf 1135043461646352504) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 13872528070710259515448) (lf 990869992743075854) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12148121763) (lf 864774700667502616) (lf 8117459201921619902512) (lf 12148121763)) (node (lf 12953575611) (lf 139650460008506) (lf 12953575611) (lf 12953575611)) (node (lf 13134568226422340206660) (lf 12013699092) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 115457138711704186097745982) (lf 999907978323411014) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1106053) (lf 70927023808609) (lf 1062970467734618204) (lf 1106053)) (node (lf 6912548903) (lf 954870333855924252) (lf 7305793462074738245692) (lf 6912548903)) (node (lf 96718788228421268288241712) (lf 139653278580836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 87968916832288) (lf 1892455) (lf 1892455))) (node (node (lf 1215997190170861574) (lf 3178785) (lf 999877188910710798) (lf 1215997190170861574)) (node (lf 3154436111) (lf 1135014320024813612) (lf 127556637229126) (lf 3154436111)) (node (lf 1486246157188972610) (lf 9150539909450900865052) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 130307900350637) (lf 135805256138832) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 88520954929301) (lf 3408215) (lf 1044923081459761178) (lf 88520954929301)) (node (lf 1515687) (lf 1026943873429831776) (lf 1515687) (lf 1515687)) (node (lf 1108007568553951382) (lf 1080980470479093806) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 8781496930589865377800) (lf 2007219) (lf 2007219))) (node (node (lf 122608365592719) (lf 1138755) (lf 8191237162221244547104) (lf 122608365592719)) (node (lf 68723839311917) (lf 136350046027806) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612319) (lf 1071955126732570632) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816747) (lf 120955675050010) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409359877) (lf 141304358904001) (lf 882783596853805070) (lf 1409359877)) (node (lf 10920940896786848227366) (lf 783713205909569566) (lf 127555966140476) (lf 10920940896786848227366)) (node (lf 106115288670369) (lf 6862900449926877265948) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266164902) (lf 1062947930162167856) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 3211569) (lf 8781695092272004923406) (lf 29139004497941)) (node (lf 1450033) (lf 1008905281906409524) (lf 9445804931310846591046) (lf 1450033)) (node (lf 15906480269) (lf 1117024659453181980) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 1044956071842349148) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10404369013426501156891) (lf 3375461) (lf 13153894426) (lf 10404369013426501156891)) (node (lf 3825639449) (lf 1117019164512288870) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 8412670162993851039802) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 9445624753240890982408) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625756950164884652056) (lf 13087703092) (lf 1153009474127659040) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 105564659515436) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313249) (lf 108861047365702) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852675792889672121417788) (lf 1071944681640542240) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1543626759) (lf 9482770504547611443392) (lf 8560009904213916385294) (lf 1543626759)) (node (lf 128105521225897) (lf 774711504212951080) (lf 1044942872669454404) (lf 128105521225897)) (node (lf 1859779) (lf 6641602571436743295004) (lf 1859779) (lf 1859779)) (node (lf 136905372803303) (lf 990899682174271556) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 86321931657349) (lf 3391803) (lf 103364025614356) (lf 86321931657349)) (node (lf 132504104607913) (lf 1135009370007896122) (lf 1071984262045827152) (lf 132504104607913)) (node (lf 14295916691) (lf 1080987067146305576) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 1152998479548645384) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914654638229) (lf 3162479) (lf 122052099571738) (lf 103914654638229)) (node (lf 16711622809) (lf 92369177608216) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 9372062987713613070400) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298276040562678857908) (lf 8781641045777941495816) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8265006124671624773784) (lf 1966275) (lf 8117414165925346115632) (lf 8265006124671624773784)) (node (lf 9298010295745849426076) (lf 105565196386356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789603) (lf 806225706689396750) (lf 15369789603) (lf 15369789603)) (node (lf 139104664395965) (lf 891820487754694724) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 92919001325703) (lf 3277077) (lf 7305793436785970806798) (lf 92919001325703)) (node (lf 12685025453) (lf 1135014319756378152) (lf 8781650085962545086532) (lf 12685025453)) (node (lf 1035945575395639430) (lf 9297969746852769595420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1007723) (lf 1062958371697426502) (lf 1007723) (lf 1007723))) (node (node (lf 2080563219) (lf 3260741) (lf 990873288056635412) (lf 2080563219)) (node (lf 1482805) (lf 1144019867797536832) (lf 140753327095916) (lf 1482805)) (node (lf 134704470204565) (lf 9150449846254446313516) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014896) (lf 1044909887320178696) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 18144022454287) (lf 3506553) (lf 7231916398394055458848) (lf 18144022454287)) (node (lf 137451705688242) (lf 123155772080156) (lf 137451705688242) (lf 137451705688242)) (node (lf 69825498701911) (lf 806222407751811080) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238713) (lf 846758103201841172) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11611218053) (lf 1008913529116033048) (lf 11811815472) (lf 11611218053)) (node (lf 12819325103) (lf 136352327729216) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425541) (lf 98418102239258) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358985951) (lf 1153030365654286406) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1597573) (lf 70926889590849) (lf 1062977064804384872) (lf 1597573)) (node (lf 11342766215) (lf 1026906486276390940) (lf 8781532987974186729532) (lf 11342766215)) (node (lf 96718788228420168508112928) (lf 16913399932) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 108203214755541699262988326) (lf 16577200160) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 86871016292486) (lf 3293473) (lf 120955809267726) (lf 86871016292486)) (node (lf 131403519221927) (lf 878307492130979886) (lf 8191345269503022563398) (lf 131403519221927)) (node (lf 1679499) (lf 8412724189696705167388) (lf 1679499) (lf 1679499)) (node (lf 132507057823917) (lf 140749501890640) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715631349909) (lf 3244381) (lf 891809487940616218) (lf 101715631349909)) (node (lf 1466535) (lf 1117015862219309152) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 8264979113515059462196) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 8117450172732132589576) (lf 2056419) (lf 2056419))) (node (node (lf 999903581619609742) (lf 10470121500) (lf 9445615759235775758368) (lf 999903581619609742)) (node (lf 68723570810909) (lf 95668786282536) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144037465621479582) (lf 98416223944724) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16846119099) (lf 130851279847450) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000343173) (lf 141304224751809) (lf 990869989521309710) (lf 10000343173)) (node (lf 11342766217) (lf 878307491057238046) (lf 8560280145480326545468) (lf 11342766217)) (node (lf 7121298999747529801888) (lf 9297870667660967264284) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047274597) (lf 1112497972228702268) (lf 7047274597) (lf 7047274597))) (node (node (lf 83417800140907063963435012) (lf 3326257) (lf 81369229377556) (lf 83417800140907063963435012)) (node (lf 35737416605737) (lf 131954483036212) (lf 15838576720) (lf 35737416605737)) (node (lf 5436465167) (lf 9372062967922403770396) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538450182222) (lf 1062977067421630568) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 18143888236565) (lf 3539301) (lf 1062957271447273498) (lf 18143888236565)) (node (lf 8120705081) (lf 136355549569144) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 1135039059975962682) (lf 68725987057755) (lf 68725987057755)) (node (lf 7852564533) (lf 1062924286098538504) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357631641) (lf 13087801408) (lf 129753110380576) (lf 88521357631641)) (node (lf 139101174472885) (lf 16107536428) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490653) (lf 1146931) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224768189) (lf 96766419140656) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 7305703364793423233038) (lf 10134560903)) (node (lf 3959808045) (lf 878300894658461736) (lf 120959433146436) (lf 3959808045)) (node (lf 1026937276964839618) (lf 8264916049926136627228) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132506789388457) (lf 1062957276212330564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108257235077) (lf 3178813) (lf 107762072190996) (lf 117108257235077)) (node (lf 1080969475564880044) (lf 954870336271843392) (lf 1153052355081388112) (lf 1080969475564880044)) (node (lf 8043744303020015894674) (lf 1117024660258488360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144046262788341934) (lf 78074452492296) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 121508719763613) (lf 3309935) (lf 140746078945306) (lf 121508719763613)) (node (lf 4094124059) (lf 105563317338136) (lf 4094124059) (lf 4094124059)) (node (lf 123709890928797) (lf 1135039062526099552) (lf 123709890928797) (lf 123709890928797)) (node (lf 974935) (lf 9445777875628221857800) (lf 974935) (lf 974935))) (node (node (lf 1335331) (lf 16913031292) (lf 107763951239216) (lf 1335331)) (node (lf 4362592303) (lf 105565599039546) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 1112497969141694478) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345000124) (lf 999906878811783236) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 92368171745412) (lf 3490073) (lf 8191237152325639897102) (lf 92368171745412)) (node (lf 130304812916909) (lf 837764098019508268) (lf 9445777908613570691140) (lf 130304812916909)) (node (lf 7047094343) (lf 8412553052910864777244) (lf 7047094343) (lf 7047094343)) (node (lf 16040943843) (lf 1153030364848906310) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893319) (lf 3260747) (lf 127553281785876) (lf 10268893319)) (node (lf 12685090997) (lf 1026937276360065108) (lf 9445732885811436437596) (lf 12685090997)) (node (lf 1098995421161226388) (lf 9371909854331165917228) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153054011597586608) (lf 7231844327605877866504) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 52229017165839) (lf 3375485) (lf 8191147090228696973344) (lf 52229017165839)) (node (lf 35738222026781) (lf 138548935098396) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451359) (lf 806241099449761800) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153058410315284664) (lf 9933258772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15369314437) (lf 1135014318682636312) (lf 120958090969136) (lf 15369314437)) (node (lf 17114325167) (lf 16107864148) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 12013142042) (lf 15369789637) (lf 15369789637)) (node (lf 140204578824415) (lf 127552744915024) (lf 140204578824415) (lf 140204578824415)))))) (node (node (node (node (node (lf 286725) (lf 9445881521099733975230) (lf 14899314782) (lf 286725)) (node (lf 1026919682631073954) (lf 878296495806578716) (lf 140749300564016) (lf 1026919682631073954)) (node (lf 70922862583857) (lf 139652339056726) (lf 70922862583857) (lf 70922862583857)) (node (lf 16443580645) (lf 135804584968218) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171595) (lf 3277083) (lf 8117459183229922230286) (lf 1171595)) (node (lf 130304812884109) (lf 1008900883859898412) (lf 999907975236288582) (lf 130304812884109)) (node (lf 7046995977) (lf 8265006121918684200988) (lf 7046995977) (lf 7046995977)) (node (lf 68726792429613) (lf 2023504) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429708439) (lf 3244369) (lf 9445777882225291624468) (lf 14429708439)) (node (lf 134702859460757) (lf 1144030866671910996) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672278) (lf 1135039059036438572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007715) (lf 96766150443016) (lf 1007715) (lf 1007715))) (node (node (lf 86441664369572614550765582) (lf 3359103) (lf 8117414157129253093408) (lf 86441664369572614550765582)) (node (lf 33539064438813) (lf 98966650126366) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862875) (lf 135798813491208) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615675) (lf 87970325725210) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 141304359002353) (lf 7305577264003856629774) (lf 1204363)) (node (lf 15503581351) (lf 1116999920441557020) (lf 8560181066288524214332) (lf 15503581351)) (node (lf 141300197744801) (lf 6346382606463792283672) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777063) (lf 1112496871911751728) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812111379) (lf 3522857) (lf 140747018862606) (lf 1812111379)) (node (lf 131404458745999) (lf 131954482987054) (lf 8560289158177139441734) (lf 131404458745999)) (node (lf 1925259) (lf 8486529180390187106332) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 15570722920) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 828750302635278484) (lf 3277151) (lf 882808885621522458) (lf 828750302635278484)) (node (lf 1368215) (lf 1144037463741677664) (lf 1368215) (lf 1368215)) (node (lf 6376087635) (lf 9298023803242437673012) (lf 6376087635) (lf 6376087635)) (node (lf 1728691) (lf 891787498379329544) (lf 1728691) (lf 1728691))) (node (node (lf 35736342749209) (lf 13087604776) (lf 8781541979780278698016) (lf 35736342749209)) (node (lf 106115557187765) (lf 16107503656) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 135801498337328) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492573) (lf 891800696545394720) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13221601413) (lf 141303956250817) (lf 6936696425724523053070) (lf 13221601413)) (node (lf 12416589993) (lf 131954482855966) (lf 8191246189211708604484) (lf 12416589993)) (node (lf 9445602263833815416992) (lf 8412471988117571960860) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121032805) (lf 1112516663926652988) (lf 8121032805) (lf 8121032805))) (node (node (lf 83418980840616371656237060) (lf 3506485) (lf 720657309608706068) (lf 83418980840616371656237060)) (node (lf 106114751783085) (lf 954865384912748602) (lf 1062970465587003472) (lf 106114751783085)) (node (lf 6375989263) (lf 9371720695450234617886) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735787) (lf 882782501905924104) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 51131384569883) (lf 3539303) (lf 999907975236206618) (lf 51131384569883)) (node (lf 12416622745) (lf 1135043454868357240) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 9298167925027583557696) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114357) (lf 127552476479496) (lf 16712114357) (lf 16712114357))) (node (node (lf 123708011454623) (lf 15033172035) (lf 9445723845626832846880) (lf 123708011454623)) (node (lf 139100905971885) (lf 116559910174766) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709958095008) (lf 135804451127388) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224719069) (lf 1062946278478807088) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 8781442890692871716878) (lf 13355835527)) (node (lf 1342130966965354530) (lf 963877533915988008) (lf 140750642741316) (lf 1342130966965354530)) (node (lf 1630279) (lf 9371720694350722990108) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 13289021510) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822230220957885309074) (lf 3408193) (lf 108861583835156) (lf 7822230220957885309074)) (node (lf 483379) (lf 1035935129564659776) (lf 140752253354076) (lf 483379)) (node (lf 12544308438262509879316) (lf 1080959579623637036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363561) (lf 8117233999950018412552) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 846764701413179532) (lf 3539315) (lf 17180917786) (lf 846764701413179532)) (node (lf 94905178124558541550665754) (lf 92369446043676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344076) (lf 1080990369707769956) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2039929) (lf 891790800940744718) (lf 2039929) (lf 2039929))) (node (node (lf 11611218083) (lf 878294296514854936) (lf 8781532981377116962864) (lf 11611218083)) (node (lf 8523341883) (lf 16107651130) (lf 8523341883) (lf 8523341883)) (node (lf 64328745918533) (lf 1044933529370951694) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023726687) (lf 108861047046214) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 286739) (lf 70927023841401) (lf 17181016192) (lf 286739)) (node (lf 1026919682631073924) (lf 878304192388087836) (lf 8560289146082511536176) (lf 1026919682631073924)) (node (lf 70922862567457) (lf 138553498501216) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906676933) (lf 891811143248035872) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707914) (lf 3359007) (lf 9445624756539425865742) (lf 918828892453707914)) (node (lf 7449485359) (lf 1116987274916986924) (lf 1153030364848586822) (lf 7449485359)) (node (lf 745539) (lf 8265096193911231774748) (lf 745539) (lf 745539)) (node (lf 13429788191944845590572) (lf 135804450734160) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 18143619768329) (lf 3391829) (lf 87966299193370) (lf 18143619768329)) (node (lf 93696104730989123072213014) (lf 1117010368419266646) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 118211661586583) (lf 9372080991117006307372) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 103363220307976) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326799) (lf 3506559) (lf 882793493264105504) (lf 122606352326799)) (node (lf 35738221977629) (lf 117658348077086) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862815) (lf 990890333439754248) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599019) (lf 108861046964250) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 141304358969569) (lf 720654007852548110) (lf 1597587)) (node (lf 26940786663433) (lf 1144021518205829148) (lf 12617121852) (lf 26940786663433)) (node (lf 106115557105825) (lf 9150395792063801491480) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394310) (lf 990890336124108848) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161207443) (lf 3309867) (lf 8560289127390813863950) (lf 14161207443)) (node (lf 1071961176731410574) (lf 1144021519413788718) (lf 9445777909713082318918) (lf 1071961176731410574)) (node (lf 13758931085) (lf 9371972895929856196636) (lf 13758931085) (lf 13758931085)) (node (lf 8855504637150434525356) (lf 17180917811) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 32437673631771) (lf 3440993) (lf 1044938474622779418) (lf 32437673631771)) (node (lf 1515577) (lf 1135032463510175844) (lf 1515577) (lf 1515577)) (node (lf 14967087323) (lf 8265006138411358617658) (lf 14967087323) (lf 14967087323)) (node (lf 8121131109) (lf 8560181037701221892104) (lf 8121131109) (lf 8121131109))) (node (node (lf 53330676293661) (lf 11678081070) (lf 999887084515360800) (lf 53330676293661)) (node (lf 103916399665325) (lf 95669054717996) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329633) (lf 135802840514628) (lf 70925010329633) (lf 70925010329633)) (node (lf 68726792364093) (lf 999887087602483232) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 9482770506747171700928) (lf 87970459942926) (lf 1105927)) (node (lf 15637881001) (lf 1135014319085289502) (lf 9445624786226239815748) (lf 15637881001)) (node (lf 1614019) (lf 9297915703657241051164) (lf 1614019) (lf 1614019)) (node (lf 132506789404901) (lf 135802840023108) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 99516339626131) (lf 3424567) (lf 8117360107336654782484) (lf 99516339626131)) (node (lf 106114751766697) (lf 131953878720570) (lf 1062971565098647632) (lf 106114751766697)) (node (lf 5839167571) (lf 8265006128515753967656) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 1044912088491556872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51131384569877) (lf 3260781) (lf 1153030364848504858) (lf 51131384569877)) (node (lf 16711688377) (lf 1144052853146370172) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 1135039060378615872) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443547861) (lf 8191345235418162102280) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454617) (lf 15436636262) (lf 9445777888822361391136) (lf 123708011454617)) (node (lf 9298023808194401697964) (lf 138550143057966) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 129754385711212) (lf 6913040483) (lf 6913040483)) (node (lf 141304224522429) (lf 990895281510514748) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1122313) (lf 3178773) (lf 8117414147233648443406) (lf 1122313)) (node (lf 7315267629) (lf 1035935127954047016) (lf 8781641078763290329156) (lf 7315267629)) (node (lf 126458200121538) (lf 6862999529118679597084) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449976939) (lf 1044943977214443590) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3178821) (lf 8781541973183208931348) (lf 1237015)) (node (lf 1532083) (lf 1116999922857476160) (lf 130857453863016) (lf 1532083)) (node (lf 134705007206597) (lf 7084387488397454164012) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856689) (lf 74772159610888) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990895282651824268) (lf 3424633) (lf 1153042459476590618) (lf 990895282651824268)) (node (lf 1126004373065261234) (lf 102265050841116) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298154428528259072156) (lf 1144050660901109880) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 13872496543863466164280) (lf 1071934786035892238) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15369347235) (lf 878307490654584856) (lf 8191246178216592326704) (lf 15369347235)) (node (lf 12953575599) (lf 116561118134336) (lf 12953575599) (lf 12953575599)) (node (lf 13134604255219359170628) (lf 990890334245060628) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 115457138711701987074490430) (lf 1044943974597197894) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1138821) (lf 70927023808577) (lf 1071977666989375580) (lf 1138821)) (node (lf 6912598055) (lf 963877533110681628) (lf 107764756545596) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 16108011622) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 61029942616163) (lf 135800424103968) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1216014782356905990) (lf 3211553) (lf 1062927584633421838) (lf 1216014782356905990)) (node (lf 7449468943) (lf 1144008872681259052) (lf 129755660517446) (lf 7449468943)) (node (lf 1679555) (lf 9298113862040845713436) (lf 1679555) (lf 1679555)) (node (lf 139104127639725) (lf 129754385449040) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84122774184073) (lf 3490135) (lf 1062937480237678618) (lf 84122774184073)) (node (lf 1515671) (lf 1035951072684589152) (lf 1515671) (lf 1515671)) (node (lf 1108003719927611542) (lf 1117024660661141550) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 7305793433487435923464) (lf 2056439) (lf 2056439))) (node (node (lf 855771900802154638) (lf 85771235647516) (lf 8560172043696106668064) (lf 855771900802154638)) (node (lf 68723839311901) (lf 138549069316126) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579551) (lf 1152996279987888136) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816731) (lf 122055186694170) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4630585349) (lf 141304358772929) (lf 891790796242763790) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 878300893987373086) (lf 129754989428796) (lf 10920940896786378440712)) (node (lf 141300197695665) (lf 7895918118056491204636) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 882808893070671932) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46731190542357) (lf 3244337) (lf 9445777878926756741134) (lf 46731190542357)) (node (lf 26941189365801) (lf 1008913530995081268) (lf 14764703824) (lf 26941189365801)) (node (lf 5436465223) (lf 1135039057962696732) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 1112516666074136668) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426366930962) (lf 3391845) (lf 990899676335603738) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 1135033563021803622) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 8486457139288823463994) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 9127460872) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625756967207516225564) (lf 12483387450) (lf 120957017227296) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 116559775957036) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010214945) (lf 135802974732358) (lf 70925010214945) (lf 70925010214945)) (node (lf 114852675792886373586534460) (lf 1153009474933358624) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2617368583) (lf 9482761497348356702400) (lf 8781370833098833657870) (lf 2617368583)) (node (lf 128104984289417) (lf 878296496611885096) (lf 1062957271447371844) (lf 128104984289417)) (node (lf 1613893) (lf 6862963500321660567580) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 1112510067393658948) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516339658901) (lf 3440955) (lf 8560136008302017871892) (lf 99516339658901)) (node (lf 864788446912544936) (lf 1135014320964337722) (lf 1153049056546455632) (lf 864788446912544936)) (node (lf 14698602707) (lf 9298167911833444024360) (lf 14698602707) (lf 14698602707)) (node (lf 1144046262788374758) (lf 6936615357632695353352) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 121506840682645) (lf 3211631) (lf 127550328799258) (lf 121506840682645)) (node (lf 9150449853405299277976) (lf 94568200896536) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 121510733455517) (lf 9372081002112122585152) (lf 121510733455517) (lf 121510733455517)) (node (lf 991351) (lf 8560289124092278980616) (lf 991351) (lf 991351))) (node (node (lf 1008911880453079196) (lf 16644137080) (lf 8191201142220318539824) (lf 1008911880453079196)) (node (lf 9298023808193998979228) (lf 123157382692916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772475619) (lf 806241099852414990) (lf 15772475619) (lf 15772475619)) (node (lf 139104127525053) (lf 107761535418436) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 92919001325701) (lf 3375385) (lf 882783597659455502) (lf 92919001325701)) (node (lf 11879686285) (lf 1144021519011135528) (lf 9445732872617296904260) (lf 11879686285)) (node (lf 5436399685) (lf 7084387479601361141788) (lf 5436399685) (lf 5436399685)) (node (lf 16040960235) (lf 1071965574978715718) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838725143) (lf 3162443) (lf 1062930883168305172) (lf 5838725143)) (node (lf 11363716799950966136882) (lf 1144021520621748288) (lf 140753461313646) (lf 11363716799950966136882)) (node (lf 1098999269653364932) (lf 9298023798844391161900) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919587504) (lf 1062924286098096136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52229017165851) (lf 3539321) (lf 792721500716531744) (lf 52229017165851)) (node (lf 1548349) (lf 125354795368476) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 806225706286743560) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956185273) (lf 882786900220870676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15369347241) (lf 1026927927625547800) (lf 990888681219424304) (lf 15369347241)) (node (lf 12819325087) (lf 138551351017536) (lf 12819325087) (lf 12819325087)) (node (lf 15638241507) (lf 107764152565786) (lf 15638241507) (lf 15638241507)) (node (lf 141304358887647) (lf 1146960) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138823) (lf 70926889394241) (lf 1071984264059142248) (lf 1138823)) (node (lf 15503532199) (lf 1026927927893983260) (lf 9445615774628938547260) (lf 15503532199)) (node (lf 106115691421873) (lf 17047617662) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214782563847118569510) (lf 999887084515123232) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 95667109314694) (lf 3326241) (lf 122055320911886) (lf 95667109314694)) (node (lf 105015240155279) (lf 954870335063883822) (lf 8560280150977884684358) (lf 105015240155279)) (node (lf 1794243) (lf 1080987066340999196) (lf 1794243) (lf 1794243)) (node (lf 139104396091597) (lf 140754065293392) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101715094446217) (lf 3277149) (lf 11811553306) (lf 101715094446217)) (node (lf 1466519) (lf 1117015865977405536) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 1080966177230372916) (lf 6376104027) (lf 6376104027)) (node (lf 2056403) (lf 8560172030501967134728) (lf 2056403) (lf 2056403))) (node (node (lf 8191210140627843072142) (lf 13087506460) (lf 891800692518862880) (lf 8191210140627843072142)) (node (lf 68723570745373) (lf 98967321215016) (lf 68723570745373) (lf 68723570745373)) (node (lf 1144037465621446814) (lf 12013633562) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9372081034554964132026) (lf 140746884644890) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1122437) (lf 141304224686305) (lf 999877188910268430) (lf 1122437)) (node (lf 15637749927) (lf 954870333990141982) (lf 8781695117560772362300) (lf 15637749927)) (node (lf 9445602264933595545776) (lf 9371657643955939688476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273498665) (lf 12617932860) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980732527781374738436) (lf 3375413) (lf 9932324884) (lf 83418980732527781374738436)) (node (lf 11215908654132681343016) (lf 1116999922052169780) (lf 15972810832) (lf 11215908654132681343016)) (node (lf 6375989319) (lf 9372080982320913285148) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 1153057309863182440) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 33537319477275) (lf 3359079) (lf 1071964470836232218) (lf 33537319477275)) (node (lf 8120639529) (lf 138554572365948) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605853) (lf 1144046259230720058) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852433461) (lf 1071931485487497224) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677910173) (lf 14228217940) (lf 130852622024736) (lf 106113677910173)) (node (lf 106115557073053) (lf 136350985551916) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025212065) (lf 1466508) (lf 123710025212065) (lf 123710025212065)) (node (lf 139105067180253) (lf 11812306992) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 792711605111881742) (lf 11208302727)) (node (lf 7181131821) (lf 878304193193394216) (lf 122058944790596) (lf 7181131821)) (node (lf 954875284410613892) (lf 8412490002516081475612) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136904835899561) (lf 1071964475467087940) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136316053) (lf 3195197) (lf 8560172037099036901396) (lf 117110136316053)) (node (lf 1080969475564880040) (lf 963877535526600768) (lf 122060555403356) (lf 1080969475564880040)) (node (lf 1744981) (lf 1135039058768003112) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 8117206978352254140424) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 103914386137229) (lf 3342703) (lf 14764703770) (lf 103914386137229)) (node (lf 8254890043) (lf 116558433779736) (lf 8254890043) (lf 8254890043)) (node (lf 139103322218701) (lf 1144046261780856928) (lf 139103322218701) (lf 139103322218701)) (node (lf 2040055) (lf 9445804897225986129928) (lf 2040055) (lf 2040055))) (node (node (lf 319523) (lf 17046790270) (lf 8117450194722365145136) (lf 319523)) (node (lf 4362592287) (lf 116560715481146) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 98415820800014) (lf 1876069) (lf 1876069)) (node (lf 9445872513899808129212) (lf 1044942875085570116) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 756688309476966532) (lf 3522841) (lf 8560172033800502018062) (lf 756688309476966532)) (node (lf 130304007577741) (lf 864785695783780396) (lf 8781713136357328388164) (lf 130304007577741)) (node (lf 5436399625) (lf 9150422815860589019164) (lf 5436399625) (lf 5436399625)) (node (lf 16846282987) (lf 1153057307581481030) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429659287) (lf 3293515) (lf 130851816718356) (lf 14429659287)) (node (lf 12416622741) (lf 1035944475614822484) (lf 9445777921807710224476) (lf 12416622741)) (node (lf 9003002017000365523092) (lf 1080987067414741036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974965) (lf 7305631303900850290696) (lf 974965) (lf 974965))) (node (node (lf 17044242358287) (lf 3391869) (lf 8560081971703559094304) (lf 17044242358287)) (node (lf 68723839311931) (lf 139648446742556) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 846775145363636232) (lf 69825364418591) (lf 69825364418591)) (node (lf 1121531563521933496) (lf 990873291277959188) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12148121733) (lf 1144021517937393688) (lf 122057602613296) (lf 12148121733)) (node (lf 17114325151) (lf 138552693194836) (lf 17114325151) (lf 17114325151)) (node (lf 134706081112293) (lf 7986610202) (lf 134706081112293) (lf 134706081112293)) (node (lf 140204578824383) (lf 129751768203344) (lf 140204578824383) (lf 140204578824383)))))) (node (node (node (node (node (lf 155655) (lf 9445881518900173848766) (lf 15570403432) (lf 155655)) (node (lf 1026915284316078212) (lf 783712106397941788) (lf 8191345257408394657840) (lf 1026915284316078212)) (node (lf 35738222010417) (lf 125359358771296) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241477) (lf 127555362160666) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907278172292) (lf 3293467) (lf 8191246159524894654478) (lf 774704907278172292)) (node (lf 1062952877965025420) (lf 1035935128222482476) (lf 1044943972181082182) (lf 1062952877965025420)) (node (lf 7047094281) (lf 8486367050803601473564) (lf 7047094281) (lf 7047094281)) (node (lf 1639378441399517284) (lf 120952453726259) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14429642887) (lf 3260753) (lf 846764694902669338) (lf 14429642887)) (node (lf 16443154581) (lf 1008923977362178134) (lf 16443154581) (lf 16443154581)) (node (lf 12618104419007622332438) (lf 1144046258291195948) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811091) (lf 8560081958509419560968) (lf 811091) (lf 811091))) (node (node (lf 88521357582479) (lf 3383707) (lf 8191201133424225517600) (lf 88521357582479)) (node (lf 68723570860077) (lf 102265185058846) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195679) (lf 9127223304) (lf 123710025195679) (lf 123710025195679)) (node (lf 8523833435) (lf 96766418878490) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1335435) (lf 141304359002337) (lf 666610815545278478) (lf 1335435)) (node (lf 15503515783) (lf 1134992877333479452) (lf 8707755018878469062716) (lf 15503515783)) (node (lf 106115557171377) (lf 8264843990133075312664) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608413863) (lf 891811144321777712) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812127763) (lf 3162411) (lf 8191345238716696985614) (lf 1812127763)) (node (lf 855780697969049742) (lf 1116999921649516590) (lf 8707863110767084290118) (lf 855780697969049742)) (node (lf 1053962173263921290) (lf 1080989265364287516) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 139104127393965) (lf 16577790056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 828746454143238280) (lf 3318163) (lf 891816085010481178) (lf 828746454143238280)) (node (lf 2023591) (lf 1035953271707844708) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 9298167918430513791028) (lf 8255168603) (lf 8255168603)) (node (lf 9224480056518695862450) (lf 108860778528776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53328528793625) (lf 11543863340) (lf 9445624766435030515744) (lf 53328528793625)) (node (lf 106115557187757) (lf 136350717116456) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051105) (lf 103366106644540) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492541) (lf 87970326118432) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1220741) (lf 141303956119745) (lf 7231844330904412749838) (lf 1220741)) (node (lf 11879653513) (lf 1116979578335592478) (lf 8560181070686570725444) (lf 11879653513)) (node (lf 1597507) (lf 8486258964412544385052) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 891820490371940420) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 86321931657363) (lf 3522869) (lf 8560009907512451268628) (lf 86321931657363)) (node (lf 106114751783081) (lf 954870335869190202) (lf 1071977664975962192) (lf 106114751783081)) (node (lf 7449731087) (lf 9150539910550412492830) (lf 7449731087) (lf 7449731087)) (node (lf 132507192090799) (lf 76974941405192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 33537319477269) (lf 3178861) (lf 1044943972181000218) (lf 33537319477269)) (node (lf 16711622837) (lf 1135043458626453624) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 9371954901322555981888) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549861) (lf 129751499767816) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677893785) (lf 15033983072) (lf 8560289137286418513952) (lf 106113677893785)) (node (lf 139100905971869) (lf 123156980039726) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564941984) (lf 135804585345118) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719037) (lf 882808890453426236) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355901063) (lf 3260687) (lf 7231970431693979353102) (lf 13355901063)) (node (lf 1342130966965370914) (lf 1008898684836642856) (lf 8191345268403510935620) (lf 1342130966965370914)) (node (lf 6912925767) (lf 6862972507520915324956) (lf 6912925767) (lf 6912925767)) (node (lf 1117024664621465768) (lf 16577511494) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 8117459186528457113620) (lf 7822230218758660702340)) (node (lf 417827) (lf 131954281373760) (lf 127558247841886) (lf 417827)) (node (lf 121510330785989) (lf 6862999537914772619308) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074417) (lf 8191020976244990836744) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 990879889489035404) (lf 3252619) (lf 999920069864292378) (lf 990879889489035404)) (node (lf 138001528627387) (lf 94568469331996) (lf 138001528627387) (lf 138001528627387)) (node (lf 8265136760400524181660) (lf 1117024664285020260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 13872528070710259515496) (lf 78074721468430) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12148088995) (lf 774702708119928856) (lf 891809488611885104) (lf 12148088995)) (node (lf 8523341871) (lf 136351925076026) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 846775146168942612) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 115457138711704186634747966) (lf 13288702022) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 548883) (lf 70927023841377) (lf 999920072951316572) (lf 548883)) (node (lf 1368103) (lf 864776899690758172) (lf 8781650074967428808752) (lf 1368103)) (node (lf 70922862469153) (lf 139653010145376) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443547845) (lf 87966299349024) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3440927) (lf 9530114062) (lf 7527046286980775231620)) (node (lf 26941189316623) (lf 1116999921515298860) (lf 120959567364166) (lf 26941189316623)) (node (lf 876611) (lf 8412670146501176623132) (lf 876611) (lf 876611)) (node (lf 1639378441399468076) (lf 122057803939920) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 18143619751945) (lf 3490133) (lf 10737680410) (lf 18143619751945)) (node (lf 1515699) (lf 1135024766928781398) (lf 1515699) (lf 1515699)) (node (lf 122609976533143) (lf 7084387489496965791790) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 8560136001704948105224) (lf 2007267) (lf 2007267))) (node (node (lf 122608365609119) (lf 3539327) (lf 107762877497376) (lf 122608365609119)) (node (lf 68723839311925) (lf 123155906297886) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612375) (lf 1112510063367127048) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980599003) (lf 9395896346) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597603) (lf 141304358969537) (lf 792711602964217870) (lf 1597603)) (node (lf 31339370061833) (lf 878294296917508126) (lf 120958896275516) (lf 31339370061833)) (node (lf 141300197728433) (lf 1080969473886257176) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076870068535266394278) (lf 1112510066051481648) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 945853788350218387) (lf 3326251) (lf 8781650056275731136526) (lf 945853788350218387)) (node (lf 8781505959783715618958) (lf 837768496066019380) (lf 8781713137456840015942) (lf 8781505959783715618958)) (node (lf 15906611405) (lf 1080990364875931676) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 17181335680) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10404224882845128286226) (lf 3490145) (lf 891820483057057818) (lf 10404224882845128286226)) (node (lf 4362543157) (lf 1144039662764933220) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 1080969476167958586) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 8707754990291166740488) (lf 8121131093) (lf 8121131093))) (node (node (lf 53330676293657) (lf 13087653934) (lf 1062937480238071840) (lf 53330676293657)) (node (lf 103916399665309) (lf 98967589650476) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010313297) (lf 108861046964275) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672658419772) (lf 1044923083876270112) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1006706695) (lf 9482770506747171569856) (lf 8117288046444081840142) (lf 1006706695)) (node (lf 15637749897) (lf 1144001176099864606) (lf 13153992772) (lf 15637749897)) (node (lf 1630403) (lf 9371702679952213475356) (lf 1630403) (lf 1630403)) (node (lf 136904835916005) (lf 13154803780) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108525670547) (lf 3506487) (lf 7231970434992514236436) (lf 117108525670547)) (node (lf 132503030833321) (lf 131954483085370) (lf 1153043558988234832) (lf 132503030833321)) (node (lf 14430150867) (lf 9150449844055423057960) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 1062926487001071624) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85837127663781805736280084) (lf 3309933) (lf 655386) (lf 85837127663781805736280084)) (node (lf 12416524441) (lf 1144052856904466556) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 1144046259633373248) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443547829) (lf 8560280116893024223240) (lf 16443547829) (lf 16443547829))) (node (node (lf 864779649745649816) (lf 1966219) (lf 7231970450385677025328) (lf 864779649745649816)) (node (lf 9298023808194401697948) (lf 139649654702126) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504023779) (lf 135805524869228) (lf 15504023779) (lf 15504023779)) (node (lf 139104664527069) (lf 1044938477039059004) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2751668233) (lf 3195157) (lf 8560136005003482988558) (lf 2751668233)) (node (lf 7315365933) (lf 131954482937896) (lf 8560289157077627813956) (lf 7315365933)) (node (lf 117661100425350) (lf 7084360458003596869660) (lf 117661100425350) (lf 117661100425350)) (node (lf 893035) (lf 1112516664597741638) (lf 893035) (lf 893035))) (node (node (lf 2080579607) (lf 3195205) (lf 9445624759837960749076) (lf 2080579607)) (node (lf 1466531) (lf 1135012668542779456) (lf 140753058660456) (lf 1466531)) (node (lf 121510330671253) (lf 9297996777246626889772) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347121) (lf 9127018504) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8117414157133615890572) (lf 3449251) (lf 1071984262045827098) (lf 8117414157133615890572)) (node (lf 137451705696443) (lf 105563585773596) (lf 137451705696443) (lf 137451705696443)) (node (lf 9298167940976408625308) (lf 1144052859924365436) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 13872528070710259417144) (lf 81373255909396) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15369412771) (lf 954870333587488792) (lf 8560181059691454447664) (lf 15369412771)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418583777348) (lf 1044933529773604884) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 115457101795695841518534718) (lf 1062958373106712646) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 70927023611969) (lf 1153042460282191964) (lf 1204357)) (node (lf 11342766243) (lf 1008892087766876188) (lf 8117450201319434911804) (lf 11342766243)) (node (lf 96718788228421268288176160) (lf 138553901154406) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 61029942616135) (lf 10737836064) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1216014783430647814) (lf 3244321) (lf 1071934784022380558) (lf 1216014783430647814)) (node (lf 61026049777679) (lf 1144021519279570988) (lf 130855172161606) (lf 61026049777679)) (node (lf 1794253) (lf 8265105201110486532124) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 135805524607056) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520954929289) (lf 3178845) (lf 846773490995822618) (lf 88520954929289)) (node (lf 2023609) (lf 131956428857440) (lf 2023609) (lf 2023609)) (node (lf 1108007568553853078) (lf 1144046258425413678) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 882780299124572168) (lf 2023651) (lf 2023651))) (node (node (lf 999887088878010510) (lf 10201686040) (lf 8707745996286051516448) (lf 999887088878010510)) (node (lf 33538661785629) (lf 139648580960286) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144037465621479638) (lf 1152996279988445192) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114816699) (lf 127552744914970) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630683653) (lf 141304224751857) (lf 78070694494222) (lf 4630683653)) (node (lf 89464347826477860678582280) (lf 837756401438113822) (lf 130854501072956) (lf 89464347826477860678582280)) (node (lf 141300197695649) (lf 8264852999531353325596) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 1112496872717058108) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3260721) (lf 882786895388688404) (lf 46732801155093)) (node (lf 35737416622125) (lf 1026927929504596020) (lf 14898937936) (lf 35737416622125)) (node (lf 6376005711) (lf 1144046257217454108) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 1112518865097424988) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10404369013426501148690) (lf 3424613) (lf 999906875724562458) (lf 10404369013426501148690)) (node (lf 4362543145) (lf 1144040762276560998) (lf 4362543145) (lf 4362543145)) (node (lf 1126021967399051474) (lf 9150539925943575281722) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 8389566517) (lf 990866690986868744) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625756967207516225560) (lf 13087752250) (lf 122056528871456) (lf 10625756967207516225560)) (node (lf 106115557138605) (lf 123156845821996) (lf 106115557138605) (lf 106115557138605)) (node (lf 12987084341976450695200) (lf 12013633616) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224768237) (lf 882802293383659568) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 6936768483318561112078) (lf 4764852231)) (node (lf 128105521160329) (lf 783718703467708456) (lf 1071964470836330564) (lf 128105521160329)) (node (lf 6778691653) (lf 7084324429206577840156) (lf 6778691653) (lf 6778691653)) (node (lf 136904835915945) (lf 1044942877702815812) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117108525703317) (lf 3506491) (lf 7305793440084505690132) (lf 117108525703317)) (node (lf 8855301943827497320616) (lf 1144016569262653498) (lf 1071986461069115472) (lf 8855301943827497320616)) (node (lf 14430134419) (lf 1080989266169593896) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 7231763262812585050120) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 103914654638221) (lf 3260783) (lf 129749620490266) (lf 103914654638221)) (node (lf 1531963) (lf 95667712540696) (lf 1531963) (lf 1531963)) (node (lf 123709890928845) (lf 9298167936022699835476) (lf 123709890928845) (lf 123709890928845)) (node (lf 1040503) (lf 8781650052977196253192) (lf 1040503) (lf 1040503))) (node (node (lf 1008911880453079192) (lf 16644595832) (lf 7305793455477668479024) (lf 1008911880453079192)) (node (lf 1564735) (lf 16107601972) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 882803942785318926) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131228) (lf 13154484292) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 756688309476966532) (lf 3408153) (lf 107761669537806) (lf 756688309476966532)) (node (lf 15906250925) (lf 783720902490964012) (lf 8707908145663846449220) (lf 15906250925)) (node (lf 7047012421) (lf 7822257242551085383708) (lf 7047012421) (lf 7047012421)) (node (lf 15906726115) (lf 1112519963132674118) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893331) (lf 3195211) (lf 1071938082557263892) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 963886881576763476) (lf 8560289170271767347292) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 9371810775139363586092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731837104) (lf 1152996279987683336) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18144022421519) (lf 3187075) (lf 96767761055776) (lf 18144022421519)) (node (lf 35738222026805) (lf 16107405340) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 98415417704456) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284712) (lf 891794099475628052) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12148088965) (lf 131954482806808) (lf 999895880608383024) (lf 12148088965)) (node (lf 17114325179) (lf 139650862661696) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681093) (lf 135802839924762) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358887615) (lf 120955675050064) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204359) (lf 70926620958785) (lf 1153049057351958632) (lf 1204359)) (node (lf 11745419427) (lf 131951865454620) (lf 108864268189756) (lf 11745419427)) (node (lf 106115691421857) (lf 138555109113976) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777123) (lf 999887086193197088) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95668115988618) (lf 3375401) (lf 127552879132686) (lf 95668115988618)) (node (lf 131404458762415) (lf 1008913530592428078) (lf 8707854103567829532742) (lf 131404458762415)) (node (lf 1925315) (lf 9150593952646429409308) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 14765416540) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715631349897) (lf 3293533) (lf 990888681219162138) (lf 101715631349897)) (node (lf 1564839) (lf 1135030260728823904) (lf 1564839) (lf 1564839)) (node (lf 6241869907) (lf 9297996781644673400884) (lf 6241869907) (lf 6241869907)) (node (lf 2056371) (lf 8707745983091911983112) (lf 2056371) (lf 2056371))) (node (node (lf 999903581552427150) (lf 10604339230) (lf 108862389141536) (lf 999903581552427150)) (node (lf 95509714830349899919622172) (lf 102265856147496) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1144036915530088606) (lf 16577036314) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 2072701) (lf 792721504743063584) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 141304224686273) (lf 1044913185855062030) (lf 13221568645)) (node (lf 97318121824393) (lf 1008893187278503966) (lf 891820483728162884) (lf 97318121824393)) (node (lf 9445602264933595545760) (lf 6346436651858344083484) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032807) (lf 16577429564) (lf 8121032807) (lf 8121032807))) (node (node (lf 83418980840616371656237074) (lf 3391797) (lf 990873288056193044) (lf 83418980840616371656237074)) (node (lf 1369121227842879528) (lf 1135014320561684532) (lf 17180917840) (lf 1369121227842879528)) (node (lf 7449731143) (lf 7822176178857304195102) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538449985582) (lf 76974940962824) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 51129505521691) (lf 3408231) (lf 108857020432410) (lf 51129505521691)) (node (lf 8120639513) (lf 138554572824700) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 9298122889031309770816) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980582645) (lf 1152996279988125704) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863954589) (lf 14228676692) (lf 8191345248612301635616) (lf 123705863954589)) (node (lf 139101174472877) (lf 138550008840236) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490593) (lf 1146999) (lf 141302345490593) (lf 141302345490593)) (node (lf 139105067180221) (lf 990888684440748080) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 96766553096206) (lf 13355786375)) (node (lf 1342104577880981538) (lf 864783496760524840) (lf 127556503011396) (lf 1342104577880981538)) (node (lf 1026932878448541828) (lf 1080958479038251036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803241) (lf 1112519962998456388) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117110136348821) (lf 3277117) (lf 8707745989688981749780) (lf 117110136348821)) (node (lf 1080969475564863656) (lf 1008911878976176192) (lf 127558113624156) (lf 1080969475564863656)) (node (lf 51132995625029) (lf 9298275998224501112872) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 8190993954647226564616) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 121506572181645) (lf 3482023) (lf 14898937882) (lf 121506572181645)) (node (lf 67624059232283) (lf 123155503644696) (lf 67624059232283) (lf 67624059232283)) (node (lf 123709890863261) (lf 9298276029010826690656) (lf 123709890863261) (lf 123709890863261)) (node (lf 2089207) (lf 720654015100354574) (lf 2089207) (lf 2089207))) (node (node (lf 811043) (lf 17047249022) (lf 8191237171017337569328) (lf 811043)) (node (lf 8523358271) (lf 123157785346106) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520133) (lf 135799216144398) (lf 59930162520133) (lf 59930162520133)) (node (lf 9335178535360133824700) (lf 1062957273595084868) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 92369178402950) (lf 3162395) (lf 8707745986390446866446) (lf 92369178402950)) (node (lf 12684992653) (lf 878307491996762156) (lf 9445804930211334963268) (lf 12684992653)) (node (lf 7047012361) (lf 9297996768450533867548) (lf 7047012361) (lf 7047012361)) (node (lf 1126030764565946594) (lf 655411) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10671546515) (lf 3342667) (lf 8191345242015231868948) (lf 10671546515)) (node (lf 16443187381) (lf 131955624009812) (lf 9445777922907221852254) (lf 16443187381)) (node (lf 1098999269653250196) (lf 9371954890327439704108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007733) (lf 720650712538939400) (lf 1007733) (lf 1007733))) (node (node (lf 34636696870927) (lf 3416479) (lf 7231970441589584003104) (lf 34636696870927)) (node (lf 33539064504365) (lf 92369580261406) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186958) (lf 882803942382665736) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315186360) (lf 1044916486806503444) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15369412781) (lf 878288799225069596) (lf 127555160834096) (lf 15369412781)) (node (lf 9371810785588751483038) (lf 123159664394326) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307766132933) (lf 16576544794) (lf 130307766132933) (lf 130307766132933)) (node (lf 140203773386943) (lf 130851279847504) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 286727) (lf 9408965512754617893054) (lf 15838838892) (lf 286727)) (node (lf 1026919682362589316) (lf 878300893853155356) (lf 8560280138883256778800) (lf 1026919682362589316)) (node (lf 35738221944865) (lf 16107962464) (lf 35738221944865) (lf 35738221944865)) (node (lf 134706081079493) (lf 135805256138778) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 918820095354028164) (lf 3326235) (lf 8707754993589701623822) (lf 918820095354028164)) (node (lf 1433647) (lf 131952939196460) (lf 1062958370958999622) (lf 1433647)) (node (lf 745551) (lf 1080969474154692636) (lf 745551) (lf 745551)) (node (lf 1639370194860933164) (lf 120958292295760) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7895918115861830975622) (lf 3293521) (lf 882793492458504218) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 1026938375871692886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248573974) (lf 9298276000423524368428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 111830139851395718072385586) (lf 7231970428395444469768) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326807) (lf 3408255) (lf 8560136014899087638560) (lf 122606352326807)) (node (lf 68723570860061) (lf 105563719991326) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 12013600776) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833403) (lf 103363488743450) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597579) (lf 141304359002305) (lf 8117234003248553295886) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1135014318951071772) (lf 8781541995173441486908) (lf 8486285992611741450374)) (node (lf 106115557171361) (lf 1080950782188306456) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143526599) (lf 98418102501424) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10134659219) (lf 3195179) (lf 8560280120191559106574) (lf 10134659219)) (node (lf 1071961176731410598) (lf 1135014320159031342) (lf 8707908146763358076998) (lf 1071961176731410598)) (node (lf 14832738501) (lf 9150611967044938924060) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167116) (lf 15839158380) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 828750302635278472) (lf 3342687) (lf 12616957978) (lf 828750302635278472)) (node (lf 2023575) (lf 131956697751652) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 1135039059573309492) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 8117459179931387346952) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293663) (lf 11543273516) (lf 10738073632) (lf 53330676293663)) (node (lf 106115557187741) (lf 138549740404776) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329681) (lf 135802303643708) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889361469) (lf 10738565152) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13221666949) (lf 141303419248833) (lf 7305631307199385174030) (lf 13221666949)) (node (lf 15637815465) (lf 1116999920575774750) (lf 8707755023276515573828) (lf 15637815465)) (node (lf 565315) (lf 1080956280014962716) (lf 565315) (lf 565315)) (node (lf 7047258153) (lf 1112497972765573188) (lf 7047258153) (lf 7047258153))) (node (node (lf 99516071190675) (lf 3359031) (lf 7231916391796985692180) (lf 99516071190675)) (node (lf 132503030849705) (lf 1008913531397734458) (lf 1153042459476590672) (lf 132503030849705)) (node (lf 6510223439) (lf 1080987066475216926) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735783) (lf 9396355080) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129505521685) (lf 3195245) (lf 1062958370958917658) (lf 51129505521685)) (node (lf 12953526441) (lf 1144050654123114616) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 9298194946625347829824) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549845) (lf 130851011411976) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863938201) (lf 15301959780) (lf 8781650066171335786528) (lf 123705863938201)) (node (lf 139100905906333) (lf 16107552814) (lf 139100905906333) (lf 139100905906333)) (node (lf 140752589668512) (lf 127555362455656) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224653533) (lf 891816089708183612) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13356032135) (lf 3293455) (lf 7305757407988951777294) (lf 13356032135)) (node (lf 1417261) (lf 1008913530189774888) (lf 8560280149878373056580) (lf 1417261)) (node (lf 56630687948871) (lf 8412499009715336232988) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621449384) (lf 990900775847247923) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7822230220957683957892) (lf 3522881) (lf 8191246162823429537812) (lf 7822230220957683957892)) (node (lf 417811) (lf 131954483134528) (lf 140752387571806) (lf 417811)) (node (lf 121510330785941) (lf 7084360466799689891884) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363505) (lf 882780298318921736) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 990895282853224596) (lf 3375481) (lf 1044956066809085978) (lf 990895282853224596)) (node (lf 104466222637234) (lf 95667980976156) (lf 104466222637234) (lf 104466222637234)) (node (lf 9298167940976811344028) (lf 1117024664419237990) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 113643749955258445950943288) (lf 9530605582) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15369314467) (lf 878300893584719896) (lf 108863462883376) (lf 15369314467)) (node (lf 8523341855) (lf 138550948364346) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418583777378) (lf 882803943187972116) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 115457138711704186634616894) (lf 990900779068653638) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548899) (lf 70927023841345) (lf 1044956069225103452) (lf 548899)) (node (lf 3154452519) (lf 878307490923020316) (lf 8707908134668730171440) (lf 3154452519)) (node (lf 96716463925156082222497824) (lf 16107995236) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9003074085041039229124) (lf 98417028759584) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1171471) (lf 3490079) (lf 990869989521752078) (lf 1171471)) (node (lf 61026184060943) (lf 1135001673426501676) (lf 122059079008326) (lf 61026184060943)) (node (lf 876635) (lf 1080980469271134236) (lf 876635) (lf 876635)) (node (lf 139104396091627) (lf 127555362160720) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330428900450345598996) (lf 3359063) (lf 999887084514967578) (lf 10330428900450345598996)) (node (lf 1564857) (lf 1144031966183538774) (lf 1564857) (lf 1564857)) (node (lf 1108007568553951430) (lf 1080969475362652206) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007251) (lf 8707709954294892953608) (lf 2007251) (lf 2007251))) (node (node (lf 122606218043535) (lf 3309953) (lf 8117450185926272122912) (lf 122606218043535)) (node (lf 35738221912093) (lf 16107421726) (lf 35738221912093) (lf 35738221912093)) (node (lf 122610245099679) (lf 1044933528968298504) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980598971) (lf 1146906) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 141304358904033) (lf 846754799297970190) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 774706006654812190) (lf 122058407919676) (lf 57727649128457)) (node (lf 141300197728417) (lf 6346391615862070296604) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076843046387410583718) (lf 1044933531652653104) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1220629) (lf 3178801) (lf 8707908115977032499214) (lf 1220629)) (node (lf 1071961176664227982) (lf 954870335466537012) (lf 9445795924111591833670) (lf 1071961176664227982)) (node (lf 14832738445) (lf 9150620974244193681436) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 1112511168515915868) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10404368998033204142098) (lf 3514795) (lf 107757508788250) (lf 10404368998033204142098)) (node (lf 3825639465) (lf 131956831969382) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 9298023806540972556346) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 8781541966586139164680) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625612834976808796184) (lf 12080734260) (lf 1071944679627030560) (lf 10625612834976808796184)) (node (lf 139100906021045) (lf 102266124582956) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 108863664783430) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792889672658288700) (lf 1062937482385784864) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764803079) (lf 9482770506746634698944) (lf 8191075022739054264334) (lf 4764803079)) (node (lf 101716705222793) (lf 1144021518340046878) (lf 990899676335702084) (lf 101716705222793)) (node (lf 1728707) (lf 6420241642551826022428) (lf 1728707) (lf 1728707)) (node (lf 128108608659625) (lf 16577495108) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117110136283283) (lf 3359035) (lf 7305757411287486660628) (lf 117110136283283)) (node (lf 132504104607917) (lf 1116999922454822970) (lf 1062977062656868432) (lf 132504104607917)) (node (lf 14698586323) (lf 9371810772940340330536) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485231) (lf 1071933686255829000) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88521223348365) (lf 3342701) (lf 120952453726234) (lf 88521223348365)) (node (lf 16711622825) (lf 86871619387416) (lf 16711622825) (lf 16711622825)) (node (lf 123709890978005) (lf 9298276011418640646208) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443416757) (lf 8707854069482969071624) (lf 16443416757) (lf 16443416757))) (node (node (lf 1008894837821505688) (lf 1966147) (lf 103365904662576) (lf 1008894837821505688)) (node (lf 9298023808194401632412) (lf 102266661453876) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772459235) (lf 130853897338990) (lf 15772459235) (lf 15772459235)) (node (lf 139104664527037) (lf 1071960074803331132) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740061028098481635332) (lf 3227925) (lf 8781496933888400261134) (lf 9740061028098481635332)) (node (lf 59927477755949) (lf 1116999921246863400) (lf 8707863109667572662340) (lf 59927477755949)) (node (lf 126457193447558) (lf 9150395794262824747036) (lf 126457193447558) (lf 126457193447558)) (node (lf 909419) (lf 1062958370958917683) (lf 909419) (lf 909419))) (node (node (lf 5838675991) (lf 3227973) (lf 9932767252) (lf 5838675991)) (node (lf 1466515) (lf 1135014321366990912) (lf 130857722298476) (lf 1466515)) (node (lf 134705007206549) (lf 1080969475228434476) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419314353) (lf 999873890375385096) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1302559) (lf 3473785) (lf 1153049056546455578) (lf 1302559)) (node (lf 137451571470514) (lf 116558702215196) (lf 137451571470514) (lf 137451571470514)) (node (lf 1826911) (lf 98415687041032) (lf 1826911) (lf 1826911)) (node (lf 141303956283625) (lf 720657313635237908) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12148121769) (lf 1008889888743620632) (lf 8781541988576371720240) (lf 12148121769)) (node (lf 17114341567) (lf 16107700288) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132963) (lf 1071955127537877012) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358985967) (lf 1071965572361470022) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1335429) (lf 70926889590881) (lf 1071978766501003358) (lf 1335429)) (node (lf 11745435815) (lf 1008913529384468508) (lf 8560172059089269456956) (lf 11745435815)) (node (lf 96718788228421268019740704) (lf 16644964472) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108203214782563847118798886) (lf 12013797408) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1216014783430770703) (lf 3277089) (lf 1152999578523009038) (lf 1216014783430770703)) (node (lf 97318524477583) (lf 864786795295408174) (lf 140750776959046) (lf 97318524477583)) (node (lf 1925325) (lf 9371909845535072895004) (lf 1925325) (lf 1925325)) (node (lf 132507057823949) (lf 130853897093200) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 88520954912905) (lf 3195229) (lf 882802288551657498) (lf 88520954912905)) (node (lf 1564851) (lf 131956429316192) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 7084387492795500675124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 107761266884616) (lf 2023635) (lf 2023635))) (node (node (lf 999903581619609750) (lf 13087473688) (lf 8781532972581023940640) (lf 999903581619609750)) (node (lf 68723570810925) (lf 94569274638376) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008928926708973726) (lf 98415821291534) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16846250171) (lf 129751768203290) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9463472261) (lf 141304224751841) (lf 9529671694) (lf 9463472261)) (node (lf 11879653543) (lf 864777999202385950) (lf 140750105870396) (lf 11879653543)) (node (lf 141300197630113) (lf 8412426952121298173980) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755045) (lf 891816092325429308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801187861) (lf 3309873) (lf 891794094777647124) (lf 46732801187861)) (node (lf 35737416622121) (lf 131953476067380) (lf 15570108496) (lf 35737416622121)) (node (lf 7449747535) (lf 9298275991627431346204) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 1153057309192093790) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286173) (lf 3457381) (lf 1044942872669356058) (lf 1286173)) (node (lf 4362543129) (lf 136355549110392) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 9298167921729048674362) (lf 1810525) (lf 1810525)) (node (lf 7852564565) (lf 1044909887320621064) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625756967207516209176) (lf 12886040640) (lf 127554087092256) (lf 10625756967207516209176)) (node (lf 106115557138589) (lf 125355869110316) (lf 106115557138589) (lf 106115557138589)) (node (lf 12987084341976450596896) (lf 16577036368) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224768221) (lf 891809492638416944) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 7231916388498450808846) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 878297596123529256) (lf 1153029265336959044) (lf 8560118009301034123400)) (node (lf 11953940565910645915652) (lf 7822194192156302082076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803301) (lf 1112516664463523908) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516071190661) (lf 3522875) (lf 882786896194338836) (lf 99516071190661)) (node (lf 1080961229026328744) (lf 1144021520219095098) (lf 1153051255569743952) (lf 1080961229026328744)) (node (lf 14698569875) (lf 1080990365681238056) (lf 14698569875) (lf 14698569875)) (node (lf 1144046262788374702) (lf 7305550239107557474312) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 121506840682637) (lf 3285391) (lf 130849266335770) (lf 121506840682637)) (node (lf 34638710399003) (lf 102264782405656) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103322218709) (lf 1117024664016584800) (lf 139103322218709) (lf 139103322218709)) (node (lf 974951) (lf 8781695088973470040072) (lf 974951) (lf 974951))) (node (node (lf 1008911880453062808) (lf 16912572540) (lf 882802289357127728) (lf 1008911880453062808)) (node (lf 4362592315) (lf 138550545711156) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 891811142040076302) (lf 15772442787) (lf 15772442787)) (node (lf 9445872513900345131196) (lf 990899679557025860) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 83572078723204) (lf 3424537) (lf 8117450176030667472910) (lf 83572078723204)) (node (lf 103915728511117) (lf 878297596391964716) (lf 8781695121958818873412) (lf 103915728511117)) (node (lf 4765294601) (lf 8264979100320919928860) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 1153030368271532102) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671562903) (lf 3244363) (lf 1153002877057892372) (lf 10671562903)) (node (lf 11363716797751741530132) (lf 1008922877850550356) (lf 8781650099156684619868) (lf 11363716797751741530132)) (node (lf 1098999269653364884) (lf 8265105209906579554348) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153054011731804336) (lf 6936696422425988169736) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 34636831121423) (lf 3219847) (lf 8117360113933724549152) (lf 34636831121423)) (node (lf 35738222026797) (lf 136349911810076) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232909938719) (lf 806232303356608520) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445854497302812360888) (lf 81373256351764) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15369412777) (lf 1116999920173121560) (lf 1044931877553176624) (lf 15369412777)) (node (lf 12819226783) (lf 123159530176596) (lf 12819226783) (lf 12819226783)) (node (lf 15906676963) (lf 108863664209946) (lf 15906676963) (lf 15906676963)) (node (lf 141304358756543) (lf 122055186694224) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1335431) (lf 14167680482238421270592) (lf 1071986463082397804) (lf 1335431)) (node (lf 15503515811) (lf 131954482839580) (lf 8117459208518689669180) (lf 15503515811)) (node (lf 106115691323553) (lf 139654620758136) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 846775148047990832) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 783713206178758790) (lf 3408169) (lf 129751902421006) (lf 783713206178758790)) (node (lf 131403519221903) (lf 1026927929101942830) (lf 8781641079862801956934) (lf 131403519221903)) (node (lf 1925339) (lf 9298167905236374257692) (lf 1925339) (lf 1925339)) (node (lf 132507057627309) (lf 14898937907) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6789122479188201341064) (lf 3342685) (lf 999895880608120858) (lf 6789122479188201341064)) (node (lf 1564823) (lf 1135030264486920288) (lf 1564823) (lf 1564823)) (node (lf 8255152219) (lf 8265006135112823734324) (lf 8255152219) (lf 8255152219)) (node (lf 1859795) (lf 8781532959386884407304) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 13087522846) (lf 8117459193125526880288) (lf 1318945)) (node (lf 95509714816837451367415836) (lf 105564391079976) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 135800424595488) (lf 1843297) (lf 1843297)) (node (lf 68727732019293) (lf 846764700271607840) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 10000375941) (lf 141304224555201) (lf 1071934784021938190) (lf 10000375941)) (node (lf 128104984289447) (lf 1008913529518686238) (lf 108864805060676) (lf 128104984289447)) (node (lf 9445602264933595480224) (lf 6862945485923151052828) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500754985) (lf 990895284127760444) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840614172431630340) (lf 3424565) (lf 7231844334202947633172) (lf 83418980840614172431630340)) (node (lf 1369129474381430828) (lf 1144021519816441908) (lf 999920069864292432) (lf 1369129474381430828)) (node (lf 5302181903) (lf 7895981169550786134046) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538181550126) (lf 792710509358350344) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 33537051025429) (lf 3424615) (lf 13288128538) (lf 33537051025429)) (node (lf 12953526453) (lf 139654083993726) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 1080987068756918336) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114405) (lf 120955406614536) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677910169) (lf 14362894422) (lf 8560280130087163756576) (lf 106113677910169)) (node (lf 139101174472861) (lf 102266258800686) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474209) (lf 2023564) (lf 141302345474209) (lf 141302345474209)) (node (lf 139105067049149) (lf 999895883695505456) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 8117360104038119899150) (lf 10134610055)) (node (lf 1342130966160048162) (lf 878307491728326696) (lf 129755526299716) (lf 1342130966160048162)) (node (lf 1026937276495052932) (lf 9150359765465805717532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9150666052579048063144) (lf 108863664291910) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 8781532965983954173972) (lf 6641530511650192507012)) (node (lf 1466419) (lf 1008913531800387648) (lf 129757136912476) (lf 1466419)) (node (lf 51132995510293) (lf 9372080988917983051816) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363565) (lf 8559928836122088685576) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121508719730837) (lf 3359091) (lf 15570108442) (lf 121508719730837)) (node (lf 4228341787) (lf 16107372568) (lf 4228341787) (lf 4228341787)) (node (lf 139103322218653) (lf 9372063005305799114848) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023655) (lf 846754804666957838) (lf 2023655) (lf 2023655))) (node (node (lf 1368227) (lf 878287699444989976) (lf 8560172052492199690288) (lf 1368227)) (node (lf 4228341807) (lf 125356808634426) (lf 4228341807) (lf 4228341807)) (node (lf 64328745951333) (lf 12013649934) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445872510601273245884) (lf 1071964472849842244) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 92369178402948) (lf 3195163) (lf 8781532962685419290638) (lf 92369178402948)) (node (lf 15906349229) (lf 954857688331354156) (lf 13288210502) (lf 15906349229)) (node (lf 7047094341) (lf 9371783744745506291740) (lf 7047094341) (lf 7047094341)) (node (lf 1941613) (lf 1466448) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 3178833) (lf 8560280123490093989908) (lf 14429642899)) (node (lf 12685058197) (lf 1117009268907638868) (lf 8781713156148537688168) (lf 12685058197)) (node (lf 1761367) (lf 1080989266438029356) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 87970057289736) (lf 958563) (lf 958563))) (node (node (lf 52228882915343) (lf 3441021) (lf 7305757417884556427296) (lf 52228882915343)) (node (lf 33539064504349) (lf 94568603549726) (lf 33539064504349) (lf 33539064504349)) (node (lf 105784551419033653416149022) (lf 1112497968739041288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056315) (lf 1062930885316018196) (lf 2056315) (lf 2056315))) (node (node (lf 15369412741) (lf 756690508633669660) (lf 129754184122416) (lf 15369412741)) (node (lf 1581121) (lf 16107880534) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1466394) (lf 15906709733) (lf 15906709733)) (node (lf 9445881521099734106334) (lf 140746884644944) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p38906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc06980d5135e26ec196873b05ea4ee4208544da896067c2e4544b804a004ca25944d0b72480ca16880f103227344ed89d30eba0d449b587790cba195c3a18206a89b512c88fc99d205b020c816911f02e24182816c08302e605e4816544b833e020c9f781950b72480c40789da95d3066457454498eb60d3c3bb54478a4e05fc0975445863e1102a21c1c9087d5106051812ea87f020c07b80d3032626bc1f983ed13664c144db48ed92ee23b2a1ec3ed08820c4c0c9543b820650e62668512a86f004c01181d70772037aa1ac3f7054a0c8c0c95433924225d447f53d981064f62473c8e711d22602a18c19f004e0094009801b010650bc0ca859307f6064c9b689c1035a2652a17c99d034e2702a16c99d03462652467c985119d50ae0d389e0947b068c0d68a3ca8530fdc152541ba8362a4aa13c55f27fb26649fe899ca84b020c0408fab1f0605fc7ae54238ca650621d7c3af2739508615a89aaa83f47dc8f6847323bd50764db89d31026276aa0dca7b10262a2aa0cc21b0c5d505e471840ea8230faca0854158bde1c92a09c0b521b52b563ad834f15a921d643a82f4a823085c16282a4a81f1d6c32d8776a81b1d6c56a53c98ea60ccc9e4540b87f21b2c10b82aea8131d6c1a7873d0cba1ddaa03c65d12bd50161fc86d4a8072c5459b881d15c94f2e3a293caa7b70d1c1f782d108754de69ed9378967f2c544088b3ea803036c2b253e58ea61cb4990876b121f4fd4487533d86164cf444e537f86164dfc44653dba7b64f92462c14b1f21216642c88c485eb0b8417a53ff8eba1e243ff53fd834226da485c97d12154fee512881914194fe60a09106a7ef0ba41dc833f0e920c1a9fac98512cd2cee59d881915c94f5619d875327a94fce4eb8819136d22864ae88a0a7e30c4415253ef8106162c0ca53ed85d61e541b853eb81020b3c142802500264f329f4c69d0fb54f9e05b853f025642f29f2caf1103a2c829f1c8e527c325b44b553df8e8a1f629eec1a5146d215e42b8970a7b720444098adca7b31b2c15453bd85d64ef29ebc7890fad4f5611a876b27a722844ae896ea7a30ba419f8306a79f1a7414253cd8d32081a9e5c6950fad4f263b582f3278f4edc4b4419983322c7440c8adc8333205c40e8aec832b065418f8198a78b05047c1531d87f64c72887c359221d4f0e3a487d8a7831d243c487d8a77f2164473487792da21da9dec3e906cd4c760418103263925064ae8940a7771d6c39f93bb06221dda4afc75b0e860d143bb487590ea043a42dc85b12be1c1a43ad3b710e94eee2e6862ea773238c9dbc97d11794ed63ca8802918f216c463830a9277261449d53b3821e0c2c99e887295ab1cf43bb4aa995522a4c12c8ad4a7631c7419453af8f121c929d6c8e1081d4eae3ae83f91006201438e829906514ea6083832890af215c43c531d8b2606728f0c2eb2639476e175875d0f2a1c925a3d1e10f46476a5a1cb43168e203c574531d8f2a4c729d3c81b16854e961da8206a747261448742ab8f122002154c2a9063a0aaa9d0c15303ad21c643880baa73f077c113487191e2255c43847df899a13e23edc7df0e161f6a9cec2eb0f1e0dba9cdc76101f6133428853998eb61cfc9b7536985d60d9a667c75b273133363a387dc882f0f6420b830b267a23822eac75b26d1110e3af821f0baa18b2094c70b0e3613da090c1290626048221fc443061e10fa665cccf199620446665399869e1d043bd4d699a9235a44078d6aa72f055c0218086a72b1d2c3075393869a095a9c8c14f27194e3e06a938d810200fc043538b824e0634194443388661084194538981020a042588041011123be4b288eea70f0d1c12b9385863a10ea283c7590a0d4e0e257803f02ba021a9c0c34b0ef94c5e0219316a6ff25b4465446f889a11ba9bdc75b26f54df60408043095602229bdc34f0ef94de65a38b19102a2ba29bbc347069a075227ec7610d861294269858d0f26144418f880289eb13d438784fca6eb1c2c38d84f2a6e709cc044537181f6049a318c21b0c614dbe1a7877aa6db03dc07a8597094200ba9b5c3510ef94da61a8877aa6cf020c04d53658446173431653638e7e1dd29b0c1030b260fec288871b10054d7e0418099013601e403b810307ee0d3498f535d92ea22929adc5e10d0d4d6619f843ca6af255c48d535582e2015425f8092a6a7133c392485590aa22aa9a8c67309494d3e08b80dea69b14c4392534b8f9a1c92453c977114d4d261478094a64b025499288a6a68f1cf43bc534584a601e24b0c97d12c14d0e00f801700f14d063368686a67f0c2c45d933d930a231a99dc477252d4ce61f582aea66f091403c5335805a007c310846ea66704340d8533180aa0252997c24d00f103461fd878901a14cb6244825e90c325d4430532b822a0ca2994c97510f94c9e43f932592ee218a991c53d0e661eba496c92f12594c86265850281a31d742c588251005031606280d1005d4c7e3af821b06514c761fa8370a6370fd43ca836aa633079c0fc802ea62f12ac22e531586920714091531387b6069c20b53118eba1b44987c2230c654c366b3863b19b14c2e10d862ca6130cb4170838905e54c1e07d8510847f094411f8328a60b0cb41ba84108c2f172c30b5303894612740f8c1e303e200ba3b2c7530ec930ae19683371855) (ReplayFast.packedGroup 6 0x52fe2958598a97b020c7d18407292225dc458949ca9773ca47978f31296f14ac3f994b6a97314aca5bc5b90b3152d6134826b2449411e8238fa329423beaa55c4b929564202a58c5bb296152ce25c9080a96312bc0ab852b0b3215942b487f9295f1d1c3eb54a181025282a56c1490a9152ae7f2808109124a4c344894712ee22c404e8287057e102490e54a7889612ac02194a6a9534a340a4919ca94f181422e54a581065282a51c3a105e20a1410054a180ae0262a4fd225293e050c8a3549f8972421c04184870a92247449288b7293b0afc143809ca937157c5f95493a4521fcc91352a589124a94a499220a93312bc041949782ae021aa4ac489234245fca49c26f0d111b0e36186f4a923251c24486891fd9523ea2c8906a91b1d843ae859ca9171254a44c7610eba1652a43c4970c421b9436a5485849201eaa41c69f0d360f4a3b8c7710e4952061788206a213062c884537f92ae220a078c131026603c49bf8182a8ff25d443e947d86b204c2a3dc5af231951e63f98598a8ef00f403d47b98f721f14392547580ba11baa39c2a50db551c601d8074a8df125c37186210da551b64a6891ca8d7108c21a8328a8d3124c24c946785de0bb40175465a5b616bc8da5463823a01daa30c4b5251d517e310846ea8bb1e74344545b90a61b2c4265459924a22daa2ac7f31091514e0c58596a87f11cc94b543da63e11baa1ac255023601eaa17c047094e13b422d542b80f201dc1a68122a84f06140c48328a7fb084430b494d924a25329dac4ab01194e9e024845e9697127c2cb46c38d8612925a1c0ff0a212cee3ae83f52769200e3ae880295e30d3c12b4aed85d2034c1a1830686cf0bac1b34ae996862ba4576880b15e12ba640988191695105e59d8b3685230a4420b419995d206649d38b18a7eb020c189830f033929269f989d2948b28dc52488191489474e2dd856891fb23f4248436787e60d9a8e8c3ef08751de63ad8778931b29e40958a2e88232634208920313ae47440e481c327ea26644ce8427083a474c4d982eb23c20dc44ed87130e16202c3bc89d2a3a704ac88d51d193ae104490184a1093202044e09115101a0d2c4ed89cd23c20fbc9ec89b3087626ac8e88569133215047de51d1877609644d2485f92ca217a88ac9d3102e270282ac17f13391df63ad877c90f321e45048385140121e61c3839b14f110464c6842f277a128c24c808113ae26cc9fa88790376267482a8381070a26bc4d2828503fa1a9c42189d308224ff282ac99d085e4fd42508083222a4154208817f13a6474c416859890f327044eb84a1093215a44cc8541070e4742208c7290ea610bc9de89b30f0620242088081025626640e2899501da0cf43b4896912e225f4497897b10f2043c057816b0a6e0d643d753fd93ae128c24c8081222a0e041c289af134a0a140f781fd13421a9c4e386e90c8a44829fad3bd136607240e18999133a0e1c0959114a23f0a9411186d2931b45d4208c41113ae4fd44c6819f077e447c21f53f5a8b226340cf942727ea447e9fe898d033e209c51e911ea84f514c9fec41113ae51644c6819f107e4fd6a1e899c947b12842cc8a3d0b292636208898d13ad4f769fa8982a7731a24816c863149b25dc4a3498da84e067c5269455205a4ee40cf8083094206542ca810303260fcc1ea856f28aa27044db89db136606ac0d687550f0e26644ca87e7024626349df943ea77320249a39378a05b10444eb8a4d033e40b4a2a942709464ee4901883b0dae4f744d553b9901250749a3c75b268d40b60419434949b509c9dc89b7240610442508a4d205a16744ed88130ec250b44e9945113ad29365268a49102629143ad945128594ee6a1384a1285626dca1688090822067c040911f133a4ff44eb85b907b605940b483b3106e02bc06a80d306e626cc4e989bb135e0ce4396930527720bd2a13c411033e50bc9f789d7104a067ca1385c8a8a30d449a353dd81064f72a15c599223d4f7682e8293240128f604183ed13df040c0c949e993d22b7451e89ee93d34f74a1589e8a7bb06b49ee54318cba5122a17d431136d4db61f788310881104620889c1285e516c9b6945d13294db688f945b285e10440cf936d28a1447e0cf8083032a447aa2ec083033e06944ce945507da10e40c983bb074e0c8c4d289b3054a09644d5536d86924db406a8122a8b710443ce9453894212644cc856928a54db601380250026006c07d936ca8a310444e0879d094212642b189bb0a7a47e2a17c411033e27044db881b286250bc0d681ab28aa26544cc80f728a2048a208c41128b3020c82e817122351046208899ca8a70204a298f8486c70b8c0958362a8af0b8c1b144118822515c4db88471399515e0cf8411287a26daa2ac083289b0c4c1878192a87b020ca1e4411833e1044901880f289a4fbc4ed544da89a2672a25c3d707ba28d48f08a4c88232024a26944b033e0204041899d27de06542b789db0eaa1e04a2a83dd0fce26544c181a9066e26144cc88e102d20dcc208545593b61e043aa819f010606542b7808101ee064c18783d507e6048c4d994510fce0b8c1bd8999130e25f4468836328a704f47de5451810603dc0c983d5032a15bc4ed943f0eaa1e043f388e1289f26144c1544da8960ffc0cf808102de0f6ca268809285a4ff40b4816506e6)) (q (ReplayFast.packedGroup 6 0x259444a84c7036d0db6052836d1fdd48860c59108a33f020c04e4fef9fda1eac7f347e9880e06ca1b6c0a506da3fbc3f451459ce20d64454937f02613fbe7f184b91ec612dc7f787a51fd93fbe0c5852b1fe244247f74fa38022007c142820486db451493f9293097212dc295836d014a1e743d28fa31bb24224845d08b0b7245fea5b87f30ac650ec2ca4fa3896e02943ce852b1b663fc47f785b9296e1fcc2b48563031e165494b81628fd351847f1436d9fc61fa41b68b751f460ac42038b6d087e211c2638b7086db15741b682b1050a131c5da5145a8c249fa8a1c52b296e4f5c2cc512582a61592884c5bd28f143a63fe8598a1cf00ec08e824900fd1c6638687190fb9433e3f986d6a1831cf43ee50b78f1e0da2796c4510e493ca601b80869e1304240374efb9ce239bc34448db92ee236a774c349087139c624494c09cdf4d744a24e3982360ca24a4c4872881245e08b8076916f0a145dc48b58082021a052c0a524fd226602b9366912f136c2a547ed86b20e723f4c9171f451bee4a5839d12ae23721b6c26f1fd9029605294b286bb045c07040a5929205bc25a80a5031648849529143128a25d443e8fe90106121c1ac8131028604fc94c938321cd0296041894902de52d425a8489014a4884912917f031e1a248928945128e252c4ba897712ae21f4449891b06ba3c247e3803706da04dc09e8087095e487a1aec4890d12252c4ab891b128e25dc4588893128a25d443e8e39096e489c25a92211f8e0db409e8139243e433c1ad92290b6610341ae436d9c7212dc91384b52442121c09780a3219e0db490f835b245216cc20681b286b71fcc1ad436d890e16bc2a4435b8a5612bc0ae85b90aca4a5c2ca40a5a8c225240b794b509120db41ad919d080e029409d914722961a242d9894712ee224c458835d836a01b416040a5880e1224052914722961a242d9894b03660d5e4ab8896814b122424380a5045b1fa434440a5880e12d425b8487255e39c473785b30366224c44c8977124a21fc46d88b7131e04c409783a1057e0b0440f835706ba028c052820f045a1fb494d86fa86db52d44a4816f06da101c774813b11693ba60418489228e3ba43448057128e026c4bb828711620afa45ac4070106122445a86891e5a015c04d8e79850e530c15f88a5182b25d4457491782763e2a45ac4870fd351fc4a2436da96a2524a4a8efb2212251402b8975114a530c9b3435b929239e43f9819106b61fa41b6813b029245021b6c407296a122445a8689253a0db460a88b1117f25dc48b48b5880e252c4ab88dd12360e7460a835922811fa64a4816f090e5254884919f128a050ca3f435b92923ca425b94b502de39e43f98191096a1224243835b0d1252548a3840702760db445888b512ee255c43f88db112e04bc1d081af0142028c178810921d2057401f80de86db451c15f82c1050e08bc95386e30dae19ec1b6835917c50d6e25787f30a5616e42ca8761031e05bc4a28947129625d44bb8957112622c446e90c1080e0afc160820f045a08bc1ad8137027605142b29297216d0d6e40481af073a0e84086810b05c60f7c37d896d13120d641ad9145216e1fa4371815d19691bee46588bf06161bec17b50c190fa1d84295818f02de121c8848359026a04c405181372182159494bc4e70a253ca6a5a8fed292225dc458808305621224344894512963e8c7c5897512ae101c09d88a511ba0b04a61822901363c9e008801f294539e625b9294929312e44a49080982b121ca644949896e52d4a5584b50912020c4a49221245248949138e3929261a24a5b894b243e255c48d8e7922fe16f460a4e79890e16bc2a4813d2249252604184b7296a52ac25a8f27294a25247948f2f1afe3cc42de87f3182b16642cd85310132017c28949499e4e020ca5a84b5091230544a492a5128a25d4452809d050e09841ac9142982b12dc25a94b529564a5c04182b109124ac49578e790fb61a244a3809d183225dc14386f90d921b2c4588635182a308415f82bd0422186c1ee87eb127f24fc94dc96d1311252625b84b5296a52ac7939297010616f494d8099013a018402f828712921fcca4fc5992543166c2988e758ec2144a739c35917cd252624484871cea4ab4739946b0d1207540e98945128e25240848137029e25d44bb896521d6452443e88b110de028c01880b9057e0dd4099529b9fda1224243868912963f9c7c589570286246c2638548a52f411c7f78ff1296e3fa2823c0832932004404c4f27897212dca5a94ab096a122424394bd29424a5c8238f2d29761a24a628f26a52f51848ce8407296a52ac2448487252e527c344894b12ae246c94d94c925414a6e24494b5080e527c34494c729521fcc2cc849f2535527e94e85af293d4a6e2038487128e252c4bb89571162246c15f82c1050e08bc36b86e3253653262d794aca953101ca5a84890b3e527c344894712ee224c45882c100da52a40db549fa96a527c94e54c7896e122424392ad253e1a24a62c5af029252e64a593570a914a5e8ce84b7296a52aca5e92970a565234257840701061224a5c87f10fe61fdc9568e730d12251c4a5897712ae22c446e82bf05820a1c114822f013e4aa4008801f0042018402f84a50652531417882fb0742051487554c5840e17cc33e54c389120a1ca60c35904c1) (q (ReplayFast.packedGroup 6 0x246c44b929a88cf0294259835b1f4a09bc2ae840705620a14233888f087e1f6c67987a50f564b1a447c16918aa220e4238c5c8d8724bc4474467856212cc25e8fa51ffa467c14282a304de1574203816908cd15760a48ff488cf31546178c59087206941a48c2286b70d6c67785c7014a12cc95c80a5097e12cc84680a51bba12cc233813b2299119e052835b0aba33bc158843f1bba101c29584af010212f425988830d86162460a8a0f190e320425284670d82321260ac4af010212cc2af92bd0f4a352c5778d3d094a119c3608d468d87101c29582b1087e12bc040948d182a283c64384a50d861b1433d859d013e017c289870f099a1f5c2b54c15880e305495e4ddd8966469a677c0a506b612ec25985b92569157625f84b30aba3d9260ac7a5293515762598ffb096612f42cf92af0b723e94203852b05621224137855d02de3ffc3d28689128e25dc4498a7d0fd1157621f919f0aba29f609d8f8c8abb020c441828519de29f462a86c50aba1292441d2d90dea1e94643855f1a950d6e05284bf096612241ad88832126412484b826f080e1e94344894b12ae23744b2813b2069259625984bf11570e741ac9034910712ec259848911064b3496591ab0f4a102413786891296255c46e8c15097612cc454c39d06b24542441c965056210fc2598883235a101c13484b3097a4b5429584af090e22a40b79155027622ac3ce8359073a04c499488d8915704ec25984bd25aa3a5474984af010215a4876815d24a643cc4a4888508ee249479c88ab29862262454c0810b324ac436586cf15ce1292441c52b12ca0204158843f096612241378ddd080e220c3448947129625dc4ab88931162237479d816f11524e0ca1d48a9896622a2709c4bd0966455c4a490f49153101c257808105622fbc37a943902ba32245078565094a1d1c33d87d6910712bc04084bd09661e743d285691d364b6474c813702ba43b487b915924ae11dc79e94a1113205bc1438949110639c44ab88a89bbb09bc2958965096612248d887a508121a244a3894b12ee255c45888dd221612cc25782bf050e1fb444c8137027e3bf42b290c309da11dc8c5496589663e947fd8407096612241378fff0f4a1a244a5895711ba3e3409d87ec86b7029425e84bf097612cc4b28e952596424c96a91ad296e101c0b7818f22aa04ec7fd84af06b6468c879879d129221f44ba88d904d21fb24b2c0a5097a12fc25d84b3091209bc4b28689128a25d443e929d1c2637748489095209214ac3f994b70b2a05bc081835b204a05144a490349c27384c9524f3b81025272709c48904de1a244a5895711ba251c4bb88b1112625144ba887d097a12cc2958e131e761fcca5b859502de063c3b0835b287350ec20382bf050e2264a1c543b8276051485c5439873a06bc1ac90b9021a3baa79dc407090e0afc14388991e760104958816f22ae04ec73d812f074206bc87a80a105e204240ae80dea563020404e4e13897a12cc70991af296e05bc0c7910b06b6430c09f8948a53b029494e92af897612cc7fb529d814a09bc24489650d1245fc4a2897510fa12cc24394b702de3e947c6813b28f94a6e2438f8d0276252409783a1035e3ddc05082f10212038a8bfc4bd09663ff24b2c0a5097a12fc25d84b30f3a4a6c257917f25361e7405289652549305609d915092cb12bc13784bd096614ac8d185690ac646bc09b815d080e43d48ab852b095e12f425982b1182a3cec73d847702de495402184eb09ca259260ad4a1113205bc1438949057e305443e529b8f3a029425e84bf097612cc94d929d22ff377484890950a5645fa94ec0a525361e7425e84b3253a4a9625d84b325694a768d192baa53712fc2598f650f3a12ec25992b5094e12f425982b11ffa3f4c8d286e308ea3fe28d2c7f323494a5e07b942aa453151c912c8bf1201474e4a38977120146964278849069610e40c882a30b32127c36b51a3a96e063c8d140a5814a48728d0c4a721d921b64bb886ca2970c7c21c50ed889643b42b1514789d6139487550ed89d61394798508ba96e1fcc2ca876128752596a4685970a2603ec07f819f291a165c2cc85130fe21fdc189831b020a1c9421c845113d212942eb802e90df25944375087a7c224aa475c87d12ea23aa7f7c217054d0da61758368814b029493f4e7b821a252444ac1af06db21f44ba8890814b02941b692930f564a321b6c4b509720db4052879d095e22540ab8e77210a39e602094989cef14ac8e94895912a51826ecc057006e01e244dc8df113522561b684af096e12e4052879d0a5622548438dd921121e948454895896e52d41b680a50f3a121c44a816f031e39dc3d291a1228e16cc09d87e9112625dc43f947c9cef14ac257808105623fbc8d1843f234a39dc73d914b080e04ec73c90ed02ba15ac50784ef09ce3cc687584a49cf3252443e8975115e224416081af045204240868e791e61468e29585b90fe6158c2ca91498ec250e2875c67b0cf21c927f7c52b095e4ac48d191490b72101c09d856902ba43ac4a4887d12ea22bc44882c1035e08a4084810d1e5e39e602b803700e92256052879d06da52d444a87a52525225644a94b7234a101c040914b1cf2027244ac4b7096a5284a5d852b095e4ac48d185b9080e15a42b1813702ba136c8759149021a028c01880bb10de) (ReplayFast.packedGroup 6 0x18443304e7180b60ca2706ce0d01c1384e04084af292d384633586bc9c1b007403a4dfb810212bc0ab8f289bbb129c040939680ff094c03ec07d002201fa6a3c7450fad121e24389618f561522464c30b0e0e25844644d3d890e4512105c24b0651080e10580170405026e04180610542026a677c7450fb9337e267853499bb14b43924cd3a1d61b4a643d46d0d1532160b48b6484ab09541944a7d94fa3e92640c8551109308e42790c110a121fe4bb887e982b101c8d34be197c2050c0a4910a97c346a409d914e941f00a407249ef9f3e3e1c09e8fca9307113c252496b8896012422e4965881a48da4a3d2150f46486a495c92b0286052c810492ba04e04fc81c492985d64c6a48dcadf15e6204457548f19236255c47848dda01a050c7c948bd8f26200a45cc7ab0d1122ae14288aa916b3374669881119bd22ae1378bb89153015c452c03900e9225e8a5811e86d70bac1f9836a911f020445a47ed8fda21f609d81491f211fb67d481431f051fae1f593f1087108ae24484870f5608aa289c7a725bd10165fa8bed10222fc2200c5b10a910d6e1fb89ee865f1c948758451094908b618882a6814b101c15f40a1802a00a4102404f814a12cc91580a5097e12cc027908c813b52dca58404f809e029425d84b3065e028404e818b22a239e40a192be8143013c19780a5097612cc2448487013a05bc0c592cb22a239e413492bf0f5608b204ec04f065e020c05284bd097612cc2449047294a0274143840504d20d6c28980a11e723bec775435b89124b2c95f835b22a1028605284b3009e0cbc25e840508020282289c7eb25861e9c28940a1814a12cc1348083065e013c04e8287208e122415f88b112ee251c05087eb0d11028613480a106b245523f5c7a50f561fac96344018106013c04c809d05460294259826900be018425e84bb0812100428947eb8106026402f85bd0fe64a849104401880210249b4828709121fac3f686888a27020c04c805f1d2a4b5c2de87f32442166c29885128fdb10241ff8945128e25d44bb88a511620af41178e711bf237f48ac9153065216f43f986e30ee621423f5c37b071a2ebc5f18bcf0d961b240f781fd17d22f845ce8bdf0eaa1fac31d8211127e185a202c083013a0a1c823848925aa4b148ab826f06b71eac77d432f809e029425d84b3065e062c7fb432f814a013c8bf84bb09660cbc1ef835b1fee3fec2dd852b296e52348748fff04d212243d28689129e10142dbc8df117115760e981cf069210ea202cdb504d2020c15882bf05820a1c114809f0022007c030805f06523e34142813f04020bec7bb435b88123fdc1ad83df9fea050c7c6432fa94a02942598ec5014a12cc7fd80a5009e0f7c197826901060ac4244840509661eac7fa44678266002c131432f896612ec7fb84b322fe16ec29594b7291a3fec13480830562122419784058d12251c4a5897712ae22c446e82bf05820a1c1148f27013d0cbe25980830f3a1e9474c832e87bf529405284b31d8a029425984bb1fee02948bf83df08120ffc02780a509663ffc2de87f3244214cc23387dd0e7a10144284467909e1016371847d1ff10f7e25d84b31fee1024259835ba96e3ffa197d1a108ee495a0d9c4cd0e49042e37181b2809f0294027810a845752e434441b38ee6212a085c4b32455013e05284bb096612241ad804f257e4b2c8d587ab029209bc20386891296255c46e88a8809f029402784b3257102862448287057e22c44538260809f119c1ad80a5097e12cc244826f009e101c050908f0f560524344894b12ae23744b240a189661574115816f080e09bc2598489090e02840d98689128e252c4bb8957112622c446e891b073a10142a5840707421cec1ce84b3057e0b040d78287016a226408587ed1dd5042e19783df041e0b8408582f7117a25f4464830b06b237ea0d9c40704de0ac4243879d0f4a1eac963914f080a04c443e8975115e22442db92c10dc646942cf81b28b6f0afc1608287045e226479a40a1880e09bc25e84b30912121c96291570f561a244a28947129625d44bb895710fa224c46e891b1c2604bc1d0854b007e028417884db01ca04240d7422b880e09bc25f84b309121574115908f0f561a244a5895711ba22aa2aec13b0292453a115d4a1080e09bc25e84b30912121c115840704de122496291570f561a244a5895711ba1fb2115c22b0d12251c4a5897712ae22c446e891b073a10142a485b10b6e167c2ae45b786b245622aec4070fe6166424f83591dd60afc1608287045e1b5c3719152880b0d648a7422b8f5608aa1cfc01f040908ae25992b281e3007c100404f84de0d6c05284b30912121c8d487ab0d1225144a3894b12ea25dc4ab887d10ba237448d804f02de442c0a1947c809f0294259835b235203c4027839d06b2442a078c1432215013e05284b3097a46bc20491b10fe610042028e1106b646a423384bb090e152c2a484db0b3e1664299804f0b6e24ac494896d130a25ac4c187eb197632d441a87dd19721c9c3b4404f8966442c2008405097e4124a508efd009e383470884bb090e059c01f8359073e03c409982f1045602840008f0901c9119e05284bf09663d9405284b31ff60294259835b1f4a15742038489090e09bc233816f02d23fd43d58689128a251c4a5897512ee255c43e889311ba)))) (q (q (ReplayFast.packedGroup 6 0x9ec0445521899a13da2fac5f50c0e1c924a4c04d12914a5e94b8076aa3f1814103551d8652046c454551b8cd61a1a12ac24104a94d6e336935aaa3313044664f0981323c249b3551786860c1aa8ac2a105460ca2a89c4e729a954460c7819106513c261fb8f08aa1f00ec02b9336aa1b02a4a85c50909b1235e0f6802e8e0f515c46b8706aa1305cc293812eaa0f017c0308328a9d712a4a75550584ea080a488d4d50949138e265850309c6242c488550386da06c2477c52102e223bc0975501823639c2a7fc01f040d2276463889d046953f628584d8a9f711349a854f986ae2192a7bc03b00ed53d60898328a9e7019c19454ef898653ba4a4c1711292024aa78c0a3017553be0bc8092a9db12b43e684ef0ad553ae30594a2a9d3182c98754e78686049a464c5fd1e710d8601b808686bf0d7c1b088c8a9cb12c4140808a910321bc44054e38e865322a70c4a90bfa4a72a6fc4c302fe025aa6ec0df0e9e03821b5c78f06d5536e0c594a4a9b3026ca1394a4a9af16fc2b454d58cee534e33a8724a9a308041028609060d4d2e25684a50ad219dc9a554cf99ba1c9433b84a4a99b112c25484a49d3712a474d53098ce61b7498454cb83c2187c2ec54c9868a1de274dc60b12d503a674d830681c703a400a80e293071f343dd8cdd13061c92a63c3f111d1528e33982752945531626f80baa8a300f4a2854c38f821c92a60c4ad297b1f1c35354bb8952182c94e4ec584ea3b12a5cc0490c161182a5ac3f50f2a201aa0ac5fb282952ce2e6862ca9630a2495054ab8132017c19454a9899a1442a51c6e10d554ed626293b4a93b4dfc248549b8ce61b7435554978a4e23f4443812e9d8b00ec370824505ae0b6c16e82991d8a4cae08e932aa92b143408354938dd652462ff86aaa91b12a430386af0e8e1182a3fc7470fb123ae4759440a8fb001c048546f8fe651baa3cc03f01cd514e02082730109514602e8076a74f1b8c88487f3274d512e3f98594a883028c0a0812ea8771e641b5543981fa040401748efa6fe2194049468189be00d4440932911de245422b86810a9523ae4758456a86f007403b54358c4211aaa17c05d005d508e3d18688a8334e6c236540f851250244318094a813229c336828911ea003c12f532585124c9496253fd821202ea9edd3db04bd4fc67388074a7b722b447e53c9848e0b729ddc4ab0086021a9dac04d26914e9e24f86d28c3b078430e539980c60a1c04f539783be00ba9c5c52102614e0e2748724a703011c23053738d12123c2a4536f8bf21834392536b8c524e7a22bc4df08ad4d963f9884ea6c7045411e4f29808a3ca29b0c9590d754d7e01e933180ba01e298dd3290a424c6c0975321a6521484099931b801a233298bc03b048a01d2452c11711494c3e253804709da1182985c29f26cd4c2631086d4a60f01340494ec59d8a01d2982c11102320ca230ec5f30c3a176296cc29f233d4b2e031809ea58b19b4961c28904c14ac614792a0a55f001404950b78cd60a3c35e4e7b850a2d92127c06328bd08f611e824f0651263e0318098930b129c94e497d81ee4e2a4bdc05726bd25de09c8e7a92eb0544a1b496d8e5e4f224b1c039286925763ab93fc92a302049b946178eae185a30cc7570c31186e3ab861a88af111c22b45038eb2140a49ac75926411da63a987688edb1d4c3b647678ea61d9a3b5c7530ed514163ac85048fcf1d543f347e58eaa1f92179c2e105e50bde17082f6925f0f5c98248e985d642da46bc8e911ad228e47488a290f723a443d48cb92da232a46fc96d126922b646f88ac910f237c443486991be21a247ac97711e9244e4978912921b24bc4864889925e222249bc95d126d24ce4be897a924b25f449948d192fa2342445c98511152486492898e919b25d446648fb92ea254247cc97512411c1e4b18706892323e424848f791ee124247ac8f5092123ce47d8490919b23cc248430b919a0c2a465c8cb06154a960418194a54312fc998529d807a117294dc75b28a1488604093b4a4371d7ca0c51af8ebe508a5a1c4d516850aae3ae82aaa34b0d3ca0751a388964e9a8c5c64d277545fe41893daa2af1d749b051458eb64daa885c75b26c543d63ad9380a1db1d6c9b750c18ebe4d92318c75f0c6111ae226846a813f020c04f47ff8eba1ffa615c33918550dc6175837086df0bac1b748078eba201a400c75d1001136622784d881170204045408d81020232042c08101091dee3ad877a8eef1d6c3bb47758eb61dd222dc44b08b520163ae8804815b0bbc056430785d20c1a317c75f0c5d42563af930e8c671d7c319462b8ebe18aa847c7392611411e3af930a8c5b1d7c3164471889a11c2236c44d08d9176622885d888b3112c22c44618896118222fc44b08bd026604180988113020404440878102021a81cc761260d143e3b0850e8a2f1d8428b45118ec2144228ac7610a293c9e2258f26a043112ca174fa5906a50227c1c3db28953cf632d93989e7702049c14f3988964c5a4abc6bd0b022554491c9571245089e31482269e530ca408c82fb01bd3c9e02484a709d618342304cdd8a5e3372784c2970651256649289588c0317c430087249dfb129c22ec44b08b93bee3f186bc9dd714ac2dd94529c1b045c7064ec5886239c274dc045040939c602c8e7085b7107c14e82da9d33) (q (ReplayFast.packedGroup 6 0x5a9c1ac888510aa098ab54c15504ee0212b53c359028604cab52c15501095a8e17f8200ad43054421783d2ad3f08e40ef8200ad3b029c08980e4ad370a2404a5699848a0b72b4bc6090bee1c924abc09926ce05bc1438956ad2b06f44c756938b425a4625a84c8ad1f10bc21586f6ad1b12dc25a9270ab1f1254ac7568b807a117ab44c34301b60492b43c2112d093ca60ef8f28ad0b172c30c568382ee4c1ab40c0630c4e11bab3fc4b7099126264c487e6a93717fc2588281293559f6102820303c20c0439244918cda09b41ac849111e64dfc42a8133001657321aac3550f3a0f42045c4b10506022ab3dc407058159e6290813d025d25860a485a50a362582b3bc26b0cda1324b3ad1d30d0d59ce02b9297294154ee28d88f910c21694a778179009654eab38c79d0d0959be0818510acdb17fc354566b80ee59a623680fb2855599e0c5898eaccb1f243545663884a598612182dc926b03cc49a565f86661da2a79c06529e55976255845aacb703dc2cb5659a1d218cab2bc04308c15956014801701c9283e0228a0f0411594e1189651a7a61daab27cc9908aa322ab26d2b92c8e497ab25c44d09495926031846cac8f12047a25645869210f2b21c0fb1ce9590618f830f024d58fe3b5892512d153fe00894feac7b4f1c17b563b894e1182b1cc04501ca58de0148206ac6b53fc03a563386ee2f42b18c17f260d58be2538458ac5b2dbc22a8b72ac572fdc22a8c04ac531cb43b456278b160fec4025625895e058404647538ea60cf407688ca81b30364064802eac474dbc22c561f97aa2fbc1ba8be299cb0e3c1ca83831a2d31566728ce718a20dd462a4ce799ca0de41bf8ce699db09d4acf4ce985d233b4b0f8ce9070e3142b10c6210daa0a940318ceb8a2211c2672cc5319ca0e2c675561f99da0e041bf8c6099db0bac1748ced19ca0e64629560b85d60ba4b05561da526497c23992b8ac3705641e75619ac3233cc674837519d95866b0c8ceb0702339ab0cc37b071a3392b0bd21104de4752b0ad61524fe120491f561588ee11ec92644e38ae6138a748ce9108e639b2b09c0f901ea00bab08c15309da011c073560f897202526c7cd8f08fe12146be4d8f9b1e39562408e54a8f30ba41779478abef3c4cafb8f14ac1b05643e58566ac17056421787cb079958260f78750ac0f1b7cacf56058bde3372b01c0ff005d58063138470abff1d7c3ae86daabfb013404855fb8f0256ac3d78933130d57e625c8096abef120c23e923c9e2711fc23c84851e2554be397952e930321644c055f5919e25e2af9c75f0eba1b4aaf8c06508dd57be02280deabdb04fc91555eb88f63d0aaf4d5e92bd611f479955eba4fe57a623c84851e49511e051813f29be4c9ca235551808a038c07082e92aa1579e23f8479247d5796af28cd90c8e3592af2c6490c863352af1c66b096e2332af0c03700ed577e02e846c8adb146c25a88f48acf159c24a856cabbb0fdc153547d84d60a2415f88b1115e229c430947d04bd576e08080f700ed576601b9522abaf058413b808aabab00f44bd54418a425102ae9c8f10a955746443891eab9f12c49c655cd8cda098a4a4c10d0272028c05d886b10c24ca44a455238962548aae5c201040a195c4af46b18e561d92354c6a9092e1ac2ae4c47308ee3ccaae3c6c92b8b088c31655c3805e519c10e83288f171e2c3c684a4ab830d4409347e587ca1f92adfc011003e0822adec2a30312467aaddc28b04c156e602e945eab6f112c25384a4ab6b12bc0ab8564ab673cf4667845ea1db2144427873d21d956c6397876aab5f0674ad6c06326cd56ae3c087e4ab53208c1fc86cb0555215e396810f10ae1da2ad3c80f07ba104aad2c70b0e1e161c288831f1005568e3638804ab430f1457653e390320ce43b493e30825567e33986acab3b1e24401555582fe149caaa8092ab3714ac2525575809255d2accc6e10da9565e3f986d8ab2b23344a2868892a301044a85593969616541fd8800ab232284460489f8462227c2f3558f893e1aaa44fc925113d563624f8564a89716e4a25558b807e0574046538389e24e0aac4c75b0cbd534e35886ab0f16534aac3d3f704055616123827505b9560e0c58098ab031f1c2df8569093e1a9a05fd481017d55fe33b867509d655f62728724aaf721a4484557982e2024aabbc7f30b3554163059504aaeb182c77e55738a4223d2a4bc0a3292d4b660c592d8aae3062c2cc556fa5b20a7ca13843104860b4aab6c861115d55ae2e6846eaad316e42b45567851221849ae93492acb001c12f5563889a3cc2ab0c6250651557e1a18122aabb176ca40555b83fa038aaacc26b009a4b14144885510ce0242aabc6730dad555643488fcaaa7092411c81f12aa3029c1945361a6c223caaa7d49d026555362ed8f38aa6319b447e8887115a54c2aa5c02f019608229adc26b26b5063e0c78098aa9321fc4539531aa6204ba2fac5330a6217d2aa3c94d11e5551633688ccaa87170c5c655418cda23d2a9fd4a107ee2262a9ec191294154ee2bf84ff08d954e6147809684bf19b4135825eaa6f0a24a9ac66d04bd54ce126820692f70174237897b08d954c6005825ea69313149a4552f86661d9aa96c293254154ae19182a6aa5315a42b287470f161c92a84c0a32a11549e3ca83f51001549649987acaa47) (ReplayFast.packedGroup 6 0x3e3c12d8fc9078627945418a7b14f20cdc0d5805302560f5c8058413145e1f2c47288e1200221dca2781410a7e043c53f80eb01de2a0498e84cd152614442b796f890570eac4158841075602047c7825b0026008c09f81431ef23a7c8004841875e264c0408f8f1f920f0c53c812b145e0344420900b10762a1a420c80929c6506a415c3ab01023e3c12d801300460ee49fb8fc901c2050c2ab9000875702047c780831ece126450283ab1012538c415813b02860d647d390011cee400c0bf8a491322070c51a482b87562024a718a05132602047c780831ece3f244158fa702e2210457493ef148921061da89a4905702047e48a0513263e3c4158991076a070c4c6482b87562024a718a4887570eac502899301023e3c8058a8b10822b2c7e489e1033e41521d5ca0501023e3c12d8a2920162b2c7e48a8b13c216fc8008141132a02047c78a29201616f480185bf200214840cf89b70102020c7b38f8f02fe3f2480589931b7236f419b84c30b3e275c4d29055075620ac4d989db07ae569c472887700a2043c077892693c302047c780831ece096c7d3813d02e24004ab492a5146e06a44f04a8b81023e3c8058acb1f92264c12d8991108a0ed42178a8f13ca2a2c53c8fa7067a1ca43c1813d0ed21ebc4998968959704ec0a18fa70b7e4002514c99301023e3c40494e3082e264454383b51f920d645654a0581023e3c25084990ad240040a081432dde3de24c9ca050102264c803826b1f76096c00d93171d8e265403689a0940b02044c99007140a07dc4eb8683138d2816b8083c513325c041e2970327ee02047bc8f8f04b604e47d381d701025c0c7bc8f8f0282400409c8fa71326401c33680831ece167c2dd8ff3200605fc29384b90992240447f88f510c200240494993ae0a5c0417c830113261dec3748778932702040418f6713263eec14497012e063de47c78b3f27ee0f143e487d3201640040a08a0d1442281440993d914512cfe040826709461264357860b1faa17fc50cd00508fe3fca4c9d70101025c0c7bc82671f1e020c7b396f52016538cb8286e120120a4c4c98b3f143204e40a08fa7200210acb7f4b3f8102402433780831ece0a4c2628ff329c6402c1db819915d2167c3f086bd12b2241c2644a19967e0b24502499381025c0413396f52e0a1b84804866f01063d9c14984c50dd64014a7197031ef23e3c34a83c50fa640040a085211326288450c863726c15c1604097012e063de41338f8f0946126435683c50fa628740a09000ae0302040418f672e023e3ab81c0811f1e020c7b382ff2e030a447e453e38e524f8ab7fcae923c2586aab4c4a109321f2cab456fd8f9615a2b7dc323055d5be63c387e6a7f705e48ae4b3fa7f6288259bcb3f166d33b63708ceca9934764a16c47f23f93aa63c385750fcd232e3a18ea880a7202440d881d151e2a2c3a494c880a3014402988caa2130fb421e49e9833e4a944f44eab868a0c1a754c3450ef53a7e2ab80e09c2b128c24c82750d590a4612d84a106b226cc8f093bd075e0d9c9b483f113b626dc4eb942d133a26ac3aa8291101e05fc1498ea91c2a3aac8848e9e8523265419b837b136647841b3936907e2276ca16899d1356203c076828905215bde3a780dd27a141564db89d7134a274c39483ab27c60f5c4d9497584b60cfc25084990ad225d40e783ed0102269482a843b0f8e0a1282ac2cf139926461d193bc84b726440408f8f04b6034c06d84a1093241547e48359028626cc80083af0ad55bd625184990dda1f2435656ef85fe3f2282ac2ff04b5264612d80d3133123de1f8936885e30bc4825817321350bc60bf81712369096e1a180811f1e096c1838fc90e160d641b789b284b75bd40408f8f1ef25bbc250849904b604dc0a0900105e239dc2b4900303824152178c0811ef23e3c12d814120020d0c1d793f70f96402c9a382f1136650744e682592b5226aa178c3c31349096eb7a96ef01023fcc25c8f7905e2096c3a495a113310bc61e0899884b702047c780a302120bc401280130036008c4d289911332275c0ac81c7075a40048e889b30a4214f412d88f710de02f2b7ac0811f1e5bbc1a181231f4e03dc0b8899cade71f4c35656f180120252b77c08101063d9ab76c1411f1d576e226844f2c8547464e289c1005d20b61a5882d23a1225e1a481c5112d4a5e1fb807700f2576c94b811b042e0ca2b75c0792bb60952b74c7410ba95b9e11182acadcb1fdc0c68598adc70c7c2884927924e15fab70c52106b25a9c64095baadbf0d3419456dd877610fab6dc0972db355b415f481f88121e9c40f56d780760be41248200adab00dcb5256d3857a0cd415f56d182c25aeab67c23b0c4a4e7a3e8c7d10e495b362988594ad97018c01756c985f2092c10041af827e05c4203810d035d58c62619630ad8f50d493a56c585125b0eb4d956d05795aee02096ba835f25dc0d794f9260d5b062d784c8ad7f010413e8088ad7b127436d56bb84fa0232b5cc14726650e76204839cab7719bcadd56b7907a075ab5ac3590cde4c82912d2250a915ace24e802ea48f491c93d96b1853e56b20bac05102ea024ab57d4dd09e60382ab7c09b2add0e7e008839ead5b007c221846e974319245d056ab8b9a18aa493c92710d2024a246c52102e204c21cec7a70739122e245800d091a))) (q (ReplayFast.packedGroup 6 0x3cae2299777273e3cacbc9d6152b923c8aacac66b2b291bee13787a50df61a22bc0d7810d195e4609e85469e573cacbc3939f1fe55e3e1518191013d5e3629096c12bc623fabc5c27d2d45082e11d820aa6375b0498d88feaf1311cc7f2539f88e61204bbb8f251e564e7cbc3c24d1bb14e7e23997771fc9188e311939eaf0b0bec100457f82e6149c2bf57838a4e52749f7578185825dfe52688b0aefb04ec248577b880e04ec1ac82bf026622ba686c40706b23432bbcc2ff02455dde795806308de189412795dcaeeb54a425255dd931e5774ad6576f85161aea79bc47f08e64a42795d76f1e565dcc94b8f3708ea120c7914f37a50a11dc79b57739ff211d47f14f2b890211fc2398f2b1fd64a5e02b803729424a5c44c576faede5cc4ba0576fae625dbab3ad6752d215dc6ba0976f89025db623f8f42aed71aecbb4c8fb115d5d9e47d8944aecb11fc80257638106015cbb0c03b28cd0a6e14d919f07da0b6246bc1ff11ad5d7e10193f705b95d7617482ed04115d6e12182fb0405063e02f818eaeb310ac1e95757892a127c3564f0980c6263c0c28f08aeab1d7c3b0806308e10a5e13a86eb0bfe091cac4820305d20a5aba9c4cd09e55d3e14d8189013d3cbe25b84b31e5d0a5eba78297053652acba8c43104a20b72ba7d367233e0b5c02f8189047d040614f97252b7a19cc37086d702020b6438e843710055d3613c87d30d5147262d085ad23915d2e3af8470ae93113402b80832e8f519c4bd574584f25bcaa67c4ad299d5d0e29388ccae834adc2418f32aa33146c3379518ae7f1bacb36573d84865c82b9dc4b709664a7ab9cc5210a364542b9bc52702e604c2b9ac2e905d60f42b99c4b721f503f607e80f72bdd4be62d485b325f15cc601d897aae5f015c48b56918b525a42b96c4b72d815cae24a9729893e1abab93c9012d255c960c5919eae4700640168200ae430be4101559986e20f2aa55d4272955040614f86732b324c2c36b82d705b2467c08083fb068e4c7ab8fc76102060ca2b8ec7c92b3956263af9588ae3712b43e981591ced3bee2608efaae33044c45457178fc6306ab70c0f70245160617f8202891312242c056af81fe5abab5ac1432d695556261955491df04f447748eb806a23aa992c26b2649502613594089b7b1cbc6de4a798e6229e2673c2692dc1104e40c841299cb33946735581895a560242bc33d10ad1a062478680ae1b09d4b8640b9806202e259fc333167d5a9e29096a6891b04f424643aba2160eaab72c5bd2dc9122e007848aabd711e4af5494980622522ac2c6eb2b09566614f9598a92b0194a4a549384ea524a962c26b2589115e01a845692db0b844b655a78962569ab4ec0392d3926461998990ad3f00ecb4f56f987c65be2b43c63b2d0d58362df960cabaf12bcaeb55b1866656c2ae0c0fb2b81257631d895cab1712bcac556d1895e5b42b7bc3b72ded20de41b929aacbb010cb2e56578956595aad0c7492b415c5607d91488c3b19e430e4b438ec22d0a8d2c73f23495c4e17182e52e2319bc1314bf5983e2fd440c8c20ade712b4b79570f88560b72997c03b265d03a60748202ae1b094c375803b0bfe081435487c7003e01ec94d8666ae17103415f570987d60ab2b83c70f0ef15c16126807ca867146c2bf46b580ba245a2c0c51b0b421ad4b4994330b01597e022965ead5f03ec28596aeae074c1406f5405a80a1b4a43bc03b10ed5c062e6864f208d5bfe29596f58b761592b51c0452d455bbe2d684c8acbf0bfc55693052bdd4d8e30291a2a44312ac4a842e78086488205cc2e705c2043405c423d847a01dc9b18078847b016c02c932b047a01f2ad3c2830111245e01c8916aad300ec99b5565a94a577444c554f8bfe0812a9dc3510ef14d1601e93449c1b00e4706552f91fe218448088a705125594b4d550989824d82a78c0c7005d15462a884a4a98f03fc23854b98a461ebe42d89790f5d506e2528f2d889e3cb29f7c1392a114f6614086aea79304e4a7853978e821dd2798c44b09ca153c798532d8892146c25d88cca63b162c4015185808e117288fc4c32a75441625494b8a0ab00f422d492782f2130c2d2851b124d40ae01f808c9d530a24996969a9d3f133428743b18762531a6dec0ef2cbe243c2834b3f93224f1ca974acb89620232560c3590cde553a556c44d00ce4e5a367c6cf09492a4e882817f23092a2e3c187ae93df1fb44f74a818ae624d253fc74f01b6545a53cc3910d061eb251ec4a1147a06fc2cc4a458e56191451bc33b0ecd28d619e962894630f8c7544a2f8946020c88f82a89453040c0ce410f81de043a502c97f27c21da211ac06d046927961f882a491cf1cd417a441386721ca41bd87830826239c3d649e1a6d20dbc187870b0ef5264e32e937a93231cbc179498d90720d2c9a3497581a6058a472c08320860d6481548e18e5e597a43bc245040921063c1945690570fe440243c38f021f9a1d7c3f10dad0eae012801329c64dec103426184c22b02148c17f14610986556838d15a104ce9ae932904c20974247800b0265014e029837301023e3c04182911ecd096e37793c880a7264c02980811f920f044d240539332264c0408f8f075620ac02983b927ee3f2409d81431f4e25d4800405390560eac0408f8f04b6014c09d81d71f4d014e1d789930102) (q (ReplayFast.packedGroup 6 0x4b4098800b091e098ac44d74d0141621e1888124ae9b090c11b8328a55f05c49579678ae1f056421582790fa60f4cba681f72e1d42b613a9886a10b42b4adc9084b10f1bac12385ff2ebe5cfac42c2d531070c44c41582982e260a2c41c30f055d620639e87d8af4700e4bd180e705de0ca2c3fc325055d5bd629581532de940d60b99034b0fb127c2b5587b896e42b2c3cc5310b3961ce1239872b0ef05c4b3c5875822e01f2c39c5ff306561c63e984ad0d5d61be38b84f2aa0300e403c950100f961b6c3282d705ba0fac2199644b0d7538c3bc873f040d61a61f786d6b0c70a64c31580385de600ac33c75f0eb61992c32c2e905da080212dc42d04b5618e14e8328b0c308fc16b550985d25422c2fc5b926c901860308622b0bb0d64ae6800b0259616e3f08405102620546045427931e0614a13573d84e25cf2b29c33b2ca5616695a8473251d615e95d84811e8d6156ae4845330a758547925851a56a12047a0584f8dca0b5a99dd33b1e91505e9db9416b09b6134c2784751e49613e7a1984d890611dc948584b89862332c24c7a32f8d611e13882d4aa2f1d34a8b5845848e610e01d9330b0830174238583f8e361f52c1ed4f30a1a11c2c1dc75d0db160e602e80748a8b146c2a240178052005c0735837891e1512c1ad4e3040d60ce1388580b0630174ab4582fa56e11d493f582d8eb61d74428582bb056075a9b5c29926d560ae07b81d2b0530d649c55827871a2eb2c12c47f2139608e95984df21dd60763778621303a57c4c0d823eb03b1bbcc0e5821a11a11cc84053a1822e4e82c0fd32b27e16076310945f0cca57c403387730652606e14e87f50db110063d184008eab1d543ab86b8b033012c237542780ae518c01d94db089a5d54bb19426817f002c0ec80beb02f5164be0581580ae4cba099c35902655cc6240847f08e63d0c75197312521604e02b946329b10ea61f483a911d14b460a98566a5134a24968580f881a06dac04c45103c200bac01c2e901c94a2623a9288af23058c2b357478c8a3292b52c4b73011542619f83289aff194c379497b88a6111c6bf897b30265a94b2697912576018cb33846f2b5a19ac3088287256a54248a656a5b006020c02b80372e8e25ec8f8897b1afe600c8a68037257237646fd84472d4a0934c078475256d604e4bd98132f22018ca2f9740b02735fcc01809b2b7a25ec02b8037294201dc08e81b906c251a474194aa91d7148447555098a4e5422c08c0412d496036031980cb01f48ac940804f2f316036237980bab5a088caee5807800e54d2c01c97b1fe55fe605484f2ab7716ec29590e8a8db0d64add53618d961b4432f497b9afe25ecbfc4f2f8cd64d824bdc041090211cca36980708a6111ca4c897b30063c947768f2f1e8e3d0403195ad08de149c33582870c224d82c01c08300ae245cc019747889a5d1ac01c447251e4a3494a913f21c61684bde8915300525eeb26961d1d4e25eaae8d8032ba25102c04c66b0d75601e239847f0902602401b9806b0133d0c1278f24b00f015ca508077023a06e41b0946929b225ec732546da9b6599c792468da8da1a32c02d37506e1215e0768856b007148426f81410a8d600617d80e29eab39d42ce4f2f896e12d479796671ea95a9613e96a4ab2b09bc2909594afff1d843ae859aaffb09bc3d5868caff707bc07157f99afe120423f84731d8e36fc6dd90051fca015c237898f0c4a06240c297f784aa4cac03e57f591ea254a3b8c32904161dc432f57f38f56050c2a442ab904e0aaaae1ca7f060e1d242b3542781061134ad6898f0312509cae182232fe32d0c23854638076518abf7c3eb08755fb61f582a6a9030764a4057eb881246c2bf4c4cd2072037ab9bc13b2e6e0db4735489582e622549f757e7828a02eabf2c10d21dd5f8e01495eeafc3211c21f57df84de56563d59594afbb0fbc40257dbaa822402bbbc66d04da5ddabecc5af23f11e5e3cb836eafaf18a423857d582765cde1ac9736a6e32d0c07380e106864dc2be9d50b0e495176ac597c304ce5172be8c1e10bb15f3e336826b0d115f0620397c0af9b0a2cbbd57af80825eba37dc4090df55f2e3108470af9309bc3d597c78cd61a229b9c26f0f5605249b957c58ff21e6abe1c4af02ba15aabe0c28b04d20afa4a0c94112dd5efe17d8206af3b046cbce43c18782081abdec5212bc554ae18f952aaf774d7412f57b987da0eec21c57b785162f1abdac52715815ece3f985b910a12cfe1c68b3eaf630ba41768206af5f09f4bd357ad8b5e4812bd5c96f2f5324dc2f3548fa91e0af2bd3c15b01095e9617482ed0e221c843078206af4700e408980a701c15e86124823906515e7e07b8328af3b0becaf740a584de0292735c1731cd55e6e48389592edd4f1e9e388e0af3314840a18490aefb1484bbe57978206065abcac5a928c955864b1956108dd5dee134977aaedf19bcbb7578580760924bc2539982de4e62bc9c029040139ae09d87e89b070644151c2a3259535fe73597932eaa35fc6c184771cc135fe24084731afd5e4e7358e830ec21d7c02b847108e63992bc8c4532f25531609e8033021a028ca62578784de22e2bbbc7a50d115d865a1802ea73f120c8fb534184d64d02795c5212f2139ae7958e7f090211fc2398d87273e36bcbc38e6aa73f015c041844d2ec1) (ReplayFast.packedGroup 6 0x4e241ab82b106320c5c4bd82a506ae0ac49c4897b062e0c345f58439090235dc6bd8d71080e623a5f5c04105d20bb413e820104120c6418683570562095c31a865b0cb20dcc1748c1712da2f525c3c4ab2d7e2e1a5a8c10d16a12f46133937c970f38ecb3c83571c2e0ac418b830d0872010c255871d0e220c6c1748407170e4df49dd8bd1305e1f742b0947908c22fac08f860503e62d645cf80b51ae608bc6f6588f85122f025c3c3571c2e101cb3c82b1062e0c3421c871d0e222e1c3ee982f85d60ba4c01cbd117b20e045f94b879bbe015c1ab8407062e0c3418d82eb05d251e40c9812327762f445ec8b8716b20e040d28bf30abe2fb2bd3d56d01495d861c6837b1a3559e602182811b1d51e627694789cc7123c2a548918e421c4417682e904e601049108e3f0c1e08221abce291cc6385c1ab88909bd702046f54ddf8102112c0219466912322446ef4e3f84e60104c174dff84e65c425c1c27702cd22466ff988f1b760c5c18d819302e212e444880a3170659e49bf89052d8137ae01b942e970704e405781711706362c5b0816704ee5c425c1c9490902136cb2e8e50912302040b884b90e3a1c4417682eb05d20bbc4488037133e2e145c1802f0096024c43088ff1d3a37acbd387dd31a238fa74ec4b92d8122464488deb31aa35ca448c171097200fc74e8d8b0b5e04f42909761112224540d885470212136cc014e9d9d3a635625c8171260e634e43088ff2d8163461c08b92b11f0c5c18d81931b76575cc47817105d62e12c65c8ff2cfd0d5e1ab8dbab11f0d6471d576190c24ca49575735b11e39326c7c2ed05d2182c10448c984ea5c421abce631c2e38a4aec98c92bb2361c13d84851b1e0d5c6ea88c91bc50d5e2d784b92e6a630c983886310ca21fc1ab96b91bce00fc565815b1be638cc1ac848c9b1f12146c797359e7217f47514d8fabb209ec6c78e510dd65cd4ac59760b18705c46f9582f848e6192a8fc2ed05d2547ab88c245305d398e71498cb0896020c17682ef1cc6018cb8858b3895262ca731d8c308f6398ac67d8c91c99632ec658e28b19b12b4a7d58cb9c9a543cc64c4811b0d631e2578950b18b11ec72258c3aa1e361aa17c2ed05de1134a17547982ba51e2c51c05731453226644838118e563065b58b6906ea2db2c5fc12701bd62f61418acab177028c477573582c21f4c1419734aedb03841a180e6a9a709e412385ff2e7e0f1410154cf895a534c3e686a88bf717eca675761848e09d42ff973f0406199c3e68eaa984f096c6138fe49e2b121496e4f0f9e1e5db478b4f0f89023c52616c063089a020cb2496ad2ec1309e7f98c271e1e40840318c2d08de184425b866b2cfe241c4ac96a5050e4b2c0b78f8f20024c6e09e931ab16b0024af158a988662142b17c0632eaa08dc121962eace30524c54562faa2202629ccc7b91de7214c42787730fee0ca2613c25b1fca543c7638f791fe63c3c6139398985b16bc8004c27aa1e0484c5b8063021a5d54b24846f0a1a18946138ef302723e3a613c5b31b76402c3778c2d0866309a779d67f1212226c0868ef2a7333c3c7f9810d00c619acb24846f0c2262d4b3f93991202241c09b8147149a2564b5282872596040c28884d3099a4004253856b2ce258bac5ac5a920054e66b3f89071212226c4ac81b127325a9278ecf1d2569629ea54856aaefb174c3165711809200baa91c5110206263a616c6ef032208fca914c27985a069c61355c9a58e1694966552386521dcc30286669e9f181477e4f1d8b4a4aca779cef303613c56242925c9e1f62d47f984811fa93bce0b7898e84b7543c12d8eff08f6096c8d34ac1890a46da12dc25b097a1124a878f1d2b923cec01f97a71e2a4eec9be813704ce2b0425e84491e7e3c2cbbe8eec958300fca91950f0cde3cec7a797a71e1e3bcc290835911fa2b04456800b2e21572678e98b49e2b3c74ae48f14ac0b17ecb0258338c661982ae4d50f1e4311cc78b4f159e3a543cae48f148c6318c4b55844304093c7678e922108f63c7412d803f2a465e9c79d8477097a1124927922b24a65df48974f1d88f63fca78dc2470c0a60ca789c03f2f4d3be6c3282471b8d1006239847b1e2d096e78d825b2442629ca87840108e63be2200c47b314d096e78d9221314e543c12d847b08e63c4a12dcf1b12a212bca298137244209cc9c498a70892543c23d84731e323c740b38ee73176096c290891508023c82c5dcf192f7a3b9ac5cc4db2cb9629e78d9221314d570e1a195c29e373c6c7f955c9aa1e572277ec0491df962de24290049e3711ecc5a4f1388c63c4c78d56718bb659c2c5ad50f1d8d62ce2fe8458b163148409e8400b15f1eac91b58ad80160992a4ed49d288162ae19d8230b1531eac2a658a7aa1e572492658a5a712497ac51c44b007a519ac50c71b0fad627e07d8514af071124bc1589da3a6546abd3c2772f4d626e136985cb133320409652a988e611fc95452cf88fe11d473052a7a54e4b3c23a9286a54f11cc23f92a69b3b36746cd8328b05f00ecc325773aee611cc23f8fea9e6f3cdcc1758978b5e16847d558959f9a04ec7d6571982ca0f4aa8ed7192a391f462c485108f7f1efc3e852f98b5e4be2c49c5b1257d4ec638993b0b123137c871588f88e6398ac46c4e701520382892c4ad2249622e22180e88263))))) (q (q (q (ReplayFast.packedGroup 6 0x3a72007c8a72a820a2c007825eb29b05e4a9c56df80ae026c03b807931ca03e4b6f522388e6488a3b6cb770eda2dcc39587688edb2ddc3b6994cb29f085401745d18ba200ba3b6cb7703ee2d8c3b6864916ed65364708b688f231e443ff594b888e5462ac6c21705594d460419350a7f73f142398fc6a06f125cac642f185e244349fd9036b0bb21fc453985ca71f4e3cb2e591da42e639e1ac91369a8713c4b2b4d259a4a0dd46a158cb86b2441a889d23306b2444a386c71f0e1a13ca821c0f719af162c0cb4cd5a086335431b8cd6a087191431f8d6295272a4c821589d87ae0f645df57e7b09a4972640d23706b245ba141c15b050524460bf8289190117d622585f51221506e233891e8d1f1eec34787cd283557d60c3818d2f41578e0238e32a717578cc65502b87da10ea68ed89d2cfd345e87598e6850712c4141902a99034e2c640825c99fb165c2cd8533324133e6afa94568f67083c15982308f63085cc8e46fd8f621bf43d944198da2430220ac41906121052289c51324661e8c91645138f4a144a67bccf706fa0e5c1ca8c7c99ef33dc635839b1a3933de1c2838318e1330e1cb83851a2d330608697e6997f32fc67b8cc10af633f265fccf9197e15c46614cf98ae615d467c594986ee0e441c48d1cb28f0c441918126a9df53bcabd9690b28b12ac1b056f5894e5bd2ca1c03d3071540e0b99502b233204cc8c54d7895a535a6c7c0491b1d018611d80608c4708ec3115795833e5e528e4c5af2391598e13896629e135d54784441387ae104a85bc4c5216d64e62dd9938b1d317dcc7458fb869663eaa8fc0492a3d22469c48890aa1b14c4a8655d59c165752addc18d2b75649e3a09752ae7f09d4b9f4f318206649a707c3571c1d3a4e72c8e9292af13044ab45558aaa3cc2b2fc1512cbd0d7e171835ea87b53cca1e567daf6259f2b39c0372ce5552e022954aaa53127ca94540f84d6503aca0c791094964fe45782bcb27b00f4302824d08be080c53f9476b2771d2c27b58d38966634c95859398a5656d2c9bc573245d64d62618861119a0024a77543780fa50dc0f780deab7b026cade94aaaa074fbc2d48139021a540aab0c05d2ac164ce0b7817f0b3248ba169c29d083e0b4aa0cc05d049a1814a3b94192d153a8e75198d0b2630174997592fa71251e2957c901255e23fa2fdc7f5109d17be2f785fab1d3078431398e8b0c3053ca29429ba616017c14f86e505366182c96d405054964ae38f870d09ed54e62629538b25357c4a5459278b1252a2c57c7a3315d50de00a9436a1cf439c126934330d6199ac92c91d129a5f3ac91d4e301bd0f061e08204b2431b2c1fc8800b0df005400e807899cb61bc67297a0858f0b1c7f7591f87d60fdc0ea4d6997ea35a4c908813323d64864058d4ab23f20646b6591d87ee5c7ac8dc80d1a81646640588111a85645e22a925cb22b0c6c3918510b2270b141a397eeb22312fcb6142bb85120aecb4d54d78f8e535ac87c5db2cad6436b2b82e70d4615aac85c2832c494abe43f8861255d642602e846f2e0201e2c83d459057d5bd627696f4b20b056c9c653658b7a4d92c81c9a711996406040965d228f451cc7353738b5e5b0448088bf149a4dcab03c7c92c0d5c2e135828928465dfcb8558ff80ae027aa90c7412a4163f617a814d1112230ac7dc8430cae1ddac7cc34b0e7e21143bc4b3f90322cfac7bc2f32b2208cac7ac657221561be384986e99cb1c8c38884f298e732d465888111935315662a8ce518e631ac1bb8c6c98e70e241be8c72b1e7169c96d58f1808a0bfc10440f981ee03e404c4f879f963dc40a08f86b1d763ac97185a1257963be4058bf2b1db616c60658eb8b46169c95952dba5ce4ad42d692dab1d319d42ec58878646621a845c52b2115639e22584a72b3563969b383f701313eb67d6900f028e3df2b1ac03b2c69638e2c184a4b1c3182c0248204b1bf12b43e39606b1bb053c1b0580f8b62603a07fc4d501fe02b2c6dc7410ef1119e44388ad08cd636624b849507de0fa43cd58d78092091ca8f58d180c611bac64c87f025d630e01f8f3b029e5ee2c51c4ab2721623e4ac8ea38c225dba72cce591d463932bdcc7110e460ba417784f301cd4d3e01c934eadb709d412385ff04055b2e3bc865eacf30bb41748045040d55b62589390aa5b55eca964ea39d466322a99d3891b75022e0aa808aaa5f020c17682ef089a5b2a751c03b1d453a9e33984ad2b353a8e753952f08fe3a8aa97c2ed05d217fca995479aa1e25ea72cce9b1d4d38de4d989af06ea26da6c7c319061a363c71b827504ad38ce2548e329c6f0bb4174860b040d38ce2fe845c9b8f12146e34e0b8106628a704c1a70991372e1358dca9bef12e4a9784c89bdb0a245e34d0d8b2611b25f5c27f2de50aeeab682ba970f0134b4d43579b762fac6f58b8706ae38242398e0a86af4e241ab82b1170e2fac6f68deb062e0c3470b84391a1a12cc2398e591c66375413784070512630cb6d4d0d85620c6418b82a505d6375c71b82891a1a37da70bc0370e421c4417682e904fa0824100824d0c1d37b601b8081061a0bac174805728d2519c1b08089136a26c4a5097b913720dd49c4897b2d7e38ca6bbc03701112f062038bc097d70d5c1588317061a2fac21c8b8705d635dc7048e33080e2f641ac8df29aef) (ReplayFast.packedGroup 6 0x336457680e91d76539c21b94e318853aee16882c9059e0ac4ab4839f31f6310a721cb7f07062e126e4cbb507062f72621cdc91c863aec7608c4317660e0c5ed4ec197760e0c5f24ebb977e0e0c5d54e43972e0e0c5ce4e07841e594a6e4cb6316de2d9c5bb8c43841e62ac19d872d2ca103a6074834319b20c1c06b842115da514c16886312456310c3028fc527f612049988ec09887514c7e640e98686336421082cf05a218c407481df2686372462195089b931d6c3af86631c853366210874d060a0b441678343073e55a40924cad892e61f2649cb6516d60e145bc4c7598ae31d41c28c92988b31145f38383177931161cd8387175d24d62bd8934944b3c3c38a9250900308fc33347159e1e5d02210c4210e9a1d0c31893bd14fe0d0c18291a3188a336498a94530e2a072c512471588421c243a1874d060a0ba41a193bd19b2311453f86311f5a107cba6871530de049238ac2e9068629fc9de863108421c243a487430e9a0c146228cd91f5a107ca84974d086e4c54a2991a30e16381cab488011d760b0c354871518e637247ed47158e2a32b275dd56905ae07ec933480190020a6416b81fb1d75381e1a193bd08421c243a683050e864c5453f8631188a33647d6841f2a1210dc008805b0442381a7d6d31528a6468c512c11f1f5a543c5128c309b93440c91b9301329e4bea622ca7f234618c49de834319b24c54ae194530396047ca878a25247230c2210c34308420c1c21b94e315da045c20f80c701ae18c453f8c45220a3364a2991671b9131161a18421060e10dca718cd915da514c20f80c701ae18c48c9926905860b146228dc99b925422622c1df04420814c048c4511ad49a6210843706860c1ca718cd915da072c08b841f018e035c3188a7f1c0f381c75dd26732f1381e66c92672a123aec7598e071c86050c6395267846e2ab416b97e703fa117a8c9c34308420c1c21b94e319b2072c08b841f018e035c3188a7f25a240843eb93b122cf2ab4bf34421868610840934cd9848e199c33281fd24d132be6068bfd0af62e3238acecb09023fe2210c343060e32bc81093bd15da18c453f950f28a6289421092390e2a07f4618d62d226e485c8c9907b31ce30c238ac343060e32bc5768a7f0842459c810824519b20d0c1228307018e035c307871530120b5c110986c88430d0c933824508421994934cd6505ad499e3bc898d108a159a210c24530ce0ba40fe95010cce10843bc5167868632bc8b38126a47362547ca516784ea543c12282d72ad20fac110964531be0aba66cd34310ed32be1a1830701ae29fc657964507d665bc8b38cd904ea0b5a888c5ff0ccd3366576964528a665c48888cd8a2cf117c0fe82d6a2232bb4b228343060e514ccb8996f063a0c8406b8a7f30da07f4b164d67a2220e1463d8c651ace30fa888cc3d189e317c6b3c20f32b933663ed8fe11966251e66c8947246533663d387a524d1328e6519187225604f491c4ca3994644440a191be995f0d0c6578245024d32be3188caf30ce3a92657c34305d21084183950129cd30c60b88c30995b44dc9338143242d328e0a4813b22cd18c631a88cb0c61325e50f8c47043e19046564c458896183a568cd6719b12a3e556862c944b0fb40c9487990f22a3c5688383144930463b097ff174330cc7504631995e65ac3188ba08f0f18f43248c448c631e1c31a85cd182255a43188c43883e5902318c6350f0e1734608875f06861d3418380c703fe07b4cba82cf00a6235ccb2844b0c621b843074c118ebe0894a84862f083e0174b204ba18c7a2e825efc4d90f361c923c3d3bd32e665d41678caf32d6658453f82e9073e65dc06b80d3040a514c0ef997918221e1c0e588472c8a55a4b204787980a2f7c40886350f0e325c6218c67191a0cec31f872d0ed2328c4b38443289e1acc3f24c97859e325c91b8383176d325e21b8433107a159c64b59798eba0fbca845977868604941a183070e1265d4167887703be542420f8122b2eb65cccb582d732c207f46075973995e65ac1648d651acf2e8c609c63f182535961f5875f04465422657ccaf0592305a66ccd670c823362657d3bd17ca35946578bbab2e3107c4f74caf84b22f22624cc490c8232ba6b2d96103fa0b3c6b2596b83ee0b44607996186860ba4cb582d132e2107c98f9960b2e365accb7c24529cd3ebe06993149f2f3e5c09d8faeb2db09b47e248c5918a3db40a18f7a918b04fc462596b8c8e190c5d25969860e1c3c0565967901648da6b1d9611ac618f46b259618c72190c6b3522d8b5a48b263fcc7718f6204463f4ca9995231e41c28c5a843f087ccb0530d889a57a266accd5261a3592cb2c34305d21134a7994f0b2c7150c2a08af6b2c30894a78595f8a8615045fb595db1561ca49e98764992f367c6e181491b4d30ee1f48368986730cc61d8c950af6328261dc5750ae6325a619cc35186615c461d595b8a7e48b2cacd95716e214f45b7595796f22fec29f8c0ab2ab2fe45d18b8f17fe305c079833b27c9653e3d5814b09be324aa78c0d729e156ae10c994eaa4b1e0c1f195ab130e09aca9259538f0e513c14587e4b21b1b2c15357c38cf612929c7c4ab271d351e295844b095e02040ae930f09da64342b297c30b721e2c6a34927809a249aca8c77522161cf43534e9d897205c4049886111fe)) (q (ReplayFast.packedGroup 6 0x2d921eac5db14fe473c1ea8c3d18c2315c6318c53189e317c3c1880b246e654c4bc9323110530f661f86a9187a30ba61fd1cf04d648ca61ec6e91f9930be91b876596f22dec4058b7687ab473c2ed83430e862d9413592330d52210c3bc438597be25d40348ba132f203a49de8385239e0f543a18c2f31f61d9462e4c2f98f2319c12c8c5a87ab473c53f8b7303ee0f543b2c26b246617fc7e643d598c2315c6318c53189e317c61e87331016654c4b38a36870b2f7c4ba8069182265e49de8a7f068632a463a874d060e0f540e5842325a231dca7183851c7a3eb480543d5a77a07dc53f806917be25d463a80e9087e0f544228c7714fe159c5bc853d20010f56074843f14fe4ef40348bdf12ea31d460883ed07aa2e84cbc8c4d0ec90e1663d8cb7070a317a3b2c80918ca1d946178cb71896381c6304c2f9012359c61f8c2f18c615d4441c88318b130fe1c282b3187d31966328c69070a313a3b2ceb50eca31941c28c68989b1cb43998cb68ecb3ad43b28c7b070a32da3b2c7651c0e259c61f8c4d289e5be275acc6118c6317c1e193dd0ec925d60e2897497bf3ebc5ef4eafa7a60cec10782329c0f0acc7034bdf97be3abc0e58f3b2b853abe5ef8f3b2abd390e19d962897bf2f7cad094e50fb620f403495a116e92f7e034997901d22f7c21f81c514fe2dbc21f81c503962de4a718b711c7b14f49718de1902e203465c4bdf80d20ba4608832128d637346f095cf01ae29fc5ef808503fa58b45bc925924be1eac9094e2da4563c1c23d92109873327c61c8575197531de63b9103193d31263238c468f0f1e1c6244e0196c619243238ca69bc30d0c1748c11064251ac0914dcd81a6059a6e4d23304d23f0a6e2c5a50b4245ca6d1c1cb2fc1338e5b88b610aea2dea651c76518434f74b7c4421993a32643228c4080d329fc0749979174201a40e5843f108e20fc2108c21026e01040424c2194fe03a4cbc8ba100d2072c21f8847107e10846088c2103fa03a403481cb087e211c4228ca2984304dc25783612c81108609b89ef195a1b5c61094c103fa12b43564069826e2e84cbc80e914fe108421f806913de159c81b87c7107a1b5c610c2851842368c1368dc51f32338c7c24dc584da04ec7ce8ce31f61368e8e7826b1f9e338e1458ce299b31264250856498433e5c919406999b2035c210808100d21134a73805d184253c26b2d7952365308609b81e901092f7eb2b81fd05cd01a609b8a7f1aca159c60883ed19b203a42108ba132f201a444c8c2103fa368cb2b8bdf1b19368e09b95ce9843035c0424bdf826e29fc2b381fd172a4e34b158b8b313e30843c6946517c118c618280c701ae0ba4a78980909361274aed8bde80d304dc53f8d650ace020466c80d7084203a46d18493096212ac6c6897b00d218c40424da3826e4e326c6cda31b1a463c09d91329b474854891813d22f9359666c8f3b01d2108421f883d1072359466c4d8d8292050c8834d65826e035c04281fd194707bcaf2866719453366210955e997f001c9ed4c21a39e460c917906b246648ac5c0c5a91bed14fe2d08df6884330441f68ba132f203a453f84230a7e4fdc5ca81372b8610848c988c529ca01040438085092607a48cf802f00962e025cac13732be655a5c0cb8b17022e5465f8c21125641aa65fd5ed229d30865c58c2122d245948b585a71bed30865c58495027e48dc91799330b4e2e325cad0bd21e243f481391010a4e12e4a074b81a39e432c09f911c8bb348ac0a58143217114fe9de80e932f22e84608832107da108c2ec94e314fe2e0451e859b2bb62e2c5ca853f184232bc3c593c2995f04dc5f399570256456a610c54118420e1c5f2881725c530862a092372252205c0958be4972b538c5ee8c09181a166429993c318160e1ccb34b8b892a16625c0c137170248bc46e95cf0fb6459c5ee838718152e063c690390e1e1c6c3ec8b8117ba2fdc5c68c0b0256150c5c4c38722512e0629f857517d230840958387224d14fe5c48b91172a14fc40892e28f1b32bc3c68b950ae22e2a46ec8dd245d176609b8a7f05d23cec2b38749297e17640f481e119ba44943eb871b20722e046578dc9245d2e065c08c03a46e48bc2d3922a9703300c72145d9826e29fca5f8567233e1d2479d81171702176489282850fae390c38d8dc92072300e801878d8ae615d460145d9868604dc53f85670e92310c81b8f3b29c60ba425084950f1a14b466e94f12c461f5cb4b85d900d2187c31382570dee579438a8fda9703473c8cf922f20d2449c0bf8289170130461a180e9087254243848307022e06fc0e281cb087665e453f8c111c7a1c241838e012ffe050c6b28cbf19b249a47168d8d2b9e37841ac8eb502fe556265fc7611e76159c3e38dcd1b460a141378cbe9acb371479d8eae974365e40748a7f06860fac6b297ef087254240e581bf038a1d8438497ff060e0a941539267174249a666c98a32b9e25ec71a8e53028637d2933c567206e20f4369525181320a9291cc3ed032d08861f582212a11464e1a180c732d1459ec7592daa2070e1462c4fad902232ea7c3c80b19413b0603397d69d77014c0174da783be081266cc3250642370c6ce81431b4d310e249849b0ac923164628f868c6307a4a784421810223147e540e980a618c415893bd14fe108416782c905a2) (q (ReplayFast.packedGroup 6 0x4f147b7453d828e04f47b640d780d20edc1dc81cb0a7a01a421580d70612286cc08826b1f79286e03481bf06120ed41db83a314362ebc5b28b7f02563e4250dd3bb1435035e18480d700d2557c0e583b70772604429e9010944300dc042490b87da0facc7f4631848a18c2382c96f12d224dc48585eb0e0a138250dcbb7175e2d945d98b7f08aa04ac899497180d20d0c4b84a0b80d20d0cbbc4a0589465aca4bfc4a1093600ba4bcc2ff00d125d629680ac86130d0c034830912e3072cbbc492d806e5892184c069076e0ee42b3968900d20ed401d83090b6b08e46d3430980d20edc1dc83a305d265e418481bf083a4cac2178225affe0892184c069076e0ee4496856681af0ba41a1806907720e8c1db83b501ae65e418485b52ef124b61a180db0245220e0b995d08e6705fcae8463180760e7c03c45b5839606fc20e932b085e049c112430981ae65e403483b9076a0edc1d194e7039606fc20e842f024e5424112c75b0ec21e347018eb70612089229ecb9532b1138e29e92fa870b40540a08f8086130c241c2812b16e2205c5bc438597ce205c5ee4309971a205c5c9422596ee2f940958b90843f16bc97a42198932128c35742159ef25bb480040e98926127435740d780d20ed407480d71b4d07d62548460824f2e2cb94859881af0d0c06b803b024903a611c806900e30d0c17f812480d303a41a18069063a10e40e581bf038a01c409381f5047204920faca7f0ace085410c80af01ae031c0fa821f172a3aec249938d2001087e02995ab2bb628444fe8a27142e284c626853d01e6138a0fac23b1195049e0348071042a08641a180e9063a10e40e281bf039610ec19293bd14fe4fdc4138839047208ec0fa80c7024e014ccb295ab18664c341c24127863a10e40df81c50396049c039c44d08964c34bf34071868603a40348a7f05d201c403993f701ae031c18e8439037e07140ef843b107a20e441381cb064a274409394f3044a087ca4f989f15a2655210fc56f313e1e32093d1d1005e020451e89db19b226742ba88dc80e701c41a180e900d20c7421c81c5037e072c21d93bd14fe159c0398843043e2e545f18387225204ac5c74073a77a01cc0938be7277a2f9403893bd173a0d0c0748069063a10e40e593bd17ba4ef4074834300d20c7421d8439033e06fc2a18b851012390c4b8892d0b6a15d41a180e900d20c7421d93bd17d220c45f1412780e60d0c0748069063a10e4038843b101206fc10f85430e660e1c3c1812712fe25e49f088cf06c60c24074834300d20c7421c81bf17210d8e1f083628613390cb14830928ae04ac5be421f868603a4034831d087206fc5c98071277a03a41a18069063a10e40e281cb14fe159c657407394fe2fec1a180e900d20c7421c81c5039629fc2b38bf700e20d0c0748069063a10e40df93bd14fe15040398cc51a6a04ac5c4407380e215041a180e900d20c7421d8809087206fc9de8a7f0e5201cc19d86310c8a18fc10f8a05024d087e53f8343158a2b0c6988d330e9a087c18347878aea0f9c1e14631901215043948a3712d224cc5ed8127870e2a2a039ccbd19920f8409583870f0633e45454071868603a4034831d0872071453f8b6f068603a4034831d087207140e5812700e601c421d81bf277a18c44188b748e6f421c2da463196e22ddc3ce8c4d0e6d049e039807101d201a49de8126870b282c5088a2b142e288c3968c3c824f0d0c18e8439037e10ec0e281cb14fe2de44138b71110630c2039c34301d201a418e843b087207144218b7480e318d44658071068603a4034831d0872071470040718c6a0d0c0748069063a10ec21c81c5064a4ef453f874d03da0c1c4658053192e20c441e8631044a1e1a034c1270c6a232c034919317be25d409380e9070a18d49c9807300e207dc0f283d50c86288c510802e87ab286c4e3802e870b049c5ef897500d22ddc3248b62824f0d0c093874907aa0e145ef897500d229fc441cb6f0e5a2dda1eac8390ef10e16074812707aa0e145ef897500d230441f69979277a2dc439bcce317422daa1eac1cb107e10fa1c2c06917be25d45bb412794fe4ef4cbc8c1107da01a45ef8975070a07f41ea8883024e31e461b8cab191a329c64c8575189a30f2093c88307aa2f7c4ba806918220fb4cbc93bd14fe1cdc0938c7f1872312e6f08f8719391cde3958737192130c65b58ce316ee2e8661e8b7a824f220c9de9979174230440348bdf070a0f5407481271862312a61ccc391975312e5ef8c110686048c211900a987330e464f8c3d196d049e5ef897514fe159c0348c110686049c211995925c530c653f832103d2014c318811700ba10fc42481ef12ea07f41f68c331862166c97286e9050930c61f68a7f2c86627c38f84d3171663fc87493810c66198c6184c338ade627c619488387aa0d0c1c281fd17be25d40348c1107da0c84cbc8a7f05d21d0c0fd81ef0ef251ac42188cb024e4cc4625989f1866220a625c3ed0b36590c38f84d32cb21982441d1a330b2496a1eacbdf12ea01a40748da316e90e165ef897500d22e84cbc80e9277a0e142ed83d518ca220c6278da30d52312c62e86831f85313e53f8c7518ca159c63b8c4b0a7a3ef2625cc7d04b23182441d3bd174201a45ef897501d265e41c283d504d2220a61ec8111945220e0348bdf12ea) (ReplayFast.packedGroup 6 0x14cc2ca43e78af60f9c49a83c31226262a63bc827077210ea63ac7431d5531a6395876a820b0414b014c67877220e421d4c63876623a262fc79127fe1ab262dc4b72ddd090626d990e80b7090402d80592fed090603b807904824caa627c4b9096e3daa61cc55709e523f633784bd11f9304e18c8317061a0c6c6ce813d1b812fee33584c511f92f9e29e8b7497bf091c1014bdb9cb239fa38ec71d1c512f366da8deb1cbd25c63368611096e1aea4a4c7f3184522469108dba8e4762e44a442ef83860262176c72305da22447188bcd1c5e0bbc133826d1b42473c02089710cb26192448c72317b60bb6a998bdf11220bbc13382ed05d22fec32c8be704112fee177826705da0ba41008be78082372a448c72305de099c18c830d04ae22425efcbcd05de099c01d9865049a2f7c1358eb897bf2f3433f8e591d1d2f6e33f8c4e979b18d4a998e930e460bbc1338319061a09ac1368da1239e224412b96d506ae389a448c7210e220bb4174820104060124307472385de099cb8888911c7e635c6b787231b6922465e68bdb05de099c7478e550092224477c4bcd979a2f6e17782672e2222446b74bcd890a22446da47859cb2317a177ce7f05de22445e6878505de635c5e682ef1122318a5e6cdbb1bfe0bba45acccb116a203c40c881b1abd2f265e28bc910222f325cdc21131ed25c6020827d2eb90bbe1778e7e888b1a744058aee85df0bbc11484451cb219fc3798d7f049a25c4c688b9b0cfe25ec5ef4b9ba94e2f9a4b8c97109022e6ca538dba9737388472d8dd5096e0a3c02696c292e336446bc8d71051e2f6cc9f47859ade1c8e2408da885df111471482ef1cfe396433f86f50de620245cd8785015e373c1ab8deb0e465cd23c2c3570f0a382ca6d9735322a59223c2ce590cfe0b7c5fd951f0af237542398dd71bd625c22bcc4b70cd6251447d8755129e16dc430828f216e4d2404b82bf2da60f74c5a857900a21e144c44bfb9cb2546c2ed803b2f612f6eab38e58927b172c49e89250bd52e6e2228e7f1cb219fc379951f319d1c8e391965c85df39fc714844506ae396433f86f317360bbc0a981571b310bbe1ab84451cb219fc37a8e290de62e6cb0582e905de2f6cb088c37319d2f6e72c867f1bde37943358bdb0d121a1c3ce85db19d22fec1424bdb86ae25144308d991bf635cc9da8e791ba12e6e6f4835717b6304c5cd81511b4930de17482ef269d304e1ab814f18252f6e1ab8bdb186e373a5edc35717b6370461bc14f17352f6e72c866b2f0e25145ed8b9a982700fcc5197b897b739641ab814f1b365ef4223951f1b512e6ea8f80452f7125c66cb897b1b5111166dd93891d26111438ec8911b7511162228dbb12e20c64186825717361c747474b9fa68240b4b4d471d86ae1c7438882ed05d60ba4020820104fa384c7208eb10fba1eac7398e0497370c3418c844512e2095c6dd8b9b1b020d5c38e871105da0bac1748041040209f47098d7b1b161f743d58e731ae92e6e6dd844512e22f6c37c830d0632095c17582e9045e2e5c5cd8b9d090a09f4915837507022e7c41e8ba697b71c7438882eb1af2389c1ab84811c424eec6ee81551c561f7470f8df117831eac7394445888a36ec62d8c13178230dc5ed8dff1ba530de2228dbb1bfe389a5edc4bf1d260d5c6fd8dff302238ac70f866d0f562f6a5e0cdeb1bfe3892222cdbb1bd625c4222808f178219fc72c8e5f0bea30e402a9910978337ac01b808118ce013c5e08289011e0ac418c8317054a30dc4d696c30096519a5e0cc67011e0ac401b8319062e0c34255937d054a3ce40f9845b00fa4e3c39183571c1e10e42fa8bc124551c8e38887231bf613da633ce17186712acb5f44459b7625c42228c3298cb204c4ea4c339bb64e2461844459bd600dc04083571cb237ec33f8c332942226402b8e0b28f205bc14394671c8a37ccc618e51088a12cc6f38521028254c2631cdc71add317e7478d810906392262ec28926825dfc15e4c5b8cfe1b84627ce591c4d313672c8db498730bb4174822900764f341004c3784525e92609d50f182530ce6f58dd708f2378a618d4791c163922609d4791c163882608c15527752fee02097b092e325c46dd8e7f294e633a5f3cdaf08f635ba5efcd7d318a39224b8c6dd1d261b8c3728971302a00ec12697b10bb6547cadc8bdf17ce17d41448dd708e637525f3cdb51b5e11cc6ea92a1205a4d025efce251c4e11cc7104971849a547c38e87111c2e1f5c1868317087638a471d89711d592f6e2248689128a23342908df094172f5c1ba8be692e31024c1745f58512376a2c6c59307f6040c401871b0a2d089630385f481af163445e40719812302c4058c0c80d301a4038897101ae01a41db83a307720d0c50581bf083a10bc0fb81ff05d201e402d8e7132f208925d9cc13182d2ea66588649188d2e868bc8dc522ed2e561358fb49727113c22584930ad213ea5c4c79b1e592e164058ba896ff0fac164844096df0cec324876a95870fbc401453d8a7a3e447bd81391f512a2e3c9934c86133e247eb81411ee5035e06b968900d20ed406b80db0e9e0c241a182e90b6a048c20e932b147b1c5c27b45b5807616d251bc66d2e1528ae51593f9217d28ae09e81472169286ebf3984d2bed25e624a83ed07de167206bc9790686035c091453d8a7a)))) (q (q (ReplayFast.packedGroup 6 0x463e31b8b38a3072ce41ff8e790896113c3b18813210e2c9c5a0875d0f123934b4b51798eba1e247964c7b865a31ea893d91322fe5af231fd1270c7e272431b89d4a2ef12748b2c703068e2dfc36d463f932618fa31cc63915f118fe8938635005a00648b2863b0c7e2ca48b5c95f040d459631c8a68a24f1a6489391091f2d449e3049127234a1a5434c861108a2113c8b296bd23b626a48b4c9ad04b226d28b2ce790d9627744ec915b90162752894c9d913aa20644dc51278c6a3ab437b51259b962a6285fd0bf14e13e5e7cb89a2a23b19245985109805a0064ae54615889a1144315844b1c8e395c72e8615165d441e8d28200a20718fc53650fda4ee0a4c83d50cb893a124ca0687770e7e1a9a85ec78927bd3ad685e8b3294a72a34542863f14a53ab67568eb500e542fe52f881914dd42f6598881915c542de225844d048a286a843cb3d16722064573506b889641ac78c5027a04e2c5a835c44b089a493c23d9240a04f2cf440b8b389f9f2d044098b389f7b2d044078b3c9f5f124ca484fad90fe229cc4d4f998a1e26fa7cbc63f13a93e1e24d95db0b393dc63a482069e3b124c00c80889df31d7c19083250eba51ca75dc493003202241dd80869d7316bc6e34eb7a55e5b0275ac01900424cda758c74f09f13ab624e849329253aae114810900e939e695e844b089a50fc9314e73805a0064010802b23a139563a2860e9ca3020c29997c283f707a40fd802e9c8b5e5478e4e4386265112720c8ff10c238fe14995f89c7b00f424a8531253a64ec22d4c899f1a3ddc0a08ff498fb32241ba838d18f938ee38798a0812712ec02a8179012653e43f44e3181c65fe406f4e2f8bfe4012715d1a52b9537fe18883072d3d318e6ff8c63029205147bd4e27aba6115a712c8391921387ec11924c9c2f14c4b4b4e118a665a5a705c03b0c1617fc38acf0f0e2a4932703d1e3051241fa702c46d09a653ea701c4432966081a2e8c4510ba136a6261851b281d1a36b2e8f3909b6176c346854a94f351348844a458d3a20d43ed4821869a36a23ebc7890e7a20843eb49378ac251fa499c0b51bc91c0e1a382d126d90b261dc883d067e0b24bf745e78d061cc43228a4512de25a449b89330bce1c0c53c4e0184fa0b9a2bcc5792f8d37fe6318f6f02963ea26e5caa710322a92677d78500525e7263fc249007601f49a183430401318e7cf8dcb1f9523561a483eb18fe0ca407d859c8f6703b41ed88c6858b0fac162844085e71cd417995910f6521d619880b10e6a0e6443a46fd8dfa260417947d182061f42444c6c52b5921ee3518cee90e71584666484187e6318a3b4c039286d1cbe1a382cb08751c060e28ee88c330d1c1658438897b0cfc1da843884630cd42e582110e720bcc45d88c1127624dc450895d0c32179c1188acb0cd612f415c8e112ece1a22281c52b0ad1043e19e881101de043c439887b274625cc28187010ed10bd63978811278e0bd20a6c841029a222446a4df3a9e611c26f8c741192137be3ac830b1226141a6f4c0230026037a0c0c12b0301379ea83809e9bcb0cc44734de38a8642f26f0c0b70166279a2c1c5831919375ec1090749bab1ce4c7b4dd3867e0ed421d4111822201a26e8c0b10e6a0e64c7e4dcf8da6088c36b4dcd8952182c3554dcb828e05247b84dc789724abc264489d87b2083c19a889c8dff19cc36e86d2865f139c277832e8bdb12acc8245e98bd21bfc2f64dc59132085cab24cf587023142678ccf119e936be3e482ff04fe5a826d4c21718fd35666ab8d59103234fa6d2c5bf2df93586a6b86e91ac10f363928365079936866058c0910322fb26cec4a720aa1394275929d00ba00f4250852f1a1650bcab587249b37442c9cb963a9b3310bc9b24d61ac0a5602466c8610cd6233400493489abf13946a2ccdd2ee9342e3b0875f08d534266af8d6110323512683c6272fa133ce66e84e521d656da678cd0719e6202c6784d079026203c6834cf59a1633d440c8d089b2f14ac2dc908b0ac5362e19f8347040d35f632c80789af709fcc7847c18f6a1f047964d798f7a1f3c7964d75891e1a126b9c749060d35be3c594ae9acf0c7418782568d8712bc046458f8b1e59ba30bc2130d6e185a0c0c3e128ae060436188d483370fb40cd4acb841e0adc11846bf87b24f8a2bec7e31df61afc24786110afa13fcc20427b84f62b2a69ad22b19d23c2c7e48d33806e514c139874d848a18c49a1807d04021d345764c978ce6325a698c47f242533e601e990899d333a47e48481294e484a4b5c60512d533a6242923099c71e0c1b14cd98252595a3f8c5330fe21662665d63102fe149c05198c910c5332626a8470998b14242384b99845e2e6265cccc51972205464e4cc590262074650476da76e25a43b64cbd893e53b4a894cbbb1ca065a314c0670c5211ba4a6c28f128a253c4a6857911f616dc48390b7057e2054b3f4cb7ac26048a657c39f0406373498b48b98cda09b445c4cab8ab2154c2b091a0970719cc37097448aab4df45c193ba844b13ac2aa41f58952011c0fa950d044932a63de8724994f4e6c2384ca38ce6170c2e48c978dbe433a2add33f18f515462ad8550926b2084ace490f8e5a24d4487876899230d2c3bb484586962114c6d4c8d87de22f263fc3f72f3d31ee39a838d05e531e63a0953a9317) (q (ReplayFast.packedGroup 6 0x2af2280c50713b2185407485070c9e195c3288e7908060adc19a82c90cfe113c226868f153a2c4c58899210eae084439885cb0efe1e542f28ac712620b8c49d88c710b65a1c07585011cea2c12347c61501d21b7415b8ead2c4e008404c82a91359193e73c8faf13b1185673c80e9056e141c1ff8ead0c2a193c89290870d961bda32dd19f168a207458f464f92be45144d8895f272e0b2422580190056039486d89bd016a265a30ac2c91cf21024225921701d20ae4283801900561854531895f0c9e203c55f9397228a0394581941313f5193e13f8a908c2b204c54c8a948a0f141c22586151c9a35e230ac44b1c9d141e22592131d5a39e4204844b23b10ab601680190bfe081a074c0e9055a1cf43ad8507093a124c228844b0032113c013802b268e538c94d830d069e278c6bc898314b22a942798a5b14c203941ba80b521990ab628380e90c9e0b2473c844b089e0ab4ad483f92b3a15bc59c8339103a2c5c068858714862c2407993e5088a2bf2156ce790cfe0b2432385070c2a196c228864f089a1b7484a89eb16621a3c59482ad111a237c2f4468f889611343b08e4708ca2c2a156ce790cfe0b2432385070c2a196c07484510c9e113436e909513d62d2440a8b1b14de0f7410b8b3105da3ab424d8493089e009c3478d790b92170452b819f0ade11945858e750b1203ac18f8a47055a023c0c149eb8672204c5968b350e56172cb1f85e48cb7127424986ab15322ce230ac50701d239e434a8fcf01d2191c33f844b089e1d743c48e492829141e0748a770c8e0b2452f8507150a2bac33f84510896113c2268ae70d2a46bc5708ae30e56172c2f2892512d20cf44f5964315b6119491f433d867a31a2283ca7701d21a7457344458e8e30e2074c64f14ee191c164867f1cf211442268a2d01d2196c84386dd0cb246bc75a861515d611145708aef239a20ac39885cb102e28e42b785e515be24c42c393a315b6119407985068c2b39e43238a2d0cb603a430a8a9914c72d244078b448c2b3ab43278a2d0c8e39e453b865b210e1b7430a4a57889611348ea8409242128b63278a770c8e0b2433f8e7908a2113452f8a71217e460c40d931114da299c53586dd0cae589c4158a69145a15bc2c387310b96298c2f2846501e624c49d185068c9f29dc3238ead1cf2112c010864f14be295c5398a712306206c5368a670dba589c5554a738c9e29b473c8ead0c8e29dc3278a73005a006434e95ca94e7295c52f844b004242fc537881d1026299c5398a6d01a21b74555c09f1c0d2a963ad849d09261144013878f13066202222caeb15e611145734a999032204c5a6869d1681193e53b86471cf244a43278a99154a196c8924aa59cf22a94555875d1af20bb45514aa590262a8c32e8aa48c9f44a453b86471d5a39e424e844b0c9e4a84711875b0cba35e436b8e210516396a711c451089611347118ae715e60bb436e91af1af22b8c35b8e5ca54319fc225875d1c9235e2711c44b2542204c59c82ed0d3a35e47118a8ca543112c5a082ed0d3a35e454a8e23856a388a327ca770c8e3ab473c844b0042193c32d8e07013e47349348b45103a204c58f9627169949a673c919f1032203cb138b48a39b39e45778aeb1016205c579962715bd196e24e84930cba196c3534e079c0e0a4c1459056a2d30d3c9a3512994ee191c8b485ff1cf21274249912905d612742498451005a006401388e90f1e0c844c193c304121a744e851698c8e29dc73c916924d227428b8d171239a10348be51718812102c8b85269849a112c226869d137226a44da83771c5945a62ff849d092644a6353865d22513ebe40c89d494ef191c756844b089a268c1a38a7701d23ebc21d83e9049a07bc71689d9136a0e044d84faf8c8e268c53b827f01d1193e24e84930dba1b5432786a681d3127424986ad0cb203a253bc9a3068e191c756802d003229dc21d83b9077a3ebc34a82089f5f12747d74a85893a124c32e865b0d5529de756802107d60fbc1f683e9013e2744228844b089a1b7434e91af22d22a1454a8a770d6e381a724ce591c91467e40c881b163544764fb881913d5440e01093668c8f0b24225925c8c2b0fe47f742c98c6a18544e891030c8e1a7434a82c908a200b400c844d1662486c10242c993a2191c34a869d05da185431a8ead093a124c228802d0032009c88e864505921d743c489831af24f0c104518f8d8e18aa164c6950d3a0bb473c919f1026463c93482c92d7a1bda164c02d00320b24104526988a211343af862f1af2499e1889384a33f11442268b35243629ca8c7c451089a2b8c90d8a5ea23b1a541768e7908a21134592875f0c5618bc3638d7906220c74596843b10262b82323d103231e44743238649165144764e8844d0c6a114475686152206463c88e862b0d92112c34c919f154a2a3415991d508f2475a8cfc649231f440c4e886150c6a39e44e58451089a18ac228844d24361b1c5378a71101629ca881c63508a21134881862f06221df28c1ca71101e29ca881c615139518fe2c3850e8c2b18fc8c1919f231e18d431f86152306467c881844b164e2b9c9348e4d24cd49a624e849303e61ab230ac49d2be61852933c6a315121d146bc8f2d32261e3c55182591599440e8818b38a33f18d4865834b15cd460e31f8635093a124cca8863f2306) (ReplayFast.packedGroup 6 0x27ec382876a8bd718d40168019210e196c2ac85eb217e081c3258eb50422275440c8b01157a1cb4b29840912d917ae843863508a2113432c91af1d6a17ac49c892510b225a43178abb18f62d12317c8192b622af22f5c62f10322c0459585cb0e5a17aa317cb29168a1cc44f142cd89c202d44a382cf01d239e4228844b059a183c3858745210e1f5c55d8b4514c60cb463d862f3242230475a8dcb1142230c85f81f3151a096456783f506e1230e3208aca8faf03a42258e79059a1144307874513f10b3627080b5128e0b1c4cd82cf01d239e40168019040e082446187d7103a1144226921b0896157c1e389fb162e2c4c166863714a6485a461c4e1005a00641048207016a251c163899b01d239e424d844b1186157c2b083c71636295c166890da2e256d414248c3803213840168207016a082416780e91cf21f5e84382cd0df113864a38a59016b03a4016801909c202d4c1a83c188a2112c39f86570c1d02d61e08947058e266c0748e79016a157c3eb8a26816b13844a380e908a2112c0168019089a538c10380b50e7e462c307953b165e2ae44fa8a6d0c6a0844196838d0e6a01b4c7b44e1a9c639e44c98947045228b47de91a5058e14dc4cd80b5103613821e0c9471cf2288c1e088c313263ef21e0c9471336288ca7180b506e603a4228844b005a006422683c10e7e462c307953b0c6a24c44fa8ab914da2cbc03683370e6a2e6a461c99b13d646944a38e791336288ca7180b510360b1c29b84e195722c5c593873918f6156416488c315fa2c2448684cb09c1296e0168019220e082252cc2c7133603a473c89d51032276473c855f078a1d249eb8a3894af207459c4a538812477a51cca391646204c58d4a39903a20545a44a2da2d229b2513cb41102a2c5a511c75b058e114422787bf061a4d1a4fdcb11103a2ca24fcc947103227624f5c93126f5278e2e585ea858f0b1c4a3c2cf137124c601680190cae19741e042c79336112c73c80e91262251c163827d24be1e8c7eb463f9f5e39e2164c44f089a18fa163c44b1cf203a400c8021058e497c3d1807920d50b1e2258e7901d2251c0168019058e4694104895f280e091c5448b27168e0b24341840d02aa4652163ce7910321e7416780e90896421c5468a6324be0b1c3418dcb16520ad432c90b7168d24c64cd89d908963f5407487db078e3c72163c3f90d960b1a1a7c74109e502d60748451089602d439f860f0cae2cf205ac44b005a006401594e3157a081c1a798db160224c44fc80e5016924c68a2865d167902d605a90d891bf39e424d849308960064227802b144e15ac40c8a2318f2538c3a082ac911b126c3a08b928c9f39e400c802b01be039c0e58c79204d0b3e16789d08c4700b400c834b30d517a601680190e8a3dc21dac3b926b10cae1f598688613124c00c8086859f0c2442d849300323aec04482cf087d0c262f480e906120d2c328832b059e0ed475d882d2fde5af437a43b5865603a418482cf050a00b42f48657003219749d2432b8bd20c2432e9108861303a41848f1d065610ac4d4844b05910cae1848f1d01d2112c1954309859e03a418483b50fb600647098284876b0c2416782ed0bd203a473c802d00321bd41da864f0eba0fbc8bf8dd3050a384c10386031e5a1fe48b38513163d0ed6225925f003200842268da300ee27643d28e2c86130b3c0cf80e90896497c2f48e79076a0eec1d283bd0dea0c240e181cb13aa266c4ec89b51362265c4cf87a3066604ac6e8430980560eec24d83bd076a1074176849308960064010864f0ad222343ae86cb1d760c2406f8623260922365138a23102e285a2f4c5e91d76216e2258fd48c8f162c59d45e9889627442f4849300320b3c04480e906570cac4d4462f88a211348c745e981d22744225925f0de2191c36597ef0696216c2f4921723be09bc14289a88bd303a44e886f10c8e1b2cbf7834b10b617a4228844d24ce18bc22582850656294a42dc43f1cf2124c00c80871c26510c3ed864e8c8f114422692670c5e274407486f10bd2127436d882d0c8e1a3e7cb89ca8c8f03a44e88019093a1bc4228844d24ce18bc36d83ef0876112c92f8e79005a485c3d289d90f124f2c6c545e988a2113490d912705a21bc2195d96d1fb90b265ca925e855b037c27c40e981d2191a118c079143508b60e2807481d303a415686dd1d5a0b22074c0e906560ab436e82311d5a17a488183eb045a2dfa2f4ce790bd20bbc327c64f0d1e2c8c4058b1e8d1f204440b8b4c8c9f2d145a4880d16350bbe01082ee8bd30084ac197dc8593112c16440e9855a03a4114869d0c9d0cae118834b01d208a400c802d30d50b261548e0713590ab624e8493055a17fc35342ad81d208a43278231131a3ab411883bd24ce03a411486a32b120b2433f849d09261144013844d0cbe0ab4319955707d65fbc6e9830d06560d244c18ab9164e112c22787390bd224e4492885912d20bdc057868f15fa1d1c27d468f816a1dac4fb42ad81d208a41188ead07de374c156464f805a0064aa7461588a2113436490948a0f48ac1ac912e846308c44dc450184224f52118c44b1d5a47642838e79046214022f2c5e5169a205458f45e59036203c591450193b2203c4ee423193a21f8430a80e91cf2102428382c90c9e194432b850110362ccc595823129c6))) (q (ReplayFast.packedGroup 6 0x127424d832107d22e22077ce7901e6053407580ef016a63e44a3414d967a203458b40f381de0d2c0168019124903be3f080b1016a39e442c80eb15ce2b640c1845515c102c605a8e7907fe02c43f0880f10b217ac7de80eb03062c0422a8b2a816302c44ec40eb88960064227802b18f21d04c6d814d068a0ab2058ce7908a2113440d80b10c7e03ac0778a170bca0c24988992103062c4c3858795162250c45638a6703460dec19a82110c7627ac63c89f100da3754559834501ba24c418340ef81d602c431f80b5060606840d48615041e0b241fc86cb3242589c402870b0f2a15bca9d943101e60f6c11a8a6115f627b457a80ef158908d622a8a69164a27cc5838ac901df0cd410880ef08ca0b8c6f741a98342251c05a41a19cf21144227844d234a1cfc8c5953b03063ef457e8a6d13ea2cbc16491db066a1d5c1088b09159a132c07782e307ae0c2c48984650a0903ae058863f1cf202d40d081a9060608d40758fbd0306083a075c0b5093a113416486472c4e03ac385953b051a462c0c186d4851b251c36382e108aa2a7c5348b2513e62c1c56482b70eae190414642e19536298457d89ed0c722bd456282b70eae0a3603680ef051908d605a91a5041e03ac38589e32891083e5968455160506a673c881b089a17941848a9d0b1a2c144c98e790612299c0d18335041e0adc31a86510cae2c4c58889eb08ca31e4b4289f11286228c11a41a18c7e39e440d81a106122a7451f899314ce0b840d1c1a31622060e0c181a885c30adc73c83090bca114422786350ca22c4c3ab89eb18f21d044f891db01da01b4563828d85c622720d1c5db005a00648b541a1816218fc0d18993016218fc18181a30342099c0d48391016a0a3431a865105c22a7c534833505e6538c55a42e18e621a0c22a82e08607112c2278741029a237c27942e19536298457d82b5066a083c2e5889e851b18fc05a8019004211348a2807b309906a68d29108834718fc73c8451089e287c7de8aa31486053416483d915fa2c243ac81a9164e469439f8a6d2a76476c19a820f056e27d456681a305c60dec3d993ac8353115405a41a1816218fc05a844b005a006422780210056068446f8a0303060f5422a834f1421068631f814d016a26a44de84551392060e34c83c0829b112c2278559069d03ce5208455147502c673c881907fe00640158137072602c4057834d210e196c2f580f301be27dca6e80e1060606a456783d7029a291c1fd858b2b460cda0a6c44b089e04ac0a6853709e503ce73c834d0cb617ac1ff9087015e0e4c40c844d0ab6291c0d0870507b6036cb8a8abb0bd22c2c170832d11ce2b3c3ac80f311764edc3ca8b3b118e222c47199210ade060c207828d22491c160d080af072604dc00c802b01ce2bfc1818543159e0f5c095814c869b04dc00c802b069a31e4a7180e6869b04dc00c802b32450cde75a834d0eae39e432d85eb07fe421c057839310321144227853709de476c56782e307ae17a406d89f7066e06a40a6812b148e49a479886cb161644940778213276517a60578393026e00640158abb01be0cb447388bb119e338c523855b87f60704821434d8eae39e42f5865b07fe421c40c844b089e13cc9ba874f2b4a648455d8b0b224a0b8419688e707b2084c45d88c701e6291c075c3fb263902c605885e90e0a39e440c885b01d6156c55d40eb9cf2196c2f583ff210e0e4c40c84510896113c22682e1065a239c45d87a1223a5c5458584f90eb21c2cc90912507b224e485f91af069a3ad40758213118d1e8673c88190cb617ac225844f035213e4ad28b0b01de21d2382c1371cf2206424d84930ad62bfc2a189fa8bd302c448d863529c604dc382885b072639e405a89f90bd2194432b89fb0f461e842a18aaf15f62be419688e70b965ea446049fb892600640438f7a8bd3113457e85430bd243924fcc1370e0a216c00c802113c601e24f5c0b51cf20c2457b865708aa2c424f1c0b5234a19744a3cb2708aa2bf248dc0b1026e1c141c980b51cf20064226891b21fe434c7be87a3317a4a9a48dc47508fe43822f4c4771dc502c605894e30c7d156e09b849b0926112c22785e881630e4c09b8e7910320ffc24d849308a2112c227844d123615a42b58705210e17ac55d82e1065a02c488e9715161613e43ac870b324244941ec8939217e46bc1a68eb50426156c075c0eb01e6048c0e08a4692730f643ac832d05c2083c15b8c7b11764edc46388e301d603cc2078a47033e0fec66b491b9cf200b400c891b10b6230c4868351124b264cc35491b9032112c55d80b709ea2bfa486cde1155e02c44f648c395fa02dc55c485b889613d242cc5e515e62bbc4068ade8faf3dcc7e2813f1f111dae0738c7901bd1c1624d84930896113c2b5874109f10c2659e881b162d02d642d8309016918be51c891a8607114422789290606476a2f5ca631032204c5a645e99d6215aa184c1370611138658b82cf8eba1e241768f2c859b1d1c163c44b089e13ca074c2ed15cd02d616780e91cf2126c228844b005a0064227899b058e251c05a84e1059a17ac2af856114721d743c4862f1636295c17687bf1e5a4f2c2f48209048e2432317ce79059e266c1638947016a138416685eb0abe28e43c4875d0ac218d429b8451089e0ce440e8b1715ee0bb439687bf2796) (q (ReplayFast.packedGroup 6 0xbbc11944658f6e27ba119c2b100e61c74232874722f2277426580731cf2204411944cb89962712222c0730896113c22244cb80e6112c227844508c90f8e06a83e288cb08444de43e38e8e0aaa181c0730422112c22789bd0e8e158427942d180e639e4470883913a90aae225844f0ac213ea108c2d100e60844155830313a10cee39e89d486071acc03987890eba08a4228844f05da1b1c39289cb0e8a1cf43a48f97139227544d8895d128256c2108c9dd04222742119c98d13a9084626d83e30996271405a82d100e6114422580f313aa0cec23287450d2a183c31a864b13960c0c108896712de24ec450823308ee01b430d89970d6e0d240e58b7f1359119626d83e308c903ce07980b4899702d473c881113aa03cc4e843e380e60bbe41e89d0816302c41f142d189b6268c17789d100e60b4441e84cb08cb03b405a42ef934601cc228844d13a20bb48d7883d1f4a45dc73c89d505de11948bc42ef93ba5af4408941105de2712265c6590d2a1bc2232c0730e921d14016801922fe0ef41044455862e10e2039c0730032008403c83e0816315bc2b880b1137d0f8e2ba899e87af1d6c3ae884a861715ec46e423185160a4c82d407393a201cc4ec41adad7e059a0d1c3130646095a07bc49b089e11342878e7502061662059c3332c7a2382058c44f089a040c28b4073816602c4228844d235e0bb43f0849d08960064010844d139601cc03b80f7035a208436d89ad0d6e068c93b924908f249520d6c9cb0fc2112c227844d133e3e1c81c89bf08ca15ec921928308fe4a8a07bc44d0ec21d6c4df89d508ca18f473640b381660c2c0d680b30462277441780ef1372067c0168019004200ac8e881a7133e0fec07b819281df00b400c8021005603ba118c1ad13ba502c05988290162114422691af0462112c4e589d5137226b431e941f0d7e0ad41c689a903de26c20d6c23100424d9c10b83d713b903be4dc91d1035a265a058c0b113b203bc059830b90622772077c0b113b202cc371880901de0fa432c863508a211348d782310f020c2cac689cb139226b430b86b7127e1f92185c9d901661ba4118845481df02c41a386590cba18d4228844d235e0bb40778809108e20c44ee830b16662d145958ad3163e1ac44b3893b289e185cb7c8a31154e15c452587b116190c2e31a865d0cb202c41a380ef108e20c44ee88090f02114422691af05da00b400c80210056272c4ea89c9136a47441f186b112ce24eca2786170fce0c2c4d68571133e1ec44df445580424d9cc728fef0dc625ec05a40b18cba18d405881ef137227644d88b3f13a902c632c865d0c6a114422691af016220244ec89cb13aa27244dc89a90e520ce434185cb2f561d9a118c23108aa094c1f0445580e60914118440f8dde42da118c44b0032008422689d901662744377823087c3112c226961507c10fe63b189a30562114422686e70c5601cc4e5868f00d614020cdc0f703350f86c2a8f1687b700c466043d9893e564a109c31b04250f5e1fc990c87ab543c6e243c184d251b21ddc1591b490e9619a8aca870f0fbc63b4363868a319a1a7c44911f90d363ae8a8a867b12c49ec43378722330a198c80931e50c2e4068786861317cca6540f581ea464a181c72d16dd0bcec5198c280c30a8403042e180ce5b3a165cd35239d0b2639e8e24858b20cc2c142ad89a6163a155c3ef055502ce3ce80b2851b60b4779423589825ed2109c3133079083e24b9528841b16e484541a9833e309a0d1d2a92511060e09c8894829b232476240ef93b202ce4e880b1016603bc24d844f004211340a6834705a21c0c1628e4308820fb4527809f1eaa0bc20c0c643067a01b4757414d816a0064010844d00f26152079c18301db272422a89bc81d705fc88640b38162053424d8493069603cc07581c90ad6060407681a9016503b607789dc816710741b981c9005603ac0e581c306961d6c01082c9020e0ca410693ed136a538c015801901c203b451989e7140e2abc09580b31bc503b617180190926021c107890d0426150c4f68a3b15ea0cc40768de507c2068a109cf910256267a107c2e3142227f44ef8a1307c20cc4076893303471d6499f4181839200ac00c81cb01c2124c043859f118a068a079c14d01de126c227844d03020c7c18b83ef07da0fa4079841d16462b5c52785990e86145c55f8b0f070264da0c0c14d069606040d4c7110ef106060d4814d069610ec00c802b0302083c1dd8dd30ed63aec1dd814d111a00ac0c18213016a00b400c80211ce608d41ea8455142108d622685411fea11cc7f342138936124c0ac8568841f053410783b714b5083e0a681a9041e538c1e8420f8342296a0c0c14d030206a40a6834b0876126c24983a50776374c2b4864f111a08d4107828d162e2ae45668213143d0a363ad801900425baa11ac34b016a3244865873f143e230c593996321fe1784880421395fa4f9c521420f816a1134c2a41a9829a06a41658622835305340c0d4e314b502c605889b8829b02c44dc8e7913aa205c077802d0032008401591d11cf2205c0d1819f0386072c4cf89dd132e06040a689b4830303b41f789d105c61e0c1c383e106c60604469856f0ea65f74ad186cb1396084c4d641a39ce607244cd41a187d20cfc1d1843a829b0fbc9f640ef81de27648ad8e7881e7) (ReplayFast.packedGroup 6 0x14420489888937137c2a34493800e4d22245cce70a42122c00593da84bb002c12e44658536286a22ac01900ae554ca8e44518f320dba227c51b0b421522226c48b2f31112e26b9696844b006479384a70106117422d85f9195608946af44458cde14841ac8467069d10563af983a85374c2c00886e50536022424b95f2881f09dcb1243f9827e332a1f1c4b112a10f86295944a87bb11cc8c643c788f646721dec28126f90e663da94c2872b081410181e10e9e1c921c5c66f05165fd477d436b99d23c2a1b1c675299a1c3219dc4d309aa53ec547430b8e9606ca181d1dd12f64182061cfbb200e37dc7b340bd901e204c60e40018186000405e42f5aaf66532177cbdd17d220445f242eb87320e545de42d187020dfc5bc42cf97c62dd41bf8bd4859b499cb8442c795a24304af242ab803222f4ca088028467018cad6828712e211c2059c38d016508462178852835716bc92c410f9c0e5a9207bd06d02b640a2079d94b11fd03be10b86d481db0c4c8a540e98a42503a05ac315064210ea059c73518f626043d640b197c248aa016d22b08fe00b2039d2cf1d2100b6911922a80570ad4a0b908e804f11cc8f34021a36e16a495b40198042274400c80f30032008401380b48033111400c402781da0b440108e7918ca27440398745058d008603980191076274200cc027137200b400c8021005647440588073059a207419d40b1816201cc0778561137a11442278e790f861edc05989b1065a03a41ba89b505d621048ed8725133e27743b0875b137e243c4ea40e980e602c43db87c30f9603a2077c0b100e6126c249899b0aca1d1c1198e790f961edc05989b1071603a6167810e816701cc05887b70f861f2c0138451089e0ba439283151ae602cc07780e90ac2075c70c40e99886054c70c40b38936124cad09400816301cc00c84930166022404383c7093600b42278021005611348e889d10d3a291407489d51012208c07b89b1016223843c7884112ce21cc4cf8599274626f45408f9881ef02cc4e8807309260064043808901d2208c4ee802713720f1c52289d510121a74016802b004247443a495a105561f744cb89bd0efe0bbc51a40b380e602cc07b873d046639e441a89d081ef00b401580190042474401389b9056201cc228844b13aa207473c80f713620ba43a4917910a21bb4377860f1392103c39583f881ef009c4dc89d50672207403988e112e64efc989892f133e26d4420899b03560e2c20a40b393a2084473c80b301ee01cc228844d106a208c16882f5235e0c2c01380730936113c058884103aa16641f1903913aa27744cf89bd060626fa058c02d0032008401591d113aa27744da80b113623084470430b804e01ccad081d503ee21040168019004200ac8e889d513ba26d405889c913961cac31b8c3c85eb01cc07b801900420bd4ad0807507c10bd617a972286070ce448742f580e603dc1e393ce8557037415542ef87ba259ca2780b10fcd084601382ef137208444e242ef80e61cf411940e9878e4fa2059c0b301d208ce16689c481d339e4074807313a220d44ea40e9816601cc0748e7905de383c1198451089e367c3dc4233816603a473c82ef1c1e01cc11989a9016603a473c82ef1c1e009c3b1807322f24f3c42842339f3a367c7cf87c104de46e2074c763004e01cc317823322f2207407442ef80e603dc01380ef07c656844e289b9101201cc19c81a7137a26c4b14899f12d221049db89b506ea2642059c0730e7a02cc4ea89c51cf2009c40e89b8816703dc05980730e9226c2059c0730f8a05b439e89d5015e202439380b285a3009c4dc4233804e01cc270862e81ef03dc11982cf85da2742119c02d0056006401091d104660b3473c80730936114422787b922f252244ee80b11d410b3601389b900e620544e882c7859e2772119c027137201cc3e2873d1cf2084640e89d4821f00b4015801900424744039849b08a2113c8bc872513ba5224058922e81ef03dc0138073005a0064010802b03a60dac4da89b9133647441bc82cd32b626f207bc9ef1335009e119821100e600b400c8021005626f4177819f05ea009c53f93f7067e0e1c4cb80af13ba0b1c1b1843b13aa20fc8e880b1021e03dc4df42c7846601cc013833f070e277417a8211137a29fc17783031336124c00c80870936113c226831f07da3d540e7899f0a2e155c18589be804f0bd40398211137a1d1c181899b0466124c00c8087093a11440168027004200ac4d882c70aae474416883bd06420c5c1f48983136a0a141bf8c3f13510b46016802b003200840398211137a1d1c17782c70aae474429b89b1033e202441389dd01621cdc16843bd85ea01cc10889bd0e8e08cc73c843b061a0d2c8bc89d51022277217ac2ef00e608444de874700321144225802d06e60ee421783bd13620b1c3e98a5b04122754307863512d90bbe0398211137a1d1c181899b0466124c00c808708a2112c22782ef08aa0bd4232844106421c943df937488cb0ef41dc83472e450bd60398211137a1d1c181899b09260064043823305de11548bc89dd077226c41b9844b005a113c010802b107e20e43e591d113aa13ec19980af05e9115618180730466124c00c8087061a0c5c22087cb1826383a177c451089e10fc23282ef0e4a0c3422a42ef862a0c8421c423380e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6004aa84753892a1d4a1e6c4630c6a00040a783cd0ebb288408b87688ea71ff40c6859c879b0f34200473f8f5660dcbc3470d8a66129229dc9790b8114a690c9799227511160a18444879b118c31a98a30001016689883c124c1000600080590a7614a41e6465d8dce565a294c52920091946a7082853279160613f85808a8f0fecaab453b8002016423d8ec6879b000402c81ad88e63f5202cc1fb0e1a06b402a8e9d079a14ec02c922108e644da29dc70d03f606b402a8e9d0a7611ec778453ba94e10021e6c70d03f60f340d680551d3a16bc29d8df7224114ee2d78df7294e11cc8ec41ad86ae14ec0d6950f24421d4c02cc951092e091413980410dca1d7416e95f3265e007c02c8221040106b69108a1b035a151a29dc1fb0e1a16bc1e684b30a7612ac23d94a71e72176c39f865d2cee19448e7473facee3c12328c27d1aed14ee0fd870d079a0d5c23984010a76395c317907a8a7716bc2598449049a376482b84c9120219b4aa095731212226c4839459120229342d797cf04d614ec328464f9212226c48394590c9d1c361e684b30e1a015439f94a71e72176c5cf9221240d141613685048e1b0d5c386847b294e3d348538eb30c5d1c361ab847308f641dc729862f1e310f361e6870d079a4e242399274879b529ca4d83cc8ebb0934139984e8eaf14cc33d84a48e1b3a6c97441ad84e60a6a000c1fb000206b43868f67200240242d787568e1b07ec386875d00aa4b742d78e9d0eae45b23aec4b3089242c4853978d20791d663ac82412ce11d4e239907a8e1b07eca53870d0e7e16bc3a98757aa5a59fa3a9c47324c11cfe23992588e1b11cc83a454788e611ec76a41ad800206b42a3854d9d36401a2a3c001035a15342a384731fb515362398fdc8a8f00040d681fb1c5e40047b3854d049a151c38682750dd621dc2da81e130651c36c6984731f691536717854731a6153413a86eb048e42b4ac282d7008a0fac6d382ae8a9b11ec75f41ad83f615340d694a71d364bfc85798d32442483a2a6d389079b11cc92f41ada7124b7a05fd38924f5000ec0b8906800312cc22481fb035a000405f800320365e347ca400383f602fc2d78001035a12cc224854d201206a4bc6967f120211ec7c2835703f606a41e6860500923af402b824d2d1601ec26d810900063db21e6c67f1d7a020c02b83cc8a9b19fc25984490a8e1c34bc68f888a8f11cc7ef40bf835a4002001c86d114e18fc00180be800306b4800873f08f6000474d9018800301240fd85af01060d5c3028e9b203e3b3412d8057049a3f0cb45807b079a59fc26d81091efe24044848147117e21b444d980f036e151c2a680010a3e02ca39fc1fb035a40042d784b3089211cc7ef967f0cde2404ab98f88835b07ec39f81ad095611ec3a9875704b6543c2398f1e8eaf12cc33f897b08924984bc691308ea711ec0d684ab0e7e1d4c12d950f1ea11d4e33f897b24b106b639f81fb0ea611ec96e87530eae06b425984491eae5e34778475789661404c8287568eb31eac6ba86468eaf12cc224923b2f1a44aa3a9d4a712a219fc3a9847b24b21d5c3ac81ad835a0d823acc4b308923c7cbc68ee68eaf19fc3a984b3089264143ab978d22464dcc88b4757a3c64dcc90c475392a225ea39fc4730e7e4e249744743a71249d239fd4a731491cdea878fba826321fc45381308e6b14aca4484af0102159433d815d065e40da396c6732979141609d85048e4f16cc979470d84b625ea382d1df24da485cb9b91368e0716a4b9b46f18c72480c20591ce8ddb00dc040953d1e76015c44c82a71fde0c4410e860f00e91b3e82b8e0720ca5dec81846bf895e02042b246b7901e306a358c3270642064cbff461992161862347d50322751a0e45383c08ce316bc061465d8cda09b41d245018a025b0232dc1fb0caf16bc6fb4651a062193e01b805711325284143816f057a3aac0d84505a6aa05c428243a58f56010c255965d08ba136c2ed8c872ce10cd619a933d0749191e3d594ac8a3b147438342e385c6098a320d2b1051e5e9a31fc28b04bd18f633888f48c73101c4b246378b52024a319d5f3269a1292317c0372dbd07ee0fd919c8c571b8413c87bd2b3d0f76129803d0c0a0814b45820704e229fa1e3c75f0eb6198a0fdc3dd078e11e477f8529236d006600c81fa8c470064728461b8032351230bc0191add154600c85508c2b0064a1c410580320412307c019196d17be00c94f08bd700649a845e98032638a2f2c0191d4d172e00c85ee8b1f006446b458d80325d8a2c1c0190d9d036600c80d88aeb00643c545658032566a2adc0192a95150e00c934a89fb006427e454180324c62252c0190949031600c80c483e300640f8402f803200ba1e6c019007a093403d86052d1603544b180d909e213a408980db03be07841018633050a198433186f50eb6210c41a83cd065114a600c803d0c0a093499797052d164d0c00d94ff01b60d0c65b45178fe6170a287d84923a6316a155c59105551416c2e88628a03474c45c44fba392470a279c27f2cd91386122950f04ea1bac2ff958505ae16d499c44cb93de321224ec245195d0976144813482fb4cb44a2413586b2149c0bf94df10c621fc453825d02690146134866f051e0f0442a935d114e219c47988af12a654e49a494df0a520afcb6986bd02fa) (ReplayFast.packedGroup 6 0xb624eac2750dc25d7c354432392e60ac438e944d03260c8c2a349cb832a05a44f7893f0b860bc461a49c992e605a44f786730dc257cc158871d04ea53ac4e482271395274650e858e844f011400e8029014e5d3410082fb0652618c11349cb85621c744cc89bf13460bec16e83492bdd27264b98169138b19cc37095f305621c7413a94eb29465d6c24c89bf014e62224dfc045155a26f24b9c27512e526f619494f32d5e11b24dccf81029640524dac9a305b90ffe01d9838866f0ffcb0c83371a460df469749b1aea611b24d6cf59090249e24d4c1f70d51268e12194f30a8126462a28990933f09d430481f727a20b724cdc27516ca25cc5b4839706fa2de44748b6a93031b8414e8980932f5954b4e8e3887ff0ffcca49618932353ac787498997a62ed41cb837d181623a45ee4981aaae0fbc16a49799e0e11fc78649738dc20a74aab83ef05b1151e33986e12be625c414e854692e35c7c4b7d4f308d913ee97c84fa92db1204242921692d3336466f965692cf5dc492b496584d209724b1c80b2a4925763e7872492933b7c7a9825d1de1251e0c687fd0b35206e40d837b246d250e4058c8092832e742408485323924fea3285a11ac924ee36498d09273115419185111d8124ce5d68baf06ea2ec2470c6c911c1227e254889f0d4d24c6392850908d924be36f85c0924b164c238491b8b5e3e9a489ccbb0131243e2d79098921b16bc6e3913091fb0a24afc48f58de22db2479c4b923d23adc88c48f1abce3cdc9224133a45641cc28391d724ae493c89782890265126e22b88f10935239e26f8e2691c73b0419448e1855a11c246fc3130a2123662d0851b24525a4a46bc16b118a2662469c3590265177e14e841f05b1088e2de86730dbe433c3f985df04460e76c8f82a4826709a40a1839d02662362467c71b0159231e30a8328918739c4055802e918310bc2e047c98dbe1f246cc48bd84fe5c8245dc575278522b69c480011fe504d61448135229903ae0bc80ea913f227c9c048a384fe20d401498f091430634874489f8aea4e0a44ec001249918ce3ab8632912b0554915488d8b463ffa43ac4a90ce6523435586af0dbe21d23d9c7b32d3516c62d891a6908733c415c8d4f32363542412c84328fe44123ecc789104a1f6236ac8252b391156c9686d4854312ac0418d77113254fc1508454911707cc6ec4881a7922204a204877a4561bc4bf5917290eb15d43ec487389ae02b242dc4df1ef1216613491f2908f17ac3118e1690533fec4148ffe908719cc13f8dcc90830d342cd483da72a005a41cc5c316e120d617f81512bdd1946302824d1f461942419ce9b25dd20c60a88d7b05fe045cbf147c59972320a23cc47908e649723dcc04904491cb6012805304011a1613f98708bbf19cc36f86d285cb1ea42ef868485c70b94171470d84fe20a22a2c6e10ce657cc0a643dd895a1b7c396435d89ce054c1ae43cd9e4e0124b1d97d12af906b62408ec680ff16842a240598a425fca000c70d00b2000423d84731d8e3f549a2801f07ba01fa02cc70d00b20f347a781ac879b00047dd8001200220c43dc87c5079920c6000847b302a3b1a386c00108f2401231ec0152c6d024e33b870c80b311ec23c8059012653840d6c0010359147e28f863c905f3b3ca878f6a90531b7cb3248238ce6637cba292368fcf170460347c3a6564ea23dcc001200d1d0e2b697268d9f169c7a4464180ae639402d46378e9e13da282ca4d117e1eacbc3814b1cc50f360008f668127000480240599d8e000600084af12a211cc02c91d900b211e4a5391fc80b311e4239800108c6024c1e687c31bf607ecb68850500b21b3c02b932f0e85016600096d1079a024c23994b110c6229c02c92128a0b000423c84630f8637ecb6881fb079a024c23985050d9e015c9979277242e5f3489b45058002118c3e18dfb2da207ec1e6809308e649843209212879b024c23c8001079a118c3dc8dfb03f65b449c494a725d24bac91886412ce64272049c47908e600041e6808108c61f0c6fd81fb06ae5b4404987e70a0a1794a4d94e520f6485c93681370c6d1f9e02b862f265e395a282c3cd000211e43e184631bf607ec1ab80932c3a118c6eb800108c65b440fd8473095e12cc02a94ef0a0a52c44318861149a23fc26497cf0b661e746cb92628a0b44d4282922e8fcb40b4be74093ada237ec040965d294e3a9487c9231228e18bc0a292e5213a008404947c388f61ee479047c1a9620a2420396d88f67219c1449906880312bc4474001800211cc23c9259294e4b72000c4010f66514c139804108c611e43a696a900011ece3e084630f664e24b0e47b388c61f0c20087c1079a11cc86c91d90f661f1613587c48f6760443d947c580aa19b4259940f1bee52c429c93b8880310043e0c7c1294e4e2423c92e88f83118c3e087c388f200023e0d4a709661124608847924625e648af47b9a94e57aa3d9d0752426536c0a587ab24b61ec628d85a1244a5a4a3d6c14b0f56146c34647a19e4e18743028cf308c10d3e456834e8f1f05841b0478b82ae53923c3c13f16e91e0e3ab89488eff16bc0fd476b806e12c4ad38167010d1da6853950f1e990f3679d83cc8e6b16ec39a43cd88c60f3423984790002628c92e4767822e5fec706475d829e1d72327c3611aee04dc133864e8ec7)) (q (ReplayFast.packedGroup 6 0x4ddc1018267128257947fc494192da57947e08949128201b424098e716ad26a60d1843692e3072436a888c8bd30114174936902020a7433995f313aa067c2ad867f01ca58e4507801d004603bc1a3831126ee4944aab89710d4a17a436a497197c6305c60c841317dd156e080829d018e19ccaf9855b05f653cc0b4897108da5c7c51485931b9d25c604d94aa8ab7040414e86732be60ba44ea855a853b0c6414e455b820227c44d4855b324e3b04110455b93520ba406381bb26d20404339855b0316088c4b889899b9e0a9436b497193e21fe449b888d8ff61b464b6922a8ab7031c4d480cd02020ba40dd81bd26d219ccaf998e912e2068c077819d2b5e4fd403181f10d52156c42886d1245622344c446d190a227ac5dc86d117dd27ae91792370b4e63b2368c38906ee346a2adc6d10ab613342384971808a19ccaf9820706a6077c4b849a982020ba4022867301ca58e400e80a7015203bc18889a9054a067468695569353599c288964893375d8469383751a711feec018a0b06f60e345e743eb90a61fbca6142e982d2031a14ec30d04ae59e2110caf129fe27aa063c6732be663a414e82e9060a266c1fb82210152031c39287fb0dae0fac0e682d8933f50b48ef4221853a19cc110805d008a20fc16c811700f520fe0f281ef005e12643554221933619cc1fb829d05f60c1417495f3020263a416c899f044202a40638725039a20fcc6c86a6933f19cc25491050d4e29fc41f4221853a19cc4cd83f7060a040416c8d6713e608844cf81cc84430c7c33995f3044226a24f9c9f3139a00624f9c2fb060a19cc354883f133f175421b483f839e073441f87d9133d266e14e82e9020227c44cd43df87be48aa4f8c6732be663a42549105113e1a9c274855b13b328bc36b499b853a0bec17486732be6266c05389bf8c520ca24cdc29d05d20bec33995f329e601144cd89cd005d266e17482fb0ce657cc01289be81df068c07782568f6b00bc4f78998853b19cc080829d062e0c3c1fb899b0f6a276416c49e796d20b445b547b5808a359c4f3429d8ce657cc0808323053a363c4cd429d820219ccaf9832305b227c40d1819f053a48ac02298e90cfe5ee44ea8de92bde038c1ef801d005202a44f5936904121ed41da86a50e8e15d439249f18ce657cc02297b1040e2754bf14323a97627c411c82492f46339402e8045064527c602297b1040e00a40ef80df2f3a53d24f3d4ff040e005c4f58436853b19cc080867f1cb2266c14e830f07ee0b6478789d9822e07344e8c4232fde26a61f79556934748dc2ef83b4933f5fbc36b43f787f60fdc36b4979808a095c1038029317d0a76080867f1cb2266c33995f3008a25e414e8208933719ccaf9804531d212a4882929d113e1a9c27480251bd2156c1038dcf272525e616c867f1cb219ccaf9804513aa57bc071801d0052029c10387b5039a075c798846c8f6b57cc397843528d603be98f80ee8bbf25e480a455b8e8e4eba1dacc7d18de31b4638841318d50c8e05396af022603f408342d993de2dd214ec02903be08de02289bd2f3a3c3a080c6e104ea040416c823713020a744d442d982d60b6491583b5020231d4370832303ee2ea47fc43b59fea052c7bb432398ea09d43548d73118a090c1918ff8846f04041da85450ce61b84af982b10e3a09d411382fb29e608dc4fa82b10e3a19cc37095f305f653cca758275294612642ad81e50a8f232c21bd5e5144908de158871d0ce61b84af9810105f653cc13a822705b248ac1ef89d105621c7433986e12be60bec13a822729d627dca514101876a1b8413a85df076a0b6411b854702d609d4080922b0dc21ed4474899b18aa504421b90bd2aad1ed646287b4933709d447489e7086e31523dac27526d2277a2a3c237076a09d408082d9245619cc37095f305621c7435495bf040623a40b5974d18aa10dca0895571322567211bc3b50a8a09d416c86730dc257cc158871d29d663a4022822713b208dc30489d501ca151c121974d134653cc70a89eb13e627b43da8789037a2cdc4b34547808a0394158871d04020b7416b801f086206ec4f84237876a53ac13a86730dc257cc158871d044e1aa4bad95bf040608dcba69305141e1d1c2a389ec876b05a41da488d9fea22347fb43b593360ed413a86e113f6267c35449fb9ae64fdcb3049f9848a0ffa4e2c34900e90ed64b9804505b248ac33986e12be60ac438e827529d6089c4e2899b05f629f49b494f30b1e38545048a0106ee28341da88271b9e26f24cdc2d9245629f44cd49f7893226fa4fac0530b1d27ce185846c93e3618c4f6d753020d27aec93846c93cf1a8470593df0aea278e012820093bf33dc6308cf518a52776082846c93b30114158871d044e037c4eac62926092646286846c85b3264416c49cb8e8e5d4a4e4cd5b1aae204c69f497982863e6a14ec6e1053a555c3fa93c08647311cba38cb085b30ac438e827529d61b84c74897326d2272416c8609064625e401d805d048a13d44e582012a2e53da4e5c6732be600a40128633092a1a84be297d292f30b644e4816913de53ac370899f133625b64b6897886470b644e496b1032a05a44f786e1133e2d844cd8a93245e05e47af42d993925ac44b986730dc257cc158871d04ea563c4e5832313aa090cba6850d0426167436887f3087a) (q (ReplayFast.packedGroup 6 0x15d2057d387134a5074099401d818e1b7c00b895f05f60c1411b82ed008a0404c748673003a04dc0658181015e07a410c972b155a095c1cf82050bd211b40ec95bd08d206ec21d83ef21d2164419144698bd256f40ea87d914520fec48841e9808a005c00e80cb030202bc06e9105046e031c36f895f05f60bb408086730bd207a4a79991f0a6606ec1f786db08d21e342cd8857a2ce01c4973453383aa0fec271c0bd0bf507a60f781e912be00648e889c71342274c4dd89d70c8a4454271418180ba01d40f281ef043200ba057c01d046e07240de801701ba032c06386df12be0bec182819f05da02bc08098e90ce62234a8694950c52342c12b83290e4a1ff4155853310ae02f41f8964b02661a7c5a98bbb172e2edc0c08baa92230c8c05ecbf5017a63bc5f84323a40604cc1918bbb172e19145db4857933a274c4dd8995283a215a00ec01705f60c1411b80c70dbe0404492801d00ba24442e0401d8202031c36f8237002e0bec492801d111924960e7902b03ad007617d830505da0114c7486731222007400d806701c2095c1cf85e90d3e53ec3ab935292231b7c17698e90ce60bdc3ec88e185ee0bb40e682ef03420aac392488d925e031a2bdcc1f172215ec6004875974e2e145d2482196c62dcc5b58b7716f22dec3228942901f2dac5bb8b7908262db23b6c05d0ed91f661b3818d030e0aac19487250a123b023b6c6c722ae11c22adcd3124610bbe284853108e21b1c2ce4133a40609a491b40b3956202cc58e40e3a45648dc916832c802f08dc35a8237018e1b7c080801701c6359c09981c52c724e5c022810101c6359c1038025018e080c34f94fb046e005c09981c52c72133c33983ef0dbe510c0dd98e90bd21a74228831f05da22b42ad8533270617ec1778f0f2ee2141a099c10101c6359c06386df046e19cc02285e9002e081c101869f0d3a0094a7d84510ff61db409980d503aa0fec9cb80fc826748ac882896c81c708dc3398101008a17a406386df05da4da40718133270e27540ea876d2b7e0824507802510ea11b44e5888c8edb1b7c176869d0ff648acc74867312da44149c185c1055714ccbe2413381c608dc00b80450ce604042f480c70dbe0bb4c7488ad0406081ca7f869f0d3a00a401281df29f64c14b1c84cf131e0aaca21843b06260d2c06b855b0eae4e0c7879771026517ee78792bc8ab7156c2c8d16700e1156e28891670f1a2ff46048bd31b7a2d72191d0b322de320497d891125f9035e36380d708e10aae0ea939706a60ca4a4a85c081c708dc00b9369018e1b7c08081bd037606e407181a3055606744c986df008a0c8cadf8209141e00941ef80fd0d3615d449b43df8d8e2492191c6df0ce61a7c34e80fd0ff6164491b81992c950aae2ad80c681fb1fec19140e3837206ec0de804526d21b7c10182072c721a7c34e802529f61fec91b82ab272e1f6200bc673020201142f480c70dbe0bb4c7480e301fa0c7c6b38203040e1a7c34e8029004a005c06f94fb099e5ba422884cb07de368c2fd875727061ce43b68f0f07bd1db66258b788e7348dc2ef89e68bf714448b3878d11ba2dc2265c7fb03830dac91540fd81c619cc08080450bd208dc06386df05da03f4103938713aa073207ec0450052077cb8140e3846e031c36f80450202038c6b383fb07e60fb40c68203040e1a7401480170ff6037c91581c12dd227aa071c0fd0ce6040402285e9046e031c36f82ed26d2132c10482070d3e1a749c3899301fa067c36f867f1346038c0ce8a4929f616442c287d881c70bb403195ad0d92208423880e31e62075a265c0291e5108de0b480c70dbe08dc4af8101087e27bc2fd8b6d03de1bc4265917504d23e7a196cd09323235744078d4085ef1d84ba542378202031c36f8237061e1df40b485c9087e02bc4f78b7316d22db45b88b77065a1ce417b881d0ed9227e3fd937b06471f6491b42378ce604042f4823702d20c8a2f4d7551df108de06386df046e257c08085e91ace05a42fdc43f13de2db45b98b6316ee1bc4322917b230e10248e545e9818e1b7c0808169087e4da44f78b6d16d61bc443b910d06b217a211bc101046e359c06386df02d217ea3ecd85b17e917ee21f936913de2db45b48b6b10ee0dd42f4c43f13de2db43788ef7090a461a2adc93b2b5908de0228101018e080c10394ff0d3e1a74014802503be08dc0b4830f063e25e211bd4fb02021b7c17686730ab63be4080843f1d3605a49b487fb046e48aa2adc09911c256b22a3cae506ea2ada174c91702d1031e06386b505d10e1e1c3837d2c650e1e5e7838917b10a76a979812844308846928d36844308841c683811a55088668c837b1a3d039649f8c06818f031c08083871ace039406e91050a8d039608083870ce6359c187831d053a031caf9804531d2081c0148025113e0ba44e88437044203940e3877b0efa1cf42fd438782020a7406386732be6156c2f4830505f6032c06994f302d225041c38dcf24a21b5a1c3c3870fb207524a0c6a70d52126400c45e982020a744f886732be6011417489d5129217a457882212c7117a63398101008a0a744a480c705d24da44f895f313aa156c2f480cd131e0a94aab8941292a088c3fc8329126e25c49bb843692e307244464941931e4da44b889a91281252618881df01de081a4a0d3690652) (ReplayFast.packedGroup 6 0x2096b8e8988902f182c00b8e0b2b4e0ba20ccc013004a38ac0cc44d7802e09fc17596070b82135a2d9c5b32392169c8de44d785d6005c13f960729d617ec40b82b10e3a19cc37095f305d6528c00b862b2d2e500ca7d84d70ce61b84af982b10e3a09fc4b989b4902f0baca518609002e09fcb03877490270e7c236480f92be512410147d9a2ce301a1c2c3851f35179e64c8c411906316464e85e7193d085e678832d116a1ed442182b93232205c6a941a39ace068c12b931f042e1b6a3dac7b50b4616b48fa47b5a40a169c8f9469f8fde1fd4b4b94f3005e02ac26a88e287eb2e8c5dc82b3178d0e5e5d085a92f590bae25487148203040460342e99e1e5dc47e942d99e024e7c8eb42c588560f2c1fa879501c5040660d880d1831038e2159598802f4e2408080170c120e5c01d805d05b217543da86df0d321a540b588c501c6518c18382c508760fa41f789df185d0b16304805d01c6518c18386950d321b7c34f947481c71a5c0b586950d321b7c21f80e32a2e0b1401d8201004a0ba2071c43f00ba00ec03a81f70b920bac07147b585b2035a2eac5d500ba3cf403a444b80ba0bdc01d942f005e112ca7d47858b1e21cca7d473980ba0bdc01d807b08da079c08297a085b30e5c16c805d02021ce436f8917087d1ce602e867306561ad4397c03b08723ba4a4246b7807638c216cc39700ba00ec00b860905b207dc0f68075114a2bb407a87b48d3f1b1c27e42e98dbe1ada16cc39700ba0ba416c40e3a46e06641a680e285b30e5c00b86090c16040416c86df0d321a5c34a8cef0eee1a7c4f789990d6f0d3427e469f8076045c71842d9872e00ec00b86090c1638c408b82d88a2f214c28b884a8b0b269420889a1056626aa2aecc451925041e285810688d3032c00a439b97de2f8c1bd8c18872f005c1c1c60b0e290dde4d989af0702275a191cbef0d6e3062175c32305d62f5c1cd8bac86472da45b2839716f1005600a979285a30b44191838f07062f62191cbaf06f22ec2168cb6b16ca0ddc5b642199ace0d1c07741a18ff60862068d0392bbd005e06887d9002e04042c288d705a215740b5805d06460c1c3878d7318ea235c01d81a103ca00bc46280ad01fe2d9418f8471026610ec36380bc834301741918d7318ea23140d084688abb017401d838983de006407a807485a3005c2c280d10fb20404168820326f605ac1c444fd817a15721c4c20311ae13f434d834d0712644c1d488c516ca2dac12c8b6689fb080c33986af04920b148bf843b31b230ec46287650e710b1616283af8d8e51d2168c01702d61f640688585002e235c34f834d29f61a7402e82d103e2135c9bd82c50e5e0c7c05642c5817a0b121a6c05d0d8e13f423842d18b0a1a7434f80d100760bb402e94bb0fb2005cc748075040e009427a914529f61d444628451075e0d342e082d0864700ec124834300e9035e0b5878481a3005c0b58585020203446b3801711ae0c8c34d94fb0fb21a742ba93c32b7e035c9bd938707130e244628b6d16ee204c5bd4389a46e26e45b68b6907122d922c2c01702d61612352cbef182e204c60d4585802e1e12191c01702d60c8a2aed23702662ec4c138bbc864704043ec80d126f64e1c00b867f058a02f449488c511ea203a162d23713720b145b68b7903de0e345b442c5a46e26e45b68b7907222d92151c06306ce026210cd237037f306460b881917dd0346080801711ae1f640688219058a45141518323112e06fc6d1855d07de0fa41d74323802e05ac00b8323040631d42c24323858a040400b87d901a208640cf867f0d3e23148a28999101e1144a7d42c581a2005c19182c50d3a561a162c01702d60b121a5c78d10ad0b161918101002e1f6406882190696073c46b81a104061a7ca7d8451058a43d41d741a198ea0cfc0d0843b07de0eba1a5c101002e1f6406883ed08760cfc1a5820329fe4fac34f94fb2876035c1d74645a46e300c03842d196e22dac5b482d118050ebe46288208647005c0b580170fb2034419188d705450c8e08080170fb2034410c81d7039a0ebc63a83230b0b2314234cb6d16c62dcc5bc8b7716ca20642f34323802e0c8c06843af8202005c3ec80d10432075c0e682030647231434f87d9133253ec2c285c0843310fc631816d16da2d8c5b989990de208641518b79071a2da463a8b77103219148e542a38d3a1a6c45d82028433473c77b822f230d034600b816b01a2005c3ec91452bca08645ba40d1802e05ac06880170fb243d423493f704061a94af28219075e266415140d1802e05ac08080170fb20c8c33981d7039a20940688dcf0dae1704b339428904b005c23447d9802e05ac00b86df0f0b23145ba44698ce61a9c25484688bbf2d0c236459b870e24ca2c8c99b0a6734b469083811a9511a646283af944a3124652432398c605b45ba42a38aea209210cc2191f9908de33f8d8f0f0908667be814b201d07a600980250409060607f802e818f0fdc15140538ab648aa00ec929075e4da200bc101008a031c17686df046e005c18282fb12be0074576811114fe045c3148d0b260a095c029869d0d364f0c10280250ae9014e0cf98e90ce619fc02981d307f60fcc05e80e30bbe203a029c5c12a1a1ff439280bd0556480c91b85df07e22d9c5b682b716c5007606386df002e007434d93c300a6)))) (q (q (ReplayFast.packedGroup 6 0x12c417b94bb04fe0c4418782492dae0be44e283cb2e3260144cb419b80760174a34849509320bdc3e4854511420bac88587f92d2e142476085972656205c0c397a10652109c1a940fb802e068c07d88c10b8503ee30483df002a1dec339869703460cac01d805d28d21a8424c82f70a6203ec22088490d3e1fbc0ef96970652142caef40fb8a620f7c339869703460cac00a803b00ba51a430482f72976005c13f950f048a03ec17f82272d465a7c1948997022606544f640fb802e00541ef81a3085a459ca8785310c121dec01d86a10d2e12c424c94bb04fe13d42ca819b0c1e048c0f680fb02ca0f4459d853d18e632546508c8b186a0f9c64f459593f20052298c0170d2e068c21787d889a70454034969f26550f7e0d1801500ba00ec12489c48347005401d805d28d21a8434b84950932182417b94bb002e068c3bd83df0b82170c4258daf0d3e1fbc3fa84f50052077cb4b94fd06510f7e30481a3002e00543bd803b00ba51a435086970962126417b827f0ce6214c1ef84d3048a07dc11c854107960f4c59d81650dae029ca8a89e489a718240d180170ef61a5c350885322ce356413f84d303d2480a269c0170d2e09fc16e43df8c12068c00b80150ef61a5c350885322ce356424c805d0a8a480c11b85df0a8108de13f81e88347005402e81a328c6170a0d1c0150d4200ec34b86090346175442941e99a7e33ec15c8cd0834700540d1801704fe1a8417c83cb04920c3c34b84b100ba0bdc01d86731676442c4c48353053a046cb8c41a3802e1a5cb314065a5da11fc9314015802e09fcc74867300ca134c00a83830e1a13640d186ab0d5e0bb43e787bd03d203bc11b41e987be14242988ec12c96095c0f442378ce609fc35787bd0f9e1aac17698e9062a0be439295bf0a620bbcb2587170b1650720d1c01707061c3400a823701de068a11bc01707061c3400a859503471724c74801704fe0e0c269823700ca00542f486b10d361c3433986291a16095c0d182030b020e7c28685890602049447087250f2b0eb415546b18ce657cc35487cf195117a613f85091d82095c4094595802e0e0c38680150b92005c13f82f90b2a1a6c1e59483070656fc2698311117a4e4c254870d09b2005403298e9114606f427a82ef0ea2476c27145958706005c13f82f92b7e0c5411b806531d21aa43e787bd126114d615c920286930fdc3fe859c802b134c032801704fe63a4339801506921aac35782ed0f9e1ef41dc83df8bd21c921dcc5090a62165cb25859500360f7a1a4c01704fe0054b0384d300ca08dc1a48219077214d4220832107da1d8c8744535802e01942698015046e0d2410c83b90ce6211a1dcc695108609fc3398315084e0d1ca2687630b32592c36585848433182413f98e90ce6086435686330772382c4f1434990ae019400a801704fe581c26982370f2a0d2442186b10d2a210c33987632c9614d40cc89a5136e0c7487492032852508242bc01704fe0054b0384d300ca19cc11b87950692211e2f48763114214d2421d755108d0d26c7483488f2b63a4339831506220c3c42383490d2a10143b1c5311c211016b258199134a26dc1e7c2a52842480a1a4c6090ce6007e4e68632802b134c0328017092a00543868349003e03bc22083ed21d103be1a388bc803f0d2400a801709a612c411b80652916125413f801f0d3603bc29a8d6721d216041f98165079d03be189830f05f256fc23786c90d8e56b40c98b8a803f12c42698349002e09fc00a823700ca522c24a98e90ce61aa43e787bd0e4a14242cb83f7003e03bc2c08762803f0194a458017046e005413f86a90f9e63a43de87250a12007a1a4c01704fe005438684d9046e0194a4584a9092a0d244508535084e101229ad4f30a6a165c1ef85948a6b14344df44058e1a09fc45e82f926ee56fc1ef84050bf513664af937b04050d2600b8015046e0194a45849504fe63a435487cf0f7a1c942848ec10b2e251c0c38329003f0be4adf846c802b005c26984b1046e0194a4584a9092a126413f86730c121a5c35085350f2a0cac10c83491d82165c2ca88170ff20054b4b84d909ea26c400f96a28ec714f40b28b74869319cc00b823706561824032850d2ea61424b4b862905564ec41d383490ec62f9a3cac6a10d2e005c11b8065291612a424a849904fe19cc3ca8ec10b2e16541fb87f92b32205e17c81ed03fe231a3cac6730a125a5c1558795109e442c3a9cd690bf514d600b84d3046e0194a45849505d61ff43fc96970a123b042cb81870652109c00b806509a608dc17587fd29161fe4b4b85091d8212542cb818706520be4350827f2b310bae34b84950ce6373c5c586d72ae250a20d1c75312dd01962698065002e09fc17596070ce608dc1c186af0f7a0ee45618203068e068a26bcc0d18122ed45ee8c0b00e21ca4a92920289a753ac38a4065802e09fc17596070b820bac26b801704fe19cc26985350d561abc17687bd00ca1c5e339827f0d5e581cb258013004a02046bd8209070a0f144cc45ab89f657248d8453589a6005c13f82eb2c0e182c2fd44d389ae005c13f82eb2c0e19cc40b86ab0d5e0bb43e787bd101e16aca7d80658a6a1c5c2698064880b1014c2d98ed103a307a032c46d2b7e01941cf82f91ace50f22d5c013004a4de41028d672b39168e2d585a32351) (q (ReplayFast.packedGroup 6 0xd9415540c7807609fcbae85b500ba0bdcc74867326560ca40c39495005202ac1048725039a1ef43ca402b8056005400f801704fe107402e82f70b6a00ecbae932b00ed00ae00b801f0e1a170401540b386021f3c3a8402b802e005400f88310e1a459c00b801f0e1a09fc00a96d5005652ec33f88291fc211fc80e402b818e02cc00f80150056079402e803b0ce651d423680ff005e20fc36393788057031c00a803b00ba005c13f801f31d20824012802b28ea11b406880fb06761a6c603402b802a00ec00f801704fe031c02e82f7053a15140cf85b50e1a0dcc1ce81d503ae046c1d98bed176a2f4c6028bc518566274015411b8d521db419640fb8d521b1c19640c78166005c00f870d26f502ce00a803b00ba0bdc00b827f003e5d742da80b3083a0f9a059c015003e005c2c0803b0e1a459c2e0827f040a0094101895f2daa19cc05986ab0d5e0d341e282150f8a108497640b3802a007c00b870d22ce170413f820312be1514b6a80b30d3657940f48fc08167005400f80170b021c3413f82030a8a1acc35483af22ce17044af96d506e6085c1c285e7075a135a00fc01500ba0bdc01d801704fe03ecb0380b3018e1724175824503ee092411c801f08820c5c1f783ed0ec6166200fc27f2c0e182402e82f731d219cc08d88430ec6007c34a83b90796175420240c78166005430480fb002e09fcb0383730ce61acc2e280c71922069c0b28245049207b42204165802e09fc07d96070166069c30480c7192217141b986730d66059420d81ed87d20fbc195869509ad069e2d585b30b46624c8d5419b81d640d48244199833241e48c8817122690666075904502e640c20b2c01704fe005401d80fb2c0e031c059805d02ca27142204165802e09fc07d9607002a00ecc329167018e02cc2e2805d05ee52ec33986e12bb210943158ced15860efc6e789bd0a7a326a063c01704fe03ecb0380b30b8a005402e803b018e07dc0f391a502ca06642258023254a47444ce89b713a6069c40e84fb236106663de83650795059613f824503ce581c2e2867322ce05943de86952e3a2764225416584fe581c8d281e7047207dc12283cb167614d4574808315ba0f3c541411b80760bb44e6942e818f005c13f80fb2c0e02cc2e280150ce6442c8b3811b02ca1a541fb80c705e2331a0b2c01704fe005407d80b32c0e442c08d8981063e459c2e2805d2b3e06640b285310795059600b827f01f6581c00a959f069a442c01d98650166171402e82f731d219cc1f8836507e61b6cb4b833b0695046e01d811b04fe619402e82f70ce6066c3de86952e3a5a5c6e786d7065202ac1b88d7705ba262451785eb0b1e133c1e4969d02c9066e01d827f2c0e459c2e2805d19da567c216819905fe07b44ee8784823700ec13f830f05f20d4c216811b0f7a0dc41e4938902c902ce00a860901f6005c13f96070cfe066c3bb80b3044e107428b8bdb00ba0bdc33984d30ec65e84b25818700465252113c54504fe5b5401d805d05ee52ec456867f074e1654113858b9cb22f32113c2390076017417b829d0ce61d8cb258023044e1ef434a96970a120d243e1858b1311089e339805d05ee1d8cb25802303ee09fcacf83d30796071c0de949505de089a2eac3652d2d165613f96070ce661943b1964b0046009410096a309ea542cb4b87bd05561fe41d68ae924060e144ff8a01057228321d3c27f31d2182401d805d05ee19cc17581f704720e9c176869507721d8c1e596971142476c4c5850d27610e9e01d805d05ee09fc17581e70ce61ab43de89cd08950bae13f867330ca1d8c396964a8167005c13f80fb2c0e182400a819b0eee02cc2e085450076017417b829d083a0bac13f96070a2e079c8b383a7069a008c8e843a784fe581c8b381e703ee017417b841d0a8a00ec14e82eb05da134c34a96d506e61acc26b860904fe581ca5d83a70a6a1adc58e8b191642285440583848a2f107401d805d05ee09fcc3284d300e90bae13f8673104a1ab2059c01704fe03ecb0385c1002a00ec02e82f7053a151400b827f01f6581c33980b30d5a0bac3de831710062622059c01704fe03ecb03801522ce18240cd87770cfe1a5428b81f703ce0f2c59d832d0a6a2b7458e8b210f0202ca29ad4fb0f32112a28bc695002e09fc07d9607002a459c304819b0eee15140cc834d065a145a298c2ff0f0901960328ffe8a2f09fcb0396d5201506665418add14ca066429a442d84fe08041e5802506e21e64a7d442980ba0bdc31483e7a65601ea175c01704fe03ecb03801522ce017417b86730d5a1ef4b4b82eb03ce2c5422542eb802e03ec13f9607002a459c304819b0eee01742a282eb28063812175c2372405066e88581a281f7182400a805d05ee00ec00b86730932125434b86a128d203ec0cd82eb194617243f98dcf07ce1dec28b832b11aa1ce21f3c0150336005c34b86a100760174a3482eb0b92182421485d50a2d0bae02e82f7007609fc33982eb06560f7e269807685d7017401d984303ee0f4c0e380768347092417c8427023a0d4a0cdc01501f61a8434b8609002e19cc0cd81a30ef60bac19583df28aa11021efd83100290bae01d805d28d21a84258849905ee09fcc2181f70a820f2cb8c80a9014e089eb4b83652f41077e286965a8347005c00a80fb033600ec02e94690d42) (ReplayFast.packedGroup 6 0xeac00983af15d1031e00b8127002902f630480b3003e19cc3ba80bd03fa1a6400e8417246e151c13040bd8c121dd401280170026017405e81f7018e0cdc5249236818f24a427e40bda8c600ec45294d08167007c009805d05ee005425698e90ce6260cb25852f0a5a5a5c1ee86a7069a031c256852f00ba0bdc29696970d5e114466e85c7016607bc44f40b38b8e14bc02e82f70a5a5a5c19e8451016602f418280fc818f005425686730026017417b98e91306592c297852d2d2e1abc1ee8cdd003e00ec0cf94630efa0e2400a867308a20cf41ee8013297619fc3a880c70a9e0342063c7510aa6153c27783b50442031c7cd813f1f01031e0558ff2816714bc02e82f70a5a5a5c059877c815f428c8b1825d25cd02ae2d380a1a4b611fc972402ba99247c200fc0170026017417b94bb002a12b429b98e90ce61acc1b9827f0d0a1f4cb0396f30c1263d466e98cd0bd6007c0ca89b7134a274c4eb8f8327e61ca490195fb28421b2c4ed401fb1ea01740ac961b07a615ac59d82ff03ee1f7c574847124061b2400f802b14a20ad452a402b85720adc53a401f94f629741598a96802f004c02e82f70076005425698e90ce61b8413a95d91706543c12288c9029a528c67680ab12e6637c16a81950c121eec4c1959d0b8e65443928023004a4de400b986329a2044c083401780760094100834313d23eca009c0150cfe005c2f280830142004c18683170632396438e8d810bea095c1528b991d1d004e0578015002e1794050801b05ee009400998e90ce6007c01593bd055624c430483dd1b1610fcadd843a8057179400d82f7095a19cc13f86852c0e0864b8d80c7005502be00a80170bca059400f80af0dbe617a057c1cd002a005c2f280a102ca007c08d89b710ee02bc7938f0e815f02840e68015002e17944db86f102ca007c00d82f7004a63a4339893105561fe49b48d670eea02bc07798e0839b005400b85e502ca007c00d82f7095a63a4339827f0d0a581c305860912621fe4057411b8bca5c6c2dd95bb13824da408d89b282cb0bb44e6411b936e275c40d86df26c9007e00a80170bca006c17b98e90f9a007a050c015002e179400d82f7095a63a415894a319da1c74304801f8f7624c200bc0150ce6028400b80ab003e0c3418b82ed17d610e200fc01531d219cc08d86df07ba57cc00f411b802a028400b80ab0ce610fc13f96f3018e00ac18a8b7f2bfd00ae33980ab087e1a14304827f2de61f4cc748cdd005663345bf8584818f390c6b38347263e4592055c4ad0ce61b8413a8b83294657cc19598df0c1210f4121802a802f028433f80ab002e0c6c18683170632396438e8d811d1a37e4707819704ae3a3c117817316f9005e00a98e9002e1b7c1ee87c707ae007e304801e802f02ac0508015095a63a433980c7002e046c4c18083254a4e740b1c99d136e26cc37888e5221a2a4c0bf910e82370054063801701560284c74867302360cf40938cdd08a23c9c2e386d10ff60c143a79790817b058c05e8821246e3e6c09f813b1edd049ec6692a5136e267437894248237005c25698e90c123374c6685eb254a26744eb89b70de22a4c1c68391135e07f44d240c7802a19cc1c186848157005425698e90ce60ac437082751706528c676871d2be60074c6f89730c121eec4c188030eea507416e89a5104607dc1c340a1802a12b433983830d0a0f74a5180ab01420c3418b843a814302ac1c180a1002a19cc00b84ad29460f74c7480c70f76260c34e8ac3010603ee1958988818f00541c180a10502031c79382e8818f0e0c3398015095a1a9ca51868507ba02ac9c380a1002e63a466e80c7319a054c00d93eb0ad6374c236831f2951031e66e93d127d66332055c383014200543398685002e0f740cf80c7062e03ec3e6939d015503ee063830f002a0e0c1ee877d095a528c6b38317063e02843398685033e1a9c077870f1e4e144423586c709c503be00a801731d2337405598cd125223dc57489ab134226dc15b920281a348dc6018da0818f0e0c05082810cfe31341c180a1002a19cc3429369002e0f740cf80ab1e4e1c52059c70f06260bf428894ff08d902be1d58ae90bf502ae00a98e90cfe33743ba98cd13a626cc4db8413139a1a744eb40a1802a19cc3428017095a528c1ee98e90d561abc26c82ed1306004c01282051ace567405740178642005a015d8e9061a0cfc66e98cd0026278a00fccdd139a633200bc673064a5d54af995ff0dc20a9200ad8e90ce6005c13f8015297600ec02e82f7003e1c34bae802b0156172405980ef0142091422083ef07da0cac068812705de2572050c27f0ce6080c2c080a127ee0e8c27a972b0556542cb3e40b38e1a172401d827f2eba017417b98e901661ff406880c70e4a1424b6640c784fe0c043e783cb07e6049a059c70d0b9202cc124803b04fe5d742da805d05ee264419440b3807609fcbae805d31d222f41018581060201d409196e10a1a21040ef40ab802e007c386802b034e171400a805d180a02ac604803b297611b403b939b0c86645c5fb40ab802e09fc00f870d09b100ae00a803b002e09fc00f975d0b6a1c3402e82f7297663a43398545106200ac27a84d9034602cc07d932b0652031c0c39495005202ac10486b127ee0edc47040fb8ffa063406887250a1261e2068c6730f7a))) (q (ReplayFast.packedGroup 6 0x134c07797a1014e02cc00a40a7814e20d2059c0d704fe022c03886a90c12324400997dd02021d940598001191104060e4810081df035c213827f00e2005c20e80ee81af09fc04580710d521824305801301ae51240fb83cb2a4e35a400a40d784fe022c03886a90c12182c06b830f0eee06fc00ac2270029035e13f8071002e00ec0fc81a301ad089e0008ffe83f309fc35486090ee9005e00b86a880e3022c685827f0d5218240098071095a5bcc0ac8cad18be128ca6a867709a24e5cb8782a903f2109c20e94f306e2163c1e841f987a635a40fb80e387ea480a038c27f0d5218242fb8013044e128ca6a80e3055201c4213841d29e607e4116803b03ff134c9f8407181c6004c113879104fe1aa430494d5094617dc305877522ce17046b480712406017411b81f9a08e33242a040e3844e19dc13f86a90c12535425185f70c16004c215969903f2079c071984703fe0be4ae282af29e611c426a8aac844f09fc35486090bee182c00986ad0932089c64884272fba1074a7991670b8201c42699471208e1504a6397a080e301c42fd422d80265f7413f86a90c12324430583f5240621d408081cb1d7e0b640368481090a43f45aa4227844e09fc35684990d5218242fb860b00261dd48b385c11ab2480c2fd805d046e411cbf88540844f09fc35684990d5218242fb860b002610acb4c81f9100a079cc2387752b8a35a4111cad125d907e621586a9061e1ddc0fc82d503ee0b143a941f9861e0c7c21593ab0ea5079e0f38243208e5d340fc81051be508866038c171022306a00ec7970039086603595e8842f18d416342158a5638f2104c5ad0b6107b62b78e4483d31d8418541e58b1a604a0efc6e730350756260857c839b09ac62e419d80761d320b2c4b72f19058e1928321054a1052039c7ed02d26302009c0732936004c4568fe4829b538c9a3824b040504fe18a832504ad049e917922b11b2487a08dc5c10fb1044e01d895f281a53fc1a88074820f53fca3140fd8c7a033c31b40f983f6466a077c03b01af39c403c40d1807609240f388c32f41031e01d807918fe39c204cc05701326394041803b06260c9c07c861503c64fc2039ce9b00e502f64af937b228a58d2059cfe71eea05047c540ab881214ca039c013115a019e4788f37247900ae0398e46803f3a6c50d40178c16286a00ad28b249611fc95540138cfe004c00a8bdb0c421bfc3c486dd0ce65014af985ff31d2005c10987f30416197ca71873d29fe331439240178dba19cc31094050dfe57cc2ff930931d2567436a8935104e4d841f5824b0416142c6f940158cfe2f6c00986dd0ce617fc35384ad0932188437f84f3280a57cca4d98e9002a084c3f987f90416197ca71863d29fe11c42848771155a011406b401580261b7433985ff0d4e1264b3686210dfe13cc494973f280a57ccadc98e9002a1fbc00b84550476019c760865f168620b44a084ca802f1884031806108e22d0c0f8865f0ee61dbc194850b0e490056310940510061c6c38589390c425014031806108e258845a1831303e25b2a009c8ad0cfe004c2c58015002e1794009801f0f8e0eac3e9939d0f761f3401180830a56017417b84ad31d219cc39285092a16155c27383b90b2e00aca268a79018d00ae33980170026017417b8015003e1eec3e698e90e4a142429584ad0bca008ca85855707720d242cb8ec100764cacafa8074803f19fc5ed8015002e1794041801f005652dc1f0835b192d00ae00a80170bca12b4676801f13ae004ca5d867301560eac4db89d310321ca419c9203005621dc378919908fe472a015c5370cfe0dcc13f86850dfa26944d782b903ee268200fc015095a33b400b85e50106004c02e8e7728c6007c11181b9296d007eadd971b095a33b421d811a802f004c01d867f002e007c18d83170632396438e858d285e3a346fc8ddb0bea06741528290803f005c009805d05ee00ec00a84ad31d219cc00f802b0f9a1f1c3dd87d313061c9421f8023004a518c21d89d10d2a1a7410493d10222054c077402b803e005c009805d002a19cc01580ab0dbe637c195827f0e5d02ae009805d05ee0054c7486730d6610fc1b9827f0d0a5bcc30498f519ba633401284112dae275c4e989a508824db439483e913b6258c4d9402b803e004c02e82f700760054c74802b07ba637c30481f319ba08b4a6b402b802600ec02e82f7002a007c00b94bb095a00acc6680ab277a518c87a843b2fde0c7c4e883ef07da02cc6d1944300ea629c05e81ef06ee014a05ec879155248bc91b857b1016275a059c05d28c610ec1f790f5277a15a42b186452dee0dda055c03b04fe10741ef402b803e005c009805d05ee00ec00a84ad31d219cc297852d19ba5a5c34286af0d4e43d40158da30a9e582403a402b802a004c00f805d05ee14bc2969697007643d400b86730d0a518c21d831f0a220fb4bf78c8d053a52ec3c6802b25fa49cc23f92cc80572f24038802b01560a24848401f802e005400f80b3010602f43e3939d01a24a940b140d18026017417b8015017a1f34c7487bb0e4a02cc0128023003e00ec06886950d3a0824102834106ba35ca077c4e701c103464e680b2818f500c6b98e37246d02f605980bd0dbe273205ec0b30942007c00a84ad0ce6031c05e86af0d4e099c0689237002e480c04180ae81a3) (q (ReplayFast.packedGroup 6 0x3eec00a9389052e12042428fda816b2014415818931fd02a600980a8815f20243f340a9a712402200ac0b5015220247468014815302d405780bd016e02a43f182311012004c045922b0812034441582cd1a99034668a97dd1a1d02f605a88091b6a0052054c809015102de05a880900263a5c00a40b5901219fc72c80148167004c85040af90120ac4054c71d0029029e051823480cb004c95d404590121f4cba2815904f210acbac879129c635a200dc8090b4e006a016c66f0e8500ae02682932c1d006e3f185c11ab500569c4802b002a006c01d802d049a3ffc0008ff130724a6c888402d80563a6c032402b803600ec0168013002a4ffc0158045022e029c3dd87d30f9a054cc4680a90e4a5a5c0f094cf0ece155c9d08d8b124902a605a86a4808b02a400a80a7003600ac00993ff008a4fdc1d48537033e08842ab855f03862dd460b8bd517c6303c5fc82cf171e1cac199812b016e63f2054c015014e00b400982a90d4602cc08040a7802a006c0158013014d0116009801527fe006c352802b80560114126934729c6041a022cad5022500ae01d85ff0d464694a06895f01e1007e4e4801f103a20546b5401f939235344088d48803700b400a811b0fa602bc08d802b008a054c00a87cd0fa61eec016801305524ffc06880bd0bfe006c1d480a9016a5354392830903c2362c00f89cd059e154408889248037006c35240bda9d201143e687d30f7602f416480a9016a4e1cb4b843681a3046c0158045002a1f343e987bb005a038c06880a9016a5354392830900f5034600a801327fe1a94a7180d081c71f4c02287cd0f76004c9ff80bd059202a405a93872d2e57948fe40bd8eea1a92015c01502361f4c016802b015f480c91b8133015d00ae00a811b0fa6004c9ff802b27ee0ea44c680bc805700ac00a811b0fa600b400982a927fe1a9463a80d10037006c125934681a30054016811b0fa6473c9ce961e817b08842af82cf038100ae00a811b0fa61eec016801305524ffc06880490c16441401584e50ac2155c1109203017a1a4c07193f724ce02d49c38e030799038e00d81d7310e4e4a05ec0bd299d034600a811b0fa600b400982a927fe038c34986a301a2480c91b813f05920ea49c38be32bca320209fc01b03de359c474961e81a31f4c00993ff01a20b249c3843681a312b406840e38fa6038c0998bb881c71f343e980e3101e1a949fb93870405038e3e980130166038c1649267270e52cc1fa8ad1133e47da071c6a515aa257c1fa859b239d035e5b48b6b06fa2d92068d9510d4902f609f83f48153054cc4680a909ce0444073406989023b42016c01504ea00b42ff8247029a4442016c275005a55d405e80690c6217ea034ce0b005a55d405e8275002601a406885fa80d3005401680b30fa655d405e923704ea004cb4c806912ce26b406b81f70b35035e13a8013042e0b5205ec015005a1f4c25682750026035c16481a10d5618c433a80e3208e02f2071c2c90862038c51241a181ae09d40098e0b05d2034620f824501a261fc16b40d7802a09d400993ff00d21a9205ecd63144902ce3e9939c805b3a6c05e802d04ea005405980d70c62259c05982c908620ea413a8013135a038cc898101978e2ee412c8be281c7080c66a87493115035e13a8e0b27be1c4c2fd80d1883e10c406b40b384ea02ca05ec02d04ea10ac059d6990bf500b600a802d00260b24053d3ff01a100b600a801327fe09d4016806995aa6214a06402da2ce17044e440178b5a169c9324015802a17fcb9f84f3023612b43538677002e44149878f272afe0c54190875b016a0c1c1b481a0802f0054b36828100d200b400a973f00d2480c00982a9002e5edcc2b927c80d3004c00a85ff023612b43538791093e01a203dcfb700023ee2034c3230166306460d880b101a305c4228c06805b089c7f8401fa45600047e3401b97462fbc15b8bc6802f0174aef803b049a01ec888811d2e0e40e200ac11b0f163a6c08d84ad002e004c05397dd003e01a400a80b5017a02cc6f880e3005a006c353810116ea32f479b87d6803700ec0f9869100f2006c252402d814e046c2568017002601a400a97dd0d5a1e5c0808fe50aba00b444e40bd895a127c297852d2d2e1a9a034c017014e007c00997dd023643d405e806901c60192034d267095a017401d946308760c7c0d18075038a072c03485671c06329a0d1c1f303c61a9c502977d2fe1038e9339709270e21d451297710c92381c68940bda4ce004cb8484ad0d525d5c35685f7296619dc3cb80b303d211c402e9387017a038a059c563039215aa00fc0a7002e10c4059801f04ea00ec122934330ea5342059c275014e1aa42fb841f086238540098d0b29e6079c05940bd8202157436840a780ca06fc053910b0179029e009811b002e029c4af84ad22161a9c36887970ff503c6078946281df2f8c60c838117a9035e12281fe81a3170411040bd817a286a063c97f277a1e6a059c46f2b8a0b5a053d10b26f6257c01d805d040e110c3ba877d08e21c3c46f4071851e2f1a015d3972209005e0388017011609fc354860b005600046db401780e209fc35486090026029c25696f302b232b462f84a329aa4e5c059841d002e034406340b384fe1aa400996ab07a635a40fb8222814f01c4045827f0d52182c00b80d7083a) (ReplayFast.packedGroup 6 0x3540e141ef816e529c0f7423b85ce556cb2b423580c65774c0597f1155908b62d491b883df038c01081059e8a121497440b7a00e008607180a103de008405b8105046a37ec0fd80010b5208b211acdfb03f65a442d484ab0c9d041605b81ef0142038c05e804327764df40828234846f1c2451e4235896a00044e78bff042e13246038901037a2e3c2bb954083df008410380b6804302dc07180a1004207bc25a8f390bb637740fd85a92ced08b66fb9080844f1124bcc42178b424a32089c0eb032a2e3a010c021022602dc6ee81ef816e12ac4b580e3014207bc25a821684475ff4120873e83df168478a81f6804302dc0f784ab12d6028407184b50042085eaa696768043085c242802083df02dc05093bb2d2a3774255896b180e02b4c7540b781c6058c0f780b701c6068405e40b78142038c0f780b702c700047f240b7abaa030c2d0900b200209ac2df803d094e116c27289850bf23c9c81094192baa017405b82851bfe2a1ca178163296661045a190390385087e2d48fa6842f16a477f41ef83de038c05080011fca18147a791a30312273c80090090cd61d0a0fbc5a11e7d07be07198b71d8d07b64e7954082fb1334aef40e381c64ae2076cd3d0899038e0768ff31bba03b47f98c11042e02840f680e31e463cd40f7866d02f9038e0768ff303da07dc07180a083cf19b4aa388b881c73044027922b03ce4eec071821f026e112423e849122a507b610b81ed1e6507be91588b91e6907b60768ff3182248ac0f3821703ee02840f692c725a61f6c3d5822f19b6340c6b381ef270e352c9b4899a83db628c05681ed182248ac0f387ad256507b687881ed204902b660880810092628c03193bb26fa56b44c798e52d2a06ec0c2822303d600bc5a180ad08e21c6c20c8c22844712ac0408cd912d2308c2c1880682c7058c39290eb0fde15d407d884e816f582c21785bf305a02da073cb432fd2039a10bc1f70446017401e826b042e5a2c94e849908da2d0c9cd99432b6607c467f8d010c864ada10bc05d08da01745a1821726bd088e0768ff3277637ec0aa937d2456013c1338221a56611348a6421fa502113489e410581023a7c28a965703d6041210bc54103e609ac54342118b7e1f2c10841ff80aa3fd46d48f6481db469c7f980ed03fe3cec09081bf16bd03b67f980ed040f12ac94e937d03e64d7a088d37d11163ce2077c90b0e0103b67f980a101da3a7c9dd937d02222ffc2b0855902c2301c91585730ae22e3c60d91e107f603bc25e839a81db010cb2b93bb26fa044479d8161245603b460a8bee81db07cc0769239262a2e3c03a8057033507fe08880a083f307c445441118b860444603414db14605320fbd4a71fe507b60268da883cf099c137889505cd04962df8159085e1f2cc1581d710a60d4409241e3832a066c5c641bfafca3cca088c1ed234d02860df80a102224ad20ead0eb1a0d04462428f4081434ad408880a1256a400c9be84ab00024a3c9af81f32539072e02e939b01fe070e2a09942837f044497241a79bee087c8e241a399f226120d0c03d00ba51448109668832f188431494352be2115428884cd206d04460cb92b501a264c40008110832f529c80141898c4264a4a1a414d808654bc79c965d2c9217c409fc12903d1046e12796492eaa046a099c2bd2ed25a9208dd9150c0a468c266851106260c7c0c2952b1bcd044e0ca82f1171d0446c2c9242820f0a3cb5241018cae4bda078c0372e910396adc920c81a3614492d40bd8b86039205bc7cb1e4e0124253842f077658342df852f0a5a3374429936f03c2232c6678206813352846bb953f0132065a05ad53910d22fea055c7dd199a183423040a9895602046bb857510f63334b2b4045834e1714603401b8f221ffc3c984a4802f241c47f895911f2075200ac01b0156005c00d80150026011405b80a91bf602d2054d22f015255b40ab84811dde1e1c77240b7a7123f6205ad22f1f260d640008be305463fa2022c08b008a0004c068fe8802f006c00b80aba7123fda00bc01b002602d400b80ab016e48bc14588d322b902de9c4901681574e2480640178026005400d80b5245e005c9c480ab1f7d005eb469271002e499489a87a70a42050c2a496b5122902d600d808b200502aea8780a989023b2200dc0ab088e02a405a801b0fc6202400980bd01163e3429380b6817b48ac20482b1051603444158d4d24ce0ac414597ed1a2902de260838a816b02d400d91f0816b005400d8013016e011405487e32a1e1c7405e880900c63c24ad6974f086220ac05a40b7803602dc8f840e3ae72149c8a740b7802a02dca8780bd852e286a05bc01b01521f8c00a8063016e1ed48f9851b0cde255a05bc0630fc62024009974f100a306a05acd4d24564da40718d3b003e0dd41a28d288157493400dc0151012004c00d80bd100a20ac05a81892596615200dc0b7002a2024009801b095a02f440294b50f225f749ff882b18be062435392cb000209fc0fe80ab2421006e05b85a7015213043f180151012004c00d880510560624965800124825bbc4838921103e48440458fd08037006c05440e3ad2a56b44c78cb5038635341c7839306f234146b683b11a7502f6b8b80a8816f02dc05487e3002a20240099389017a3afc05a8c1a817b4e24a8782971d8611fc76540b7a712))))) (q (q (q (ReplayFast.packedGroup 6 0x79c9299073225e1eac290854b123a215417a41e7a1de00d495c87ab229a1484051854b1232578443793fc83af073c6fd84f52456536c0eb81e724a641cc897923d044f12fc11341e78bb248ac01b81e70f3a0bcc72f8e61227a438429088e70bb6016c187824d265e35cca7f42f3888e536cc10914d097e5e6495c41e7a4fe48aca6d90ef2e0a111cc10914d097e148495c97df329e4aec0e2936483af3cdc0f341cf8b7a00dc9c88117029e0bcc24a948b03ae073cb7284352bea4fc20f3d25320e644bc91e84bf0a4211240f34307abbe0c1ca3a430b909e214c49488cb0b210c1e28685090c3e1894a35839905190c0687784df24990be62de82f90c52045c995821511410be6adc87f300ba16f4ca1846d0c5243b4286946a859310bc16442f58a0e4b12164c117059100b6010938900590bc6b9990fb21764344337828b09150bbe000928c85bb000494f42d7a5760b5c95942d9858a44ba16bd0ef229a0b160518ce683c7000494a40ad80024a42016c021297600b2053c4a920aa4a74303817d09ed00b6056802100263fcc0168fd5200619fc72c82c52012111c7bc81e3026e05647e480a71f1d0b1633f8e5902a6078e6df8d61201500b67ea900300423fcc0098447200200b480440ad94323f5203fc4b930f5008603f802123fd02360f5965680ff01fc16b80ad0042023415b95d5294e0b1205bc36d2d7101fe16b80ad00fe008405080b720ba47c48ba817903c63cec0ca8121058e2d3a0f1c207056d02de010905d00fe170c0508021016e45d41cb8179032a2e3205bc07f004202848b991f30b4a170c0f140ad80424764050802100fe47c417580b7088e0b64a6495b922364804293938a80ff0b5c0109203014247c416e807f056e0bbc6ee80ac85df0bbc8fc82f11822473a178d02120ba43241fc911a85df0bbc15b407f8142008416b91f105ba0bac17785a105e23ce4b2e85db09b6062403f87ab239e055417382671a3a480203fc5a100fe4d5c90089052cfd0bc68f8814d890a47f2056c14d01590bbe1038f0285bb008416e91d91e0612048f842eb856e47c216ec02105ba47c2174c02723b10b7615b993129910b662d4917485af00847dd42cf80ba00f417f80e708d90b368fe95b924010b260a881d6858f45d4781810d21910b168fe84851e050ade00091e6845b0004c9891e6816f1204781408d804247c2034d2072b724822010c02100d2497c05b82b72da202320ccc10d21b10236162822d004201a404680a1016e0adc0cc8001231a16a4b488901120e242443f945911360b3c16b82c702ba0b34891950321990b1e0009691120221fc16b80411212226c48394590b521b0c13382c9045e1c149098e6b014a0a1c14582c722750b5e89697d524210b3e7838e6b1dcd0b360528287259605bc3f4814521b10b26b3d9212858f018c31092cb08e21b641fd9796858b02dc15b82b982ae100215bc06900423f5215ac063131e244c0819648845b023405b822d1bf60d5c2578099011a02dc1168dfb014201a401081d3055737dc83a422d811a028425a80690042000411681d3099223fc47c8fd11f123e842bf84ff2bbd092ebaa8e46845b02340008069004208b4a13923e845b02840468069004212d47b08f890a4e05fc1254211af4210a20e9c5a9231906660ca8199171d07060ee87ae811b00849268069804201a4b26806912f6427c05080b7011a01a40e0822d096a132447f8861237205e447e41c19bf6401a0cdc5a9055501a6046819b00d2065e240811392f63b62034c19b016e01a4257808d014225ec010811302ae5aec0e092370bf64cec0cb859f1bed065e25a8447032e12046c98d951eb6014477a41c1816e01a4050808d0336044c0ab84af2d7625ec0e998550422120425a844730ae07046c48d8500a23bb2108c5bf032d074e046819b00423c3a089c97b0225066e0cd808d00d202dc05084b512f6111cb6881d32d22000448388ff28b2084484095b90cda5d0c81797c1207d0846b488901149a4d6c84e41d39bf6412a0cdc0a1016e25ec0348dfb022501a64bd8f67011a01a4050821f1bed04962408ed880d302340cd8069011a066c4e68001016e16fc10881592c1a1f2c217960b024a0f5c0eb81d3109e03241fd84812cbe3c92108c8ab06d5066e04680b70042066c805960d04221d0415a960d2f121f7caef42b58076045c0b18261826a5d920cdc26b116d023604692b881835574060408d81420234130897b0336130c8a68527049504d61269838811b25ec84680b701423fcc257815700825b44046922b04ce04d2159cb9f128a001cbdd42799bf63fca05bc021016e09e492f42af924e13fc24296c685570bd4b3f427984f202dcb238279016e0a960f7847f32624ba213cd2b9016f008413c80b724b10a8e935834f07810a7623c806684bb37dc83840b78142146c12e84b5016d0a5e07895b920fd09e613c897b04ba028414b9099090207dc6fb429780020a44c989083042f085c6fb429188fe4b7213cc25d0142146c22384b52fb65a4a12ec021249a0974959426192f6423212ec97b211a028422384c30a3619b4135828927b6001c6d441e7b022079c915424ba8120a24124c863012d07b60008fd081c7168406140b7ad2607b44804021816e008407181ef80024a4a05bc0b7040e07ba0e1c05d019a) (ReplayFast.packedGroup 6 0x54379802d010a497c02d823104d61ad4c08805d05ee00dc04082ed0ab60194236862900f25784a3a87ab0372071407f932b0d8e1b240f883fd273a2ef2042c0773262016c148805b046212e4c08847f0ab64ba4137844d22bd01de02d81d7046200dc02d844700ee004c25895a7055263740448267010a5cec16e81cf0002399c734914100a2487a042c0850002419c8449033058a408a042c28909ea0bc426f8bc280ef016c17798210462604412a805b00ee0004027961d265e438c90e804b09be1414431969a80ef00dc0a7808504ce045c03b804b097201f411496c484c300049204255853a016a11cc4b92d26146c46688fe84633f5402d9765044f64c40b1422182c656e4bb241818f62400a08ec26b1b91016e7f9805b302248aa02dcff300b65cbc02b8037002a0bb403b811d0442392c92790d729b20602110c05b2e5e25ec00982d680b73fcc01b805b002612c4ad398dd05ae48aa02dc05b2499079e41d96b680b74ae402d8ff332626044038d22b04de0bca02dcff3002a00b4379805b2566387cc08922b1e6e017403882ed00cb017417b80370c5211b403b807900ca4caa038c13703cd019601b808106c2021424a81f12dca2d0a02dc75d1fe500b637c80130ded005602d93891f760054a5d805a802b016c009802d002a536c0328dfb00e10196016806500b60054a6d8013044200dc25895a731ba0224133822720ea13d411390a121320aa417884df05163442113c2a91bd90886016805b002a536c0098071a0120aa40388f6680cb088402e805b005a005417b94db002620240328227095a5c6c2dd852b24560aa411884091542343c04984a50cea0f64284803b285e150cb4b8153038a533c07f930300e9089e016806500b60054a6d80131fe612c4c6e82a9046213d470f8d1080cb019402d42218442479c00091f10443016c74d805b002600b400a822129b600041548bc705120a2c844422180b600b400a94db211a016c9c480131fa63f8c7fe9773097e4ac412685ff10ce256474c976e80b7016c11382070442401a113c227044207ba113d2b90443016c11c820705d608e402d937d04ce37ec016880918221f6c103804f044230643d1822684430884915423980b609541308e290592129c82a929d00ba51449af8cf9047211b43b0939b2b764caa164c2c904c20ada164d1f104c3016c12a84a704c24d7c94e81f304d62ee212ac02d04aa1e8c8004255805a202402d826100ba4d7c48b8255183109860b18ff284ab017412a90552d1612642a080ff08d909563a381290fa907fe7b28fe303fe3fda113c001044d016e016805b1bf62024c0887db0a263062113cc190f4a487a07dc00120b1016e7ea805b2f1264c4bb2805ba3e24ae47f98dfb00b613d470f8bf880b73fccc088ff3006e053c0428117272200b46fd880924561f6c20487a51966352c3b3937506de34e41bf8d27060a0cfc6e997530a76249201cc51b2a8a2514be7402d844e00e402d80fb005a536c103821a844f03ec01c805b040e4e2400084b91bf64a34000937d04ce304489f921d089a4a4a02dc03900b64e246fd981125c61f6c97898af1831086e000908083af000491f41cf8002420a02dc02d0b7a00e401b81cf1bd6017417b805b005a00e40e7805d05ee37ac2de803728ea578403c811504365e84a3587f721d9073e07d80391bf600b40e784f500022fe49469891247d04ce22495948073402c01c8e9b005a00e407d867f1cb204cc0eb97651fa9075e02e82f70b7a0c1a0c6d26108fe4baa099c16301f500e67dd80fb026600e4016816320160854a3a94db2dca0634b7394db1ece063410a96e500ba11b4286947505ee00f46dd9009030e0a3c550814a831b017417b8dbb05f1061e31282552656650a099d00b005a03ec0998fd5200214acb72816300ba0bdc6dd847f200a577c237850d0c4a095499583fe8267402c01685bd01f604cc2178fd502c636ec23f90052bbe51d428685090c4a187cc169398826714dc01c84f51faa14dc0b588c510b6323a01ccfbb01f600b401c81332016045c2de8151085e07440c68187305a30dc0b1805d32865584236859321d904ce07d802d0072075c00086b50265075e2de82c8826750fc9254039a01600b401c96f503ae40440eb80fb000200b401c96f5022e536c6e18fcb1b823da47f3826f28ea650c17c86110452404c147813283af03ec01c802d03ae3a4c91996f50b7a045c0f7805d28ea650c23682f70436143417c946b2e024a7424a96e504aa411c38c830a83af03ec01c802d1f9209bc3d5816300ba0bdca6d8dbb1ece36e417c8579201100e608b803901f600047ea82611fc903ee8f88ff3271203ea0c0c2d924a9052e23696ad030103ee7f98dfb005a536c07d92d7212e4b1c0a582071822456494582272455052ec08925703ae43dc6fd92c725ae00dc91598af0296456429088e70bb6178487392d283af37ec96392d7029e4564c08922b0fb662bc0a18b7881f73fcc6fd802d03ae4acc9be8267182248ac25598a30b7a37ec04094db05ea424c8aa90f301460d6467396a725aa22143f9878310aa03ec33492c285eb4df41338c112456081c6fd94db05e749fc84684bf0441075e7f99811005a3fcc6fd92b3039e536c0eb805d05e5016e998805b28ea1fdc211865510a10bce2ec83012456)) (q (ReplayFast.packedGroup 6 0x4a4236874f036502fe91084850002401405f8fe4817302e403d411d8026401a05fc6e50c4218141238660815302a432340b9a4423d9a053cf390be259742558081286a06243ab81e880f73c5c03d8fd5014e6294c0884b7017d029e03d8fd5014e02e48c64115896e140205cc25b2262629425b866b263605bc4c7923e814f46347ea807b014e14dc6c680b90b5e243425b907d2062419429096b5122a12142a4907b0f3a5cfa053c0b9022a029c0154115a0fa045424294d320f502e62d7967f120202e452688ff10c222e40159064817309dc2d7967f11fe218448088bf0cd612dc05c815b005640c4290813d26420bfc1aa8548817312dc33585af2cfe241c4ac87551212226c481885f11fe2184480886d145641d408e98d52d0605d414a80b921690456a72907c821b12dc08a40b9809a00c408680b900de06dc2428334823b013425b960f10c223fc08ad6c1231901ee03d8f1681c7146cc9a40bfa42603a489840a986b2506a03dc71d1faa01ec0549075231a635489840a981c602a405f40e381c601ec08e81513022045425c847b242203a48964151822a6044139895102a2125c12386e50c425d44a4382db2be6084cc31415182a2121489b4151897203a490941158a6e40c4c0898610a4219b4832811512560d6413684c72836121a08ed07f302212e490c80e92275038eb0a807b01c60474930801320fa49bc1579194823b02fc009986121ba41f49379811227248cc0a18cca81c701ec071925b20ea0134a77918c822f632c8be40e380f660440719123206244d43d5826d04e6514c28d866d134e04dcc258915089d0456074906481c7038c25a80ef9a6a03a6136844c81c748bc83c826d0972113203dc07b1e3e031eb58827308c902a6009925e80f702a4139807b018e0a6c93040c7800209cc02080c7090a4912063d6b12b5a58bcc6884432182081203dd38904e60004923807b053649c48cb968d0cda146c063921912c209b4c818914818f3c4c34790de80f7286cb58807a815302a422484b3271260441398951092e031c294927a818f55bc14f95fe8153092c9c4981104e6491cab79249243244ecb33826d2d1a1132053c86111fe5cb203dc48524ed011605180350a4204f424d845711d60694438402d805a011203cc0570c3203bc03a4077af920a3c4a785b7014901c640480658dc60082012c057010612c4a9e889906c21dac1538fef11520874062402380b601947a7801580ca009402d8023182201ec032802500b6008c608816300b6008c6088065004a3f8c00a94db1eca12fc02a8ff529c23fec0748f8c802b0194012805b29c2008c608801500e201dc7dd80011fd23d8c10b8fec80ef008c032805b002a01c401294e118223ee40ff8ffa80e300f41768057018d01960118015005a019403b8065002a00b402d802300e21bca032c1150152016c0118c1102c6029c00a805b00463044054811500f200b40b182ed00ca1bca03cc1150152016c0118c1100f25754053900101c6400a08ac02302a2045c00a802d085e016c17681150b7a074403c805d32860bdcafa41158046054402d82cf00f302a402d80231822058a038c42f05da129c3e5960d077616fc24f852f00f2015c0f2807126cd01e627280788153016c0118c111fe501e677c936f1df9008e02d803d002a008c02b80a9094e01e46be929c80f3005402d81cf002a016c01180a9005a045402b808326ce529436281852b6e25d402b8083007a01e42a08984822b16fc08b815303ce0712054c02300ae016c01e801505da02a4063d72f00f2196422f82370c8102a602d80a9039e0052054c015005a008c02d95d5002602a403d80230026016c00a802d01520a1408e80c7118a05ac5b240c7ae5e008a054d4a500ae4d9c9dd80a9037606f40f280718eb6516a012c05b29c256e4063402380b6009410380231f75009601182b723e2008e038802300b601c401294bb018f016c01e801505da1bcc37a821532860454a3a875f0c96061c94e845f092a577cb72939a804b084402d8071040e005417680132b7200b47e482070d6a019480390010f5623140c0402380b6261467c805b094e415427284eb1b3a017401e801505da56e4016947505ee16fc36086270d8e558c3928023004a1edc3cd80c713c2213210ac65328e9084602d8071040e3fca032c05d08da143410a96e500c901c6038805b294e016ca70865080e3005402d8071039f3a6c37941c589da4b42038c071039e016c009804f00e200040b1937d252648741338001251a113489f407184f2004c03892b8837300ecbd0807480b706e40e2805b0459071602d91d9038a4e2402d8fba838b06e4000805b002a1bcc35981c508fe06e20e2c2cd23d906e68f8805b8372016c6fd8fd48373016c0dc81c53262073e6fd8162838b016c0dc8dfb2ec906e613c805a80ef004c03b40ff8026015c01d83d500f101fe25a807e810b0a2c8584077895a1f1c2df82ed04fe5c6cb4783bb2c3652d4297852d2e5621343ad969680cb017417b803b0421016e118805b29b6019403b8e532266499429394273022079492082a3242901de032823100b6015c00a82ed2712509cc08946324be013c135807729b2605437940779bea113471a4065846264bc02dc2312712019483a80773262016cc12806580ee64c4042925900ee) (q (ReplayFast.packedGroup 6 0x7d605f80cf003e132448088bf149a088a0ebc1f5019e075a0fad4a702c50796000946109910196067801f056202fc33f833100ca459a0e9d5210cc5074649e9684836f0a2c850408585120212070c0632eaa020cade93bb2b5a4df41899695011a03820d2c083008608d205fc1a503a212ac0db80be83a306dc80341c5a91e59fa0dbce9b034b033c92f93890225065e0e9925a824b033c93041139faa033ebb880cf0562114c09281d1034a01c40f281130902065c06841ad8c4250d4af88510834b61540d281ad024a033c0f28113097212040db826b28be3bfc02596d10f66101c78541b7824a18840d281ad019e0ac4089808f03a25b4404ec4af02ae39dcc9c808102b2027430b831905da50a4acb40cf819e0694b6881b6834b120479f81a503ca044c0e284810cae3bfa0d2d771038a04940d280cf035a09dc1ab804130aa1b9412398670c424cd4c0e86610cca5b243018778838b120479f847f024a044c0e281e50972114cc2a8a2528be012c6fb940f2d36050e29c87e4824b12040a18f46822707442408113028612040d280cf036e0004c2b82770e3a114c09284651dad04960d2814330ae5ac409241e78b5e16a485241978d9e37da0a1c143032e06b40f38481096e111c7768d851b125b440288f0a83df09ac67041e7832e050c14781e50cd6120425b844730aa3cfc77685212ae63cbc43186113032583a0cbc1d102860ac40cb41e583a2591a0a1c1c5035a069406795d709021acc0e8814282270ac408941d584de1eac4a697c683a34e240d641cf81723cfa0dec0132529046e25c81bc80e701cc08d41c5819e60440db41bd896a3b72098c35902e204c44319579000e0014c4c8262825b04ec76c835902e219bc1498e3f10c621fc45398ad0259050e229844730ae3bb477f964d02ca3cfa067c0cf034a631c0db40cf859606f40678f3f1e8a3bb4136814301ae131c11541bda71206de0d6801e834b033c78141918a12188466941878fe61b8c369416b897212d41814159895e055c73b99390b7614ac04094890c2e056410640a98cda02a2067c481003f033c00f8f0282b312bc04085650cf2055cc9c85bb1cee083c30b80298a120f8200fc0cf0052476200dc6f3004220246cd801b0b8e10fc00f414d8086020cb338234805300a40678f4f029905460ac96fe8053033c01491f8819f05440678f1682d31f7c2364151a442033c763411b83ee3d2a082c04d097243648c69213028a0412065c7570195046609d810582e255e47d68862819f033c0149221318e4962081d7771f9103d604185cb0a125922067c0cf1fa9037637785b908660a32067c02920023d3cc5b40bf92d60412053c21f200500a60148f030052029c15b40a9827a148413680a8814f029c01491d8814f00a405380bf049e0532065c1b72c464dbc27881d52705006600c80cb01ea033c11d40198032163c17380dd2cad038623886c9180d02360218b430a2200bc266808c817f053405f80df01c20ad44c780df2c9216244e19175223648040b291fe81c35924af198b302420b1c266898f0fa22d7205fc14d00c6560c08d402d8de60084404802c814f00a405f8fbb0e3a029c0a640df8b5e45d205fc02920ba00a47dd80bf1e72176c9be8267240247fca8d8187128902fe1de8fba815f02bc010402b90c200aa03dc0011e4900a603d8029017d01662648901117e29343ac805881af3d141b5844d1dd902fe9108ec680b30164886402b82f200ac07140b98b5e3bfa039c5a11e8101b643082932de25462015c4892bf100a603d922100f602e401581a50e3a054401481a9131e05bc7d3806301061acc29b96671e125d3c218936900e648bc46e806d02d60712039d693120e23fc4ac88f9046613fc05f406dacce046491740298a6e00a44c798b7200e592408198d10c4a5d54c5986eb00da133412895110a2101b6c5985fd2a42199a014c1bd00c65d540418537008e05a44f780731c666344b24862500da1434284898f06ce064415685890b26544411f8029005e035c30280fc81af116c22f84970c9a192c300879b31521f6a014c593055a143430f80471c6600a4070896b0c0a0bec9c1849701be1e6cae087db0dde2002036d649127e170c9b88247273631040368c2480e714dc0de89ef02d21acc0e7898f06ce0744082808300c6011c017853713de05a4baa81f5019e0dacad680730586035a0e8c36700c65d540418537088611c4156858903a22dc45b585af22250386070976d328e25f20e8c4a9012607d41b19382839f14dc4f78169127e20e20dec0632e9e4da47848431010614dc0de88c502d60dac0e2cb6d16d60c4c168837506f62da45bc82fd003209d446787dc837b1acc784853719d2046608c80632e9e4da421883132b5a599c12182fb06a654143fd873d0fb61c643ee87732b8a1c6c67541bb896e412c2d796c1120222fc526875920d100ae91081510a9a3d9c015836b149a22e2015c863005506de274950c82a30544c5b41b3890a42720a8c1a50e3a14dc0a841a588f606120c3c861005506169108fe482a73a6c0f740b980f6054c05c96b100f60606910816282a7488480440bf896a1684a1940b980f602e405f883302a605d624292ea82a714dc38e81e302a212e491a80e922c105464b584970612181412383c726c609c478d8bdf073e) (ReplayFast.packedGroup 6 0x142401e824501fa00bc0ec826280c3006ca3a801f00c219fc06f935f2cfe35fc47f89cf2f7a3e12030c061056219fc016c01b283200b203dd5d5003501ce48d900080c3006c02e846d0a1a51d4158867f007a09aca28935f321250ac6bf968b019227340f88bb8803f0174236850928ea020479c965d0e965c0427b947701aa03640f582e68037007c067801b1e2d007e00f801b00f5007e00d808500c23b1c039801b019e007c04e80ad18663cec1448f0b1dc2511c77640ad80363d02039c01b00e602fc067801f1bee006c08d8edd1db616840fa8c331da5023614482b32681018600d80851d8e0184040801b017e19fc05c852b015a167ca448c331e4e361c04640b9803630cc04e8f3f0972006c05f867f019e007c13580d6815b033c00f80bf1bee027600d8ed880c312ac04080bf00c2027429581570b7664e473b9489094a0b9c27584e50f3a19a41338689015a186c2e78f38815b006c067801f017e0b7c6b8894d1b210276619801b1e7e006c7a3801b019e007c05f8f0b1db236140ea4061803602fc067801f056219fc9dd80611e9e058437982a91dfe2f1c04e8f47025a3bb2030c0cf003e0ac49dd813726fa099c255801b017e19fc03086350de65afc1548bc7013a02b405c822b03e902b61448eda813b3b4c1478f1080c3033c00f80bf0cfe529c030408580360214763975500c6010c6ef809d044a3ce42ed801b019e007c05f8f4100e612d4b3b4085810a006c763975500c6377c0569901015a018c6ef84ab2eaa020c06580d0815b018cac184ab0c6a006c05f80c31e8e4084c8284b7039e3cfc02c8f0a813b010ca538c2c810b006c763801b294e3d0a020c90f2095006e00d8041316d018615886f30552018200dc485010a027400d8041015a01340d940ad80363ce42ed8041036602fc067801f09722e7a046c52b1a2e468428483e11c75006e242801a805309bc107402184fa5e2c0ad82ff03c220f4101401b80360104067925c803701040108ddd236e018c6ef801b2eaa0084b688f270102010405f80cf003e48c48af866d0e0604ec1ac92e50df6345c01492ec804302b4baa801b00c6377cade831326fa56b4b3380810082033c00f80bf056219fc070808d0662580423895c7004102b602091b7017e033c00f8041186609ac056821125b903460318ddf1e725974b40813f2c9102b602092308037006c10c8085808202b200dc4850036033c00f82b1055202fc33f80410de601860428bc68037027403084af01020104067801f017e0ac433f80431bba5b4400d8d470187010c031808102950186030809d80823c3a030c0411e2a027405f8041019e007c03080c3182233a4be4894510c24ed40d940c380c2027425580bf0cfe0104067801f05621bccb5f82a9178e0a3c0dd409d80823c3c067801f056206940208f152cce01040308ac1096e02fc255804300c6020402080cf003e4dcc674990502950196290800e80c305d4020c04100023f94030804100ca044c0c4936280cb01040898f4f019e007c03280bf018602747b382392001030e020806120050276020900880cb01040008fe500820184089964926c61334a914041a94e010403080cf003e02fc158867f00ca01c406880cf003e02fc93185a70555019602094a7042d0106067800100ca48fc127804080cb01040408001008612ac12780651bba0d5c73287a080cb12ac302845909b601041278061019e007c00080bf0cfe01940f28909013a30449be93bb009e099c09b812703ea4a648a0866d0a4e0d64233409d8082093c030806503ca240445f84ab0c0a116426d8001017e03e4947928d12c2236490e81371c0101060678061294e5a3404e8635003e000405f80412da25264092918d03fe484a04ec635019e0004a5381f70082033c0308081003e0ac411a406183ae018408980cf003e02fc158867f1e9e25ac04e810528de400480585ad0185041604e80610c6a033c00f8001017e313c8048f67276a218c1068866813b075c030811312d612547a780cf003e0ac405f95ad049e634404e82870c22189480490012d4a25644838c5b20165b94153409d817e263c0b7900920023e9c7c7866b096e4c6a030c10d2da20184a5381d7019e007c15880bf0cfe045c310809d1e7641d40829130822f5b4402080810a5612bc25282a905c2045c2dd993902ae522473b87470aea185c33e96e50e3e1c8430f85f30bae084c19484f904165efa08bce0705523cec090879716aa2efc0cc811680c3529c08681d70c6a599c1ab96d102865d5403180810a5612bc25286211b06187403087572f96084c28490eb0c0622243b84143acce033c00f8001017e49848c69213096e07fa086d4a7019e496410a84b9009a529c08680cf003e02fc1558b870286503a10ac10d294e085210bc635019e007c00080bf0562381c10a804d0972583c4318867041a498210ac0cf20e904360eb806328be0432108c5af041f4dcc0a4822a821b529c067812524b212dc0eb96670c6a033c00f8001017e04344808907041b2934453895903a107febe088b1115e293445388fb03a34d04be787310c7e0744bb741f7a482492425b80cf003e000415880bf03ee604489692112c2e11320fbc0cf0efe04344808907149a229c4ac84b7000202fc067801f2cee0a2cbe7825f2ede1ea40e8c1db03a1)))) (q (q (ReplayFast.packedGroup 6 0xd84a5088990136063c03c83692a22160c36286cd03725e841a88ba317c65ecc5d986a51901037600a907481af006c25780810aca02fcadc80c304d60324068c015010a014a05fc001003600dc00a81fb2c2e48448ea8407010a41c46bb8361113201e43628bee8173631c052c09d0056088400d409d803e027405c80bf01a225ecb6880d7014a46ec85084af010214ac252801b002a0634a3a92350c3e101c6fb947d0cfa167c393816f0fe1029605f80d112f6035c00096d103f6489c1359089010b0a240528085115d035e05f920081a3005493040bf80365b4405f897b01a2035c06c904b28ea18440db90692d4a5da4be040d98036033c083895312b6229c43484930c7d035e06880bf03f625ecb68982100020a3c90e80a52ace22ba068c0bf01a250b425780810a56129400d805d2da200dc00a81352bbe51d42e9867d0e1615d406b85030ac605740b440d78b72161c37a9203087e54ec6b440d1804e02fe00a801b0dda41d405f80c304d6032400d80cb019f1844a3a40cb896e0a3c083895b12b216dc4348907057e3824a9c40c9802a4632061c01523b102fe0008015247d02e600d8163326202b204ec01b013a02e401b840e81730274138801b0076007c1ab816300ba0bdc05681352bbe51d4284850d0c4a187c3df80b902460ca40af82ff08360f4a05cc2452a1e1094b9e864b3106611a04ed8c72012006ca87809d00ba0bdc158801f06ae02b4aef94750a1a18941658f6704da0a4c042894502065f1c805879d01b902b6bb2802a813b631c0b1408590c24d74c03960e80f70174158871d00760914a31936b303d007e00d801500b660c400f4061802a07b2017c31f2df500ae00a8fd4803311cc9464015803600acaea801b005600bc0118357002a016400c8f668057006c0b181110002420400cc01b005600bc011801506ae006402cd4750c4e0174236808109563ce4b2e81e902fa1d5c9cd96e30e71006600a8019023900ae0a98019805600640308015011e016401780130ce2006c017802300f600aa00cc0150056006ca3a862700ba11b4017802306ae00f4042808109563ce4b2e81e90eae072c00c81c301cd02160158059097200bc0428fbb26e63f22042c01b005e008c03dc1a1200100ae02c8163005616bc6fb807a8057021401780590002479c000802b1bed0216000928d0002006c017802306ae0054732990080f7000401791e680cb00048f5866d01c5016600d802f004607ec02c8061034201cc03240618036017423680810956641479c965d00c2072a032c01b005e008c6fb8f9c80b312e40328537002a006c017802303f651d4313805d08da0d5c7d39181010212ac79c965d03d21d5c49f805880cb006c017802303f606841038fa880c3006c02e846d0a1a00bc011803d285500be00d98310301007e000802e802b007c0f180011d360052015c5a9251d005600f9293002a0184b68801b0056008c00f81fb00ca176c8f3826b0cd61a1c4a785b72f824872032cf3900c3007c7f2402f803637ec7f2402b830a007e00d81a3002b000400f928d000200bc0008061003e006c00a950f0056006c03280152a1e008c012801b00464df405e86991e7100ae00d80230efe07ec7db802b1f8d019600f801b002a543c03084b700ca006c088801480cb006c01181fb1f6e3f1c9b98fec80c3000400a801f003600f403095a71fc9018661984b70036543c011877f1f6e3fb4b3f8901120e2934453895900c23facb3f890712b212dc145976f04d659dc31d81c480c3114c31a81d0802b007c00a82ee805f007c94a40159d360052015c0032cfd005600f802b03f6006c00a92210002007c7f2402b805616bc00f8001005e47bc8448df7255900be000801f252612dc000802b0b5e007cb3f8901005e41640329032805f16bc0008df711e500ae015801f03c500ae00f802f244200ac0008f62805716bcb3f88ff000200ac7f4402fa442007c01780011ec63ae425b85af099223fc430890712b224044538a4d000236c46d68fed1fd619ac08a82931c7e0b94b52960f02ee184c0038009316a099428f851c805f00047b1801b0c0a4a7424a936309b6094c25b85af099223fc430890712b2240445f80011fda19acb3882931c7e1aec35e8fc702de18443f08f1b03a61672016c4b72f3659fa00fc02d0036007c017801b2976401a016c01b00ba0bdc01e8015268a224411e891726be0c74a3a94b3208e64acb45401f803e19fc016801b005e01848098061003600bc00f807b201a3ea47b4806d82f23904b48406180f6007c03f8061003600bc0359897202e20bc7d8851b099253bc47f80092a89018600d801f00f600bc03f98972cfe23fc0308fab00da3d72030d8972cfe23fc801802b1ecd00be67c8f38803f006c00f9009005e12dc335801b28ea184400f807b00e63da4b3f890712b20a4c35d402f80c200bc133801b00ba11b4286947506ae00f412294f7010a173430296ad0c5a0804188812301b617bc24c9054810b0174236850905ee00f4b4583950406036c094402f896e19ac00d94750c22007c039967f120e256435d807b005e0a4c7ae402f896e19ac00d94750c22007c039967f120e256435c86bb07ca15bc2878901149a5f1c1e1898711a234742ed968b09b61eac3cf88a7117e01847959457253a1264b45805d08da) (q (ReplayFast.packedGroup 6 0x914b6d95d9033e00ec047801327ee0b540179883024604d4bc44019800e006caec900508fe007a00bc041003211fc00b4041802a463400cc0150036016c00c9831000e006c00a805b0026138479b4019802a006c00c805a805b001c9c4802a805300040de8006803f006c00cc0072bb200aa003c01b000e0a94003801524bd005e00d81fb326246da007c19f002a065a003c01500360064014802d00c2008c003804100a2007c23195b901e201fc032866d04d601a40f396912cea240452697cf0e62003c14b90a9088e15b2007c26b0cda240445382e3149a5f3c483895928b20a2c007863f2f821d5400b851b0a4a148c0e04069802a411482684470e85019600a801b20f2413c84290a5088e059481d401f803e014602080070036018400c802d0052005418180ad00a256e4078905720be418c079969080a3001c030801b005209340168dd901f50106003801900c2006c011802d00525b44020805108c656e40788065210a414c8378703207d019600d80f12b7201fc23185370c6a19ac03280690b525a444808907149a229ca2c89590eaa09ac14597c12cee003cbe781d12e26005c2f185dd0a4a52e2034d6d1245e5f3481d4065815e006a028c041003f00b4003801b0032007ca3c821a8083001c030802d0052006c02080512b7203c48314051805a018400380ad00320054181816b003619b4052947901f501060168061000e02b400c8015060605ac00d866b014a51e482e4007803600a403080230032001c020805100d22e04034801b00ca56e40804069803607ecadc91c10a7e471a028c0512f2a37da032c0010cb64a62028c01b0046014411c91b280a3006c01191b48083001c00c8061005a00a4020805117020264028d6d10036008c0fd95b92312471c4b2910c808300b4b688007003201040cd8084808300b4b6880070032018400d80230082037c22380eb221a149c05a4041897200548c88e1d1c3648bc22380512219001e25c801900c2006c01180290c6a026c0008007072e132447f80410172019488f806880cb12e400c80610136006c0118007072e132447f800100ca47a2020c4b90036008c1cb84c911fe218404e84b90036008c1cb84c9120e256400091eb0526033cb5240078136000400c8061003600b401b80292da2473c03680b90b5205e4a779691000e24044848a4d114e226c05f8135021206d402081b0817f0064030802923de01c4bbb9202817303948f5406d80c2026c00c806d23f502be078904a815b006c01181fb01e24102052c0150036415c0788f3b23aa431cbc19116813b05e471f409b8036038c030c02d01a202e4016404186f20e3cae6402d8056006c01499312f1100a600d802928f211fc84e809b003200a4016847f008201842d48df723f9026e00c8029005a010406b40618082006c011947900c211fc90590ab034e42ac9058099ada20216917826f0109018600d802308fe4712020c01b28f202e423f80bf28a6026407b8951095e4b94020819500c10266972801b12a212bc05f80410b5201ac0ca80610ed2220c81e40618b52254425781792a85010602091871e264312020d1bf20a21684399910c805b5d94014401f80360ac4011801503f600049219691120221fc01680ad003e4844bd790d527de44b2016c01b0562008c0fd96911212226c2d48001002a5b449088e6b225900a600c8015003600b4158802306ae00ac0008029127e010412580af0c5e1bca020c01b0562008c030802980360ac40118357095e026400a8029008216a41554061927e0382020c01b05620322016c01500560374a644029802a496a00fc5af0051006604d801f01fa01844bd801b0082027400c85af014a0174adc846f0c22195c01690a0814b000432b90808033010404e809b003e03f4030897b0036006402e95b908de184484c92e104d6032a04ec0410136007c07e806112f65f6415b905d0036017423786110c6a0b34b3f890712b20a4cb5240418136007c07e806112f6006c01181fb2b72039c020904b03f6006c02e846f0c2256e425c84c9120e256408391ba808307ec02080d92375018600d802306ae0054052809d00c2040c000824b252e0054000801b1fa256e47ef98d1096e59fc308979a820b005400d8fa101e207ea081c0a500c2006c00a8fb501e20ba2030c01b0046027400a810500c2040c02e846f0c2237dc016829680c3006cc988060820b006c011809d002a00048ea805d2b7211bc8f186112cfe241c4ac810e81fb026c07e897b01ae04142d7942d1bee6092082c01f052203f206bc01b0046035a081c001002a097207ec01b0076005400080fd2e92019a07ec01f0136030c052801b0046027407040e78036038e011917481c3005415540df8036032601180c88137026c06ec0b901a3006c03ec27328a6091401b808118fe067403e93431e26183a022c4df008902fe00d827328a60dcc0ce40b9803609cca2980372d520672056c01504c1029600a9258813b0054a3d409b8002006c05698451fc9007e00f809d01720294b68809b12f6006c05f821b2b72609205fc09b003602fc06e80df2b7209ac06840df800209ac042921c81bb006c0fd95b901af11fc8db40bf8136006c15b95b92859026e257801b0f1e020425785650a561d5c00d803706ae02fc02e95b905ee035c06e978f1aee) (ReplayFast.packedGroup 6 0xc01d80070172032423b802b0a6e1b94a2f981d00225aa406787db003a2f0201dc4df0a6e01ac00784f5024203645ad400b802e0ac438e80370076002c003403b85621c74001804d00d6001c05c800f08ee614ca2f981d002201b420780cf081603240b88977023100de03f80a1006e000c026803b09060444158804d00e236a402680c3017e029403dc4c3088e09ac0809325281e1ecc04685250a46102420185e30bba1c1a01dc037000600ec24184c3088e029c28d8073014605040bf94970d0204ba01dc71d006e000c00a8017017201ac23b9853035a607408385c131d601b43d1810c806f000c01b80a1098601340648527281d00de07280068007000c012400babae0562001c099007601140038003015e01fc01d800a806b02749f780528017002c011800e801700ac01b801500f6033c0a28407001609bc02a84bf08ea19b4a5882bb014e218c11487ab149a229c46d868b2a6e0e842ed94808017005403d80cf028a00dc12680cf04de00d414494b110c621b445388ed2a6a002c0ec801709be030422b407b802a09f401b807a80fb14840b8949c80f7015425f826b2962041404688630452176c453820503b254da001c0af000e5b440678003002a00ac13787c0808b001c699981100f900ee02280250046017401d966a808b047401295b900f6003c057805100fe02642f08045019101ee03d8006823b005c08dd8c7000d045e9cb910b2cad04560a08c5682275b440ac41119b52029a087ce6f2f9d043627a80011aa901ee02e82f704e60914169807a820319b4144810082071b8c3f98103274d04269ae886105124b1409595fc820f1c3cc1f410584d65b12081d4290db1025e14481790986146c04b940910c504062618527197e555207ec0cf04d2038a07dc26b0f6501262ba804881671314059910d01d25ebc06740abaae6218cabc4049809202aa07bc01300e101666f5805881e71c4407940f5863e084a079c7090e1e1c2c278962281e31a0c43140ebaa92218a073c01b2da2033c2578951002a0a3cbbd80c881cb12bc4a8801481c704ec09840018002387a070c001037d037e000885881bb0004b9c40b1800202c206dc0011861036600097e481af00046fe40d380023a52068c0011d15033e000922a819700047fe40c980024532061c0011d1102fe0008e84817b000473f40b980023a0a05ac001250d02ce00091ac815f000495c40ad80023a1a053c0012581029600092c6813b000495f409b800248f204cc0012499024e00090f0810b0004861407f800243ba03cc001257501ce000915280db000495e4069800239f2033c0011d01019600090b880c300046fc405b80024542029c001229d014600092b680830004964402f80024a12016c001250100ae000927e805300048f2402780023982012c0011e65007e0008fb880370004846401980024acc00091a70572001a00bc0012565005600091f0801f00048d3400780023fca001c0011fe637ec8d340018002000c00380130036003c0789008801f0004014400380a6000601680070026006c001950f0046003c0008015006e12c46bb836101e20094ad3807903f65e542e18017017a2fb43748638802f006ca8780f1004d0056007801b0006543c0118073096e0062000c00f0036000ca878023000e004c00a8105005e005c01b84b11aee0d8407880252b4e01e42e180c300022fb42039210802f003c001801b2a1e008c08284b7002a3ed47eb96c10002241c7e889591d45003e00d8003001e64bc00d80032a1e008c25b8017014e006600c84c9120e256475181628033006c39b8002802f005c00384ad0006020c25b802d0cfe396400d8093003e000402d81632bbe03d4c6885090c225dbc4ad803b049a16dcbe080191f91007e39b801a801f007c00b802b001e006c001950f096e00547ec8fb500023f44aef98d109fe1844bb78955124615fc7c4402b802e001c256801b0006543c0118083096e00b433f8e590026005437680931b563ed40008fd12bbe03d4c6885090c225dbc01d824d12b616dc028801984fe59f200bc01b0006543c01181fb01e23e9a001c0170006019c48784b70036019482e80012cfe01048404003802e001c00d80670056019400c803732164174834909b00065a42015c01b00d201742378611000e019c032802b0a5612b425b80170026006404080373216129433481b700c241a2034c001002e4202033c01700360194011904a80cb001c00b801b2bb23d9a030d76b2f81014e00b80b3000d00b6016973100a5016ebaa8db280a700b400b982480a30054be08fc48057005c82e401fa712001a00ccf67002f001c00d80190002005c00999312529006600b8007002600540c64017800e4e2400d8227003e005c00084b9002a006c015801900ce0a44b608041920e623ca3a4019803e11fc00c91fc8057006400b801b000e00ac8028281125a47f4147801500a65dec8af402b88fe007e0158017003e023c00c8015000e004c7038017097223fc430809702e244c2017c015035500ae017802b0032005c00d808f000e004c00a892d1c0e4764909977b226100be00382810055007e00a972d24b1006600b801f0032001c2ff86eb2e7e006c12296db2e1a57640cf803b00e600bcc398163026a444406d80d313de20dcb27402f800e09d4375973f0036))) (q (ReplayFast.packedGroup 6 0x8a010c06b0241000e012801b2a1e00ec012801b002651e404c8003019e30cc003400d8bda001a001c0250036543c001800d0076006ca3c8099017216343dc401faeaa009a006c0ff0035000e006801b0106015c0018021000e65149be80cd01aa07e2006c00d06e6067c00f887d02da006ca878373001639ea00fc373033e059c01e400d8036543c13380df003e00349be8098803f09a400f40218042006a006c19f001900f600d994506c202642589478801b003400d807f019200f40129855298a018c4359329288205bc04f985700260a7c4bd403d8a6e51e4009876b019500ce2d293ef02e602da001c01b00060086000801328f20262001c01b2a1e008c02b8083007a008400399452cae12ac9be96bf03d607cc03a80c502cd00060018000804300f4253845a8037000c00d40198042014c09c8092801b000c35980008013529c04c4003800e000c0198017011e039c00c4003800e000c9c480ae800700cc26280033022033c07480c88007003c0068009006613140108003019214840518171025e4dfc43293070049000e004800d000600cc26285372bb21554057866b009201f40644049888e0262006c07f0013003c006803300120322006c049015d002602a8009098a003402a4049807e000c14195d904f6033c09b8025001e013401984c505260254431887f30520322001c015000600cc262804900b202bc064800f050619bc07e4059802a000c0198023015e03240128283276a03c406740498092033cbd78002809319fc00a80030066012403b80b280ab148433584c501562fec002888730ed000e9c48003019e015400a80af006601dc007405580460154026802480ab00cc00180cf002a4d2443188a707820322024c02300665f244a28861276a0092001c049001e000c04580ae809300cc00a807f0192028c0b89877264e54e2001c08f0006005402482a900660a3c29b827d182201fc27a809909be07ba024c0c9002a00cc335828f098a015404280490012003600688ee80ab00cc33584c5001e01f400498ba809305c4ab982488067000c03c4021828e0082000c01b0076046c01d950f004a01e400b8049001e096c0158055015e06a4a2992212b5a263c04c828702de00cc02c97af00fe00040708881019101660b78137002e033c13680ed0191015601d83e3000d012601d8079000e4e24c0880af019e09b400b80c90092033c608815504ee3c4c03f84f500020452024c0c901d21114260802b2cce028201dc007001625ec04c803b1bba003c00a96d1019e01e4be680c88077005400580af00f2005c01d800f000e25ec04c84ab00925afc0674049af925dfcbe0403b801625ec04c80af000e005403c8c11029a00ac02780c90266033a005d389000d000e00e803b001614dc33f8003000e020425592211822005401180cf004a01346d480a10eae0124064836f178100ee0058007000612ac040800f0a6e19fc047803b002a0a2461980cf00921eac2038bcb0fd62fca01dd2210005002e01d80030cfe02f40038017244230446fd8113002a033c01280a104d6013426180fb00161024028807100d900ee01d8003001e001c00b866d2da2033c6a3826d00fe032439180e3004a12fc02c802a8077003c0508007002e130c33696d1019e09b404b403784de0b02010c13d00c9000e04c8003003b004c0574003806e015400e82b1004600942418051009a000c003814f017a008439a80c9002e00ec036946f272100ee290826b051219b402680670f46234ca11803b019e25144a5894f05fe21849ae810926ae16dc13e8ea92bfa31442a596d303b607740bd873b09ba0d7a010c06900ce0ac403d80a0803b01540018007001e00740128483011a01440018f3b002e00fc01b866d051209ac51b806d28de021c0648137004100760078037000656e406480510bc219fc14481cd2ef608a400e40558006015400398610029015638e8007002a032402e8025009a02e422380370006023c33695550142015404887150fe6188437280f5030e19740ef849f0532618c11f819308661dcc085859d0cbe1d140c84091801e005c09e817100da172410498b10152245406788612652056c13b8091091a096462c405d806e000c02e95b91e76005c78980cf0f5600fc040867f04e6514c122849d08d217441368e551779015679d8002806f001c0018037014a03240158055097e004c05780bd007e1cd400b8521017e503c00a40bf802602bcb5480ee814b001c05080370056015400980af013201a4033800330c2005401180250906014403dc0f700f601b201bc007006e003c0158055097e004c0578099088e000c064935510c6293405f80a5002d02fe04080bd0172004c05786bf095e14ac334867b065e5172052c66d0155025e07180c8806f001c00980af0132000c04680370029023600780a1011a025c00b408d8142111cac582670202032201bc00f002602bc0018f3b1e26005c7228d3501520322010c52102e203acafe401d8042033a001c0130005002e026822f2d89000e04c80af00fe002c001806b0e29002e00580370006007400384770056023400b80010c4200540478629020601b43d180c90a420504c92854a811b02f4089403b8cda09ac08792c2803b01ac0038015001e048406c826b16a609f406781af0191002e00582b10e3a) (q (ReplayFast.packedGroup 5 0x12ac021801508ba59742ed84db001a217444988b100de0af40258005050e02ec02b886b02de4ca4999812f0036169402d40258062101c16088b1116621b442f806f000a597426d83da801b2934343400980ba067c04c8003001a002431a801100560c9c18a8325004e00945a8402b801a067c0018635002200ac2558069008600b438f8f392cba07a402f8218805b00340cf80030c6a0044015806926de1172015c31b061a0c641768027004a30a2004c05100ba002200fc01f0005008602e8099002a0084206806c8043067c9be93bb00b2000c0cf800d0042007c5ac4029802a09ac00e402780d6047a012c06b00a9006e01a801a8033003400c401f801a036200dc00d0125004e006807e802308bc00a400d801a00ac0088067000100460038f3b0016004c008815b1c0201c2009c05d001a006c032801f0131004602e8099007e033c0088063004a003400d98a30956000400996571a86136c27480450a320054007801d002e101c3d581490a962474a2c8051045e00da009c0150bb6033cc51800f003a00945e88017080e1eac028822f2f010046012805d001a00bc014802d016a026c117826f0f56628c25580f9007a4612006c0150002003406782690022003c00680cf00ea001c255804708b613a48c280790bf2004c00e80171c8a009a006c00d00e9004e2318075000e4e242559905009e033c0798079002201a405880130e4a034c06880d700472f440244013815a01840748e92802300e4011802500220004009804d08fa014201cc07900221124000801d002a005c050803b097600e203cd02100eb0004009807180ba026200fc0750001006e00f801a809b01340384077809a03da03ac2a1003501a6311801a80cf093c00d406581b6006a031d52f0035017eb24801a80bb006c026897a80b30134b6e4045808a558a02bc09f003500560268014805301340144055809a095a024c5210091014e06e809d0a4e014a026c00700364884158871d2a1e031c00040498f5619b41ac8467129e247c34582410a95007600e8000808b020c00d403d880e176cbc040278f5605240134011803600040c595830022018c02f803d000e12ac22d9149009202f40038045007a628cac1801100c612ac22d82372b7a64ac02f91492e4a062c041804d26ee33f45a586330e961d3ca7f404d800e00f49dd81c70392560c00884ab08b60114c518237011256f4a5384ab022e11740fe81f306a501262de9576808b4b6404185e512f6026477585bb01061794295958300be018c0c584a71cea452438781512286158a01ed2d9002625ec04c403b80da1e8c00e4027874a123c3464023808a) (ReplayFast.packedGroup 2 0xe002c02e80990002000c6ee800e80070004007801d1822033c255888f026e005c01180c880030074001802900ba026401080010026007c0048077000a0044020800d2da2029c0198072801b00540678407030601ca002c66d0006005401280cf2da2014c00c80030062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38906 : (runProg 6 (evenMask 217) (s38906,get4 s38906 0) p38906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h56 h72 h77 h82 h85 h103 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38906 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3259,(R (R (R Z7016 u6 6) u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u82 Z930 82),Z4130,(R (R Z7671 u44 44) u108 108),(R u82 Z930 82)⟩,⟨Z1608,(R (R Z4880 u8 8) u72 72),Z1608,Z1608⟩,⟨Z2581,(R (R (R Z6268 u44 44) u77 77) u108 108),Z2581,Z2581⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3445,(R (R Z7138 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 Z1140 82),Z4338,(R Z7770 u104 104),(R u82 Z1140 82)⟩,⟨(R u36 Z1831 36),Z5140,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2758,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u91 Z555 91),Z3690,Z7280,(R u91 Z555 91)⟩,⟨(R u82 Z1351 82),Z4616,Z7850,(R u82 Z1351 82)⟩,⟨Z2185,(R Z5503 u56 56),Z2185,Z2185⟩,⟨(R u57 Z2917 57),(R Z6821 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z747,Z3879,(R (R Z7437 u44 44) u108 108),Z747⟩,⟨Z1507,(R (R Z4770 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2406,(R Z5998 u104 104),Z2406,Z2406⟩,⟨(R u57 Z3106 57),(R Z6916 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3291,(R Z7037 u77 77),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4178,Z7700,(R u91 Z979 91)⟩,⟨Z1641,(R (R Z4903 u8 8) u72 72),Z1641,Z1641⟩,⟨Z2626,Z6454,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3512,(R (R Z7156 u44 44) u108 108),Z406⟩,⟨Z1193,(R Z4406 u56 56),Z7786,Z1193⟩,⟨(R u101 Z1902 101),Z5177,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2796,(R (R Z6636 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R Z613 u108 108),Z3750,(R Z7339 u77 77),(R Z613 u108 108)⟩,⟨(R u91 Z1389 91),Z4670,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),(R Z5604 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2943 121),Z6847,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z780,(R (R Z3986 u8 8) u72 72),Z7458,Z780⟩,⟨Z1526,(R (R Z4794 u8 8) u72 72),Z1526,Z1526⟩,⟨Z2437,(R Z6054 u6 6),Z2437,Z2437⟩,⟨Z3170,(R Z6936 u6 6),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3307,Z7070,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1025,Z4232,Z7735,Z1025⟩,⟨Z1657,Z5081,Z1657,Z1657⟩,⟨(R u36 Z2657 36),Z6518,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z484,Z3568,Z7193,Z484⟩,⟨(R (R Z1227 u8 8) u56 56),Z4470,(R Z7804 u104 104),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1972 37),Z5215,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2833,(R Z6720 u6 6),Z2833,Z2833⟩⟩,⟨⟨Z678,Z3789,(R Z7364 u77 77),Z678⟩,⟨(R u91 Z1422 91),(R Z4720 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,Z5735,Z2345,Z2345⟩,⟨(R u121 Z2975 121),(R (R Z6864 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z810,(R (R Z4022 u8 8) u72 72),Z7477,Z810⟩,⟨Z1543,(R (R Z4815 u8 8) u72 72),Z1543,Z1543⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6078 u6 6),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3195,(R Z6978 u6 6),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,Z7113,(R u65 Z126 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4280,(R (R Z7752 u44 44) u108 108),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1763,Z5100,Z1763,Z1763⟩,⟨(R Z2696 u100 100),(R Z6572 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z507,Z3614,(R Z7257 u104 104),Z507⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4532,(R (R Z7821 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2138 u44 44),Z5422,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2889,(R (R Z6757 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z717,Z3835,(R (R (R Z7381 u44 44) u77 77) u108 108),Z717⟩,⟨(R u21 Z1467 21),(R (R Z4751 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2374,Z5852,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6891 u6 6),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4054,Z7649,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u27 Z1565 27),(R (R Z4844 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2553,Z6148,Z2553,Z2553⟩,⟨Z3211,(R Z7000 u6 6),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3264,(R (R (R Z7020 u6 6) u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u82 Z934 82),Z4142,Z7676,(R u82 Z934 82)⟩,⟨Z1621,(R (R Z4886 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u82 Z2585 82),Z6310,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R Z296 u72 72),Z3456,Z7143,(R Z296 u72 72)⟩,⟨(R u21 Z1151 21),(R Z4356 u56 56),(R Z7774 u104 104),(R u21 Z1151 21)⟩,⟨(R u37 Z1880 37),Z5146,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6607 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3696,(R Z7298 u77 77),Z565⟩,⟨(R u27 Z1363 27),(R Z4636 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2207,Z5507,Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z6830,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z758,Z3883,Z7442,Z758⟩,⟨Z1511,(R (R Z4775 u8 8) u72 72),Z1511,Z1511⟩,⟨Z2415,(R (R Z6003 u44 44) u108 108),Z2415,Z2415⟩,⟨(R u121 Z3132 121),(R (R Z6922 u6 6) u77 77),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3295,Z7049,(R u65 Z31 65)⟩,⟨Z989,Z4186,Z7704,Z989⟩,⟨Z1645,(R Z4948 u56 56),Z1645,Z1645⟩,⟨Z2639,(R (R Z6466 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3522,Z7161,(R u65 Z441 65)⟩,⟨(R Z1197 u85 85),Z4418,Z7792,(R Z1197 u85 85)⟩,⟨(R u101 Z1937 101),Z5181,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2801,(R (R Z6645 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨(R Z617 u108 108),Z3758,(R Z7347 u77 77),(R Z617 u108 108)⟩,⟨(R u91 Z1393 91),Z4684,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2296 37),(R Z5649 u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2947 57),Z6851,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z789,(R (R Z3992 u8 8) u72 72),(R Z7462 u104 104),Z789⟩,⟨Z1530,(R (R Z4798 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2444,(R Z6062 u6 6),Z2444,Z2444⟩,⟨Z3175,(R Z6940 u6 6),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3311,(R Z7074 u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1029 82),Z4246,Z7739,(R u82 Z1029 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5085,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2667 36),(R Z6538 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z489,Z3574,(R (R Z7231 u44 44) u108 108),Z489⟩,⟨Z1236,Z4492,(R Z7808 u104 104),Z1236⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5354,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2839,(R Z6726 u6 6),Z2839,Z2839⟩⟩,⟨⟨Z687,Z3813,(R Z7368 u77 77),Z687⟩,⟨(R u91 Z1426 91),Z4728,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R Z5747 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z6868 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z819,(R (R Z4028 u8 8) u72 72),Z7482,Z819⟩,⟨Z1547,(R (R Z4823 u8 8) u72 72),Z1547,Z1547⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6088 u6 6),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3199,(R (R (R Z6985 u6 6) u44 44) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z139,Z3390,(R (R Z7121 u44 44) u108 108),Z139⟩,⟨(R u21 Z1097 21),Z4292,Z7756,(R u21 Z1097 21)⟩,⟨Z1811,Z5113,Z1811,Z1811⟩,⟨Z2700,Z6579,Z2700,Z2700⟩⟩,⟨⟨Z511,Z3620,Z7262,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4542,(R (R Z7827 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2152,Z5441,Z2152,Z2152⟩,⟨Z2896,(R Z6770 u77 77),Z2896,Z2896⟩⟩,⟨⟨(R Z721 u77 77),Z3859,(R Z7385 u77 77),(R Z721 u77 77)⟩,⟨(R Z1495 u85 85),(R (R Z4755 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2379,(R Z5869 u56 56),Z2379,Z2379⟩,⟨(R Z3075 u44 44),(R Z6895 u6 6),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u82 Z914 82),Z4078,Z7654,(R u82 Z914 82)⟩,⟨(R u91 Z1580 91),(R (R Z4848 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2564 u18 18),(R (R Z6206 u44 44) u108 108),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3235,(R Z7004 u6 6),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3270,(R Z7024 u6 6),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z4156,Z7688,(R u27 Z945 27)⟩,⟨Z1628,(R (R Z4893 u8 8) u72 72),Z1628,Z1628⟩,⟨Z2594,(R Z6319 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3469,(R Z7147 u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),Z4364,(R (R Z7778 u44 44) u108 108),(R u21 Z1160 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5162,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2786,(R Z6616 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z592,Z3718,(R Z7303 u77 77),Z592⟩,⟨(R u91 Z1380 91),Z4652,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2219 u108 108),(R Z5555 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),Z6837,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z770,(R (R Z3895 u8 8) u72 72),Z7448,Z770⟩,⟨Z1515,(R (R Z4781 u8 8) u72 72),Z1515,Z1515⟩,⟨Z2424,Z6022,Z2424,Z2424⟩,⟨(R u121 Z3142 121),(R (R Z6926 u6 6) u77 77),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3299,(R Z7058 u77 77),(R u1 Z37 1)⟩,⟨(R Z1011 u18 18),Z4198,(R (R Z7714 u44 44) u108 108),(R Z1011 u18 18)⟩,⟨Z1649,Z5061,Z1649,Z1649⟩,⟨Z2645,Z6482,Z2645,Z2645⟩⟩,⟨⟨Z471,Z3546,Z7168,Z471⟩,⟨Z1201,Z4442,Z7796,Z1201⟩,⟨(R u101 Z1941 101),(R Z5187 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2805,Z6658,Z2805,Z2805⟩⟩,⟨⟨(R Z642 u5 5),Z3775,(R (R (R Z7355 u44 44) u77 77) u108 108),(R Z642 u5 5)⟩,⟨(R u27 Z1397 27),Z4700,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z5674,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),Z6855,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4000 u8 8) u72 72),(R Z7467 u104 104),(R Z799 u8 8)⟩,⟨Z1535,(R (R Z4802 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2451,(R Z6067 u6 6),Z2451,Z2451⟩,⟨Z3182,(R Z6944 u6 6),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3315,Z7078,(R u1 Z99 1)⟩,⟨Z1033,Z4254,(R Z7744 u104 104),Z1033⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5089,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2678,Z6546,Z2678,Z2678⟩⟩,⟨⟨Z496,Z3591,(R (R Z7241 u44 44) u108 108),Z496⟩,⟨Z1245,Z4506,(R Z7813 u104 104),Z1245⟩,⟨(R u121 Z2100 121),(R Z5399 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2850,(R Z6730 u6 6),Z2850,Z2850⟩⟩,⟨⟨Z709,Z3818,(R (R Z7372 u77 77) u104 104),Z709⟩,⟨(R u91 Z1430 91),(R (R Z4735 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2358,Z5751,Z2358,Z2358⟩,⟨Z2998,Z6872,Z2998,Z2998⟩⟩,⟨⟨Z826,(R (R (R Z4036 u8 8) u56 56) u72 72),Z7637,Z826⟩,⟨Z1551,(R (R Z4827 u8 8) u72 72),Z1551,Z1551⟩,⟨(R u121 Z2523 121),Z6102,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3203,(R Z6992 u6 6),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z175,Z3417,Z7128,Z175⟩,⟨(R u82 Z1132 82),Z4308,Z7761,(R u82 Z1132 82)⟩,⟨(R Z1815 u100 100),Z5125,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6591,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u27 Z524 27),Z3637,(R Z7266 u104 104),(R u27 Z524 27)⟩,⟨Z1307,Z4550,(R (R Z7831 u44 44) u108 108),Z1307⟩,⟨Z2163,Z5461,Z2163,Z2163⟩,⟨Z2907,(R Z6775 u77 77),Z2907,Z2907⟩⟩,⟨⟨Z726,Z3863,Z7424,Z726⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z4761 u8 8) u72 72),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2388,Z5958,Z2388,Z2388⟩,⟨Z3093,(R Z6906 u6 6),Z3093,Z3093⟩⟩,⟨⟨(R u82 Z921 82),Z4096,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u82 Z921 82)⟩,⟨(R u91 Z1590 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2570,(R Z6246 u77 77),Z2570,Z2570⟩,⟨Z3240,(R Z7008 u6 6),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3277,(R Z7031 u6 6),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4166,Z7695,(R u91 Z970 91)⟩,⟨Z1632,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1632,Z1632⟩,⟨Z2618,(R (R Z6324 u44 44) u108 108),Z2618,Z2618⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3473,(R (R Z7152 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1181,Z4380,Z7782,Z1181⟩,⟨(R u101 Z1893 101),Z5172,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2792,(R Z6626 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z603,Z3745,(R Z7334 u77 77),Z603⟩,⟨(R u91 Z1384 91),Z4662,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,Z5591,Z2276,Z2276⟩,⟨(R u121 Z2939 121),Z6842,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z3978 u8 8) u72 72),Z7452,(R Z774 u77 77)⟩,⟨Z1519,(R (R Z4785 u8 8) u72 72),Z1519,Z1519⟩,⟨(R Z2432 u103 103),(R Z6034 u6 6),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3150 121),(R (R Z6930 u6 6) u77 77),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3303,(R Z7062 u77 77),(R u65 Z63 65)⟩,⟨(R u82 Z1018 82),Z4212,Z7719,(R u82 Z1018 82)⟩,⟨Z1653,Z5071,Z1653,Z1653⟩,⟨(R u36 Z2650 36),Z6500,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z480,Z3551,(R (R Z7180 u77 77) u104 104),Z480⟩,⟨Z1212,(R Z4456 u56 56),(R (R (R Z7800 u44 44) u104 104) u108 108),Z1212⟩,⟨(R u37 Z1962 37),Z5191,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2827 u56 56),Z6690,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z672,Z3783,(R Z7359 u77 77),Z672⟩,⟨(R u27 Z1401 27),(R Z4712 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,(R Z5703 u56 56),Z2332,Z2332⟩,⟨(R u57 Z2955 57),(R Z6860 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z804,(R (R Z4008 u8 8) u72 72),(R (R Z7471 u44 44) u108 108),Z804⟩,⟨Z1539,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1539,Z1539⟩,⟨Z2464,(R (R (R Z6073 u6 6) u44 44) u108 108),Z2464,Z2464⟩,⟨Z3188,(R (R Z6974 u6 6) u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,Z7109,(R u65 Z116 65)⟩,⟨(R u21 Z1044 21),Z4264,(R (R Z7748 u44 44) u108 108),(R u21 Z1044 21)⟩,⟨(R Z1759 u100 100),Z5095,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2686,Z6558,Z2686,Z2686⟩⟩,⟨⟨Z500,Z3598,(R (R Z7250 u44 44) u108 108),Z500⟩,⟨(R Z1251 u72 72),Z4520,(R Z7817 u104 104),(R Z1251 u72 72)⟩,⟨Z2112,(R Z5412 u56 56),Z2112,Z2112⟩,⟨(R Z2857 u103 103),(R (R Z6741 u44 44) u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z713,Z3824,(R (R Z7376 u77 77) u104 104),Z713⟩,⟨(R u21 Z1455 21),(R (R Z4740 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2368,(R Z5848 u56 56),Z2368,Z2368⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6880,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z830,(R (R Z4044 u8 8) u72 72),(R (R Z7645 u44 44) u108 108),Z830⟩,⟨(R u27 Z1558 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,Z6136,Z2537,Z2537⟩,⟨Z3207,(R Z6996 u6 6),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3437,Z7132,(R (R Z190 u72 72) u100 100)⟩,⟨Z1136,Z4322,Z7765,Z1136⟩,⟨(R u36 Z1824 36),Z5132,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u101 Z2738 101),Z6599,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3666,(R (R Z7274 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R u82 Z1344 82),Z4600,Z7836,(R u82 Z1344 82)⟩,⟨(R Z2167 u108 108),Z5487,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z2911 u104 104),Z6783,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z733,Z3873,Z7429,Z733⟩,⟨Z1503,(R (R Z4766 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2398,Z5982,Z2398,Z2398⟩,⟨(R Z3101 u108 108),(R (R (R Z6910 u6 6) u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u82 Z925 82),Z4116,(R (R Z7667 u44 44) u108 108),(R u82 Z925 82)⟩,⟨(R u91 Z1597 91),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2577 82),(R (R Z6262 u77 77) u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3251,(R (R Z7012 u6 6) u104 104),Z3251,Z3251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3260,(R (R (R Z7017 u6 6) u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u82 Z931 82),Z4132,(R (R Z7672 u44 44) u108 108),(R u82 Z931 82)⟩,⟨Z1615,(R (R Z4882 u8 8) u72 72),Z1615,Z1615⟩,⟨(R u82 Z2582 82),(R Z6276 u77 77),(R u82 Z2582 82),(R u82 Z2582 82)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3446,Z7139,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1141,Z4342,(R Z7771 u104 104),Z1141⟩,⟨(R u36 Z1834 36),Z5141,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2771,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z557 91),Z3691,Z7289,(R u91 Z557 91)⟩,⟨Z1352,Z4620,Z1352,Z1352⟩,⟨(R Z2193 u44 44),(R Z5504 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2923 57),(R (R Z6822 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z749,Z3880,Z7438,Z749⟩,⟨Z1508,(R (R Z4771 u8 8) u72 72),Z1508,Z1508⟩,⟨Z2411,(R Z6000 u104 104),Z2411,Z2411⟩,⟨(R u57 Z3112 57),(R (R Z6917 u6 6) u77 77),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3292,Z7044,(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4180,Z7701,(R u91 Z980 91)⟩,⟨Z1642,Z4906,Z1642,Z1642⟩,⟨Z2627,Z6456,Z2627,Z2627⟩⟩,⟨⟨(R u1 Z411 1),Z3515,(R (R Z7157 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1194,(R Z4408 u56 56),Z7787,Z1194⟩,⟨(R u101 Z1903 101),Z5178,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,(R (R Z6638 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R Z614 u108 108),Z3754,(R Z7343 u77 77),(R Z614 u108 108)⟩,⟨(R u91 Z1390 91),Z4672,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2287 37),Z5606,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2944 121),(R Z6848 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z783,(R (R Z3988 u8 8) u72 72),Z7459,Z783⟩,⟨Z1527,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1527,Z1527⟩,⟨Z2438,(R Z6056 u6 6),Z2438,Z2438⟩,⟨Z3172,(R Z6937 u6 6),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3308,Z7071,(R u65 Z68 65)⟩,⟨(R u82 Z1026 82),(R Z4240 u56 56),Z7736,(R u82 Z1026 82)⟩,⟨Z1658,Z5082,Z1658,Z1658⟩,⟨(R u36 Z2661 36),Z6520,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z485,Z3569,(R Z7194 u104 104),Z485⟩,⟨Z1229,Z4478,(R Z7805 u104 104),Z1229⟩,⟨(R u37 Z1973 37),Z5221,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2834,(R Z6721 u6 6),Z2834,Z2834⟩⟩,⟨⟨Z681,Z3792,(R Z7365 u77 77),Z681⟩,⟨(R u91 Z1423 91),Z4722,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z5736,Z2348,Z2348⟩,⟨(R u121 Z2976 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z813,(R (R Z4023 u8 8) u72 72),Z7478,Z813⟩,⟨Z1544,(R (R Z4817 u8 8) u72 72),Z1544,Z1544⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6080 u6 6),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3196,(R Z6979 u6 6),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,Z7116,(R u65 Z127 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4284,(R (R Z7753 u44 44) u108 108),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1765,Z5101,Z1765,Z1765⟩,⟨(R Z2697 u100 100),(R (R Z6574 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z508,Z3615,(R (R Z7258 u44 44) u108 108),Z508⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4536,(R (R Z7822 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2140 u44 44),(R Z5427 u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2890,Z6758,Z2890,Z2890⟩⟩,⟨⟨(R Z718 u77 77),Z3841,(R (R (R Z7382 u44 44) u77 77) u108 108),(R Z718 u77 77)⟩,⟨Z1470,(R (R Z4752 u8 8) u72 72),Z1470,Z1470⟩,⟨Z2376,(R Z5853 u56 56),Z2376,Z2376⟩,⟨Z3052,(R Z6892 u6 6),Z3052,Z3052⟩⟩,⟨⟨(R u82 Z910 82),Z4060,Z7650,(R u82 Z910 82)⟩,⟨(R u27 Z1566 27),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2558,Z6154,Z2558,Z2558⟩,⟨Z3219,(R (R Z7001 u6 6) u104 104),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3265,(R (R (R Z7021 u6 6) u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u82 Z935 82),Z4144,Z7678,(R u82 Z935 82)⟩,⟨Z1622,(R (R Z4887 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u82 Z2586 82),Z6314,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R Z297 u72 72),Z3460,Z7144,(R Z297 u72 72)⟩,⟨(R u21 Z1152 21),Z4358,(R Z7775 u104 104),(R u21 Z1152 21)⟩,⟨(R u37 Z1882 37),Z5158,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2778 u38 38),(R Z6608 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z570,Z3708,(R (R Z7299 u77 77) u104 104),Z570⟩,⟨(R u27 Z1377 27),Z4640,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2211,Z5508,Z2211,Z2211⟩,⟨(R u121 Z2931 121),(R (R Z6832 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z759,Z3885,(R Z7445 u104 104),Z759⟩,⟨Z1512,(R (R Z4776 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2418,Z6006,Z2418,Z2418⟩,⟨(R u121 Z3136 121),(R (R Z6923 u6 6) u77 77),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3296,(R Z7053 u77 77),(R u65 Z32 65)⟩,⟨Z995,Z4188,(R (R (R Z7705 u44 44) u104 104) u108 108),Z995⟩,⟨Z1646,Z4988,Z1646,Z1646⟩,⟨Z2641,Z6470,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z447 65),Z3524,Z7163,(R u65 Z447 65)⟩,⟨(R Z1198 u85 85),Z4420,Z7793,(R Z1198 u85 85)⟩,⟨(R u101 Z1938 101),Z5182,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2802,(R (R Z6649 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z621,Z3760,(R Z7349 u77 77),Z621⟩,⟨Z1394,Z4688,Z1394,Z1394⟩,⟨(R u101 Z2304 101),Z5656,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2948 57),Z6852,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z793,(R (R Z3994 u8 8) u72 72),(R Z7463 u104 104),Z793⟩,⟨Z1531,(R (R Z4799 u8 8) u72 72),Z1531,Z1531⟩,⟨Z2445,(R Z6064 u6 6),Z2445,Z2445⟩,⟨Z3178,(R Z6941 u6 6),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z88,Z3312,(R (R Z7075 u44 44) u108 108),Z88⟩,⟨(R u82 Z1030 82),Z4248,Z7740,(R u82 Z1030 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5086,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2674,(R Z6540 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z491,Z3575,Z7232,Z491⟩,⟨Z1238,(R Z4498 u56 56),(R Z7809 u104 104),Z1238⟩,⟨(R u57 Z2067 57),Z5366,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2841,(R Z6727 u6 6),Z2841,Z2841⟩⟩,⟨⟨Z690,Z3814,(R Z7369 u77 77),Z690⟩,⟨(R u91 Z1427 91),Z4730,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R Z5748 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2980 121),Z6869,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z822,(R (R Z4032 u8 8) u72 72),Z7485,Z822⟩,⟨Z1548,(R (R Z4824 u8 8) u72 72),Z1548,Z1548⟩,⟨(R u57 Z2490 57),(R Z6090 u6 6),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3200,(R Z6986 u6 6),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z7122,Z141⟩,⟨(R u21 Z1099 21),Z4296,Z7757,(R u21 Z1099 21)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5115,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u37 Z2703 37),Z6586,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z512,Z3632,Z7263,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4544,(R (R Z7828 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2160,Z5443,Z2160,Z2160⟩,⟨Z2898,(R (R Z6771 u77 77) u104 104),Z2898,Z2898⟩⟩,⟨⟨(R Z722 u77 77),Z3860,(R Z7387 u77 77),(R Z722 u77 77)⟩,⟨(R Z1496 u77 77),(R (R Z4756 u8 8) u72 72),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2380,(R Z5870 u56 56),Z2380,Z2380⟩,⟨(R Z3076 u44 44),(R Z6899 u6 6),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u82 Z916 82),Z4080,Z7655,(R u82 Z916 82)⟩,⟨(R u91 Z1584 91),(R (R Z4850 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2565 u18 18),Z6210,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3236,(R Z7005 u6 6),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3271,(R Z7025 u6 6),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z4160,(R (R Z7690 u44 44) u108 108),(R u27 Z954 27)⟩,⟨Z1629,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1629,Z1629⟩,⟨Z2595,(R Z6320 u104 104),Z2595,Z2595⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3470,(R Z7149 u104 104),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z4366,(R (R Z7779 u44 44) u108 108),(R u21 Z1164 21)⟩,⟨(R u101 Z1890 101),Z5163,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2788,(R Z6618 u104 104),Z2788,Z2788⟩⟩,⟨⟨Z593,Z3722,(R Z7304 u77 77),Z593⟩,⟨(R u91 Z1381 91),Z4656,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2220 u108 108),(R Z5581 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2935 121),Z6839,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z771 u77 77),Z3903,Z7449,(R Z771 u77 77)⟩,⟨Z1516,(R (R Z4782 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2427,Z6025,Z2427,Z2427⟩,⟨(R u121 Z3143 121),(R (R Z6927 u6 6) u77 77),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3300,(R Z7059 u77 77),(R u1 Z39 1)⟩,⟨(R Z1013 u18 18),Z4204,(R (R Z7715 u44 44) u108 108),(R Z1013 u18 18)⟩,⟨Z1650,Z5065,Z1650,Z1650⟩,⟨Z2646,Z6494,Z2646,Z2646⟩⟩,⟨⟨Z472,Z3547,Z7169,Z472⟩,⟨Z1202,Z4444,(R (R (R Z7797 u44 44) u104 104) u108 108),Z1202⟩,⟨(R u37 Z1959 37),(R Z5188 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,Z6660,Z2806,Z2806⟩⟩,⟨⟨(R Z643 u5 5),Z3776,(R Z7356 u77 77),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z4704,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z5675,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4002 u8 8) u72 72),(R (R Z7468 u44 44) u108 108),(R Z801 u8 8)⟩,⟨Z1536,(R (R Z4804 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2455,(R Z6068 u6 6),Z2455,Z2455⟩,⟨Z3184,(R Z6945 u6 6),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3316,Z7080,(R u1 Z100 1)⟩,⟨Z1034,Z4256,(R Z7745 u104 104),Z1034⟩,⟨Z1712,Z5090,Z1712,Z1712⟩,⟨Z2680,Z6548,Z2680,Z2680⟩⟩,⟨⟨Z497,Z3593,Z7244,Z497⟩,⟨(R Z1248 u72 72),Z4508,(R Z7814 u104 104),(R Z1248 u72 72)⟩,⟨(R u121 Z2102 121),Z5401,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2853 u103 103),Z6737,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z710,Z3820,(R (R Z7373 u77 77) u104 104),Z710⟩,⟨Z1446,(R (R Z4736 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2362,Z5752,Z2362,Z2362⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6874,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4038 u8 8) u72 72),Z7638,(R Z827 u72 72)⟩,⟨Z1552,(R (R Z4831 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u121 Z2525 121),Z6122,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3204,(R (R Z6993 u6 6) u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z181,Z3432,(R Z7129 u104 104),Z181⟩,⟨(R u82 Z1133 82),Z4312,Z7762,(R u82 Z1133 82)⟩,⟨(R u36 Z1819 36),Z5127,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u101 Z2729 101),Z6594,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3661,(R Z7269 u104 104),(R u27 Z531 27)⟩,⟨(R Z1329 u18 18),Z4552,(R (R Z7832 u44 44) u108 108),(R Z1329 u18 18)⟩,⟨(R Z2164 u108 108),Z5462,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2908 u104 104),(R Z6776 u77 77),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z728,Z3864,(R Z7426 u104 104),Z728⟩,⟨Z1500,(R (R Z4762 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2389,Z5962,Z2389,Z2389⟩,⟨Z3096,(R Z6907 u6 6),Z3096,Z3096⟩⟩,⟨⟨(R u82 Z922 82),Z4100,(R Z7661 u104 104),(R u82 Z922 82)⟩,⟨(R u91 Z1591 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2571 82),(R Z6254 u77 77),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3245,(R (R (R (R Z7009 u6 6) u44 44) u104 104) u108 108),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3280,(R Z7032 u6 6),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4168,Z7696,(R u91 Z971 91)⟩,⟨Z1634,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1634,Z1634⟩,⟨Z2619,Z6329,Z2619,Z2619⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3475,(R (R Z7153 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1182,Z4388,Z7783,Z1182⟩,⟨(R u101 Z1898 101),(R Z5174 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2793,(R Z6628 u104 104),Z2793,Z2793⟩⟩,⟨⟨Z605,Z3746,(R (R (R Z7336 u44 44) u77 77) u108 108),Z605⟩,⟨(R u91 Z1385 91),Z4664,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),(R Z5594 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2940 121),Z6844,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z775,(R (R Z3980 u8 8) u72 72),(R Z7453 u104 104),Z775⟩,⟨Z1520,(R (R Z4786 u8 8) u72 72),Z1520,Z1520⟩,⟨(R Z2433 u103 103),(R (R Z6038 u6 6) u77 77),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3155,(R (R Z6931 u6 6) u77 77),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3304,(R Z7063 u77 77),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1019 82),Z4220,Z7728,(R u82 Z1019 82)⟩,⟨Z1654,Z5072,Z1654,Z1654⟩,⟨Z2651,(R (R Z6506 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z481,Z3563,(R (R (R Z7181 u44 44) u77 77) u108 108),Z481⟩,⟨(R Z1222 u8 8),Z4460,(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z1222 u8 8)⟩,⟨(R u37 Z1969 37),Z5192,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2829 u56 56),Z6700,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z674,Z3784,(R Z7360 u77 77),Z674⟩,⟨(R u27 Z1403 27),(R Z4714 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2339,(R Z5704 u56 56),Z2339,Z2339⟩,⟨(R u57 Z2956 57),(R Z6861 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z806,(R (R Z4014 u8 8) u72 72),(R (R Z7472 u44 44) u108 108),Z806⟩,⟨Z1540,(R (R Z4810 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2465,(R (R (R Z6074 u6 6) u44 44) u108 108),Z2465,Z2465⟩,⟨Z3192,(R (R (R Z6975 u6 6) u44 44) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3341,(R Z7110 u104 104),(R u65 Z117 65)⟩,⟨(R u21 Z1051 21),Z4268,(R (R Z7749 u44 44) u108 108),(R u21 Z1051 21)⟩,⟨(R Z1760 u100 100),Z5096,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2688,Z6562,Z2688,Z2688⟩⟩,⟨⟨Z501,Z3599,Z7253,Z501⟩,⟨(R Z1252 u72 72),Z4524,(R (R Z7818 u44 44) u108 108),(R Z1252 u72 72)⟩,⟨Z2117,(R Z5413 u56 56),Z2117,Z2117⟩,⟨(R Z2858 u103 103),Z6742,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z714,Z3825,(R (R (R Z7377 u44 44) u77 77) u108 108),Z714⟩,⟨(R u21 Z1456 21),(R (R Z4742 u8 8) u72 72),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2369,(R Z5849 u56 56),Z2369,Z2369⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6883,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4046 u8 8) u72 72),Z7646,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1559 27),(R (R Z4840 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,(R Z6138 u104 104),Z2541,Z2541⟩,⟨Z3208,(R Z6997 u6 6),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3439,Z7133,(R Z191 u100 100)⟩,⟨Z1137,Z4326,Z7766,Z1137⟩,⟨(R u36 Z1825 36),Z5135,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u101 Z2740 101),Z6600,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3668,(R (R Z7276 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R u82 Z1347 82),Z4604,Z7839,(R u82 Z1347 82)⟩,⟨Z2168,(R Z5490 u56 56),Z2168,Z2168⟩,⟨(R u57 Z2914 57),Z6784,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z735,Z3874,Z7430,Z735⟩,⟨Z1504,(R (R Z4767 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2401,Z5986,Z2401,Z2401⟩,⟨(R Z3102 u108 108),(R Z6911 u6 6),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u82 Z926 82),Z4120,(R (R Z7668 u44 44) u108 108),(R u82 Z926 82)⟩,⟨(R u91 Z1598 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2578,(R (R Z6263 u77 77) u104 104),Z2578,Z2578⟩,⟨Z3252,(R (R Z7013 u6 6) u104 104),Z3252,Z3252⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3262,(R (R (R Z7018 u6 6) u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u82 Z932 82),Z4134,Z7673,(R u82 Z932 82)⟩,⟨Z1617,(R (R Z4883 u8 8) u72 72),Z1617,Z1617⟩,⟨(R u82 Z2583 82),(R Z6278 u77 77),(R u82 Z2583 82),(R u82 Z2583 82)⟩⟩,⟨⟨(R Z294 u72 72),Z3447,Z7140,(R Z294 u72 72)⟩,⟨(R Z1145 u85 85),Z4352,(R Z7772 u104 104),(R Z1145 u85 85)⟩,⟨(R u36 Z1837 36),Z5143,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6605 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3692,(R Z7296 u77 77),(R u91 Z558 91)⟩,⟨(R u82 Z1353 82),Z4624,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2194 u44 44),(R Z5505 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2926 57),Z6825,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z755,Z3881,Z7439,Z755⟩,⟨Z1509,(R (R Z4772 u8 8) u72 72),Z1509,Z1509⟩,⟨Z2412,(R (R Z6001 u44 44) u108 108),Z2412,Z2412⟩,⟨(R u57 Z3117 57),(R (R Z6920 u6 6) u77 77),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3293,(R Z7045 u104 104),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z4182,Z7702,(R u91 Z982 91)⟩,⟨Z1643,Z4914,Z1643,Z1643⟩,⟨Z2630,Z6458,Z2630,Z2630⟩⟩,⟨⟨(R u1 Z417 1),Z3517,Z7158,(R u1 Z417 1)⟩,⟨(R Z1195 u85 85),Z4412,Z7788,(R Z1195 u85 85)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5179 u56 56),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2799,(R (R Z6640 u44 44) u108 108),Z2799,Z2799⟩⟩,⟨⟨(R Z615 u108 108),Z3756,(R Z7344 u77 77),(R Z615 u108 108)⟩,⟨(R u91 Z1391 91),Z4676,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),Z5636,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2945 121),(R (R Z6849 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z784,(R (R Z3990 u8 8) u72 72),Z7460,Z784⟩,⟨Z1528,(R (R Z4796 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2439,(R Z6058 u6 6),Z2439,Z2439⟩,⟨Z3173,(R (R Z6938 u6 6) u104 104),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3309,Z7072,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1027 82),Z4242,Z7737,(R u82 Z1027 82)⟩,⟨Z1659,Z5083,Z1659,Z1659⟩,⟨Z2662,Z6534,Z2662,Z2662⟩⟩,⟨⟨Z486,Z3570,Z7198,Z486⟩,⟨Z1232,Z4480,(R Z7806 u104 104),Z1232⟩,⟨(R u37 Z1974 37),Z5282,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2836,(R (R Z6723 u6 6) u104 104),Z2836,Z2836⟩⟩,⟨⟨Z683,Z3810,(R Z7366 u77 77),Z683⟩,⟨(R u91 Z1424 91),Z4724,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),Z5737,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z6866 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z815,(R (R Z4024 u8 8) u72 72),Z7479,Z815⟩,⟨Z1545,(R (R Z4819 u8 8) u72 72),Z1545,Z1545⟩,⟨(R Z2485 u104 104),(R Z6084 u6 6),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3197,(R Z6982 u6 6),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3386,Z7118,(R u65 Z129 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4286,Z7754,(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u36 Z1773 36),Z5103,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2698 u100 100),(R (R Z6576 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z509,Z3616,Z7259,Z509⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4538 u56 56),(R (R Z7823 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2148,Z5431,Z2148,Z2148⟩,⟨Z2892,Z6759,Z2892,Z2892⟩⟩,⟨⟨(R Z719 u77 77),Z3854,(R Z7383 u77 77),(R Z719 u77 77)⟩,⟨Z1477,(R (R Z4753 u8 8) u72 72),Z1477,Z1477⟩,⟨Z2377,(R Z5857 u56 56),Z2377,Z2377⟩,⟨(R Z3073 u44 44),(R (R Z6893 u6 6) u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u82 Z911 82),Z4062,(R Z7652 u104 104),(R u82 Z911 82)⟩,⟨(R u27 Z1571 27),(R (R Z4846 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2562,Z6190,Z2562,Z2562⟩,⟨Z3233,(R (R (R Z7002 u6 6) u44 44) u108 108),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3267,(R Z7022 u6 6),(R u1 Z16 1)⟩,⟨Z936,Z4146,Z7680,Z936⟩,⟨Z1626,(R (R Z4888 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u82 Z2587 82),(R Z6317 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨Z298,Z3463,(R (R (R Z7145 u44 44) u104 104) u108 108),Z298⟩,⟨Z1154,Z4360,(R (R Z7776 u44 44) u108 108),Z1154⟩,⟨(R u37 Z1883 37),Z5159,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6610 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z576,Z3713,(R (R (R Z7300 u44 44) u77 77) u108 108),Z576⟩,⟨(R u91 Z1378 91),Z4644,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2214,Z5521,Z2214,Z2214⟩,⟨(R u121 Z2932 121),Z6835,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z760,Z3886,(R (R Z7446 u44 44) u108 108),Z760⟩,⟨Z1513,(R (R Z4777 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2420,Z6008,Z2420,Z2420⟩,⟨(R u121 Z3137 121),(R (R (R Z6924 u6 6) u77 77) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3297,(R Z7056 u77 77),(R u65 Z33 65)⟩,⟨Z1006,Z4192,(R (R Z7712 u44 44) u108 108),Z1006⟩,⟨Z1647,(R Z5008 u56 56),Z1647,Z1647⟩,⟨Z2642,Z6472,Z2642,Z2642⟩⟩,⟨⟨(R Z455 u77 77),Z3525,Z7165,(R Z455 u77 77)⟩,⟨Z1199,Z4422,Z7794,Z1199⟩,⟨(R u101 Z1939 101),(R Z5183 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2803,(R (R Z6650 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨(R Z639 u5 5),Z3762,(R Z7353 u77 77),(R Z639 u5 5)⟩,⟨(R u27 Z1395 27),Z4692,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),(R Z5659 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),Z6853,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z796,(R (R Z3996 u8 8) u72 72),(R Z7465 u104 104),Z796⟩,⟨Z1532,(R (R Z4800 u8 8) u72 72),Z1532,Z1532⟩,⟨Z2449,(R Z6065 u6 6),Z2449,Z2449⟩,⟨Z3180,(R Z6942 u6 6),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3313,Z7076,(R u1 Z89 1)⟩,⟨(R u82 Z1031 82),Z4250,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u82 Z1031 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5087,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2675,(R (R Z6542 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨Z492,Z3578,Z7238,Z492⟩,⟨Z1240,(R Z4500 u56 56),(R Z7811 u104 104),Z1240⟩,⟨(R u121 Z2093 121),Z5370,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2845,(R Z6728 u6 6),Z2845,Z2845⟩⟩,⟨⟨Z694,Z3816,(R (R (R (R Z7370 u44 44) u77 77) u104 104) u108 108),Z694⟩,⟨(R u91 Z1428 91),Z4732,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),(R Z5749 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2981 121),Z6870,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4034 u8 8) u56 56) u72 72),Z7633,(R Z824 u72 72)⟩,⟨Z1549,(R (R Z4825 u8 8) u72 72),Z1549,Z1549⟩,⟨(R u121 Z2516 121),(R Z6092 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3201,(R Z6988 u6 6),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3413,Z7124,(R u36 Z161 36)⟩,⟨(R u21 Z1104 21),(R Z4300 u56 56),Z7759,(R u21 Z1104 21)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5116,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6588,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3633,Z7264,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4546,(R (R Z7829 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2161,Z5452,Z2161,Z2161⟩,⟨Z2900,(R (R (R Z6772 u44 44) u77 77) u108 108),Z2900,Z2900⟩⟩,⟨⟨Z723,Z3861,(R Z7393 u77 77),Z723⟩,⟨(R (R Z1497 u77 77) u85 85),(R (R Z4757 u8 8) u72 72),(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,⟨Z2381,(R Z5871 u56 56),Z2381,Z2381⟩,⟨(R Z3077 u44 44),(R (R Z6901 u6 6) u77 77),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u82 Z918 82),Z4088,Z7656,(R u82 Z918 82)⟩,⟨(R u91 Z1585 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2567 u18 18),Z6218,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3237,(R Z7006 u6 6),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3274,(R Z7026 u6 6),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4162,Z7691,(R u91 Z964 91)⟩,⟨Z1630,(R (R Z4896 u8 8) u72 72),Z1630,Z1630⟩,⟨Z2600,(R (R Z6321 u44 44) u108 108),Z2600,Z2600⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3471,(R Z7150 u104 104),(R (R Z323 u5 5) u8 8)⟩,⟨Z1167,Z4368,(R (R Z7780 u44 44) u108 108),Z1167⟩,⟨(R u101 Z1891 101),Z5165,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,(R Z6620 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z596,Z3742,(R Z7332 u77 77),Z596⟩,⟨(R u91 Z1382 91),(R Z4658 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2221 u108 108),(R Z5583 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2936 121),(R Z6840 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z3974 u8 8) u72 72),Z7450,(R Z772 u77 77)⟩,⟨Z1517,(R (R Z4783 u8 8) u72 72),Z1517,Z1517⟩,⟨(R Z2429 u103 103),Z6027,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3144 121),(R (R Z6928 u6 6) u77 77),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3301,(R (R Z7060 u77 77) u104 104),(R u1 Z44 1)⟩,⟨Z1014,Z4206,(R (R Z7716 u44 44) u108 108),Z1014⟩,⟨Z1651,Z5066,Z1651,Z1651⟩,⟨Z2647,Z6496,Z2647,Z2647⟩⟩,⟨⟨Z475,Z3548,(R Z7178 u77 77),Z475⟩,⟨Z1203,Z4448,(R (R (R Z7798 u44 44) u104 104) u108 108),Z1203⟩,⟨(R u37 Z1960 37),(R Z5189 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2821,Z6664,Z2821,Z2821⟩⟩,⟨⟨(R Z644 u5 5),Z3778,(R Z7357 u77 77),(R Z644 u5 5)⟩,⟨(R u27 Z1399 27),Z4708,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2325 u77 77),Z5677,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u57 Z2953 57),(R Z6857 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4004 u8 8) u72 72),(R (R Z7469 u44 44) u108 108),(R Z802 u8 8)⟩,⟨Z1537,(R (R Z4806 u8 8) u72 72),Z1537,Z1537⟩,⟨(R Z2458 u44 44),(R (R Z6070 u6 6) u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3186,(R Z6972 u6 6),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3326,Z7107,(R u1 Z101 1)⟩,⟨Z1035,Z4258,(R Z7746 u104 104),Z1035⟩,⟨(R u36 Z1726 36),Z5091,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2682,Z6554,Z2682,Z2682⟩⟩,⟨⟨Z498,Z3595,Z7248,Z498⟩,⟨Z1249,Z4510,(R Z7815 u104 104),Z1249⟩,⟨(R u121 Z2106 121),(R Z5404 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2855 u103 103),Z6738,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z711,Z3822,(R (R Z7374 u77 77) u104 104),Z711⟩,⟨Z1447,(R (R Z4737 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2366,Z5800,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6876,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4040 u8 8) u72 72),Z7643,(R Z828 u72 72)⟩,⟨Z1553,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1553,Z1553⟩,⟨(R u121 Z2529 121),Z6130,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3205,(R (R (R Z6994 u6 6) u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3433,(R (R Z7130 u44 44) u108 108),(R Z188 u72 72)⟩,⟨(R u82 Z1134 82),Z4314,Z7763,(R u82 Z1134 82)⟩,⟨(R u36 Z1821 36),Z5129,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u101 Z2732 101),Z6596,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3663,(R Z7270 u104 104),(R u91 Z541 91)⟩,⟨Z1330,Z4592,Z7833,Z1330⟩,⟨(R Z2165 u108 108),Z5463,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z2909 u104 104),(R Z6778 u77 77),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z729,Z3866,(R (R Z7427 u44 44) u108 108),Z729⟩,⟨Z1501,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1501,Z1501⟩,⟨Z2392,(R Z5966 u77 77),Z2392,Z2392⟩,⟨(R Z3099 u108 108),(R Z6908 u6 6),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u82 Z923 82),(R Z4108 u56 56),(R Z7662 u104 104),(R u82 Z923 82)⟩,⟨(R u91 Z1592 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2573,(R Z6256 u77 77),Z2573,Z2573⟩,⟨Z3246,(R (R Z7010 u6 6) u104 104),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3283,(R Z7033 u6 6),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),(R Z4174 u56 56),(R (R Z7698 u44 44) u108 108),(R u91 Z973 91)⟩,⟨Z1635,(R (R Z4901 u8 8) u72 72),Z1635,Z1635⟩,⟨Z2621,Z6331,Z2621,Z2621⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3508,(R (R Z7154 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1183,Z4396,Z7784,Z1183⟩,⟨(R u101 Z1899 101),Z5175,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,(R (R Z6630 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z608,Z3747,(R Z7337 u77 77),Z608⟩,⟨(R u91 Z1387 91),Z4666,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2281 37),Z5596,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2941 121),Z6845,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z3982 u8 8) u72 72),(R (R Z7454 u44 44) u108 108),(R Z776 u77 77)⟩,⟨Z1524,(R (R Z4787 u8 8) u72 72),Z1524,Z1524⟩,⟨(R Z2434 u103 103),(R (R Z6040 u6 6) u77 77),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3158,(R Z6934 u6 6),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3305,(R Z7064 u77 77),(R u65 Z65 65)⟩,⟨Z1021,Z4226,(R Z7733 u104 104),Z1021⟩,⟨Z1655,Z5073,Z1655,Z1655⟩,⟨(R u36 Z2655 36),(R (R Z6508 u44 44) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z482,Z3564,(R Z7182 u77 77),Z482⟩,⟨(R (R Z1224 u8 8) u56 56),Z4464,(R (R (R Z7802 u44 44) u104 104) u108 108),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1970 37),Z5199,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2830 u56 56),(R (R Z6715 u6 6) u77 77),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z675,Z3786,(R (R Z7362 u77 77) u104 104),Z675⟩,⟨(R u27 Z1404 27),(R Z4716 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,Z5730,Z2341,Z2341⟩,⟨(R u121 Z2973 121),(R Z6862 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z807,(R (R Z4016 u8 8) u72 72),Z7474,Z807⟩,⟨Z1541,(R (R Z4811 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2471,(R (R (R Z6075 u6 6) u44 44) u108 108),Z2471,Z2471⟩,⟨Z3193,(R Z6976 u6 6),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R (R Z7111 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4270,(R (R Z7750 u44 44) u108 108),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1761 u100 100),(R Z5098 u56 56),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2691,Z6564,Z2691,Z2691⟩⟩,⟨⟨Z504,Z3602,Z7254,Z504⟩,⟨(R Z1253 u72 72),Z4526,(R (R Z7819 u44 44) u108 108),(R Z1253 u72 72)⟩,⟨Z2122,Z5415,Z2122,Z2122⟩,⟨Z2886,Z6743,Z2886,Z2886⟩⟩,⟨⟨Z715,Z3830,(R (R (R Z7378 u44 44) u77 77) u108 108),Z715⟩,⟨Z1457,(R (R Z4744 u8 8) u72 72),Z1457,Z1457⟩,⟨Z2370,Z5850,Z2370,Z2370⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6886 u6 6),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4048 u8 8) u72 72),Z7647,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1560 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2547,(R Z6140 u104 104),Z2547,Z2547⟩,⟨Z3209,(R Z6998 u6 6),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3441,Z7134,(R (R Z192 u72 72) u100 100)⟩,⟨(R u82 Z1138 82),Z4328,Z7768,(R u82 Z1138 82)⟩,⟨(R u36 Z1828 36),Z5136,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2748 u85 85),(R (R (R Z6601 u44 44) u104 104) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z550 91),Z3670,Z7278,(R u91 Z550 91)⟩,⟨(R u82 Z1348 82),(R Z4608 u56 56),Z7845,(R u82 Z1348 82)⟩,⟨(R Z2169 u108 108),Z5493,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2915 57),(R Z6785 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z738,Z3875,Z7434,Z738⟩,⟨Z1505,(R (R Z4768 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2403,Z5990,Z2403,Z2403⟩,⟨(R Z3103 u108 108),(R Z6913 u6 6),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u82 Z927 82),Z4124,(R (R Z7669 u44 44) u108 108),(R u82 Z927 82)⟩,⟨Z1603,(R (R Z4876 u8 8) u72 72),Z1603,Z1603⟩,⟨Z2579,(R (R Z6264 u77 77) u104 104),Z2579,Z2579⟩,⟨Z3257,(R (R Z7014 u6 6) u104 104),Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3263,(R (R (R Z7019 u6 6) u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u82 Z933 82),Z4140,Z7674,(R u82 Z933 82)⟩,⟨Z1620,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1620,Z1620⟩,⟨Z2584,(R Z6280 u77 77),Z2584,Z2584⟩⟩,⟨⟨(R Z295 u72 72),Z3449,Z7142,(R Z295 u72 72)⟩,⟨Z1148,(R Z4354 u56 56),(R Z7773 u104 104),Z1148⟩,⟨(R u37 Z1879 37),(R Z5144 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6606 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z560,Z3694,(R Z7297 u77 77),Z560⟩,⟨Z1356,Z4628,Z1356,Z1356⟩,⟨(R Z2195 u44 44),Z5506,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2929 57),Z6829,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z757,Z3882,Z7440,Z757⟩,⟨Z1510,(R (R Z4773 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2414,(R (R Z6002 u44 44) u108 108),Z2414,Z2414⟩,⟨(R u57 Z3118 57),(R (R Z6921 u6 6) u77 77),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3294,Z7047,(R u65 Z30 65)⟩,⟨Z985,Z4184,Z7703,Z985⟩,⟨Z1644,(R Z4933 u56 56),Z1644,Z1644⟩,⟨Z2632,(R Z6462 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z434 65),Z3519,Z7159,(R u65 Z434 65)⟩,⟨(R Z1196 u85 85),Z4416,Z7791,(R Z1196 u85 85)⟩,⟨(R u101 Z1936 101),Z5180,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2800,(R (R Z6642 u44 44) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R Z616 u108 108),Z3757,(R (R (R Z7346 u44 44) u77 77) u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1392 91),(R Z4680 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R Z5648 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,Z6850,Z2946,Z2946⟩⟩,⟨⟨Z787,(R (R Z3991 u8 8) u72 72),(R (R (R Z7461 u44 44) u104 104) u108 108),Z787⟩,⟨Z1529,(R (R Z4797 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2443,(R Z6060 u6 6),Z2443,Z2443⟩,⟨Z3174,(R (R (R Z6939 u6 6) u44 44) u108 108),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3310,Z7073,(R u65 Z70 65)⟩,⟨(R u82 Z1028 82),Z4244,Z7738,(R u82 Z1028 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5084 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u36 Z2663 36),Z6536,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z488,Z3572,Z7228,Z488⟩,⟨Z1234,Z4488,(R Z7807 u104 104),Z1234⟩,⟨(R u36 Z2016 36),(R Z5294 u56 56),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2837,(R (R (R Z6724 u6 6) u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z684,Z3811,(R Z7367 u77 77),Z684⟩,⟨(R u91 Z1425 91),Z4726,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),Z5745,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z6867 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z816,(R (R Z4026 u8 8) u72 72),Z7481,Z816⟩,⟨Z1546,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1546,Z1546⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6086 u6 6),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3198,(R Z6983 u6 6),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3388,Z7119,(R u65 Z130 65)⟩,⟨Z1095,Z4288,Z7755,Z1095⟩,⟨Z1782,Z5109,Z1782,Z1782⟩,⟨(R Z2699 u100 100),Z6577,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z510,Z3619,Z7260,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4540 u56 56),(R (R Z7826 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2150,Z5432,Z2150,Z2150⟩,⟨Z2894,(R Z6769 u77 77),Z2894,Z2894⟩⟩,⟨⟨(R Z720 u77 77),Z3858,(R Z7384 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1494 u77 77) u85 85),(R (R Z4754 u8 8) u72 72),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2378,(R Z5863 u56 56),Z2378,Z2378⟩,⟨Z3074,(R (R (R Z6894 u6 6) u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u82 Z913 82),Z4072,(R (R Z7653 u44 44) u108 108),(R u82 Z913 82)⟩,⟨(R u27 Z1572 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2563 u18 18),Z6194,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3234,(R Z7003 u6 6),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3268,(R Z7023 u6 6),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z4148,Z7682,(R u27 Z941 27)⟩,⟨Z1627,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1627,Z1627⟩,⟨Z2588,(R Z6318 u104 104),Z2588,Z2588⟩⟩,⟨⟨Z300,Z3465,(R Z7146 u104 104),Z300⟩,⟨Z1158,Z4362,(R (R Z7777 u44 44) u108 108),Z1158⟩,⟨(R u37 Z1885 37),(R Z5161 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2781,(R Z6614 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z588 u44 44),Z3716,(R Z7302 u77 77),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),Z4648,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2217 u108 108),(R Z5538 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2933 121),Z6836,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z768,Z3891,Z7447,Z768⟩,⟨Z1514,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1514,Z1514⟩,⟨Z2421,Z6014,Z2421,Z2421⟩,⟨(R u121 Z3138 121),(R (R (R (R Z6925 u6 6) u44 44) u77 77) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3298,(R Z7057 u77 77),(R u65 Z34 65)⟩,⟨Z1008,Z4194,(R (R Z7713 u44 44) u108 108),Z1008⟩,⟨Z1648,Z5058,Z1648,Z1648⟩,⟨Z2644,Z6478,Z2644,Z2644⟩⟩,⟨⟨Z459,Z3545,Z7167,Z459⟩,⟨(R Z1200 u85 85),Z4436,Z7795,(R Z1200 u85 85)⟩,⟨(R u101 Z1940 101),Z5184,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,Z6656,Z2804,Z2804⟩⟩,⟨⟨(R Z640 u5 5),Z3763,(R (R Z7354 u77 77) u104 104),(R Z640 u5 5)⟩,⟨(R u27 Z1396 27),(R Z4696 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),Z5661,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),Z6854,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z3998 u8 8) u72 72),(R Z7466 u104 104),(R Z798 u8 8)⟩,⟨Z1533,(R (R Z4801 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2450,(R Z6066 u6 6),Z2450,Z2450⟩,⟨Z3181,(R Z6943 u6 6),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3314,Z7077,(R u1 Z92 1)⟩,⟨Z1032,Z4252,(R Z7742 u104 104),Z1032⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5088,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2677,(R (R Z6544 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z495,Z3589,Z7239,Z495⟩,⟨Z1242,Z4504,(R Z7812 u104 104),Z1242⟩,⟨(R u121 Z2096 121),Z5372,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2847,(R Z6729 u6 6),Z2847,Z2847⟩⟩,⟨⟨Z708,Z3817,(R (R Z7371 u77 77) u104 104),Z708⟩,⟨(R u91 Z1429 91),(R (R Z4734 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2356,Z5750,Z2356,Z2356⟩,⟨(R u121 Z2982 121),Z6871,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4035 u8 8) u56 56) u72 72),(R (R Z7636 u44 44) u108 108),(R Z825 u72 72)⟩,⟨Z1550,(R (R Z4826 u8 8) u72 72),Z1550,Z1550⟩,⟨(R u121 Z2519 121),(R Z6094 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3202,(R Z6990 u6 6),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3415,Z7126,(R Z162 u8 8)⟩,⟨Z1110,Z4304,Z7760,Z1110⟩,⟨(R (R Z1814 u100 100) u103 103),Z5124,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6589,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3635,(R (R (R Z7265 u44 44) u104 104) u108 108),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4548,(R (R Z7830 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2162,(R Z5460 u56 56),Z2162,Z2162⟩,⟨Z2903,(R Z6774 u77 77),Z2903,Z2903⟩⟩,⟨⟨Z724,Z3862,(R Z7394 u77 77),Z724⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R Z4759 u8 8) u72 72),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2382,(R Z5954 u6 6),Z2382,Z2382⟩,⟨Z3089,(R Z6902 u6 6),Z3089,Z3089⟩⟩,⟨⟨(R u82 Z920 82),Z4094,Z7658,(R u82 Z920 82)⟩,⟨(R u91 Z1586 91),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2568,Z6226,Z2568,Z2568⟩,⟨Z3239,(R Z7007 u6 6),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3276,(R Z7029 u6 6),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4164,Z7693,(R u91 Z967 91)⟩,⟨Z1631,(R (R (R Z4898 u8 8) u56 56) u72 72),Z1631,Z1631⟩,⟨Z2616,(R (R Z6322 u44 44) u108 108),Z2616,Z2616⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3472,(R Z7151 u104 104),(R (R Z324 u5 5) u8 8)⟩,⟨Z1180,Z4378,(R (R Z7781 u44 44) u108 108),Z1180⟩,⟨(R u101 Z1892 101),Z5171,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2791,(R Z6622 u104 104),Z2791,Z2791⟩⟩,⟨⟨Z602,Z3743,(R Z7333 u77 77),Z602⟩,⟨(R u91 Z1383 91),(R Z4660 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,Z5587,Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R (R Z6841 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z3976 u8 8) u72 72),Z7451,(R Z773 u77 77)⟩,⟨Z1518,(R (R Z4784 u8 8) u72 72),Z1518,Z1518⟩,⟨(R Z2430 u103 103),(R Z6030 u6 6),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3149 121),(R (R Z6929 u6 6) u77 77),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3302,(R (R (R Z7061 u44 44) u77 77) u108 108),(R u65 Z62 65)⟩,⟨(R u82 Z1016 82),Z4210,(R (R Z7717 u44 44) u108 108),(R u82 Z1016 82)⟩,⟨Z1652,Z5067,Z1652,Z1652⟩,⟨Z2649,Z6498,Z2649,Z2649⟩⟩,⟨⟨Z478,Z3550,(R Z7179 u77 77),Z478⟩,⟨Z1206,(R Z4454 u56 56),(R (R (R Z7799 u44 44) u104 104) u108 108),Z1206⟩,⟨(R u37 Z1961 37),Z5190,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z6688,Z2824,Z2824⟩⟩,⟨⟨Z671,Z3780,(R Z7358 u77 77),Z671⟩,⟨(R u27 Z1400 27),(R Z4710 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,Z5691,Z2329,Z2329⟩,⟨(R u57 Z2954 57),(R Z6859 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4006 u8 8) u72 72),(R (R Z7470 u44 44) u108 108),(R Z803 u8 8)⟩,⟨Z1538,(R (R Z4807 u8 8) u72 72),Z1538,Z1538⟩,⟨(R Z2460 u44 44),(R (R Z6072 u6 6) u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3187,(R Z6973 u6 6),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,Z7108,(R u65 Z115 65)⟩,⟨Z1040,Z4260,(R Z7747 u104 104),Z1040⟩,⟨(R Z1737 u38 38),Z5093,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2684,Z6556,Z2684,Z2684⟩⟩,⟨⟨Z499,Z3596,(R Z7249 u104 104),Z499⟩,⟨(R Z1250 u72 72),Z4512,(R Z7816 u104 104),(R Z1250 u72 72)⟩,⟨(R u121 Z2109 121),(R Z5408 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2856 u103 103),Z6739,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z712,Z3823,(R (R Z7375 u77 77) u104 104),Z712⟩,⟨Z1450,(R (R Z4739 u8 8) u72 72),Z1450,Z1450⟩,⟨Z2367,(R Z5847 u56 56),Z2367,Z2367⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6879,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4042 u8 8) u72 72),(R Z7644 u104 104),(R Z829 u72 72)⟩,⟨(R u27 Z1554 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2532 121),Z6134,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3206,(R Z6995 u6 6),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3434,Z7131,(R (R Z189 u72 72) u100 100)⟩,⟨Z1135,Z4316,Z7764,Z1135⟩,⟨(R u36 Z1822 36),Z5131,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u101 Z2734 101),Z6598,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3665,(R Z7271 u104 104),(R u91 Z544 91)⟩,⟨(R Z1331 u18 18),Z4596,Z7835,(R Z1331 u18 18)⟩,⟨(R Z2166 u108 108),Z5481,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2910 u104 104),Z6782,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z732,Z3868,Z7428,Z732⟩,⟨Z1502,(R (R Z4765 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2395,Z5970,Z2395,Z2395⟩,⟨Z3100,(R (R Z6909 u6 6) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u82 Z924 82),Z4112,(R Z7663 u104 104),(R u82 Z924 82)⟩,⟨(R u91 Z1596 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2574 82),(R Z6258 u77 77),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3247,(R (R Z7011 u6 6) u104 104),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3288 u56 56),(R Z7034 u6 6),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R Z4176 u56 56),Z7699,(R u91 Z977 91)⟩,⟨Z1640,(R (R Z4902 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2623,Z6450,Z2623,Z2623⟩⟩,⟨⟨(R Z352 u103 103),Z3509,(R (R Z7155 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1184,Z4400,Z7785,Z1184⟩,⟨(R u101 Z1901 101),Z5176,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2795,(R (R Z6633 u44 44) u108 108),Z2795,Z2795⟩⟩,⟨⟨Z612,Z3749,(R Z7338 u77 77),Z612⟩,⟨(R u91 Z1388 91),Z4668,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2284 37),Z5601,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2942 121),Z6846,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z777,(R (R Z3984 u8 8) u72 72),Z7455,Z777⟩,⟨Z1525,(R (R Z4788 u8 8) u72 72),Z1525,Z1525⟩,⟨Z2435,(R Z6044 u6 6),Z2435,Z2435⟩,⟨Z3166,(R Z6935 u6 6),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3306,(R Z7066 u77 77),(R u65 Z66 65)⟩,⟨Z1022,Z4228,(R (R Z7734 u44 44) u108 108),Z1022⟩,⟨Z1656,Z5076,Z1656,Z1656⟩,⟨Z2656,Z6510,Z2656,Z2656⟩⟩,⟨⟨Z483,Z3566,Z7192,Z483⟩,⟨(R (R Z1225 u8 8) u56 56),Z4468,(R Z7803 u104 104),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1971 37),Z5214,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2831 u56 56),(R Z6719 u6 6),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z677,Z3787,(R (R (R Z7363 u44 44) u77 77) u108 108),Z677⟩,⟨(R u91 Z1421 91),(R Z4718 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R Z5734 u56 56),Z2342,Z2342⟩,⟨(R u121 Z2974 121),(R (R Z6863 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z809,(R (R Z4020 u8 8) u72 72),Z7475,Z809⟩,⟨Z1542,(R (R Z4814 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2477,(R (R (R Z6076 u6 6) u44 44) u108 108),Z2477,Z2477⟩,⟨Z3194,(R Z6977 u6 6),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,Z7112,(R u65 Z125 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4272,(R (R Z7751 u44 44) u108 108),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1762 u100 100),Z5099,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2695,(R Z6570 u104 104),Z2695,Z2695⟩⟩,⟨⟨Z506,Z3613,Z7255,Z506⟩,⟨Z1254,Z4528,(R (R Z7820 u44 44) u108 108),Z1254⟩,⟨Z2135,Z5417,Z2135,Z2135⟩,⟨Z2887,Z6744,Z2887,Z2887⟩⟩,⟨⟨Z716,Z3833,(R (R (R Z7379 u44 44) u77 77) u108 108),Z716⟩,⟨(R u21 Z1461 21),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2371,Z5851,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6890 u6 6),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4052,Z7648,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u27 Z1564 27),(R (R Z4843 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2552,(R (R Z6142 u44 44) u108 108),Z2552,Z2552⟩,⟨Z3210,(R Z6999 u6 6),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3443,Z7135,(R (R Z193 u72 72) u100 100)⟩,⟨(R u82 Z1139 82),Z4334,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u82 Z1139 82)⟩,⟨(R u36 Z1830 36),Z5137,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2753,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z554 91),Z3689,Z7279,(R u91 Z554 91)⟩,⟨(R u82 Z1350 82),Z4612,Z7849,(R u82 Z1350 82)⟩,⟨Z2170,(R Z5495 u56 56),Z2170,Z2170⟩,⟨(R u57 Z2916 57),(R (R Z6786 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z739,Z3876,Z7435,Z739⟩,⟨Z1506,(R (R Z4769 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2404,Z5996,Z2404,Z2404⟩,⟨Z3105,(R Z6914 u6 6),Z3105,Z3105⟩⟩,⟨⟨(R u82 Z929 82),Z4126,(R (R Z7670 u44 44) u108 108),(R u82 Z929 82)⟩,⟨Z1606,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1606,Z1606⟩,⟨(R u82 Z2580 82),(R (R (R Z6266 u44 44) u77 77) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3258,(R (R Z7015 u6 6) u104 104),Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38906 ok38906)
