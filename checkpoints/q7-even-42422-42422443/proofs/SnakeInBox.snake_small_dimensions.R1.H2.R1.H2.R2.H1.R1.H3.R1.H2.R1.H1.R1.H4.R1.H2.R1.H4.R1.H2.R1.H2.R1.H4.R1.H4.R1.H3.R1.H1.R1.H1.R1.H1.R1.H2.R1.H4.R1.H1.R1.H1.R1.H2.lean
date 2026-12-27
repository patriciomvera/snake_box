import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s31633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 963886881576763476) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 9150422829054728552500) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777123) (lf 103364428267546) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 40134925950981) (lf 3408231) (lf 40134925950981) (lf 40134925950981)) (node (lf 130304812884133) (lf 9298023787849274884120) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791076936) (lf 9372081021903331885156) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104127639781) (lf 127558113624156) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117108525703317) (lf 864776899690758172) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 8265105201110486532124) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 8559955859918876213260) (lf 6376087579) (lf 6376087579)) (node (lf 9298276040562678857908) (lf 8560226107782356140102) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384569869) (lf 1144021519279570988) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697948) (lf 9150449844055423057960) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918370892693662) (lf 103363622961166) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8523620417))) (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 11745419399) (lf 1117015862219309152) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147913) (lf 9150620990736868098106) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755017) (lf 8117450182627737239578) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 147336437276676) (lf 3342703) (lf 147336437276676) (lf 147336437276676)) (node (lf 131403384938639) (lf 9150296715071022415900) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 8117261021547782684680) (lf 14698586323) (lf 14698586323)) (node (lf 17114718415) (lf 8707745998485074772004) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671562903) (lf 1144021518205829148) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 8264898036627138740254) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725718605853) (lf 130851279847436) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 129756331606096) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873420) (lf 1144021519413788718) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114341567) (lf 9298167911833444024360) (lf 17114341567) (lf 17114341567)) (node (lf 15369789603) (lf 8781650056275731136526) (lf 15369789603) (lf 15369789603)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3260747) (lf 1409392645) (lf 1409392645)) (node (lf 828755251310133384) (lf 1135043454868357240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695939) (lf 9371972915721065496640) (lf 1695939) (lf 1695939)) (node (lf 16712016101) (lf 130852890460196) (lf 16712016101) (lf 16712016101))) (node (node (lf 7600842271574514024582) (lf 3375485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661720085) (lf 7822194192156302082076) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785941) (lf 8191093033839028895752) (lf 121510330785941) (lf 121510330785941)) (node (lf 958563) (lf 107764756545596) (lf 958563) (lf 958563))) (node (node (lf 828746454143238280) (lf 1144021518340046878) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860061) (lf 9371846796239801221150) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 8117459182130410602508) (lf 139103053717661) (lf 139103053717661)) (lf 8389500989)) (node (node (lf 999886538786652302) (lf 1008908580441292858) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1597507) (lf 7084387488397454164012) (lf 1597507) (lf 1597507)) (node (lf 107598382910851810972958756) (lf 127553281785876) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3408153))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 8412426949922274918424) (lf 4094009381) (lf 4094009381)) (node (lf 7449731143) (lf 9371981927318366765128) (lf 7449731143) (lf 7449731143)) (node (lf 1007723) (lf 114362497499206) (lf 1007723) (lf 1007723))) (node (node (lf 945840594210685075) (lf 1008913529116033048) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1564857) (lf 8412553052910864777244) (lf 1564857) (lf 1564857)) (node (lf 1540282755446259734) (lf 8191291192222633558024) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 8389566565) (lf 8191246189211708604484) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073885339) (lf 1144021519011135528) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399665309) (lf 9371720700947792756776) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025195735) (lf 8117234003248553295886) (lf 123710025195735) (lf 123710025195735)) (lf 1139544861982818492)) (node (node (lf 55528894275589) (lf 1026927930309902400) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670170696942895236) (lf 9298167914032467279916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134706081079461) (lf 7674737328758622568468) (lf 134706081079461) (lf 134706081079461)) (lf 3309861)))) (node (node (node (node (lf 155655) (lf 3506485) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 1117009268907638868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 9371810779537410097204) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608413863) (lf 120956614574106) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9740205152082650513412) (lf 3309929) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129754989961380) (lf 8486511163792654336024) (lf 129754989961380) (lf 129754989961380)) (node (lf 184724396580936) (lf 6051171642093026263048) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980484269) (lf 129757271130206) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136348821) (lf 954870333855924252) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 9150593952646429409308) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 7231817308207136849932) (lf 16846135515) (lf 16846135515)) (node (lf 16712106216) (lf 127556637229126) (lf 16712106216) (lf 16712106216))) (node (node (lf 103914386186389) (lf 878307492130979886) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592315) (lf 8265042157312772997160) (lf 4362592315) (lf 4362592315)) (node (lf 6510338141) (lf 107761669537806) (lf 6510338141) (lf 6510338141)) (lf 8120967233))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 2751782921) (lf 1144037459983581280) (lf 2751782921) (lf 2751782921)) (node (lf 1044949476249747652) (lf 9298059838636526469184) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500738601) (lf 129752707727386) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10537246853) (lf 3473779) (lf 10537246853) (lf 10537246853)) (node (lf 130853629116558) (lf 7084306414808068325404) (lf 130853629116558) (lf 130853629116558)) (node (lf 14698569875) (lf 103363220307976) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452463) (lf 8560181053094384680996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 783713205909569566) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261210) (lf 7895981169550786134046) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68725718556701) (lf 7231970430594467725324) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 127558113624156) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882915343) (lf 954870335466537012) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 9150620980841263448104) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 7305604288900155785236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962452104) (lf 1144052856904466556) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1794243) (lf 9372081002112122585152) (lf 1794243) (lf 1794243)) (node (lf 16712016073) (lf 120958896275516) (lf 16712016073) (lf 16712016073))) (node (node (lf 14026907785) (lf 3359103) (lf 14026907785) (lf 14026907785)) (node (lf 103916265447589) (lf 9297933718055750565916) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206549) (lf 8560136001704948105224) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056437) (lf 8781541995173441486908) (lf 2056437) (lf 2056437))) (node (node (lf 101165338624136) (lf 878304193193394216) (lf 101165338624136) (lf 101165338624136)) (node (lf 35738221912093) (lf 8486511167091189219358) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135028616763703452) (lf 8560226075896518934540) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 114852565098911132447113276)) (node (node (lf 1335331) (lf 1035935129162006586) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 128108474425541) (lf 7231862348601457147924) (lf 128108474425541) (lf 128108474425541)) (lf 3195163))) (node (node (node (lf 4764852231) (lf 3195229) (lf 4764852231) (lf 4764852231)) (node (lf 7315365933) (lf 8264916047727113371672) (lf 7315365933) (lf 7315365933)) (node (lf 7449731087) (lf 9298167936022699835476) (lf 7449731087) (lf 7449731087)) (node (lf 16040943843) (lf 127556637229126) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801155093) (lf 1135014318682636312) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564823) (lf 8265006121918684200988) (lf 1564823) (lf 1564823)) (node (lf 122060220809414) (lf 127552476479496) (lf 122060220809414) (lf 122060220809414)) (node (lf 7852564533) (lf 8117504248913009967172) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618171440365453450) (lf 864785695783780396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138605) (lf 7379508369780556333096) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862863) (lf 90169483231246) (lf 140202833862863) (lf 140202833862863)) (lf 140204578824415)) (node (node (lf 88255274414894044026257412) (lf 1135012668542779456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 9372062976718496792620) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229092) (lf 8781541973183208931348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457321)))) (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 1026938375871692886) (lf 3154452519) (lf 3154452519)) (node (lf 57729259970569) (lf 8265006138411358617658) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071984270166999206) (lf 7231862351899992031258) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 11342651529) (lf 3260781) (lf 11342651529) (lf 11342651529)) (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 81372987424776) (lf 15101206729) (lf 15101206729)) (node (lf 69826438291503) (lf 130857722298476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230218758660702340) (lf 1026906486276390940) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688377) (lf 9150611967044938924060) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 107761535320076) (lf 14967070875) (lf 14967070875)) (node (lf 16712007864) (lf 8781641079862801956934) (lf 16712007864) (lf 16712007864))) (node (node (lf 121508719730843) (lf 1008901983371526190) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341791) (lf 9298059825442386935848) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095056) (lf 8781532962685419290638) (lf 123709958095056) (lf 123709958095056)) (lf 3252619))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 3825541129) (lf 1117018065000661092) (lf 3825541129) (lf 3825541129)) (node (lf 1044949476249731208) (lf 9371900858127027437632) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282196222757233557544) (lf 107763145932836) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 4362461229) (lf 8412471988117571960860) (lf 4362461229) (lf 4362461229)) (node (lf 51132995510293) (lf 120955406614536) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040927441) (lf 8560226089090658467876) (lf 16040927441) (lf 16040927441))) (node (node (lf 7895918115861830975622) (lf 878304192522305566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 8264952079822667284510) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043740) (lf 7305793435686459179020) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9372081034554964132026) (lf 130856782774366) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10551960982613777367054) (lf 1035935128759353396) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 6862972516317008347180) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 90169885884436) (lf 59930430971973) (lf 59930430971973)) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965370924) (lf 8264843990133075312664) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925259) (lf 9371909869724328706120) (lf 1925259) (lf 1925259)) (node (lf 9150634525732254580904) (lf 108864805060676) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13959807112) (lf 878294296514854936) (lf 13959807112) (lf 13959807112)) (node (lf 134702859460757) (lf 6862999529118679597084) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364884) (lf 107761266884616) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056403) (lf 127555966140476) (lf 2056403) (lf 2056403))) (node (node (lf 32437673615379) (lf 963877533915988008) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723570810909) (lf 9150611968144450551838) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 129751768203276) (lf 69825498701911) (lf 69825498701911)) (lf 139104664527069)) (node (node (lf 15235063971) (lf 1135014320964337722) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 8265042159511796252716) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 7231970434992514236436) (lf 125909316706469) (lf 125909316706469)) (lf 3490077))) (node (node (node (lf 13355786375) (lf 3162463) (lf 13355786375) (lf 13355786375)) (node (lf 7315234853) (lf 7896017195049270280216) (lf 7315234853) (lf 7315234853)) (node (lf 14027448463) (lf 9150612004428334268512) (lf 14027448463) (lf 14027448463)) (node (lf 68726792478821) (lf 127557308317776) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 86321931657363) (lf 878294296783290396) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543157) (lf 7822320292945868685340) (lf 4362543157) (lf 4362543157)) (node (lf 999917328870719638) (lf 78074720927756) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712114389) (lf 129755526299716) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025429) (lf 1008900883859898412) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472877) (lf 7084387486198430908456) (lf 139101174472877) (lf 139101174472877)) (node (lf 122610245099679) (lf 1163278) (lf 122610245099679) (lf 122610245099679)) (lf 140204511576254)) (node (node (lf 125905692565667) (lf 954873085252239432) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 9150422825756193669166) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 127553281785876) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 11745435815) (lf 1144031966183538774) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147973) (lf 8486466146488078221370) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 8117414153830718210074) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 3211631) (lf 1155211) (lf 1155211)) (node (lf 3154436111) (lf 7822131141761518780444) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 8117233999950018412552) (lf 5839167571) (lf 5839167571)) (node (lf 16040943847) (lf 7305793448880598712356) (lf 16040943847) (lf 16040943847))) (node (node (lf 2080579607) (lf 1116999920441557020) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405299277976) (lf 9372062967922403770396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1810525) (lf 120955675049996) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8781695123058330501190) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 1035935128356700206) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341855) (lf 8265105207707556298792) (lf 8523341855) (lf 8523341855)) (node (lf 15101313232) (lf 130851414065166) (lf 15101313232) (lf 15101313232)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 1144039662764933220) (lf 128104447402149) (lf 128104447402149)) (node (lf 745539) (lf 9150593972437638709312) (lf 745539) (lf 745539)) (node (lf 16712016103) (lf 120957285662756) (lf 16712016103) (lf 16712016103))) (node (node (lf 1216014783430770703) (lf 3506553) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 167128854790184) (lf 6420241642551826022428) (lf 167128854790184) (lf 167128854790184)) (node (lf 12544308438262509879316) (lf 6936714436824497684488) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 15973843152) (lf 129753378816036) (lf 15973843152) (lf 15973843152))) (node (node (lf 10330428896601853558792) (lf 1008913529518686238) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064504365) (lf 8264979101420431556638) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733455517) (lf 8707745985290935238668) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727732019261) (lf 8781650099156684619868) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122608365592731) (lf 864793392365174842) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115624304824) (lf 7084360466799689891884) (lf 106115624304824) (lf 106115624304824)) (node (lf 59930162274341) (lf 114359142055956) (lf 59930162274341) (lf 59930162274341)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 368677) (lf 6198817661073102192664) (lf 368677) (lf 368677)) (node (lf 6376005711) (lf 8486529204579442917448) (lf 6376005711) (lf 6376005711)) (node (lf 893035) (lf 122058944790596) (lf 893035) (lf 893035))) (node (node (lf 10403094675) (lf 878304192119652376) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 9150395794262824747036) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 108860778528776) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 8781713131959281877052) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426366930962) (lf 1026927928699289640) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187757) (lf 8264916056523206393896) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364451359) (lf 8781650055176219508748) (lf 69825364451359) (lf 69825364451359)) (lf 1139548161054703836)) (node (node (lf 29140078370853) (lf 963877535526600768) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 9298113870836938735660) (lf 125908377215173) (lf 125908377215173)) (node (lf 134705812644037) (lf 107762072190996) (lf 134705812644037) (lf 134705812644037)) (lf 3490079))) (node (node (node (lf 13355901063) (lf 3391845) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 8486340027006813945880) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845519) (lf 9298276029010826690656) (lf 16040845519) (lf 16040845519)) (node (lf 1639378441399468076) (lf 1900648) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 117108525670547) (lf 878297595318222876) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 9150485866255372320796) (lf 4362543145) (lf 4362543145)) (node (lf 8255152219) (lf 7231790286609372577804) (lf 8255152219) (lf 8255152219)) (node (lf 16980549813) (lf 8707854102468317904964) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569883) (lf 1035935128222482476) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971869) (lf 9297996775047603634216) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194702) (lf 129751902421006) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8523849825)) (node (node (lf 125905692598437) (lf 1035937878545055816) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 8486511175887282241582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808365639) (lf 8707854076080038838292) (lf 61029808365639) (lf 61029808365639)) (lf 3211569))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 1008922877850550356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 9297996781644673400884) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 107762474844186) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 9371810764144247308312) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791076936) (lf 9372081032898448162936) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104127639725) (lf 129757136912476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190661) (lf 878307490923020316) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639513) (lf 9371909845535072895004) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961242) (lf 8707529812508821061644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 8707800060372300988486) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606868) (lf 878300895061114926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9298023808194401632412) (lf 9298023796645367906344) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371950412022486253726) (lf 8117414147233648443406) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8389599329))) (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1117015865977405536) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035269) (lf 9298276008120105762874) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 108861986488346) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 147337511018500) (lf 3482023) (lf 147337511018500) (lf 147337511018500)) (node (lf 131404458745999) (lf 9371657643955939688476) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 8191047997842755108872) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 8781532974780047196196) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893319) (lf 878294296917508126) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 9150341752166807830558) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 7231862344203410636812) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 130855843250256) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414155484147122316) (lf 878304193998700596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325103) (lf 9371954888128416448552) (lf 12819325103) (lf 12819325103)) (node (lf 15772475619) (lf 84672327663636) (lf 15772475619) (lf 15772475619)) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3293515) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468516) (lf 1135043458626453624) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794255) (lf 9298194946625347829824) (lf 1794255) (lf 1794255)) (node (lf 15638241481) (lf 107764756545596) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722761) (lf 3416479) (lf 9597722761) (lf 9597722761)) (node (lf 11363716799950966136868) (lf 8264916049926136627228) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 117112149942421) (lf 7231970428395444469768) (lf 117112149942421) (lf 117112149942421)) (node (lf 958547) (lf 8117450201319434911804) (lf 958547) (lf 958547))) (node (node (lf 84122707067016) (lf 878296496611885096) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738221977645) (lf 8265096195010743402526) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135030266232520916) (lf 8560181039900245147660) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8389369917)) (node (node (lf 999903581552459926) (lf 1008913531397734458) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 8264979109117012951084) (lf 565315) (lf 565315)) (node (lf 107598678058756990325784612) (lf 129752305074196) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490073))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 8486213926217247342616) (lf 3020201997) (lf 3020201997)) (node (lf 5302181903) (lf 9372062992111659581512) (lf 5302181903) (lf 5302181903)) (node (lf 16040960235) (lf 1622086) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 1026927927625547800) (lf 1220629) (lf 1220629)) (node (lf 1515687) (lf 8486340029205837201436) (lf 1515687) (lf 1515687)) (node (lf 122609976631495) (lf 8560226073697495678984) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 8560181070686570725444) (lf 8389566549) (lf 8389566549))) (node (node (lf 6862900449933387776138) (lf 878297596391964716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021045) (lf 6862972514117985091624) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862875) (lf 8559955861018387841038) (lf 140202833862875) (lf 140202833862875)) (lf 2089087)) (node (node (lf 88253503491431971867082756) (lf 1035935129564659776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 9371954890327439704108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 108861583835156) (lf 130307497435301) (lf 130307497435301)) (lf 3326245)))) (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 1135023663659057236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 9371846808334429126708) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 127553684439066) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9740205152083657170950) (lf 3178861) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 129753983254668) (lf 9150593950447406153752) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101206735) (lf 6936615357632695353352) (lf 15101206735) (lf 15101206735)) (node (lf 139104127590573) (lf 130856782774366) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6641530511650192507012) (lf 963877533110681628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622837) (lf 9298167905236374257692) (lf 16711622837) (lf 16711622837)) (node (lf 14832853147) (lf 8117261023746805940236) (lf 14832853147) (lf 14832853147)) (node (lf 136905574121656) (lf 129755660517446) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 121506572230805) (lf 900827139535339566) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592303) (lf 8412616109902717845544) (lf 4362592303) (lf 4362592303)) (node (lf 6510338129) (lf 8117450176030667472910) (lf 6510338129) (lf 6510338129)) (lf 1729451534465302624))) (node (node (node (lf 1335435) (lf 3178821) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 1144037463741677664) (lf 2751766537) (lf 2751766537)) (node (lf 936859236700815496) (lf 9371846814931498893376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731139051561) (lf 130852219371546) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11610988677) (lf 3506547) (lf 11610988677) (lf 11610988677)) (node (lf 130854635823246) (lf 7379454319987958022172) (lf 130854635823246) (lf 130854635823246)) (node (lf 8043744303020015894674) (lf 107761266884616) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 8781541981979301953572) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546503) (lf 878297595452440606) (lf 10671546503) (lf 10671546503)) (node (lf 137451571470490) (lf 8264916051025648255006) (lf 137451571470490) (lf 137451571470490)) (node (lf 12839492374438441861204) (lf 103363488743436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816699) (lf 129757136912476) (lf 17114816699) (lf 17114816699))) (node (node (lf 52228882882575) (lf 963877534721294388) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 9298275998224501112872) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 84672327663636) (lf 1876069) (lf 1876069)) (lf 3260685))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (node (lf 3959808045) (lf 6198808653873847435288) (lf 3959808045) (lf 3959808045)) (node (lf 1925315) (lf 8265096218100487585864) (lf 1925315) (lf 1925315)) (node (lf 16712016041) (lf 122058407919676) (lf 16712016041) (lf 16712016041))) (node (node (lf 9530605704) (lf 3383707) (lf 9530605704) (lf 9530605704)) (node (lf 101716973625493) (lf 9371720694350722990108) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 8781496930589865377800) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007267) (lf 114361826410556) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 878307491728326696) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 9150593953745941037086) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135030266232471708) (lf 120955675049996) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139105067180253)) (node (node (lf 303139) (lf 1116994971498381370) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 9150449846254446313516) (lf 1728707) (lf 1728707)) (node (lf 128108474425509) (lf 7305649324896429572116) (lf 128108474425509) (lf 128108474425509)) (lf 3277083))) (node (node (node (lf 9597689991) (lf 3277149) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 9297933715856727310360) (lf 7315234829) (lf 7315234829)) (node (lf 14027448519) (lf 9371954912317672259668) (lf 14027448519) (lf 14027448519)) (node (lf 16846282987) (lf 129755660517446) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801187861) (lf 1144021517937393688) (lf 46732801187861) (lf 46732801187861)) (node (lf 1368215) (lf 9150449837458353291292) (lf 1368215) (lf 1368215)) (node (lf 122060220809366) (lf 129751499767816) (lf 122060220809366) (lf 122060220809366)) (node (lf 7852433461) (lf 8560226106682844512324) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043618172539877081226) (lf 878307491996762156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557138589) (lf 8264952085320225423400) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025097375) (lf 103363622961166) (lf 123710025097375) (lf 123710025097375)) (lf 140203773386943)) (node (node (lf 95119098552483) (lf 1135014321366990912) (lf 95119098552483) (lf 95119098552483)) (node (lf 56629748359175) (lf 9372080991117006307372) (lf 56629748359175) (lf 56629748359175)) (node (lf 8707908163813707907236) (lf 114359142055956) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522857)))) (node (node (node (node (lf 548899) (lf 3473719) (lf 548899) (lf 548899)) (node (lf 6912548903) (lf 1035945575126450262) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874249) (lf 9298023806540972556346) (lf 57729796874249) (lf 57729796874249)) (node (lf 1044962122311188646) (lf 7305649328194964455450) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 13490135177) (lf 3309933) (lf 13490135177) (lf 13490135177)) (node (lf 516143) (lf 6198817663272125448220) (lf 516143) (lf 516143)) (node (lf 1712329) (lf 7305577260705321746440) (lf 1712329) (lf 1712329)) (node (lf 13503516619794991923246) (lf 7231970443788607258660) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822230220957683957892) (lf 1026927927893983260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416524441) (lf 9298185919634883772444) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 108861046964236) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 8560289158177139441734) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 1008913530592428078) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341883) (lf 9371846801737359360040) (lf 8523341883) (lf 8523341883)) (node (lf 123709958095056) (lf 114358739402766) (lf 123709958095056) (lf 123709958095056)) (lf 3318163))) (node (node (node (lf 1597603) (lf 3293509) (lf 1597603) (lf 1597603)) (node (lf 7046766601) (lf 1135032459752079460) (lf 7046766601) (lf 7046766601)) (node (lf 647235) (lf 8265105220901695832128) (lf 647235) (lf 647235)) (node (lf 15638257893) (lf 108862657576996) (lf 15638257893) (lf 15638257893))) (node (node (lf 1215997190170861574) (lf 3408249) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362461225) (lf 8486258964412544385052) (lf 4362461225) (lf 4362461225)) (node (lf 64327135043605) (lf 122054918258696) (lf 64327135043605) (lf 64327135043605)) (node (lf 15906709713) (lf 120957285662756) (lf 15906709713) (lf 15906709713))) (node (node (lf 1253401) (lf 878307491057238046) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 8412526032412612132894) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441811996) (lf 107761535320076) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2072701) (lf 129757942218856) (lf 2072701) (lf 2072701))) (node (node (lf 87421577519247) (lf 1116999922052169780) (lf 87421577519247) (lf 87421577519247)) (node (lf 532541) (lf 7895990184446622285868) (lf 532541) (lf 532541)) (node (lf 59930430971941) (lf 103364025614356) (lf 59930430971941) (lf 59930430971941)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965354530) (lf 8412417942723020161048) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1053962173398139018) (lf 9150593976835685220424) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1925227) (lf 114362363281476) (lf 1925227) (lf 1925227))) (node (node (lf 13959790728) (lf 878297595049787416) (lf 13959790728) (lf 13959790728)) (node (lf 134702322458773) (lf 7084360458003596869660) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 8117450172732132589576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1859795) (lf 129754989428796) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 1008898684836642856) (lf 50031738740763) (lf 50031738740763)) (node (lf 95509714830349899919622172) (lf 9150620975343705309214) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690001951) (lf 130851279847436) (lf 53332690001951) (lf 53332690001951)) (lf 139104664527037)) (node (node (lf 124255955353763) (lf 1144021520219095098) (lf 124255955353763) (lf 124255955353763)) (node (lf 11953868501719538221060) (lf 9298059827641410191404) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134706081112293) (lf 8117414150532183326740) (lf 134706081112293) (lf 134706081112293)) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 4094009357) (lf 8486313005409049673752) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 9298185957018279116896) (lf 14966972615) (lf 14966972615)) (node (lf 68726792429613) (lf 129756331606096) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190675) (lf 774704907143184412) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639465) (lf 8265042150715703230492) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 130855037943876) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069845) (lf 1008913530458210348) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472861) (lf 7896044225443127574568) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612319) (lf 120955809267726) (lf 140202699612319) (lf 140202699612319)) (lf 140203706269886)) (node (node (lf 125906229436579) (lf 963880284506996808) (lf 125906229436579) (lf 125906229436579)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 129752305074196) (lf 1892455) (lf 1892455)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 1026943869671735392) (lf 15503532199) (lf 15503532199)) (node (lf 110514274869385) (lf 9150548933142830039098) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755045) (lf 7305793443383040573466) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171595) (lf 3244399) (lf 1171595) (lf 1171595)) (node (lf 4228243471) (lf 7895918118056491204636) (lf 4228243471) (lf 4228243471)) (node (lf 6107603027) (lf 8559955857719852957704) (lf 6107603027) (lf 6107603027)) (node (lf 17114718443) (lf 7674728330355460833316) (lf 17114718443) (lf 17114718443))) (node (node (lf 5838675991) (lf 1134992877333479452) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 122055186694156) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833435) (lf 120960238452816) (lf 8523833435) (lf 8523833435))) (node (node (lf 846763051944411276) (lf 1116988374428614702) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575611) (lf 8412724196293774934056) (lf 12953575611) (lf 12953575611)) (node (lf 15101296848) (lf 8191345238716696985614) (lf 15101296848) (lf 15101296848)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 1117019164512288870) (lf 101716168319113) (lf 101716168319113)) (node (lf 876611) (lf 9298167925027583557696) (lf 876611) (lf 876611)) (node (lf 15638257865) (lf 122056797306916) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480967) (lf 3539321) (lf 10671480967) (lf 10671480967)) (node (lf 167130062766124) (lf 6641602571436743295004) (lf 167130062766124) (lf 167130062766124)) (node (lf 12544308434414017740820) (lf 7231862342004387381256) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 15973810384) (lf 130852890460196) (lf 15973810384) (lf 15973810384))) (node (node (lf 1261038683667218440) (lf 1026927928028200990) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 33539064504349) (lf 8486340030305348829214) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218709) (lf 8781532961585907662860) (lf 139103322218709) (lf 139103322218709)) (lf 8389566573)) (node (node (lf 122606218043535) (lf 878307492936286266) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953567420) (lf 8264952087519248678956) (lf 12953567420) (lf 12953567420)) (node (lf 64328208785445) (lf 1212436) (lf 64328208785445) (lf 64328208785445)) (lf 3227925))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 499757) (lf 6641539518842936737816) (lf 499757) (lf 499757)) (node (lf 7449747535) (lf 9150611991234194735176) (lf 7449747535) (lf 7449747535)) (node (lf 7449960547) (lf 127556503011396) (lf 7449960547) (lf 7449960547))) (node (node (lf 14161191059) (lf 878307490654584856) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675319459988) (lf 9297969746852769595420) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 52232641470535) (lf 8560181037701221892104) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131109) (lf 7674737355146901635140) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426501148690) (lf 1035935127954047016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557187741) (lf 8412490009113151242280) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364418591) (lf 81373390077966) (lf 69825364418591) (lf 69825364418591)) (lf 1139548161054703804)) (node (node (lf 55528357437477) (lf 1008911878976176192) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276696404162) (lf 8265105209906579554348) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 134705812644005) (lf 8117450179329202356244) (lf 134705812644005) (lf 134705812644005)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 9150422813661565763608) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972559) (lf 9372063005305799114848) (lf 14966972559) (lf 14966972559)) (node (lf 15906726117) (lf 1933420) (lf 15906726117) (lf 15906726117))) (node (node (lf 117110136283283) (lf 878300893853155356) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 9298059818845317169180) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 7305577262904345001996) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 8781641078763290329156) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537050976269) (lf 1116987274916986924) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905906333) (lf 7379562412976084877352) (lf 139100905906333) (lf 139100905906333)) (node (lf 8265145767599913156766) (lf 130851414065166) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8523849793)) (node (node (lf 125906229469349) (lf 1117002671837872200) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 7084387492795500675124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208364209916567371814) (lf 8781641052375011262484) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3244337))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 1026937276360065108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 8265006135112823734324) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777095) (lf 114359544709146) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9740061028098481635332) (lf 3539303) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 9371846792941266337816) (lf 130304812884109) (lf 130304812884109)) (node (lf 184723389923400) (lf 76974940848136) (lf 184723389923400) (lf 184723389923400)) (node (lf 16980484325) (lf 130856648556636) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108257235077) (lf 900827138327379996) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 8412724189696705167388) (lf 12953526453) (lf 12953526453)) (node (lf 14967087323) (lf 84671790792716) (lf 14967087323) (lf 14967087323)) (node (lf 8121032761) (lf 120959567364166) (lf 8121032761) (lf 8121032761))) (node (node (lf 10478164998020038606860) (lf 878304193596047406) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9298010295745849426076) (lf 9371810772940340330536) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1843297) (lf 8560136005003482988558) (lf 1843297) (lf 1843297)) (lf 8389599297))) (node (node (node (lf 1335431) (lf 3326269) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1135030260728823904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455598217) (lf 8265042170506912530496) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273269289) (lf 122056126218266) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 147337511141389) (lf 3359091) (lf 147337511141389) (lf 147337511141389)) (node (lf 104465350049934) (lf 6420223628153316507676) (lf 104465350049934) (lf 104465350049934)) (node (lf 14698602707) (lf 8559982879317617229832) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994799) (lf 7674737337554715590692) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429659287) (lf 774706006654812190) (lf 14429659287) (lf 14429659287)) (node (lf 104466222637210) (lf 9297915704756752678942) (lf 104466222637210) (lf 104466222637210)) (node (lf 53332555767837) (lf 90169349013516) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 8707908152260916215888) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282651824268) (lf 878307492533633076) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819325087) (lf 8486529186987256873000) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 6936669407425293664276) (lf 15504007331) (lf 15504007331)) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 1044928033423917192) (lf 1144050654123114616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925327) (lf 9298276011418640646208) (lf 1925327) (lf 1925327)) (node (lf 15638241449) (lf 108864268189756) (lf 15638241449) (lf 15638241449))) (node (node (lf 14026924173) (lf 3473789) (lf 14026924173) (lf 14026924173)) (node (lf 11363716799950966136852) (lf 8412490002516081475612) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134705007206597) (lf 103363220307976) (lf 134705007206597) (lf 134705007206597)) (node (lf 811091) (lf 8560172059089269456956) (lf 811091) (lf 811091))) (node (node (lf 101165338640532) (lf 878297596123529256) (lf 101165338640532) (lf 101165338640532)) (node (lf 35738221977629) (lf 8265105202209998159902) (lf 35738221977629) (lf 35738221977629)) (node (lf 1008927827197329564) (lf 8781541968785162420236) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 68727329366109)) (node (node (lf 999903581552459918) (lf 1026922978950807610) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 9150422824656682041388) (lf 581699) (lf 581699)) (node (lf 107598678076773038304034852) (lf 130851816718356) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522841))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 7315234853) (lf 7379454317788934766616) (lf 7315234853) (lf 7315234853)) (node (lf 7449862223) (lf 9372081006510169096264) (lf 7449862223) (lf 7449862223)) (node (lf 15906726115) (lf 120959567364166) (lf 15906726115) (lf 15906726115))) (node (node (lf 29139004497941) (lf 1035935126880305176) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 9150422815860589019164) (lf 1515671) (lf 1515671)) (node (lf 118211661586583) (lf 120955406614536) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 8707755023276515573828) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043492070650799079562) (lf 878300894926897196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399599773) (lf 8264925063722461151272) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862871) (lf 7231817309306648477710) (lf 140202833862871) (lf 140202833862871)) (lf 8523735135)) (node (node (lf 88255274378863047984037892) (lf 1116998270033264704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9150611975841031946284) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 8117459186528457113620) (lf 134705543946405) (lf 134705543946405)) (lf 3375401)))) (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 1135023667417153620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729796874309) (lf 9298167918430513791028) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 129752707727386) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9740205152083657170948) (lf 3195245) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 129754989961356) (lf 9298167903037351002136) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712335) (lf 8117206978352254140424) (lf 1712335) (lf 1712335)) (node (lf 1135037413930598572) (lf 129757942218856) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822122132367603810436) (lf 1008892087766876188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526441) (lf 9371954881531346681884) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 90169349013516) (lf 14967070931) (lf 14967070931)) (node (lf 16712106168) (lf 130855172161606) (lf 16712106168) (lf 16712106168))) (node (node (lf 103914386186381) (lf 954870335063883822) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592287) (lf 8486403086197690269736) (lf 4362592287) (lf 4362592287)) (node (lf 6510321745) (lf 8191237152325639897102) (lf 6510321745) (lf 6510321745)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1035953271707844708) (lf 7046766629) (lf 7046766629)) (node (lf 8560226109437932765320) (lf 8265096213702441074752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 8781641055673546145818) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11611119757) (lf 3539315) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664227982) (lf 7822176177757792567324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 108860778528776) (lf 1744981) (lf 1744981)) (node (lf 16040960233) (lf 114360215797796) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429708439) (lf 878300893987373086) (lf 14429708439) (lf 14429708439)) (node (lf 137451705688218) (lf 9371720695450234617886) (lf 137451705688218) (lf 137451705688218)) (node (lf 12839366271999406669852) (lf 8117414146134136815628) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250171) (lf 127558247841886) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551816850382935736334) (lf 1008913530995081268) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325151) (lf 9372062974519473537064) (lf 17114325151) (lf 17114325151)) (node (lf 59930162520133) (lf 8117261028144852451348) (lf 59930162520133) (lf 59930162520133)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3260753) (lf 9463472261) (lf 9463472261)) (node (lf 1342104577880981538) (lf 6641530511643681980440) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925339) (lf 9298113886230101524552) (lf 1925339) (lf 1925339)) (node (lf 15638012073) (lf 127555966140476) (lf 15638012073) (lf 15638012073))) (node (node (lf 114358739894408) (lf 3211649) (lf 114358739894408) (lf 114358739894408)) (node (lf 103915996881045) (lf 6862972507520915324956) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 7305793433487435923464) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007251) (lf 120958896275516) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 900827139132686376) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311901) (lf 9298167906335885885470) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 122055186694156) (lf 1826911) (lf 1826911)) (lf 139105067180221)) (node (node (lf 319523) (lf 1116999922454822970) (lf 319523) (lf 319523)) (node (lf 1859779) (lf 9298023798844391161900) (lf 1859779) (lf 1859779)) (node (lf 130307497681093) (lf 90169885884436) (lf 130307497681093) (lf 130307497681093)) (lf 3293467))) (node (node (node (lf 10134560903) (lf 3293533) (lf 10134560903) (lf 10134560903)) (node (lf 4094009381) (lf 9371720692151699734552) (lf 4094009381) (lf 4094009381)) (node (lf 14966989007) (lf 9298185950421209350228) (lf 14966989007) (lf 14966989007)) (node (lf 1126030764565946594) (lf 130855172161606) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 83417800140907063963435012) (lf 711654512359882780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465954029718) (lf 9298023790048298139676) (lf 104465954029718) (lf 104465954029718)) (node (lf 118211594469526) (lf 8191345235418162102280) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980582645) (lf 122058944790596) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 900827139401121836) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 8412526037910170271784) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 107761669537806) (lf 140202833862815) (lf 140202833862815)) (lf 140204511707358)) (node (node (lf 125905424130211) (lf 1144019867797536832) (lf 125905424130211) (lf 125905424130211)) (node (lf 98530627489893313900199942) (lf 8486313017503677579310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 8117504222524730900500) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506487) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912598055) (lf 1117010368419266646) (lf 6912598055) (lf 6912598055)) (node (lf 12101532530700077023300) (lf 9371810782835944980538) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1071984270166769830) (lf 7231970438291049119770) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 13490266249) (lf 3342701) (lf 13490266249) (lf 13490266249)) (node (lf 385039) (lf 6641539521041959993372) (lf 385039) (lf 385039)) (node (lf 1843409) (lf 7674512142180183867400) (lf 1843409) (lf 1843409)) (node (lf 13503584176538449985582) (lf 7305757420083579682852) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7822230220957885309060) (lf 1035935127148740636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622825) (lf 9150620974244193681436) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 114358605185036) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 8781650087062056714310) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572181645) (lf 1026916381881040942) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 8265096200508301541416) (lf 4228243487) (lf 4228243487)) (node (lf 15101313244) (lf 120955809267726) (lf 15101313244) (lf 15101313244)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 89464347826474012186542088) (lf 1135032463510175844) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 745551) (lf 9298122889031309770816) (lf 745551) (lf 745551)) (node (lf 128108608659657) (lf 114360215797796) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1216014782356905990) (lf 3449251) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362444841) (lf 9150341751067296202780) (lf 4362444841) (lf 4362444841)) (node (lf 12544308438262509879364) (lf 127552476479496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 15973843176) (lf 122056797306916) (lf 15973843176) (lf 15973843176))) (node (node (lf 10330428896601853558792) (lf 900827138461597726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026781) (lf 8486313008707584557086) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890978005) (lf 8117450174931155845132) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615725) (lf 130857722298476) (lf 8389615725) (lf 8389615725))) (node (node (lf 105014032031887) (lf 1135014320561684532) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115624304824) (lf 8264925065921484406828) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731139018789) (lf 107762072190996) (lf 57731139018789) (lf 57731139018789)) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966965370914) (lf 9150287705672744402968) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695823) (lf 9298167929425630068808) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 1605700) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812111379) (lf 878300893584719896) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520925860) (lf 8264952078723155656732) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9003002017000365523092) (lf 8560172030501967134728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 137455329886418) (lf 130854501072956) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10404368998033204142098) (lf 1008913530189774888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 95509714830349899516968988) (lf 6641602578033813061672) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825498701855) (lf 8781641047976964751372) (lf 69825498701855) (lf 69825498701855)) (lf 139104664395965)) (node (node (lf 1351717) (lf 900827140743299136) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 9371846803936382615596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307766132933) (lf 8560136008302017871892) (lf 130307766132933) (lf 130307766132933)) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 7315365933) (lf 9150395792063801491480) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 9371972933313251541088) (lf 16040714439) (lf 16040714439)) (node (lf 1639370194860933164) (lf 1802332) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117108257235091) (lf 878296495806578716) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 8412616103305648078876) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 81373255860236) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 8191345268403510935620) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 1026915282369413164) (lf 33537051025421) (lf 33537051025421)) (node (lf 103915996946589) (lf 8264979106917989695528) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699579551) (lf 122055320911886) (lf 140202699579551) (lf 140202699579551)) (lf 1148555359906676926)) (node (node (lf 99517413531813) (lf 1008916280780783688) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 8265042160611307880494) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273482279) (lf 8191345242015231868948) (lf 57731273482279) (lf 57731273482279)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1026943873429831776) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 8486511182484352008250) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498697) (lf 7674728324857902694426) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 7449468943) (lf 8264852999531353325596) (lf 7449468943) (lf 7449468943)) (node (lf 6107619411) (lf 6051225685288554807304) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 107763145932836) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838725143) (lf 1135014318951071772) (lf 5838725143) (lf 5838725143)) (node (lf 4094124059) (lf 6641584558137745408030) (lf 4094124059) (lf 4094124059)) (node (lf 68725987057755) (lf 127552744914956) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523833403) (lf 122059750096976) (lf 8523833403) (lf 8523833403))) (node (node (lf 990878240020267148) (lf 1116999921649516590) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 8486511172588747358248) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 8560280120191559106574) (lf 6913040483) (lf 6913040483)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 1135033563021803622) (lf 128105521160357) (lf 128105521160357)) (node (lf 876635) (lf 9371954901322555981888) (lf 876635) (lf 876635)) (node (lf 15638257833) (lf 127554355527716) (lf 15638257833) (lf 15638257833))) (node (node (lf 11745353871) (lf 3187075) (lf 11745353871) (lf 11745353871)) (node (lf 167130062749736) (lf 6862963500321660567580) (lf 167130062749736) (lf 167130062749736)) (node (lf 12544308438262509764628) (lf 90169080578056) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 15839592656) (lf 8191345250811324891172) (lf 15839592656) (lf 15839592656))) (node (node (lf 84122774184073) (lf 1116999920575774750) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860085) (lf 9150422816960100646942) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928797) (lf 7674737324360576057356) (lf 123709890928797) (lf 123709890928797)) (lf 8389566557)) (node (node (lf 122608365592719) (lf 900827140340645946) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953567416) (lf 9150395803058917769260) (lf 12953567416) (lf 12953567416)) (node (lf 107598678076773038304280644) (lf 120956211920916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 368653) (lf 6862900447727854010392) (lf 368653) (lf 368653)) (node (lf 5436465167) (lf 9371972920119112007752) (lf 5436465167) (lf 5436465167)) (node (lf 8255299691) (lf 129755526299716) (lf 8255299691) (lf 8255299691))) (node (node (lf 10403111059) (lf 900827138058944536) (lf 10403111059) (lf 10403111059)) (node (lf 319511) (lf 7084387479601361141788) (lf 319511) (lf 319511)) (node (lf 1540282755446358038) (lf 114358336749576) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8121131093) (lf 108864805060676) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008792731) (lf 1116999921246863400) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472891) (lf 9150359772062875484200) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186958) (lf 7231790287708884205582) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1139548161054572732)) (node (node (lf 55528894308389) (lf 1008913531800387648) (lf 55528894308389) (lf 55528894308389)) (node (lf 954873085387358340) (lf 9371909854331165917228) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108474179749) (lf 8560172037099036901396) (lf 128108474179749) (lf 128108474179749)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3539301) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 9297996766251510611992) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714383) (lf 9372081019704308629600) (lf 16040714383) (lf 16040714383)) (node (lf 16980484331) (lf 1949806) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321931657349) (lf 837755301926486044) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120705081) (lf 8412670146501176623132) (lf 8120705081) (lf 8120705081)) (node (lf 6376087635) (lf 81373255860236) (lf 6376087635) (lf 6376087635)) (node (lf 16443547829) (lf 8560289157077627813956) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237020685) (lf 1116999921515298860) (lf 51129237020685) (lf 51129237020685)) (node (lf 7084401006900703232156) (lf 8265006128515753967656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918371161194654) (lf 90169483231246) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8523817057)) (node (node (lf 125905424130181) (lf 1135017070347386952) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489704943750) (lf 7896044232040197341236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208337187768711561254) (lf 8560289130689348747284) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3309873))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 548869) (lf 548869)) (node (lf 8412490009117514285188) (lf 1035944475614822484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 9298023803242437673012) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777063) (lf 1261594) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9740205143286557491204) (lf 3211625) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103365704188044) (lf 8412724187497681911832) (lf 103365704188044) (lf 103365704188044)) (node (lf 184724396580942) (lf 78074452492296) (lf 184724396580942) (lf 184724396580942)) (node (lf 15906676909) (lf 127558247841886) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 954848892238331932) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 8486511165991677591580) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 6936669403027247153164) (lf 14832853203) (lf 14832853203)) (node (lf 1693419988130267192) (lf 122059079008326) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 86322065875085) (lf 864786795295408174) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298023808193998979228) (lf 7896107275837910876200) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690051153) (lf 7674728318260832927758) (lf 53332690051153) (lf 53332690051153)) (lf 8389402689))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1135030264486920288) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 9150485886046581620800) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738633) (lf 127553684439066) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1206988891270258692) (lf 3391859) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130854635823270) (lf 6862945485923151052828) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430134419) (lf 90169080578056) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 108862657576996) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 878296495940796446) (lf 10671546515) (lf 10671546515)) (node (lf 137451705696443) (lf 6420241643651337650206) (lf 137451705696443) (lf 137451705696443)) (node (lf 68725987057693) (lf 8707601870102859120652) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816747) (lf 122060555403356) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 900827139937992756) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9150611973642008690728) (lf 17114325179) (lf 17114325179)) (node (lf 15772442787) (lf 7231817312605183361044) (lf 15772442787) (lf 15772442787)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468488) (lf 1144050657881211000) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695883) (lf 9372062987713613070400) (lf 1695883) (lf 1695883)) (node (lf 136904835899561) (lf 1540156) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14026924169) (lf 3539325) (lf 14026924169) (lf 14026924169)) (node (lf 11363716797751741415444) (lf 9150359765465805717532) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510330671253) (lf 8117414143935113560072) (lf 121510330671253) (lf 121510330671253)) (node (lf 1666398940121808978) (lf 8781532987974186729532) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 101165338640520) (lf 878300894658461736) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311925) (lf 8412724190796216795166) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135030266232520860) (lf 114358605185036) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 68726792364093)) (node (node (lf 999903581552427150) (lf 1026927929907249210) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 9297996777246626889772) (lf 1614019) (lf 1614019)) (node (lf 130307766132963) (lf 6936714443421567451156) (lf 130307766132963) (lf 130307766132963)) (lf 3162395))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 4094009357) (lf 8264898033328603856920) (lf 4094009357) (lf 4094009357)) (node (lf 6375989263) (lf 8412724220483030745172) (lf 6375989263) (lf 6375989263)) (node (lf 16846266603) (lf 122059079008326) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 1116999920173121560) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564839) (lf 9297996768450533867548) (lf 1564839) (lf 1564839)) (node (lf 122609976533143) (lf 122054918258696) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 114362363281476) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539944263818) (lf 878304193461829676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100906021037) (lf 7084360464600666636328) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025162911) (lf 8781343811501069385742) (lf 123710025162911) (lf 123710025162911)) (lf 14093884496544365527102)) (node (node (lf 88255274414891845003001860) (lf 1116999922857476160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 9298276000423524368428) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074085041039229124) (lf 8560181044298291658772) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408169)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9150620987438333214772) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071984270166999238) (lf 130852219371546) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10268778631) (lf 3244397) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877763625100) (lf 9371954879332323426328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206729) (lf 8559928836122088685576) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 130857453863016) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 1008913529384468508) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 8486529180390187106332) (lf 12953526425) (lf 12953526425)) (node (lf 16846151899) (lf 103363488743436) (lf 16846151899) (lf 16846151899)) (node (lf 136905574121656) (lf 8560280150977884684358) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 121506572230797) (lf 963877534318641198) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 9150485872852442087464) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 8560172033800502018062) (lf 123710025212113) (lf 123710025212113)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 1117018061242564708) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 9298113881832055013440) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282128667113555558440) (lf 103365099356196) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774704907278172292) (lf 3252619) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154485289) (lf 8264898035527627112476) (lf 3154485289) (lf 3154485289)) (node (lf 46734814781461) (lf 1114120) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040960209) (lf 8117504231320823922724) (lf 16040960209) (lf 16040960209))) (node (node (lf 14429642887) (lf 837756401438113822) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 6862999530218191224862) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 8781496932788888633356) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 129757271130206) (lf 16846119099) (lf 16846119099))) (node (node (lf 10551960982613777399830) (lf 1026927929504596020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9371810785588751483038) (lf 9372080988917983051816) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930162520101) (lf 8559982885914686996500) (lf 59930162520101) (lf 59930162520101)) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3293521) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966160048162) (lf 6862891440528599253016) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794187) (lf 9371900862525073948744) (lf 1794187) (lf 1794187)) (node (lf 136904835670185) (lf 130854501072956) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13959807116) (lf 878287699444989976) (lf 13959807116) (lf 13959807116)) (node (lf 134702859460773) (lf 9297942725255005323292) (lf 134702859460773) (lf 134702859460773)) (node (lf 990909030104334484) (lf 7674728314962298044424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056419) (lf 122058407919676) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 954870334661230632) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810925) (lf 9371954882630858309662) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701915) (lf 127552744914956) (lf 69825498701915) (lf 69825498701915)) (lf 139105067049149)) (node (node (lf 11208532131) (lf 1135009370007896122) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9371810775139363586092) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 8117306064141126238228) (lf 130307497681061) (lf 130307497681061)) (lf 3326235))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 6862999526919656341528) (lf 3020201997) (lf 3020201997)) (node (lf 16040730831) (lf 9372081013107238862932) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 1704016) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371454885892) (lf 878288799225069596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 9371810766343270563868) (lf 1515577) (lf 1515577)) (node (lf 122060220711062) (lf 8560280116893024223240) (lf 122060220711062) (lf 122060220711062)) (node (lf 16712114405) (lf 127556503011396) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 954870334929666092) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557073053) (lf 8486313014205142695976) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612375) (lf 108861181181966) (lf 140202699612375) (lf 140202699612375)) (lf 140204511707326)) (node (node (lf 99517413499043) (lf 1144021520621748288) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 8486340039101441851438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 120956211920916) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 1135024766928781398) (lf 11342766243) (lf 11342766243)) (node (lf 114912455614661) (lf 9371846811632964010042) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071983720075411622) (lf 7305757414586021543962) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7379454317793297612932) (lf 3162479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 909359) (lf 6862900449926877265948) (lf 909359) (lf 909359)) (node (lf 1728595) (lf 81372987424776) (lf 1728595) (lf 1728595)) (node (lf 13503584176538181550126) (lf 8117414159328276348964) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1237015) (lf 1116978478823964700) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 1146892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 8707908146763358076998) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730837) (lf 1026927929101942830) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341871) (lf 9298113868637915480104) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 127552879132686) (lf 123709958095056) (lf 123709958095056)) (lf 3514795))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 1144039659006836836) (lf 92919941079177) (lf 92919941079177)) (node (lf 876623) (lf 8412724209487914467392) (lf 876623) (lf 876623)) (node (lf 128108608659625) (lf 1343524) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1216014783430647814) (lf 3473785) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1369129474180087848) (lf 9297915703657241051164) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12544200348022960848916) (lf 129751499767816) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 130857723298000) (lf 127554355527716) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1261038683667218452) (lf 954870333990141982) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311931) (lf 9150395795362336374814) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 8560172032700990390284) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732019293) (lf 8560289170271767347292) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218076303) (lf 1144021519816441908) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115624304824) (lf 6862999537914772619308) (lf 106115624304824) (lf 106115624304824)) (node (lf 64328745918533) (lf 108861583835156) (lf 64328745918533) (lf 64328745918533)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9297861658262689251352) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 9371954905720602493000) (lf 5436465223) (lf 5436465223)) (node (lf 8255283307) (lf 120959433146436) (lf 8255283307) (lf 8255283307))) (node (node (lf 10134659219) (lf 837753102903230488) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520925844) (lf 8486313007608072929308) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1098999269653250196) (lf 7674737322161552801800) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 8560280145480326545468) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426501156891) (lf 1026913083346157608) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 7379472340983537303592) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451415) (lf 8560289126291302236172) (lf 69825364451415) (lf 69825364451415)) (lf 139104127525053)) (node (node (lf 55528894275619) (lf 954870336271843392) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940565910645915652) (lf 8265096202707324796972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307766132901) (lf 7305793440084505690132) (lf 130307766132901) (lf 130307766132901)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3375461) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 8264979098121896673304) (lf 7315234829) (lf 7315234829)) (node (lf 13893165199) (lf 9150621011627589025888) (lf 13893165199) (lf 13893165199)) (node (lf 1639378441399517228) (lf 1818718) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 99516339626131) (lf 783712106397941788) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 8486403079600620503068) (lf 8120639541) (lf 8120639541)) (node (lf 6241869907) (lf 6936642381429482881036) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 8560280149878373056580) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069837) (lf 1026927928967725100) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971885) (lf 8486340035802906968104) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699514015) (lf 127552879132686) (lf 140202699514015) (lf 140202699514015)) (lf 8523849849)) (node (node (lf 95119098552453) (lf 1026930679290298440) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 9371846805035894243374) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616135) (lf 8560280123490093989908) (lf 61029942616135) (lf 61029942616135)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1035951072684589152) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 9298167921729048674362) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731273498665) (lf 107762474844186) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 8412426952121298173980) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 84671522357256) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 8117450188125295378468) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893331) (lf 1144000076588236828) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751533025091610) (lf 6862945487022662680606) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 68725718605909) (lf 129751768203276) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114833147) (lf 127557308317776) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282651873428) (lf 1135014320159031342) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 9150593959243499175976) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 8560289127390813863950) (lf 15504023779) (lf 15504023779)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 1144040762276560998) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486246157188972610) (lf 9298185939426093072448) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136904835915945) (lf 129753378816036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892837519) (lf 3219847) (lf 13892837519) (lf 13892837519)) (node (lf 1482805) (lf 7084324429206577840156) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 8117306057544056471560) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007733) (lf 7305793462074738245692) (lf 1007733) (lf 1007733))) (node (node (lf 101715094446217) (lf 1135014319085289502) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860077) (lf 9297996769550045495326) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 108861046964236) (lf 139103322218653) (lf 139103322218653)) (lf 8389501021)) (node (node (lf 855771350710796430) (lf 954870335869190202) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953551032) (lf 9297969755648862617644) (lf 12953551032) (lf 12953551032)) (node (lf 107598678076773038304280612) (lf 122055723565076) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 892973) (lf 8264852997332330070040) (lf 892973) (lf 892973)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 909419) (lf 130855037943876) (lf 909419) (lf 909419))) (node (node (lf 14161240211) (lf 954870333587488792) (lf 14161240211) (lf 14161240211)) (node (lf 1396149973103722518) (lf 8264979100320919928860) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1540278906820018198) (lf 8117504215927661133832) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8121131061) (lf 8117459212916736180292) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194837147) (lf 1135014319756378152) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399665325) (lf 9297933724652820332584) (lf 103916399665325) (lf 103916399665325)) (node (lf 105784551419033653416149022) (lf 81373390077966) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1139548160517701820)) (node (node (lf 55528894341157) (lf 1026926277485690944) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 8412724198492798189612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134706081079493) (lf 8707745989688981749780) (lf 134706081079493) (lf 134706081079493)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 8265006119719660945432) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 122060555403356) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339658901) (lf 878304192388087836) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 9298113862040845713436) (lf 3825541145) (lf 3825541145)) (node (lf 8255168603) (lf 8117234002149041668108) (lf 8255168603) (lf 8255168603)) (node (lf 16443416757) (lf 114362497499206) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569877) (lf 1135014320024813612) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401697964) (lf 8412580081105698816040) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161129118) (lf 7231970431693979353102) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8523817025)) (node (node (lf 125906229502117) (lf 1144024269602144328) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 8264979113515059462196) (lf 1646665) (lf 1646665)) (node (lf 13208364209916567142438) (lf 90170288537626) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p31633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3642888164a13300e405150978912425615e87fd109d424e21b907ea12309cc13b8ed8a11f08ec04b47c781421e943d388bd117e1f1c3cf815500120222846c03901111f2e44e87caa11722f43e3831d02ad42260298096a10f01c420d83f8a10b0a9435550838b663a72840c27720ff41e4051507d8cee3d54052507ba0de21b283ccf550ced41de43988930ced3e8e01c82331f453d36302841907f11ff643987fc842f0f247a682ed07f20fec10b844708e600d425384eaa0eb017426383dca0e7084c0fb50718082029c7aa8674a0df21cc44945818626051a2bec581088615f2836c445089a15ea835c6a10d36114a834c12909d53f861d38fe083df0d7c16b82d5064a016c0f780d90069290607f8a2186120b5a4f4c1cb1ea51ec63d888bd0f3927964f289e914822882422c845087d419e4168848a0cb0114051848320c71ebc4138850a0c30e94192505f81121e8645787a09fdf3fbc48b505d862224be3248710925324a4492824b125d414e22784470afe414c2bc505b8f66416645f888ca0af026404d901ea0ab0c5c7ba5053813a026c1cf812d037d4146325870e9f6700b401580190042111c0928fb2a02f026c1ce9016a09f053418f504d813a026c17282e1037d232646588c8a097026404d80cea09312542cc49e593d22792823c50103520552822c2e90779410e3d9882d917e20b2327c64f1f71410624f84eca07f0f4c81ec7af104e20d281dc839115e1ed2402c8b5100940e607482c49033232c40c503782ee369a7fac6451fe940d631e902ea0670274818c3631f9940be10d86128b8f171c36a4a25944a0b12816c3151fb940ae2b2877105d213c2814c0e51fd33fa41624fbb8722053418181191f75406637a86850eb140561cf83bc9ff30bdc7fc500b862a1bb4325870a9fff1bd47ff4a45861a0e841db49ed93da291242ec6dd1e9e1c1c80c885c9f7706bc16f8fbb0fad27b680589ec9a1705fc6854fef921a1e0c48d4fd99fde3f62405c3a720291e663cc880aa04f1c7c3b65025813602640655023918621527f7c0e3013a02647f7502182e6380a80fc495019d40761b6830520371be416b480d85be1c1c4069019919622c23f4c8a30fd1405e1de82e30549405604e90138e560cb2514c6890ebd27b64f68789145140461a18ffaa00f026c803500f8dea1d72806c7971171402e3be877f13b5402624986bca00f1a8c15450058e3e1d6a801c7e9114622da800c30505ad3ffe342875a9ffb03946d94ffb86021b7c0ec8ff98e0e0b0c512c803116527a64f48a250f0a276a4f4c7830f1227a20e2c1d91b6107060e082e903893fbe7f7817d1fef05cc6824fd9813a02647ec4ff58dea1a142f38ff38d9e1d626d2cda502ee374a7f8c6f90eb93f667ec8da29fdf027404c8d191b7a05bc7044fed87420ef2430c8611107228c4414feb8de60c2c3854fe99fca04da452c8c30f811e6e3cd88a50d8d3f9e7e987be9fcb200c3e04fe38b3e184a401c8c310053f8639587709fbf1e6c40682de90ff232c43f4f69826e0b7c7b487be9fbb1bb43854fdb8dfa0b627ecccf50f8705dc6de47978f2e1f0a7ebc72b0da93f5604c802b00320824103837705193d2e3958f4a94831e1c5204fd391962172155c71f0edd0aa615482e705553f460e782248f7b22743de4fcf893e134a3b0c50b02c91d7e3b086c90ebd3f36392832a96cf0bf417b8b669f9704942f8c49f09d517ae377870e8b4b087c2d28610877f1b2436884d0829317ac36585f082870524172814287770efc17083ba9f932e145be877d17013f1e06c81649f8b1bec2f34fc387421dc2444c313048d1e4e3c98888911f223c417c8af105d3f0617383b69f7f0c443884fbd80b20f7a7ddc8b510210fe61e483f89f730c543884a45948a28843c089e4872f0e2c1c7839718293ede34d8453094a15bc39484d789d60ba43b844cf899e1b3426b4fb58d921b442664249824a051a122c24505c60922387c3150e1d3ece090811f0af6113c01a4fb1820e134a7d7c3170e213eb61118fab8b3e18427d4c6ef0e113e9e0968575075a13ac36887709f4b010c1378fa381460ae47d0c7a7117e1fe27bcc40b1ef13e7e45e87ec9f3b0f0c2d8803f07a93e6e2d886749f3314bc7cbc7ab1f2b22744354f93878616e402583d49f231bd436a4f8f846602227c6c03d045e02223f9c7930fe53e2e33184528f231e444174f8990661f8643987e09f0f143436a4f85816e3d5c12747ef917e1fba7c1c0691f030a7405b47db9eba1f6a7bfc0b71eaf3d5c3f74f7d8a22114a7a9c0431ea6028a7bdc04b045610147bcc06501111e363d2878d0fda3dde32f8297049d3dd6376870c9ee7169410f81d29ee30c3c1de4f6f9186229a3c8c7910f52028a41bc8bd106d3db632c86749ed70b7c4008f69919620327b3c7ed117a1e927b2c069016d3d8e3d980b69ec30eb438f80fc9ebf02dc21b824e9ebb22f43d84f5b917a1f1a7acc7c91eaf22fc3d94f55912621cc3d64f5383ca3d463d487df915e1f7a7a7c49909b903f62b6877081e303c407e80349e9b086c1764f4b874e0cb27a4c3a70e560ca27a3c47d01813d160f681fd00693d0e18781468d531aa47a0c2230c2d3cfe10d8610851f02b41474f3d824a13aa79dc38907162fc20fbc59d0bf507ae0f581f7006929d617882fb14e9) (ReplayFast.packedGroup 6 0xfba1f6c3c507d920a622b88a4904f11d47a64821905220823f5c8290fd51f1641487c4901f22d44074795904e1e52412c82710491fd641387f48fc7209c3f147cf904e1f3a3dcc8270f7120f645f883c802b22fc00a47dd917e1f72281c8750a05218e43a886290b321d442c47d190ea1f4243dc8a310f520ee451883a90f3230c4534871918621e240dc8c310351f4e46587d2907322bc41c4813917a204a433c8bd112d210e45e88708d8f22b4363484191561b1a41fc8a90d8d140e4338502887f210421f483d907e10fa40ac843087d204e41e843e85bf205416f481190260b7a407c81105bd1e3e40782de802b1e3c00a47958f2a005284ec3c3082216c401f909c9ecb118c7b250fb80a60f7a834c4a720d12d9e1808b6682cf02740b34163813a058a0b4c09d02d105ae04e816a9f3b10447ce43fd87920ff21fac3c907e93d1e04d8f468183026c0604a7585fa29d20b2c09d02c912ae1e584aa815f026405743fb87920fea1fbc3c907ed16a61e685a887b70f1c1ed43e3878e0f8a1f0c3c707c10f7e1e383dea1ef0f1c87b5075878e41d22f5c6470bd53ef61e38fbca1f320b43cf50f780be13142f283e2999711d4229489f8a12332a439c873113d43d62e485d90da943c61e3842f07bd41c632c826b20e143be3b28694a1d7016c103406f80da01bc17650e98caa1a52860c5ab0cf142761ea9091911e19d23d1c8270f453dbe20384849db310242424ed58dea1d6a707c0652119381616f86c71ede203a106c23d05d90816106801d040938060d982ec9997141c36a48179a2a05d470247c98fe61f323b5c2df1052205a22ac8bf0f910f76017811082af0f1c1ee40dd82ae398c2318d8102ae398c22f8e4b08aa0d4c3b5816d0136055c7318461018a332c7278d2f0a2206dc0b280230062037c06e84ed1e8e114c35385829a5f343c72481771c01332e1a980c7018a11543b5816d02ae398c23085050b1e15142a386f70e66332c70790c099973b646978ccb212242723b5c1571cc61dac76a50e38466022a869c79f0f4f22fc3d34ed588be3b3a3b5c353018a1daa449c3cb08a51dae0ab8d0f02ae1dac7698277014a10dc3d6887311263b5433b50c9878e017c1ef503f8072438a761c73f1d853b5639f8e488ed7055c76981571a1e0d4c0638e6302ae14142c784551daa10dc13b80a50f5a21cc44986770e661dac3588e4321a640fc2028cc88ed714142a1854701360f1c2638453033619ac0db857f0ed61a9c8644ed588c23b5284dc09d213522764ee89ef0efa279a219c049086a10cc258853107a621ae435889d106143162828544a15f1ca43b8507d8e8e19da3e3c0390f8d20ae5d58ba10efa2eba3f6c82b0fd9321617082a682af398c0ab8c849f8f0e941944c8588be39da0abc3531cc61184231845502ae32142c78fc707761d7c83e80c5218941f60b68d05215e027428881b702ca059c01180df01ba3d1c27682a30b061da41934c85990a3f1c83e83bb0ebe43168578d790e820ecc3588493019235dc614840b190d42be6b9818119e141f60b6907d018a341283ec511036e026c0b3857f0ed642ba682d07d030205e4682507d9a3205d47044fc7a1d23a140c08d20990b05b428285470a8a1bdc64290c10eb61b443b490ce9c1f06ec3ad8769218938361598962990b14146bd8c85018a3482642c09b02da05d40bd8e0f1b8a06dc7e3415782ae398c2318d7082af0d4c0628157190a347c1398e8307761d7c1d9874320f9055e87881a706a6163c64290eb1cc6118c22a8d791a3e06dc0dd82731c1a0eec1d990ef0e66055a878c3530b1e141464290eb1cc6118c22a857f21e235e2877c5050a8e150c0cd84c121de13b42bc50ef813643ba878c09b0d460304013906aa117132436a90c3079a114a642cc8504ea0eec3af8741076641f61468bcc990b09d487583531cc6118c21b90f120fa069c13a8437036e422c3a08677112621cc3d68c84a1e70f2c2764c85818e0294642508b84ea10dc21a87410cee4274445908b1a0943c62c7850504ea118c22a84370afe43c483ed07d19e143c604d83bb04ea0ecc877c28d12d641aa875d0eb1cc543b617182a6a1d7118473e50e9818a36623ffc8270ffd41f63a0907ca1cf05640078252a1cb127c36a50e384663de2453c8a70d8d055e18e843502ad438602a818721bf03640894823804a081a3ecc8750fb10d4e73184571cdd055e1a981571eb6208a446c88d117e42b286ec3c7084e41d286dc02708a5436629690d790d22122046c88d117e2122045c08d0002022a868c3c721a2150a86ac4c5097e430a81fc0450866151c2a1816d095a40fc05350d3886e01147cd8f55014d434626284bf218d433e2bc812d09d91eee45787baa19b03540ac482b917a20aa865c219054d43260608023064e05aa863d0c308a543168208578a18719ac33486d49f1f104c7c750a58136429278ac33704a1229622d84591e2921564528854a1831414802857ea17f00c4229476b8ed615fa85ec725064d42ee1e686d4a1730a5415d50b79eb6222a85ac5890a5d42ce7cf888aa16304fc17650af8e560c9a3d7c8270f5d42b63fc82baa1571fb445e87f690d322fc43450a980fe429e23f80d2a14b0304851c06b01a5428637b875aa13f0f1c02c85dd07bd1d8604e80d90ec1427601c9092a137)) (q (ReplayFast.packedGroup 6 0x498e10182070c823faa930c401080a33723e0c69f0f7f088c30844dd82360bd409b87bf0f823f4c40184dd0d860b1292fc51102cd087601a821d05d904ee08c813aa4bb1c843918452a4b7186c0fb5259802e00941055257852e094292ac42100e222aa929c4010905483e02185b3241d494638f8758a49f1b7c383471d8e3a0c7a926c36b0771492e37182fb068e40e2924ce57248f1cfc72e52459d1a1cfc740524387561a8c15544d78d921b342b284d69f8f1a743b94c5fa0d61dba62dc3791481316608c8b8f81d204da5c6c15d1f8d2e2e62c8b8f171a186c5c54c5998b618a43118c5898b7317c30f8c5aa48310dc4258484a47f11742428851016d47b638f8770a16b13d485a40b5835214048f680b4a47b141423c8452a437017c90d523b808609ec051523988b612127b2c8511ec948de90a88a2a46b163424052339026222c33b506d888a41b42bc83ad0edd093e0e68215049d47063f488069ff347047fc5183a3060592909c505242548c62858544a45f11342a2522d80aa0654057522b8996441a914c1871ff1489e2858168a44b1fbc3d3865904d620f405280a3029e001412952238da619b2910c6670cca131425f86d490a31ee4428521f9026211a90ec2650cb216cc33a92190fc71f8c44a47a38f462142902d20507dd27a613189e8a437178c87852198396079290bc5130955485641c884aa42711ec2bd5211909e1212907c675241b3d54051520ba0c6028a904c4fb1079481e02080a2a40b187c7bc518ba316137205cc2b90172480e7ae87f6a4030f242d0859f006a0fec1fc847320d1423e09f908ea3ff0a547ae8f9f23fb3e048fdc00b239d47e62398fcaa3a70f248e951f788e60fe28fac309028947ce28881c6a3e307fc08740b38fe61edc05951ef84be118c7bf51ed8f722112821c03f08c610147b7904307a9426e0db909a8887110c05f8ff8a1ff43fc40a51eb87aa20cc41a87e10f46079400580889ef7101401f8f7aa3d30c9c3968452a3cf16ac8f2c7330d19478e2d58fbc9f133e240f24f9b84be3e6a8b1c46122c543e63d180889ef73dec2dc90f8a3c3143c28691baa3bf41bc40a51dd8ed622ea8edc21d03a5476602585b907ad475e03484630169475632c883c843f167c10f81f103a545ce2139172a3a711d486351d1853a02e28e7c65904be093a8e6c29523971964127518182d246040b24f8188d23e028e4c2eb054d1fb63f683d4a38f151c2a286f70e421b528e2c72b23870e9c3b751c1874a05a289ec049227946fe24f84d0a37b145428991bb8b9a177c36a51b990e61eda8dbc5b9236146d620d9074a36704b427751b18caa19d27cdc6591f3546be2328812a35b0f444f051ab83923dda150c2a105460bb28b4c4c122d146a60dd91a7837a0bb28d2c2b316b1468e0c591a181b205a28cfc47b08a5467622981690e5a0c9a8cdc5050a85466606d84e30955465e0f9803490430c7c41086c6a32b0b840e151938cbe093a039c07300ea0bb287ec46121f938060da8e0090b321644205191a2d2114a42bc87b10ad463e24c84dd0972408c42f518d804a08228c5c76b10c945de1e49176a31304f4176518780f60bb28c2c6631efb02747be51838a9205a48c0c3a5217945fe2f18fb6a2fb0c240a348ab88ea22aa8bdc29503963d7a8bcc28300ae02ba8bbc66319951ef605087bd0f5545d613780a2a2b71bcc8ad51738baa43ea8b8c467035202e28b7c10b0dfe04328b6c04504de16d4051916ba07a0f528b4c6670cca1b528b3c10b021a1bfc16a510d8cbe072c886516584ba197c84c87af1089045608a81e2a2c7197c41e51618c4e2ad28afc3c708a5457636984eaa2b70c2c386515981b612aa8abc02f040d45562f190c8a1d743ac16b4115857e043e08a801b021d1a063408452a2a7144c36a5151910221c42df48938ea21d2c44f88930da9453e02d8207005e04328a6c3a32179452e81f90d3213145263d291479eba44da8a2c00b07dd22a63d687a50fe63d744545143801602da8a0c41b0bc643ea89fc5b507a944f625883d2a27744dc3d987a7014944e602f85e307c5171e2e985c6907f16fc43d883ea26f0a547b2511188d2444289ac4e7026144ce3d780a0a26316d420883d4a25f177c34686f707c544b637b875ca25720dc3ce51298bc61a342a083e2a24f0014127415581aa05cc0aa51258e7e19e2891c1cb049d448630283f49efb11e47be511f87fe16ac1ef511d82ae446e37d85e8a2331cfc33b4f63852a3d8c3f78659052a20f4009824e8f2b1e5442250f9a1f20f527bfc2951efe22fa88bc40507a5445612791138fea2112888c0631f0118060e88600a21f21e4440510d853e093a885c47700ee0a440605109839e00d2883c4c30da944160be8041014d440e02e83e28bcb17442f286d4835706ac3b5510189620f5a87fc8730d2543f62fb83ee9ff303640b24fb780ba131c1f14fb1883241d27b7c06301693d3613b90989db311d41fb46018b9618042d448cb88ee01dc06048c381260fda45fc659052a094245ec72b074e0c9a45ac29d1ec922be0d49047001202d2456c655053a1a52455c60507f1209e03b8826915302dc005824e914f1a847db48a588ae3dba451c4571db1225e36f8ff88f8705bc3e148758dfe3ec21e9c3c307a50f5e1e183d687ab0f0c1ea43ef878a) (ReplayFast.packedGroup 6 0x23f426388ed057e0d8472a8e7b0086072c2dc80a313373d440f44991859a261e131826b1d7125ee166819c92d34cc4703490781da241c7d9915b20ae27944f69033248625a44c8897b1336092c4e5496992d226e4125898693231e244b88991049627027d9d15b0032026c1dd836b06da2f1c7f74907920e24a61b483ba920f456c82b892913ca0ddc483492981320064010809b0196033c2498096924b1bfc7e748ab883a22aa48fc30b05ad246e9648ed2922f0c2c37982d4921b026c6b84907813207d414349018dfe042480048fd9c0e05dc73a48f784c60d82479ce4711db05d470347bd9c0e05bc6dd40ed81da412a1b0ce47059a38da076c09d1c0e026468b83610f7a03b407f810702ee027404d81c111da39d21b0c7bd024203b407f809d013606fc1b083ad073e246c48f877b120123b6227858f0a891ef649487bd01da03fc083844f0132026c68b88ed02ea05dc7238e75059a163c2a48e3726620ddc131892491db026468b89290f7a03b407f8309013623b4998858f1cea0d8448d87431c8e0b44166870d1c6e245c131878511e60da448043618132345c07680ff06c11ef607680ff020e113c04c85451a2e39d40bb890d120e0d8681988fd063a391c16683771c6e098c47940ed86c21ef41848133057e051417482eb1252026c152809b11ee03b46af48f79b7605bc47b4929813a381a47bc29511ed0d8604e892906c2381a494c09d0132066a1b0c309013644ec1ba836120960c2404e8099013605140ce81211252163c7d9492992524cc66b881a91ced44ee0a282e905d60a923dec0991a2d03b602080d502de1ef40764a0b84ba44ea483c9070a4a149c5054907920e148c48d532f87920f2c95c503ba07643f2996c2e909d51f2627d831d26061f2492b532b86de0eea994c051059208ec1014f659eca2292993c19926214c960c780aea647072c7bb5175808645d23aac7550da94c76282846d26394c86115826f05794c7e164823d04054c762c7857ea407444414e9202a53f3d7494f531b852a4c6605b9203a4060ae2988c05726214c5e14a82b8a62b112c3555313836a03648ce531184fe02ba92bc65f24ad10ee032840908754c3e1758240887710ec451508f80a2423a986c1d30069435e86b852ea617112c01a521fa43e1202984d16f099a0432613c781184d208e00b8822a60f00942d283f8a60b1a4c3fa88a0a25711ac20f8f7980e20fe23e6c45d00c6121421dc7a3011110e6424848684a701942058f79225643f2008c439002210ec981831d0f9a1fcc1295303863a05e40ac5301859a080a97fc07711554bf60c4909aa5f7035c09e8110816f0a5405b52f98bc2173c36a526ba0c649aa97bc58708b2121a97ac05307c14bce1c8876aa5e3084c977c59d0bf94bb61b8875ea5d711f403b860b07f1481601f8849108e212c41688370f4248141ea50bf88b6121a191c09d0a2a0c8c85f509d8cb24272974c25d0145197632a865d107d20562069289252d1f2e103820503a20b3c36a443f8cb209a418e843f102a1f2c3f98159001e49b2973c25f0cb2121c0468674a5cb00fc20783d2a5c7109c87d52e1882e0f6a32bc59d0b62195c88781f6849f093c0fb52df889a19f42a452dd80ca0fba96dc2770145424e13b9092a5b31c9c62f52d7893e44ce09684ea90df105c0ab46c38a5e44cc43744bd8dee134225bc4bd0d8612da5c7c2f5171d461e03c9186a463063c91852d581220c4c0a052d388d611b427852d191761c1a967c09302854b3602c83e2a59701942028086a5930c7471452c7805e007408843dd80b60f7410552c5a0061c1a961c0ad05194b0631387068973126425c52bfa3820b1a95ec32702d12136426848299970f246654e058b3a381295dc07708ee0fda890c47522414ae609284eca56f0ba4170814689170fdc24584730b314ad61048288a1731ff485c52b38e0e21c445950bfa17e05a28c6c01723194ac602d8111005e0822957c45d09054ab613c80a6a557065c08752a98a764a9e37b8758a3ef15b41d68772978f125406783bb0b362ee60cc80ae976f13b48fb84ea820b0c0c08c880e81eb041407a80349767179402f83e2957f2ecc5db8abb06622afa5dbcbb3066a0cec5dc4bb3957a2edc1a28bc0964f2c9c5d9855317692efe9538bcd177e0cc45e352a7a54e2f0419e8bb8a54f0cdc1a38bb6a54b4a9477f840f1db94a9620284091dcd048e1f48f08823f048c08f8034a547103c01f8086a5430114051528d88ba02da666cccd251a333a94fc84709094a760249296a537211c24348af9eb63d7423388aea5331e9c4248484a52f16c420683d4a52b08b41158c9aa52702541225291825200d2947c60b07f94a36208840b1db53336206840708263332945c45d09094a268338484a50f01241e95285890a01249335283808a1e441e9528188ae121293fc03d24fb018c044521180f20fe2823c05b02150d4e15d83530ffa48427f1c0d502e245c47ac90468c6b18d47f14f7b9d6e3ccc7778ce91ef63c2293dc23f019949e632a845b102549de13b86769f2f05f49358f970a5949d627d852ea4e713d422c883c971b1c945c65079a0f2029a0aac4fb02a92096412886ea4e30f4c937c86b0a59418e8318486a4db1964129526b808205f4050526980ca0fb2933d06707a54996109861f0469))) (q (q (ReplayFast.packedGroup 6 0x49e29f1c65527bd472617491c8a7c33e7c8e74e3d8b7216c471e53df809616e41389090a7bb012c89f53db809e04f406b810ca7b308ec11b82eca7af16ac7b64b65856a0ac45b253d582420bb29e9c2cb208d4f4609e80d702614f3e32c8265224542ce2d8865904be42cc0029090a79b213c4398d48a4833e4c02585b904e220bc9209090a79713ec21fc179087d42ce7cd90b3239d4f267cd8e78a78f02347cd529d9cf24a746dd53c587460a9a6a4c65f1a914ed6028823b27694f0e0d3910aa78300bc10152ab859a4aaa9dfc1bd277b0a8c465507d84ea41f29ddc3d10a614ee601f825f045616e490c53b7a0d200d27b6c25f1ed948ce32a9232810b1f843d0808481df003c07753b3854606f47a34fd184e219647e853a5a4f2211a106c23904193f469d993a48c0f181c7e853a3a74639ba9dac2cb04054ece8599122a76341643fc53af81b2061c08653ad81b2062482353ab84fe4d929d4c18f0a16059a9d3c2cd02894e8e78093a2a74b16e41388674a747103c65753a1a38e114a780c0c31a2d352614b869299c710047844cd799c6100c2088cd699c73c042028ce29a7b35242018d3ca73f061c517539d80a20a2a9cdc40d19d14c4e433888aa347142c9894da38a16468a3e1c7c31b4638260be8e089b471f0c6d151978402465a8abc01b22ad4d8e0d2936303414e6627d81770a5d4e5e0db93959e8e4e4e011816aa5bf4b7c3465391a72206040be8db2a72339240bd8dbca4df12c4937913ca71f127c266503d814e40f41e94ea984c63aa279cc45b08b23ce29c6d20b09094e2e2c68cb0a71336dc89e8e64a70f116c22b8e6c9f13072c7c453859b7644f473a51938396464a9c1c46124d13ac61318eb0a703140440951af89ea197c8d74127824e04848234dff9c7205dc6ff537f880212129bec40d09094dee2009280a6f301fc069537781b2062402d82cd0225454e28a9152a6eb0f4c9b9d06709114dc602292e8a6df1134346536d90924bda989c09b0ec2062c98950318e4a1be4818875d0ec20b5a9b5c43107f14da600f803304054d9e23d80c0a6cb0b24102536381b205aa9b0c4450d194d7e36486cf0bd90e1e09682ec82bb0dfc0ae8386a1df1194877535da0ce4cd29adc12102894c261668204a41f04a49844f8980963e2205ac46701693dfe12f8f7e8f3b09643ce47c984b61f2262cc2f518b109ee13d920ea3df01a48f7523588b648d2981c4fb260523b67d488ec8023004c00852c18db64b0284ec25f21394936182924ca26300f4898513580f244d245fc25f117d44060249100a68f169c9a352fb809e4bea800c2f720014bc630f92f0a51f11d4947524f85ee493a38ec3930e3941ce30f9072a12342441ea535988f606f41d580c092030dac4804fef86da3fba9abc05902ad316e37c8c5aa6ab049482046018cd218029a9c40d26a34d3424250eba1d608129a7c09d0a16332a9a6d06707a94d2e09081c6a6930c141de455f89ea157a9a3c72d0cd94c2609284e5261118de2cf86371e7d4c0602d9300a68b163424351d9896247629a1c059015d1d860c58760a683106c87d4425884a43ea951c065254546de22b840925b940ee13891b69f0701a4231903b1f054cfe2eb8206a67b0c5c386533b88d60fda99cc47308a547ee4238f5d10921fbc14a91fb016d1f7e3ef87f0a66f03cc01a533588b2161c241533388a642ee1e590ba906b104411988351f394cc6141868ca59310d4241527b830e426a87cc03d21f1487601e822b087507963788708810b021400581e4a18f0f1c25f8535218d45ee211914d8bba4322884c039207e434c96d50f9845e4872878c05d21e1405e21185d507bd213629684591f2a2132803c0530836055a7ecc22f082600f43e64f899f120f527eac22b04b2018c01e879d01113d7e02a80ae8f3b1e747ae879f0fde45ea697c2951ebd20d687c88349a0b127c2744a37880e43f2519c367229928be06c816294370f2403d910893bf04940a249c58dd20b124cacd051a5d25d637f81071441255e0ef82c29223046c09b480b90322002014c80b13be00a480b89948053202c4ef802912ea0abc4ab830d122224a61cd83bc922300a44ba824b1389202e0148975101628bc15a903312ad202e01489750efe28dc405900725922712014c02913be244451789290f0a28ca494c09912521a2414549298d1200a44ef8911145e24a404c809b0f12286c24a927b0d7924a604c86891faa0a2a488c02913be456c04c802b0032026c819895704120a2c488871105c60b8415293309223255c04d86ad05524cc2014c099005600644949333145e3ecc1888fbf0e1a1bc401482870c960822014c44f003200a41b78911022615247ec533387760dc482b8a330f06286a998c2b313294b261258994a2771b9416250338c963ee2800c6df05853fbe18282d58df20b527d9c3111ee93d4629f859a9373099468f490d8e320c7a483c3ab0ee523de1d1832c91db00ac00c915b1f7208221b0c099019d07a61328d2482b33e7c7ad8251049a10f4007815881db02640768d1683c721448b840ed813a241c3de88ed11ee00a4483816d003203b404e87bd021a12b447e84c711da243415f89b906c2395402181cb2506028c3d687e10fe6078c0f4910d0c5639f43568e78937300a4483816d003203b404e87bd021a) (ReplayFast.packedGroup 6 0x22a9dbd425260e4edaa38cf3d07f951be20c914ca4471b44911546d8b461842a35c3ad119551a62098eeea8cf4fdc837884f114543c62f190f0a8cb06dc06045338e6614ca8a2c31b2289518e9c980c0a28b06dc92f489b8caa1184349889911361fbc41c914523954c1644591b0a55b010c95651938cbe4c148c95461a71a000487ed281242a43f2a2fc26504d6348aa2ec96503ba25da9eec6d10eb5099e5dd8b5903ba2f7a131c26704c63a4a4cdc17b0582266c0534f25811a46c278bc26524313c0e78b8f2508063c0a78bc401081a3c5a833c65f281d3c7e83393dc8fdb012c3f691929a7b34f4200840d1a85338e78f840d19c5346e2c38d1aa8b7116c22c8d589c3305bc70c4dad8242459a6d2cda502ea06046d65459894a13aaa2bc6670edd195e32b8dbaa8ab077475b5453874a0cb2a28c56709d53d9e7b391928eab1d3c3aa544f83ba225aa26cae916161dec5864eb18d9619b2754ce4b1d953a96754840d0806098c7524ea99d62100475451a1859a016c8d051f3a3e605a299dc375022146861ea83d30b5612b48d0525380e2107c99d422188ae494a10ec21d04420bb2a25c6ed0eb933b62c6858b19d9392e2c58e4a8f8b1f1409b54498e8642d26d0c45b1b4143162c790c4a88f10841fb5373a6e60f52a22c7570d194b7e3ab92dea887456c38686ef041151067ba870d0de215228c7c11b231d336e2068401081e336a848c6550b624242a1fc51708a550f63a093f6a877502c439884f2471339e67384051e0d498667284051e09336693083cf254a3362a1cc58b090148369068678a86f1cfc9fb54359fd608221fdc07107f550ce3688758a863461c27383fc90d71634435542f89ea14aa9d2d3a524710076017801d022550b68ad8208a0f31d040bd907899c7338c78fcf1f08063bfa906c045241950ae13592a0915322a40515429a2a605aa8a1c0a30f5a1e943f98f5d2286472aa13c71b221d499e93384848b97176c2e586d4a84b01dc1fb53ad8a1606442a35297859a4eb28cdc58f23350456005811481bb39bc06e8045252e39ec96d87ad10e650941ff84011cc601dc23b92ff07f239f42f9845b1a914e5e2889396a84b037473d804504ee4b6c3d388492472482c94b809f1cc639f492a80d2a52f037473d804525b61ea441792971cf1508e0c5909aa8433ccc2da8eb8a813035ca04541f87360d7485e541d8e7e41e2a0dc4051c1d4e0622f938084a708cc12954199c02232aa0bc19b0a95505637a85eea817116ca05520ba4164a0232ec3370575196e32d865ca8270c1417654118016472aa07c4652701503618e9256911f195489e888f20f9502e32a8692a0f741ec33c486ba27a21aca05455f89b2069c2af540b89f612c40b9852ca7e313b42c153ef852e197c0e591149f1316d412c8f8890c3019443053eb90f616fa430c03f10c20222951c11b1e9d218693483ef2546046c43053e78432090a9d5c39d076d037606e8e6ea747127c79e810aa7131bec26653858caa118440952e58caa118441e529d8ffa4fc2919c2750e8e48ca918c3a10ee542de09982272561037678093a301ba4f9a420c587090249cc42445038a062102303d1d51091147e396832a841b18341fe40dd81ba39ec9208e3681bb39ec65780dd270a48e473e848508b2147c03b8e77277e10dc23b803f04be427484885ab216e4b94419906f0cee4f2430283fd09ce083430393ab27d942de9df807700ae11dc2568e790c0a0ff4273820d0c0e195c6dd82cb0412081401780ad0225195e2588e748a3f48e473e93270912121422c843500ae147c419906f264e195a28fc58508ee01dc97284ad2462147c94e860507fa4faca0090b727114fae0ca93eb0a894e267238e071b760c740b890cca53b4b942568f9d253a3a1c0ca90c4a70b32bc73d8849271220b49729059007e0f542d584ad28024e149f793ed9cea1d1c72353899cf64c9c9c48848a7d714141245389a0b2195ea00851f8e82391a06ec0dd1146398a06ec849109e41643fe8873281603749c393ed270e00fc424882d07aa16ac97284ad1d0a195c89e93ef1b890376a05803f109220b41ea85ab25ca12b482c83c30d1e4fac9c48e6527de1964a0080dd0a3e20f2a05c849109e21cc3fe9059264e0374a0593ed0caf00fc424882d07aa16b42db92e5108e20dc82c8e6d1c9e195c21d926925ba09d433b849920e61ce4887540b8d1e398c01f8849105a0f542d685b725ca211c41b9059078610ec93492dd093241cc440887928021c5c8ea53eb807e212441683d50cb2097c9f5540981b2070a430cf4f10c241caa03d4030a8d09268348113021a0c24124540583a216a2a01c7332801195e0328656a803196412f8676a7ff089c10453fd83264c429fdc49d221d216624c885909714fe613a874727ef195433b53f58ed21cc29f9c1950a914fbe02b827f27dd4fc614b825b05754fbe0c982cd2343044c017820aa2a3061c8d045fb8b3a45442fd465788ae00fc4248847109620b441b87a125ca0f5496e926901121b9c10984990cad4fb632a825f052e19dc15d877b0d294fae2d685b7007e0f0c4518457087621244239059105a20f441b867725ca126c38b92dd27d321e44409072a7cf3c0406953d390fe469e4588706827f04fc9e9460785423d1c30391a6a7cb0dd4104527989f6)) (q (ReplayFast.packedGroup 6 0x18ac8b04b03962218b45584af596062bd2636c14d1c0d319e63385250a4e31b2633cc670a5231caa88d4a701a107460e886d4a3e703740684f1d9c86395c0bc8e029e37002c88a4eeb8b0e543a5cacb950a522e82766c39f03853b0e78d8f1c96371df458d4e1996122c2c3bb8b0c841b01ec23a820c9c1705d47014da5839e081a67bc4490a892e965d28cf71b4a05f470c4cf7974a33da685c3fb07ee11d42d24afb9a3a382c0ba8e4c95e72bcc7618ed295e71d0c3a08ef895e32bc457d852315e533ce7268e0b02f23a022a9ccd70aa63b8c2048eea95ef0e7c0b14aab955618843168ab295572aac3118af6990315242cd4c7f8742504a5d4c77d0f063202111c39d0446504a0b1c163037d2be657c8ab50c4a2c525d3c0931e852e965d28ba719e605e467f4ba782e2342a5d2c17b1b492e2e3bb8ba296072aac3148af896032e2c580861d0c56189c5d44b01960218843128ba696032e943168c7e958716347664aa3962a187c55a4163a3e6058a54ec5290a4e280a2a9ccd719a90ed61cd83b48aa315442a98b010ab62c322a9c5550aa62c0a2a8ca9d153615445514ac195862b242918ac0a66f040c99b530f86264b54048930ea60b49e498253f38d460a9a353c44d0b061a9ca644ed58cd6114a345c505078e02640ca8fb7098e1a2c9f9925d1da948560348407242a28da8b5c03f22d64262a87c45d23f6121aa86c7ef23aa0a5ca85c013239d54260fa8bfaaa0f14ec26755058e4e1db2303c4f50c0d3e2e04d847d1f1551061889440aa0714fc1b9875ea9835404a608cbeaa0308b41158cee8b6716e42d98ef6a9ff3a4c18e8e10a107420c72d54fd89964b322d0c5a103a553ee6068331187546ce2b391b2a9f31b4c3678516a9ef0c7470154f58d921b3c2f7543f8066074c36986cf0b4e50faa79c12129e315b40e1533387924cca841d0831c7e16d472e533388d6114a841c5b1210548a603f8146a3d318aca2a4f5f83263d7a120c2e705c2090241ac03f10691e7601e879c8fc73c5c3f18f6ca3230f1c8f09190837314449149151037252ac8f44221a3ae2144110474b8e9619f43a89332a9df198c23c915ea51701748dd83dea42b48549454f259e4a42fa91bd0c3246d53b639394ca9f9f1bdc7e742a385463d1a7afc2851ebd1e7e93e879f105a44c2a75c57b0afa143ca654bfb860e0b525eec6390f812f6e1cf81c6965b16247244b2b869e0cfc5fd4b2996522f6c595855b17c52ca65ee8b290aa22cb25eec5530aaa2f72a74c33306960d0c60154e785c60bac0a354bb80a652eaa72c053083601c404b5469a8d2535611594c184663adaa34ccc9045a32e29cdc77f29814e06a34939a99b70f149c04cd799b6335a8b1c3c522c522b623488aca647096499145cf8b9e5352a53c0c501b9529618894a69ff303647fc53d18dd652928ccc50d233101b603693d0a9c71bc49c75105825a44121a9c47f06a5467604e919c842f461c10b5205882248128e3c44d238d3d8e12f8f62a9c300fc12947db8e4e114a3ced1370fb61e72a6fc0530bba08fc1f0820512ea42229c2c3c5270934be00080051a5d537602284012415536e2ee9340a9235244a4954d9884e427a78fc40d1e3e4df2a6bc03d04560222a43c059290d53560e8860b293d1e763ce822b04b20ffc8f19218a4ff08ac93f52778caa49daa69c6d30d961342881cfa903ca440aa68c4c700ba21ba8e8c46923a1438e20890e2a42348442f851058ace17c240ac45d102a000491f4f9982fa3e6488254cfa2b6042aa66c5f70caa118434953e5a7ca081aa65c6a329930eac3b754c78dea3fcc2f754219c7a5082a62cd3304d63bc2a61c779187153063bb877d187552fe18693aa9eb306a40aa8f5923ad52f6285818b0a891a96352822328d952ee9a0841b00e2480488d468ba59a4d0c3458548a97346ec7de514384ee0a548a154b78a22027499cc3c9267152d61428bb8a967005c03d8fab07bd52c60db857ea1ab435491b511ba682446c80354af815a2adaa56c039014d52ae0c69310a6cf01ac9b353ef84b24fbaa54c11925e64b428dfc6f1237d529e320870aa3830b0c8e08234a94b0bd407482c6a7d319047d452bd8b3a4fa2037c4cf01b204fc04e8fb500a201bc95e8107027a0bb49ec81cf041200d437d90baa57b133c06c8fb522de4a5c26684a12579528e2f18424a943162c78e4d0780b60b341054cf79a5a33dc0b98d069e3716242c58f1a9e3b3c742c68f26a93f19942d4549da79a48e2a4dc06508ae103c902937ca93316342445497a3764d0291bc3c7247915a62b4856308a5129e2f1805f040d04a6253812901c1439e378870c8f9f1f3c3fa90e6a36f48dc8db549587420e6c39852258f4e4b6c0039224a92701dc23b83f8a92317cc6a4479d84561e7286dc09b08fa436c7a3548fa47221249c687ef291b00147bb479d80c61e7493e4f89845a3e22a45c6632479522626892cca90f175420c83de9f1b104c7c654859eee0a5ca41d0ab0571520623f80cea8ff02c406750a3a1463d1aa3ec15f034151ee200947980d20a5491f4abf84b62afa9e7cf57279d51de119843aa8eb41647b64aed852a3d9256ecaed067a2b72a12c285015d4c3603b84770792026ca1283f920d218249865469881e51a29cdd39b19a14ede03b84770792026c9db5473845e) (ReplayFast.packedGroup 6 0x20bc7ca884b259214aa426c58709ea2132a9bc0710842025a87ec40721f954d623f80d0a40709c41159202aa671614792520b84ba482aa98c43125d554be4238f5d016d4a2622e840f2511520e38c904ea7df11b422942ad877e4b3210cc219055a091a58cc191244d2c3606d805b032e0b34260811295df11b4286845295d72c245758aef0efa2ba2584cb0d16321e045844b0d8efe1e2458651938466480a41ac06310692c0e0ce8b02855b0b84156407b80f618341fc489ba1b212023f8c29723251fb62fb8297113516ee23e85388a9f0a0c916451ba9064c8a281c40108b6012c1e182972646197c8c993ef0fda1fc43f987ef0bf216ec417884f11320f4c24086950936146c2a7871b0a051ec6031927d0f623e02433c29d1116225483788670ffe213c45682bb0f0242faa96c11f028954ae213914ca0fb196483e45398a7a14e42a090d0a18f1314863552988460f7aa46c25d291a4ba2a93c431257554963a686d49fcb0e347b5951a98b30bf436e8c591fca40e2a91c3110e15548618890e6a8af0e848574b25a916515c2b44a93964a0d44549551faa3e034a9eac6dd093221e21d4c3a927a9546e3728347058543ae18586f321d6245aa8ac6f12679515629e8596a837020c09a491f8de6247aa09c6f306160b62948c6db0e0d04be09792908273046c09c4fe78236126407484df1fce04e295fc6e903ba4afc11a4bb7893e2eda9e7c45b26894ec68bc85e3227248842a09330a74f043408882cd03414e1629d84cca6d7101496e48458cbe118442253378caa11a4422531980ee11dc9b5530b807241fa8fdc47700ee4aec31d83fca323187ca2a517d8a3a4e1251bc069146d3f267e4882b0ef61e143c38c7aa1a700e4129505b8eee27ba7fbc0391fee028a810d0991eaa46c27fbd0d328353f6e344877713d53e1e03193189eaf16747a1c88110e2170a713c3b30575380e85582b69bff02b40694da59eda416c05b4d27882e3ef266bc22d263133367ab928c98cf0a547b693b1057131363fc8c4b8fde448a5f2c62114612f7e22e91fb09090236046848697530a549e79136974f15d41d6812d0ee21b442784b97872a04647ef4aff8bbe4642567c58d1ca5023e0478f42930f15bc85741e9930e07a2047c3bb06124e9c0474791808a1e441eb422387960f1c2a384d4840308040f986fd232e114468e8afc82071e0c56740f395963fb435a86bd08de1aaa047c3090446023c1de82e70b41023e18483bb06ae088c7ed80f302060db47f686fd01da023c68e8451006a2bf639890ba95e3545436c8afe95970e741de4ac9860218b43834a2f945e34423e1c7c31fed2b063948f869323342469a817319f1088e71382228ccb01443324553a04236d2111c3bb06d20dac8fa8103015e088a2a8cac915e10f862a98cd71999088e56583bb0aa20dac1b682232a3a2bf2111c30923ea040c1dd82cd2a2e2b2c5d383e1132215441b4836b06da088c691951d1751088e1118991077647d41668acb172e319c1b4836b06da07a45604b9784460eec8fa82cd13220c24a8b8acb06d20dac1b68d27172e12545d4cac103b62ab25cbc22317b12b2e4c885511a320eec8fa810306d20dac0574ac9959214a42928c54959331342938c4a93230c244c88144945f395c0be8db4932326445d3855104460eec1b4836b06da040c1f08a2f013e3bc45ec849515823a0a517cba702060f841dd82cd13222e5c2a8822306d20dac1ab836d06122b245658da51fda12541de839f145e395c5d485b91bfd2ea65f28ba917bd369604f8bd91cad2b2e5658ac09b3f125435e4acb82ee027c5658c67892a2f6606e80ce9597380c1de839f145d2b265638ac91fda2b2a4c8c223077626448fa4bd791661c1a362c8b7116621ec81185c30d8a12d25cbc6f306121c325cac25f1d412bf66338afc95832b045ca8bd917c12e56294852717ad2ab65cb8b950a4e148c5564b97972e2e842928ab69aaf1e0c3bc8be8972b2e545574bd98a4a2f62228c451261534762278449006915462a88d1d0a0a412268ec3bb06da389c1b585489627024c32849b9930e26e46864a0b809a2ee2332c2371b4915461dd836b06da389c2a5422387760da41b582231c4e4b7a111c3bb06d60da48be86650aa2088a332c04d015d15461dd836d06ae0dac1b48b1326de059c1cf94128447088c1dd836d06d22c4c63f951d06124d849b7917d2a461544a8f839d28251546049808f01220db41b48ea52a3654641b583090d5e1acc063868d1fd61994a368af522564cdc4ef85511aae367c5058f1284470c241dd836d06d24d849b78b1318fe45f4a8e95232a423fac68e809101262c04111951f0d5e51b43465337859a074c99b5523873e0e1c2bc81c2aa434d8418486b3077a0e7c1ce951f819e023c060551d892a166a713c309020e051268ece811c4e05dc68e4dab896236aaa8dc4510d193fde67e8ff71a955466225868c9d4b4d849b7857e96270b9c5894d3d9d4a34f2589c30907792bf65898afd0a462c12827c391209d2ac6489802900692a8e5588aa316212ac65878ab10c362aca587c6230c522c3a98ac4412629545e048814695971ddc56555158dba1b8c58b5003a006544e18082110469458603f80d098e71e0c3bc8b1895f33b2c66184091d7d2bd65818af495572aac57c4b039606)))) (q (q (q (ReplayFast.packedGroup 6 0x409226ed33309d9088e1d083bd05c6058c06980cf044648c4153936684471a8c851416387760dbc1ac83a1077a0b94826822309ba058c5ed80310ae641aa26ec2230d460e841de904d061a0bbc17281371ee20eec1b8836f06b22da42b487710ae615b42ba939709ba1a8c34e906b0a8e00c400f83c70216270448a88f11216233c47c8aa511f6188c08d838f15ad27063e18285294e154c72b44dd87422da41dd836f1ee20ef417282230ad21dc42ba85730a9a4134188832f20d626cc4738919142a039426e4911962a2ad45888aa515b2236637481dd238115de3de8d328ad31a8434d87690646070a111c3a1077a4134188830d05c60b947b883bb06e20dbc1ac8b6924621dbc8fb85770a9a15cc2ba86c90d9e1c9c018801f21162bdc0b4810b0a8e088c2b489b311ce24645218a15141203943728a9d231d15a61978b490ad21a1c14287c311f6244c587944e8ad30f1c35c86b52286031430c85ef0f86075444b88fa826f270409b83a1077a413418682ef05ca3dc41dd837106de0d641978b690ad21c9c46c81c7038602fc19148d9874204dc1de904d05c61b3c39487272116270418682ef1ee20eec1b78359065e2da43b485771292272446c89a314a623fa2b4c7710ede15cc2b685750ad22364835456992222b445fe811b0ad1244634e891111fe41aa488c6df01ca0b14404879712222dcc5298c1893830e8409b83bd06223dc41dd836f06b20cbc5b48c0114f62b9407289c10ee215342ba84dd183527061dd83a1026e0ef41888359139a4134394906b0aef1c9c39483a1077a4134918857708a504de1dd837106de0d6419783a116d204dc4e088d71802273459e8ae51846272c17a80e5227620044e786cf0e521c9c5268bf1149e308484582e31fd929363519231233e0aa24e7d4cb0ede2fc434e8a4f184127061dd835907423dc409b8a7b11af0c447f645698606295c52e413787423dc409b876f0d361a74a65877107760dc41b78359065e2da41de82ef061a235c4e7849520ae27042b48a4d1261273e4e78a5d98061e0c5ff49cf939e2b9c3c18ade939f1b7c07282c51002273c5bb8b1f16c6293e10a8b96939f1b7c07282c51002294c59d8bef04222e5a46bc69d11b2293c46b8569139e29da2b4c69b0ad104de1dd835907422da409b82f7060629ba09bc7270e521b3c1dd836f06b20cbc1d08b69026e12541de905705c60c3484589c114ba23642cd8599164a1da435c4a5d8e4e29345978b1f1676294e36f80e50c462cda526c11914ae268c2b4859893832b445278ae3152e2a9c10986230dbe1c1c44b88b103ba2e5c5708acd0d0e1a8c35c41378e4e1ca436783bb06e20dbc1ac832f07422da44e083bd05c60c348458137139e294c57149cf94fa29745268a78826f0e841dd835906e2270439386cf0e520ef4171908b061a2ce409b8c1c938327043c189ce94fb1e0c59f8c030232295e36f902894a71c0c1dd837106de0d641d08b6914a604dc526878315cd2936526878314f9293608c8a4d0f06300a09bc3bb06de0d641d08b6917fe2b7c5ba8a7701ca188c08c813694a73e1458f4a4d81ca04dc3c1862316f1292e5258a5314ae29340ee833d112d2a96109821515492c7608c92f295272c745498bec95e304647dd92f315e24b425b7c2131f752d264af8b358f062552539cb3514e62dba583cb49173a2fe45c38b06a3bb124c9f78b01122a28ec51e88e513620d045f651438d721ad4849c4930ca1422e34e8fc72672185a09bd24f201a04da7c2cb2f167a2a5c52e8b3f0c460d445f64c0f80620384286906a94e342ec2ed954094ab084c839888525e6046408e8a7120e621fc45888811006187c0ee86e905860cec9278a5497db1b7c0728b37944a493a550c61f20e6220443f880311622a849488b3695431ba40ee82c30676493c5504ad7a3ba493a539cbed181e2b5c5398b8784223eea5b4c30506d20eda5abc48f0c8610a2532c32f16ae29945c3836909ba2da2766c73f0b1a424a5f4c1211d991b06260908a8b673be42d98e9e8bd31ac435785e88b8b09dc14a91430cb200140008f848b83170436085c4979b2f345f452d389e24b4c2bf41e383c64bda900c1c927fd457e284925d0a91424e8498fa4a0c7418c8ba444fa00e12fc262934100e2106c029844f0a12480436a4fa5a0c64b6a704c053084e4b8c0ab85c90bb212fc44f87550a8d00367ae8655102600347c0416f82de381a6f9c2951f4937c625f8c7d913e4e8263dcc7b18fa1e1461e4deb8c1650126f1c89f097e430c8af4d5f82de3822240cdeb1be603746af845d278e37c492a8de3080201a4a978480a78f117420693c709012fae17282e1038d2f9e07582c4979b2f9c5e6877717952f9e3bf877b17cd2fa65f58bcf0f0a2fa299dd33b021947868f094eeaa830c141868208aa7f053c409553da5920a14a8c4fcda3023f32a9dd2c905025462683c2811a0d54e69e981f6a8e71bdc26652df8896112439889ef21761ddc37989e6a0b70a0c48b88bd20b6279a964c74d0ea642ea8f5c40f23d5313662682b8a3d700fc8f55133881e1f323f8c2590fe143be0cc92dea143104ca394f3fa4ba42823ecc2e705c2091a34bc5712265157631e8f3e863f085434881f6835f0e4418f81af0fb2207a26cc76521de1a5c21e85f30aba13641fd48319062) (ReplayFast.packedGroup 6 0x245a530c46709ea3d8a52ed3571f7a12b42d5907b0a61296e01d84b1082249c252cc41922411606048858094af1c7c376875a94ab0c347f64a5386da0c149d549c9a722272467a817f1a31293637785e6949735c473d8bdf1cdd273e4cf87851339272e9da802f027d27269c88d0e938b144423d94b0927309ac89392da87b30f6437d91d316ad235625084cc90ab04841d6856d03863f846d1859685bb0bd437481dd0c560b1c95f880905ba1e5ca0d46bf8dba1c1a2d4c2ff0db618a438345a1893204e442a84ba828f0c440a3870c876b0cbc1dd43a985ea039437283511fd1051e36b86f30dde302c62e83b5062e0ea4615903317260bcc0ee8faf0c3218e4630821315962fdc0a380e3028a050c2d0807f0fca49920a3c1dd05e60b1c95f880100fe16840a343a9876a1bbc62e86f318161bb463282f1068e0ea44e2951b01c607745c985a902850ea61da8faf0752192c5c943a9900221fc1d48b41076a3ebc3768c650de6302c17886ef18ba1b340ee863918c24bc410983e51fca4ae408e8c508b5302441da43a9876a3ebc30c86f318160bc418b86ef18ba04849ad814701c601fc1d485a917250ea61d492be876b2a141da8c2b0d7e0c545c982e50de6302c3788c4f0dda319492588090f2e200443f86ef18ba1b344888c5109da0f9497888d518c124363c38c5691ab1b2c1598bdd17ed1afe1da8c2b150a1afc46a8b408d7f1bcc60586f1189e1bb4632924b10121e5c366891118a2243435f8c569223046c5c7490d825a514246ac6f318161bc462786ed18ca492c404879705ea03a43778c5d023204d48198b9303ba08a47f243b58de6302c54286f1189e03a43768c6506223efc1da813b100e21ec486932b11a9243630c86ef18ba1bcc60586ed18ca1b5c5ea867303be16fc2ce863918c123565428c0b189e03a40878dba876b0cbc19e83b5182d206e32c8c4c8fc714fc51445a9862616a23eacc6318ae1e24615479d815a0a2a35fc7871eea3192350c3772a1106b60a681ad0fae1f54402881b058a1afc82745a1822e04842d08fde8bfb125435c43a9841e08441d48bf68b530484a8b45a1872a2d022b4c6ef2949158e17c859d0426077437482c31002201c43f887b20e617f42df82b30caa118415a90e9262619da2a8c2130c4a08d226ec5050a8d123694c80a4830724340c187d1103d088e16f886309c106be3ed8c5e830b060c0b7818482cf05340d7407380e603020b1c08311b104ee17a913a826f03ac07388d482073dac89d40ab82c604dc1d08f7107760dc41b7835916d2095c1de830d0622088c04c828504fe02ac24686b90d7a1a74351869b0206161409d906b1996436c018810b0b32166c2a687690a9242ec25686fb078e19441ff8167078e137475689150aa216e47394551945a26bc4e4895889bb361c7788edb17523a6a0b3c489109220b40b383d3250e012c6e641679b12543c778413b8ac6515a081c3bb04460a1412b83a116d20d641b78371026e058c13f80ab091a1af435c86a10d361a8c34e868f01320ef4188830d05de0b947b8832f09ba0ffc321855102ce112427994570a1a144491e854d0206034406080250b522b0438084ad1cea39bc2c6856909121684424879d10d22954109852d18e23eec54341038c3201fc2138103099e133407186d702751e765578b9914ce2e7c5b5811d14ad16865a38aa1164104ee09d879d13961c1c4598803138a2a543f18a5a827731b44888a4b0e0e403409d41038b4224e463689111496040c578821504222aca49cc79d139624e45318aa114b1272e5918aa116a524e636d870711623f4c3f18a9b25462a623f1ca9317da2a84539479d953e2ccc5a88bed14c116862b485a10f3a2a845a3479d842629546388af1150d16865568e748ad331dc5838a8882cf1a8434d86a302ce15ec2a3906b21b63b0c4b489388aa31a6c4c3906b199643ca26ec6b90d361a8c04c83a1077a0c347b884dd130e41ac86d8027012e034226ec6bd07420ef4188830d0d721a7432886a10d3602647b883f509ba1124a2b87290a1a48f487a855101a2529c72a45518186025c011810b099e38dc2a88f2b1e0a2ea46ca45518aa2395473184011cdd1376350857b20d63f0c1e394f4891b02641d083bd06220c341728493092a1234064856924be16843b786d10e521c9c26e857a8b430e847b883bd05ca0c341888099092603242b4854d018a123417782e3065e1a7435889cb0ade0fd403e879d160216ac2d08d1d181e038c6578e37007a08bc532840b0fc63c2a3cecce91b2e3c247bd879d1d6d272e358869b0d3a1534249906b078e05248ee8b011d6e24544e5892d128e23545b789b2939727244ae8bed11a1272610981dd1276238c7dd8a30922b23c447d81dd122515a61d094571f863f1c91886c90d9e1c9c8358ccb0d6217a41e38b011ef5088e1d083bd061a058c7b88223092615a448a94571f8648c439386a320d6436c013801f012e032a48ac3a11ee20ef41868223092615a41728163122a1ca4a65876f0d5e272400b939d1e8e032a4e4c3a116d20eec1b78f7102c60ef4172830d0622088c2498569122a1234394876f0d3a1ac4a65850506b2497c4e589c9012d272e06580c11393008c08587c3155639e248ac91508964b6248ac495091a15ec9f783cb09b915a60108019012e)) (q (ReplayFast.packedGroup 6 0x294e1868033003e294c10593e696e70f341e4861325922da61718fc096a70f341e48a3f205e258259ec3cd0792278c817894a96771a141e683c9145a183c309869d25920b8c1738a39076e1dfc4f049798e0a080430c83cd079225e459d860f0c261a7459e8b530c5228d43bb8a3896a70b9c1718a43148e1dec1de89e6967b0f2430c83cd04021c144bc8b3b0c1e1a7c3438b3d167f2674157897c967b0f2430c83cd04021c144bc8b3b0c1e1abc34e83c70c5a10a45724b3b878e0f2451d8a3d0c5218b43c18a2d13f22d5c50f49798e0a080430c897914762cdc51e895b0eee0c347f68a3e92f30f341e489790c1d284e1e683c9145a40bc4ac4979879a0f24817869d12ba257c3bb89608e0b18641e683c90e0a184c171871091cb257c3bd89608e0b18647f58201078e00cc00f89b111ca1a24342902d0dda4b24103897912b6548c0ec870513c5239630c8201147a239451f877b1f7e278a472c201147a186422588e513c615a4055868c91cb3fac4d886e507960f241788787068e287c7d781e511ca281c81c88090f2e244450985a18aca13a210cc71f2175080610082190c321684a8c902d0c4a124c5b14a4593ce186c4f045a19676086410085f30c321a2414085a10e06186c59e8625146a123c3c286bb148a27822d0c2190402186459f85a116c618925a4c2f12a352916a5f8a4526292cfe59d82810d12086410086af16a60ecc59f90330c492cfe59f903314852cfe24790331446279c3bc8a45148d2cf630d8a1d0f0628d259dc6190432091410085a1012a189259ac44b088229541868acb0d5518963128be513ed189630e8b488b4340cc10cc2010c320f1c019801f0792086434485a10c3e188c3128a3113ee3fac0f282090852187c502862513ee28d422483c7091e28742a1822d0a463a7a2d0c619078e0f244ac861d1536253210cc2010c320f1c019801f2a32081c10c85a112b2186c4ae8feb1fba4b244a3831103be252c382c3431d25168630c861f0c4628c47ee8311056a278210cc9770c3e250a100c6870be6086430c8b51167e1a141e683c7003e00c41e48b350d7608042f6935f0dae1bf437d85a10c462cec4d98a09085a024c0ec88e7022203a46e445a18be618641e383c912be25745b78947129e1ddc3c186210e0a25844aa8b3d07421dc42b2842d0126254403f88d101d2168259ac493092a2cec4af8b3512b92cee311862513f508062f086870be6086430c8b51167e1a141e683cb04024c547eb8b3b16de2dd43118b418496273259dd36907c30c147f6420184321a1c9b4861916a21a14016802700621a8c1f0830527560d5c10043e196de188c5218b3b148d086634286870be6112c22085eb04321abc5a085e103f62dcc1f085f30c322d8c5a383cd07963f5c52a837f16d22cca5b9cb4104321abc2f586850be6112c2208b7307c31aac30c83c707922d8c57283e10c4208ec5218a470ef62b2c4f34b7383f6178435786850d0e18641e683c707960f247eb8b63168e096c75f8a5506fd2d1e5a3896c96c70f1c1e4809508592d062f586870be618641e383c9048a2d045b18e9896d318842038b691d95098e1318d2904da348a5a0c619048a086435785eb0d0a1a1c2f98b4116e6101c04a89fb13fa1e1452a89d496e7186412283c71d362d8e12c8b47012a25b25a0c619048a112c22086ab27ce0c345e6809515ca09645a04ae593f627f43bb89fe843317ac34286870be6186435d8b73043209745b142198c320f1c06480c5048a2b9410c8b7516ef0a5c5394b75939e26225b9cb4712fe25f44b68783091e25ca5b7cb3912bd2da6521834b13cd2d8e1e383c91a6217dc69d4b53878e0f2475f85f71d8d2d461e683c70066007c93186ef0bd92d2630d89fa966f2cdc51e4b4792fa18844bc4b41878e0f2474d84071d312cfe4be89790c46250a59ec96d129a27ec4d389f90c46076475b4b3b8ef6279a59cc94b0f0a257259bca3b0f0a278a599c9d513f61e144fe4acf959e395a597c44b08920c44a4a83b8964b0f1c66983c707923ba42048ede96474a946684b21935a1e044db4b1f8d66034a58ac23304ba3fda588c06524092c0612e8b00961f118c2e24b07861a2b2a580d14925412a662248a9895ef1124220932f0b052bc605689bb12062b3419d950913492b9e224803112060d447e689ea95cb112c2248033003e0eec988827f06d60d6c1b9936904160c341de83a10fb21cc42ed90ba90c31bfc16d43d5a35a275a19fc53d0202133a199c33f06660cdc4bf433f92d60cfc4f543d387a625ac19c89a487a70ccc198896485370a6c4b3834f13a10a6e19c833d12fd08c65ef8d70835708a4118803f25120f4c1ea806908ba228c8db923f108e212c839829b1eba20dc3d08861110a06ac7b74ae38dfe134a570c4b125092b761e483c708512b5e11987b0959b240c4dd834113d52b0623d809b0a1e3b523cfc22f08221e7a09ac11902692ad61729044956701c4a234aab95ba0cc41a38ae6954b05ec9564aa1813a142c8bb4a9f8d9a4f7254dc49308512a66018816506ca05aa54bc5430212151a54ac5eb24c52a4e45a885124712a2627594b709d92a1e22c9438950b162c6fa4a7d9abe40dc6ed4a7b8a1a4be253cc50f25f129de64d84051bcd29ce14a8d9094df09746884a65a3c20f7a531c1112676) (ReplayFast.packedGroup 6 0x27ba143c96b055e262435686b3044e29cc1548259078e0f2474c8e9b25920974a8c89491a4610240618cba84c7174c11c8227078e0a1c4b585c114e6096c1314a738066007c99f45c18ba60a1c4b58201078e096c762428794e6170414347eb872221ec08e88108b83174c34489eb17f229cc11c82010cde07540ff89e10b8221f43f58c03131230044f387832a26277403f849501a530065fc8feb0c723002601c20103aa19bc2e98bf903fe27842e0887710fe1a244f58239078e2ff44f190730d1e30047628feb0d761d0c4f38b871dee1e0c483858f13b930062e98bf903fe278411c820103aa19bc2e089e310fa1fac11383c707921acc8ad89e70ca20c04932807f08552ff61e683c90d3e3d025fcc239044e00cc00f8bf90d0e08225fcc28714e7174c11c8a7317f226925fdcecb063a3872539c68713c21a2414183c703ba29cc7494bf98ba61a244f5868713c21b84141823904020f1c1e4891720b6279c5c389bb0f061c644ee8bf9075a15b411e8ba71f8e1a3c35689d913c64af477184db1df92fe64dd8449078e00c4499816b015a2b344818bf7829a385257cd45d03b2076c4d749498c86190459945d392920ec411c8227079a0f1c1e582b307660ad45298e4315f22fdc2eb85d31c623f5c1158cab0ba6175c00f80270c861a1c04b837f07060c2407f82d897ef0f1ca9e953b0d5a34447188bf71cbd2be61e383b31c862be43568b9d1cbe1904a9e953b1a2238c45fbcf6722e92fc65f88a490f02289a5f8c7870ef628aa5f7d15b13692f963c3878914852d4e5a98a430f12289a5c6c6a3092a1aea57cc77f15f226024a4d2c9118b0f1c58f42b78066007c2eb82088473231411c86ed056e112c1e683c7003e0f2c016844100623dd48ad9055062a23449648893128e2e342668949129e04441988bdd81d2374211cc8c50472490c337820114a60adc5ee88c5079a08e41e486ad1e822f94523878114461acc224802d08821d2c2cd4bed816206c25f2c2fd0efe28e451f86db0b3a4acc2de4bdd8d0a231215bc8c5056e294c100894b0c96279c33783cd078e0f2c1e486850c9a40d44f089d513c61b6c2ce85bd10e222cc5cc88db257227645edc3e91db92e66181929097271bdc9c248c584720adc52982010cde0f341e48b93118a192c35686450c9a40d45998b371732279c5c389e113d608f448386e10b3a1e0c499854d0b7a277443b85651fa627641f4811d09c12e665298b930c9623145cc8af9173b291c3bd8a42973308e45c98a530d5a1c125c9c239056e294c100866f079a0f244a5895f16de23943c386a912aa256c35686490c8247dc483894d12b2248c2a685650dc216744a885bd07d2047443b8fd309c108e615b8a53078e009c2208239129625145c9895f11ca1e1c4aa86ad23ee2e3a5c9ca53056e08e44a58b93078e00cc00f86890d0a498c964894321d6098c1a18946972725144a583c7004e11045b7895d0f121dfc4aa89611ec21ab45c7c0c116ed2e3622583cd005a1104392889328952e1e4f38fdb13dd2be63c2877f0d12292211cc2b714a608e457c92c90c962dd257cc23925920adc52983c7004e1104356864b16ee030411e83b714861e243bf8a2723ee29221dbcb530f0a1dec8fb8a46847b27ac4f387770f0627bc8fb89dc84730adc52983c7079208e411e83b7118a1ab43258b750d6619345bb8b3301862be41d98a7393d602b45668ae720b62692527c2951b150ede52982b7079a0f1c013844107920edc45e90bd074a030452783b3131227bc356903514e61a444f143b784722fec52982b7047a0f1c1db8e4315e30f4c1d989ba876f0edc527c3c71c850ede1d98af084c70964749423d88920f1c013844100620a1c131864b118a25ac4be8bfb0f121dfc4b98981117a3d844b3816b01820f4ca7f8d7f1be634a211cca5304721acc2eb823d076e08fc06943b7889600cc00f8283015e4cc41058b8d206108e6529823d047208fc2eb83c70066007c0138441076e293c14186b304161be416b922d159e034406091a90b2e25cc4c9824b13852c7e1d98e42949f08fc58f43b7847e175c2259331163d0ade1dd8a53076e183c4628257076211241e383c100620f24140836f06b205a45278e991c222c1c3568ea3052e197c23082b7130a23e4a9f87f6949f294c1db860f118a0a1412b830d07620f1c0138441077a2b2c1cf80c10d5a293c69d8df31b21293e99182971c0523163229518876f0edc307d2c907750ede5298201079a0f244af86ad076e25743bb878312c225541d091f712463fb417182ef061e0c1430b88d1128e256c92788b1149e0a9c4a243b794a6257c100866f089618e4320831112b61a344ac859d0dc216f443d88c5170e183c1db4b8786220cbc1b7835911e2252438c87490a52439c4a74b798f0627725a9c7850f0e288a59dc8e70f0a236a529c20112f30f1c77747058756432a307c95b078e009c220839d07420e7c4a28961262a03043488a7284030f341e4861904021c144bc86890c1e2cec52986290c4e27e4817894c8c1f0f341e48a3b12fa183c817869f12ba0abc4ce4a5392f21a1434482010c32112c1e68033003e00b422083c9167618a4529871f11264b247f8820b16a62dce34e860e96a74a4c4ad4a538d0a1a245a9877f0efa2cf45b9895b143e294c24793150d75))) (q (q (ReplayFast.packedGroup 6 0xf341e385e70bde191c9b4478b8dda08043ac871f057e1d7c1bc89b706f626040198703078e007c3c588cd1de2402c434926312c2517c0ec818d1c2249d474f486d8dda08043ac875f06f61c7c3c0898120160ad44b042bf81e60804481899114e6246415f87870f02247449086ed24a10afe5398919057e456c47d42bf94e624644c880f30402112c1e3801f0796110401882bf122a233c0858a7d123a1d7c37684d50eb22424191872501d20df46ef8ddb1b4e095c27d852f10da196483b4a7d857e29cc48c899101e6240c10083cd078e0f2c399877b15e624841c08ef11fae1cfc3788ddb01d2242248aca731232264410083c70066007c7d79055267a24743778ef10c961cfc10489151d3d29ce4c880f312061e24a8e890e932303cc4818449079a0f1c1e580310aaa264448c87890efe243c4908f610e3e05943aa90bb1e921be447f88fb0662390a4c8c0f31206155410083cd079626444878781124229c63aa8a56932303cc481855520aa233c29d89090062007c08683c722b623ec2bbc0e91bb1155622483c7003e0f2c018891d0a921e1448c951522b61bc411c43698dee134a0d6c0e51b6903ce0798033003e15542bb83bb035a02bc5dc837306d20b8c170830d263e264415386b10d46166c5294991aa3a08041e683c70792294c4bc8acf0d62185c3b794f5228525e64b98955055e264a1b4cab508920f2c22083c91fda0ef4529839f092a4fc42cb41ad956a0eec2aa80f3040211241e5844107924cac1b880ab14a6125435c81ad077a0e7c9f88598835b0dc40558a53092a0d641b4832f078e112c00f802708820f2417182e105de0c3418781ad0d5618ec5728097164506b615280b1017a25e44c8877713a224fc4da88e9123a0e4c08c80e503592646018844902d224644e6898f98da24f24bcc031089205a44e9892118da25022bbc555078e112400f80310776263c565830f060a25e4995835906e205a40858577123a24643bb80ab124125e64c78acb060a0c3c1868bfd040203cc2aa83bb078e00cc00f8979263e25f44c8897f0f061ddc4b989810d46532c35c848f29ea19424c8c3cd078e007c1e5803114e5263e10080f30aaa0eec1e683c7003e0f2c01384410062263c060839f077a3dc4182899112f225f4538897f14e70dcc3aa88f5021628ba538c7830eee25cc4c084950ada16624c8c44b089200cc00f835906e202ac3988a710515263e10080f30aaa0eec4c78371019e02ac24a8a52931f0f1c4bc896316ee1ac4067455586222b2c07986390c92080422483c70796009c22083c9156a3fb41de9315073e1ae4060849516ee15fc969898b125626844cc8993131e15541f48ee092f30f1c2e045d38ada3f82167c3cd07922dca079c3bb0402112c1e683c90ba60dbc1b9836b059e40bc18680f2859f080416793690fd61af4249892912f2250c339895892f3097c4b6897723d22592494c95f13fa28d48f489b48fd70f1c77842cf879a0f1c019801f0292179c16782028ba7174c494897904020f1c77886bd0d6a124c24a825f0fd625ca494cfeb06223f7449483848fd725b41e683c912fa2d1c3be862d205e1a744b045d384020dc43f58d9f0ba51fae1008d9f006211241ac816906e20da4100801f0a8e1bcc08581132a2a3dc41d08a528de70f1c1e485771382154c9888e9f1b163b7c5d48ef88ba7243c48e80ab0ef224822e0c25f1de116f653e89908473042c269420184020f1c11c8e5a84c70b8c1de42398d5a174c15485d30fd617042de86ad04c608e410083c716ee260c4cf899d05e61b7c3bb87831342264c1d0876f246215948fb872b131e24ac4c2811d07220ef41e683c905c6185c4cc82131019174e37985c10d66098c11c8227003e009c2e9835907360d6ca8c80af0c860ef4187809701a5174e35682630ba60e748768aca8ba700c422486f304c6170422586ad0b7a1fac11c8a730ba61a341b78169050a0f1c00f8027088203041cf91f71ee2042c2bb891d12321ddc49045d3889611241e580270882174c1de82e30b8e0a9c39891f7018129ce35986ad044e0f1c00f802714a60e847f682e3061e0a9c055951914e6190c56780971772034a539c993055e25ca529ca5314e628ac3bb8a2694e71df43c18a4894a7290c523877914451fae37985c104c60da418295190ba60ef2379c3bb04c5174e225844907960e841cd87310b8d17062de86b30d5a098c2e98239044e11241e683c7005a11041e486890d0a29cc7f78af91d363a8c964874b16d23a4c74f86170ca20ffc91a929d109d16f6131860f04c615a4359844b08920f1c00f80310d1a16f485d86f10de60eec9958359050a05a4a2081130b362b3c3e1890e8b7b098c2b4844b0d1a1124597835901561cc2143c6f709a9098e11c85d304c6279c1808287170e294c100866f0d121a1c35689eb13c208f43c186d9126627742e08bfd2996241c4f1872b0aca084c2ce89bb13b21fac2de45c1878e009c2208b8f1311098e5298263050e0a0419785d30472080433783c90d121a1c35986490c7227ac4f089d513c6084c2ce85c10dc216f44d2887706be0dd496f887f103226ec48192f129060fa44998ba713b117061e383c905e61b940ee8e991d3610248e0428784c6174c11c822712d60abc4c48287259254644f58b5113ce1e0c3bb89dd171a) (ReplayFast.packedGroup 6 0x2be43cc8b4886cb0f1c1e48649051f123c21441d782a60afc10083c729ea21b40eb8b9d2996273c15781e18f3a25f20ebc3c7040205240a98619057e1e144da878b202225fa0a9c15101e6080422483cd078e054c0eb85ab0bde052443686f50dfa1bec30c894913ce27ac4d285430eee1e0c77886450c66493c4f787411296278c45888b71ff6084c526887f107617fc792841483af054c0a88519057e03cc1e683c707960f244f081d713d614fc2a089dd13ae1b9c0f0894b206a402c4f189e7148a1d541b289a5249e22cc3629023096e0b0476041e181e627840eb89eb02a20f341e5875501e60afc0a881d713d615044eb86e70a7e27740a9851906ca26940ee828f13ce18a40f0428f878e054c07981d713d60afc0a8853f13ba0d944d281dd1d260804376875b0e4a26ec14783d286cb03cc10086f9122e1d6c4f3871f0efa27ba0ebc201078e3bc4079867312d6054c0a882bf0402075c0a982bf04020a3a0ebc1990515054e15f803302a6007c0eb93e5065e03cc4f08201078e3bc41b289a50dd20fac4f38b8f1f710d961bc837513d619cc4b541d781e6054c4f081d502a2146415f8201078e0f041e481d713d61b8477887410e6a19cc3388ebf12d60d944f3878313ba14f44eb83eb03ea252c3148ec50aee278c31d89d50d8a2b222bbc5f30b3a19442e183ff091e21dc765879b08ae126c90f43eb93c207541e68033003e0f244d28209200240d440389e310f6186c1f3c59d0b850d960eb815302a21124019801f06ca150c378915b20a208221b2c3c701e6075c4f582011de21d040a98151057e007c018853d13ae0d947f58faf134a236c0888bdc86cb00cc00f864b2859075e0a981510a320afc079853f0a8227744eb80f313c20754019801f03ae0d944f3902d28690d9637380f304021df44f7871f059e1d6c4f186f90c3626940f0c6c5249d075e07989e10dce0754100861903ae279c3be89ef0d8a1c7c927875b0df226920ebc61913c21b9c0ea8033003e402c31c820913c6247c2ce80e30b86215c25b415382a20afc0798201079a0f1c0a981d70a7e1bd43ad89dd0bce1c7c4f7877d0c82279a0ebc0f3040227ac1e38ef10e823b020a9c1d502a20afc079820108920f341e3832f02a60dec1ba81f913d626944a586e505e60b0c40188b303ae179c7e286bd0dde150c24789e7159227520ebc949171e2b244f3415381e608041e385c112d5054615f80f304020f1c019801f0aee05444f5875f06f20dec0a98b870405054e079815113d608043af837b12d60de44d283c7298e27840ef8b7282a303cc10083c70bb605440a489e1248e16ca0a8c3c70402176c5c68af301e6054443689e10c96252c0ee81db164905461e382010bb62e345bb8af301e60f341e083c913ce1ddc77889ef0e7e2ce481a864d0c8a278c4ea89e107d20f9c1f586730ce227644b58ba706ea0d9454c8933134a26ec71081e103ae05440a98794967303cc4f3878313ba1ddc4f78201078e1ccc7788b39172a27844a48633149a278a5cac67303ba2c964b58375134929361ff80f304020f1c1e583c90be60fa432889d929ea40aa2edc20116ee0f1c579873301e60f34019801f07960f2452689e70eee1b643c18ef113de277439f8b950c322c949f28b391292176c31983011fae278c4dd821307d227642b28ba71e7a24cca5488da964b193411f89d5092a2c925cac201078e03cc778873f13ce1e0c4ee877713de3bdc16789e30c42275424786bc949b0f1c1008af3079a2e3c5268201078e2bcc019801f20664f925c7c033003e190432593e48aef08041e392490aed2e36750873f1d3d2dde1e383c91dca1cfc76f49b187960f242d049ab87960f244d689b71362269c1f485a1135526461008d9e8e3b0ad44be4577857e08041e38033003e15dc4c8875f06f20dec38e8b77170f3fd41054b7784021d7c1bd8b7712fa1e24a8e897296ef09645b9c3c717291c764c882bf04021d7c1bd803306f215dc1e3801f0406531c5b482b50066007c10183c7128e1c744ac4b6992fa250c3bf8981248638324c8c57713212d1e521877f149225fc5398a7d16470ac44e74a7d87561a8c8654a7392fe0ad44af499197ca547451347eb8dfa17ba2fec2010d4617f23c5c2010f39191e1ba88c48aef0afc323878b0fd615dc1ba89168aef1fac4da8991062a15dc3864a6381d20fa46eb4577878e007c01886f1141a1c444748a630aed1c4618a83c707960f2438892b90c9e18fc50b89fd17b628f24c8c9b5040221b451a83c712be24560ee8e9c919b1bc4266486d879a0f1c43647eb84020f341e387eb11231bbc32085e68fd70f1c019801f0062456c4da8209062a439c50687eb11d204442bb47eb8c963eba3c5c033003e1e2c3f5820b040e192c7f547eb8066007c54a478b8c8e25fc15f8201079a0f1c3f5878b10db1bbc2f747eb878e245ca09819329891e2e3238a3512fe08041e389b50e3b077c5ca4647857e08041e38033003e0f2c3af86ed0eb21c941bc837b10da191c105878b0e3a26bc4bb900b20aa53144ac88e30326076426a8dc901d2281238ec37906f600cc00f86ed0c8e082c1e3871d2016251c57c8e308e3b0de41bd8033003e1bb4323820b065e0f1c17886e90fd6097c4b3900b12862be474f82c30cb2200433b881911221c747ca92748c8f)) (q (ReplayFast.packedGroup 6 0x18ac5a989e716f227aa315c15102da080422483c7003e00c420a86f702261514315875e85a305440b686711e95053e0a8816d01e6053c16889e713d61ddc3c189ef13ba19c47a5815102da03cc0a782d113d6279c3bb89ef04020f1c77887410e6a1cfc3c189dd0ce20f9c499823d0ada1ac42cc43e793760534827881f0fa20612168c8c5029e16f40a8816d16a619c41f3801f015e3d2c10084950d720b443b4859885a305440b680f307020804338844921761bfc16885490de50f9e0a8816d029e2d4c2de86711e960f9c0a7815102da03cc1c088c487cf05440b6814f16a616f433880f304020f9c33988c507060b341454673879a0f2c7a482d11fad19c6224803102d2174c0b245bd973a1e143bf8a4887cf05b422483c7079616f41e0cae30a91053e30c83e7050e0236100841502a203cc37c8219006205b422481690e660f1c00f867113de26ec3be8ef1011a0ddc4b580af298902364ee83c7079212545fd814f1c36115c0469400829f0f1c1e083c9029e53dc75f84570cb2477ca00467182da0f1c3bf8b1f0df208641e3801f06ee02bca628980850f05440b680f3003e00c414381130dee19c429d8673043216ba339c9dd0efa08644f7467182a205b400f80310226191e37b83c707961332143c15101e608041e383cb06d2269417b86df0bb61d7c197924f1166200c5f3828713ad176e079815102da0f1c2ed89ef0efa277429d89d701d615dc6e8833b15ce26ea2edc71f02da11241e683c7079600c43aa90bb0dee275c2a280eb1ec237440b2833b1e9226ea1b4c3c707961dfc1b4815102da080422483c7003e00c42ed875f145e02bc1b381690de518ae1b380af145d17fe1e385531bb5176e0a8816d08920f1c2a285771b6a05b422483c7006217047b081651e92176c2ff89a301d626fa2ffc33517ed176e49680eb126d170650780eb136d0f9e0a8816d01e60f341e3801f079600c44f3815307ce14ec50482651366044c1a280eb0b8109960a880f313ce080413245c18eaa374220ac6f90e4a0d8c3ad426582da0f1c58f83c7003e09921f3c3c7079651cc100875f02a205b41e3801f057e1c940eb826586ee02bc13241d7941205b400f80311366044c07581d6857f2824100875f02a205b41e38033003e00c43ac90190df228c44d9811301d6075c1b3820b12fa07d60ef8dc883af0f1c6ed816d089200c40b4855282a705b422483c7003e00c42d78a230e3e42ec37b86f90a8a044c50489b30a4a03ac6ed415181e608041e683c707960afc0a8815303ae176c0fa84150b8218640ea83c70066007c5a98ef10a7a0f9c5b7820926d20be43198b37042617fc3c289b50766225a2ffc9b31412290c3718741238201fc24a8dfe87cf18641e683c90c8a40d459b83e710fa21c43cc88b30bfe26cc5a48a428bff1e1492789b487cf0f9c3c28a0d146a167436e85c287cf28c452186e107cd105610083c70bb610541e685e70dea054c2fecd9f16a510560fa85db03ae054c0a882bf01e60f341e38033003e0f24104820b205e10543c285fd166e28d430d8e5a8bfb1e241e683c9205e0f1c29f837b096e287c30d83b31d8910560fa81d70066007c1058153057e0f1c20a837b163d10561e683c903ae007c0fa8033041240bc2ed8a3b146216744d986e903aa054c1008b5314862d2435e8807091e21ec31285c283eb17f410083c70bb60afc0a88153082a3bc40eb81fb03ea2d1c3c28a310ce625f22fec2010bb603cc15f815102a610540eb8b6f0bfa07fc53987850e3917f61e38033003e4f9458f45db83ae0804019801f206650b40f0c3cd078e22420ebc151057e075c0f08917032e504a0f0c1d702a6054415f820103c21e143bf841516a6191c524897f0bfa2c8a20ac53f06f2176a0f0c1d702a6054415f8201082a078429f85db8df240142d74415878e06641ba8265a98a25f20f0c201078e3bc45218741057e3a4c3ce826512f9075e15f8201078e075c20a85db1de217fc521867303c117fe20a81d70b56176c15f815102a62d4c29e870101e60f341e587850efe29247eb88c50f160dfa2edc15302a20f341e383cb0b831d5458f45b3856625522d7c5af14561dfc51145af8f121e0452344b592aa1e244ae441582a6054415f8201082a14fc37684b50b5e295c82889550f0225822d7c1510aef0f341e58754896b105415f81510a7e075c0a982010dda0f341e383cb0eaa42ec52b872516420774749833113861e044e9441583ae16ac0a98415136a0bc437484b513fa40cc4af892903ba18ac31c8a3d0b3a170c43e879907660b0a25ac4b50c9e257a25ac15103ba12d43248eb6896b112430c81e506ca150a20ac41504020f1c77881d70ce60afc25a879d12c912d61e38914882b075c37081530f0e054428c82bf04020f1c77887352066251c4aa88e50a7a26c44a78951093212d4429885b0f361e642d78b4883af054c0a882bf01e608041e683c7003e00c41e4841503ae15dc4368a35135e25643c3877b143a28e481a864b0a7a0d944d88a2d1f5e28144fb8a1111c604445314577878e2dbc2bb8a350f0a28c22bbc645029110561e683c70a7e1054a0a84b7943a1e245184415879a0f2c4368a1d0f0229c451c41d782a6054428c82bf0402075c51a89af0f0e1dec3728a1d147214f44d88a051422126425a879d10b6) (q (ReplayFast.packedGroup 6 0xf2c0a681830a3213320a8c16d02a62d4c2de86710762038c1a687850792053c49e81f5071a041c9aa89b302a22854178913b139a0474400872b1fc23f7c3e994cb0a9a06c414c8b7483eb038c1a6816d003e00c40898a090ce614a44e68389029a060a0a9c16d003e00c40a9951522b6044a0a9c16d003e00c4a6740fd966e03f40b68b530b7a19c41d880e3069a1e141e683cb0a3213247eb89cd0712054408388e705f6060c0a6893d076e44143518a1516ea046c10a8f6882a3038c1a6816d003e00c44d9810b05e244ec4008819290624f40a7c3ad29e503f62de8b5307621e141e383cb099a3ed437f84d7299626cc50a8b7505e244ec1c5821510023f7c08e893d01e70eb407e40e781ce03cc0fa8785029e05440a989b282a316f41d8834d079a0f1c1e583c905e244ec40082651676134c36494cb16ea0e2c1598b6f206a0c4c59b8151042a3f7a132c78516a616f41e383cb09a6135c50a811b075107d60b687850892152450485291b7903ce07380f304ca192430c915b02da07d40a7834d0f0e0ec404683e70c72192c32083eb082a1cfc39e85291352281c4a78a0505e244ec2ce81dd27d6201a20ac01f079237946e98cff1bda32641c09425294e115c032831b1bf23dfc6b043eb8066007c1e4864b0c821acc358820907d614a46f28c991bf237ec6e7840527c50fae24a8a0287cf05b40fa83e7019233fc39f86b31a050f9e0b681f5029e1e1c1f3859b13e90f9e3c3859b07830234501864106d30f4450e426581e6039c8ad816d03ea053c1a6808d003e0f241b4820104ca0f046fb8dd51a0229dc39f942501923c0a1e0c4030822103467d8c93019237821b4d15b02da07d40a7834d0f0e0ec454e8dd31bee0da41c04201878e0f2414740f381ce456c0b681f5029e0d343c383b1011a0f1c1e480f3040237946e98df70702100c132828f06d302341e683cb17e23f5c3778a1d0b6216d46fc953b1b9d09961a6878713ea269c4f889ff1f5e0bc489d89b111ba20244f98797122108060b6808d07922a742948177141e0d9433889f11b52100c6d740f381ce05b40fa814f079203cc54e852902ee283c31c86490ce226c450389f11b520fa450040f382da07d46f740e781e6456c0b68785076202345a985bd0ce2054c1008a0901ce2cec13286fd14620c8e1e88b33050f123c2cd4265861205b451082d926221f0a100c3c7079606b637f84d482a705b422483c707960f02079c34d02da1e141d8808d08920f341e383cb079203cc28c854903ea16f44d982f10dca039459d84d30d921beca658a3116ea0e2c1598b6f206a0c4c59b821502a23f7c3b58801118222145a485b90b6a1d240fb87190d1e470c4e64151822e0512079c34d02da1e1c019801f079203cc0a8814f026e0c5c0d6867113620d9499e8faf02a61bbc81994430c7214a40b98a01140a26a44f8894f140e07741f48e12835b26b40758a0282a704dc04683c906ca4cf47d786d70dde40cc30c863902a603ac4d58f0482a70f2450289a913e2253c50382f124c20774109807f238105463c283c7136603ac2678a08826f04dc4d480e511bd053e1e384ce81e70f1c0d6408d878e08040a8816d011a054c0a78265050e07d477880f314921cfc6ed81ad899e1702079c28701e60f1c0a88265029e1dec4da8323035a23a2191c201011a054c14380f303c228d40a789b504ca05441e38033003e0c5ca8a8a0d0e22510c07588e503ba3722079c15102da0234143826503ea053c0798201078e27ac4d28ef10e7e376c07280eb11b654544eb42bf97e227bc4f5877913b90a1e132814f011a05440b6820108920f341e38033003e0f2c01886ed050e42ec3aa872502d205bc057900b03c24ad20b7c2bf02de34a40b88d08857f37446d3817519f10a1e04686ed04ca053c0a8816d01e6080422584410ebe1d6419187250de60df2132c14f011a05440b6801f0062044ca8a810a82a7054c04681d78dda08620a9c08d02a205b41008449078e054ca8a854903ae05440b6801f029e00c404681532a2a044c2248549078e26d450680eb1bb6149451386710bfd054e0a9815102da02340a7801f0062042c0fa8201078e075e0eb8ef083eb11241e383cb0a921bc426941d78e7e0f1c72b415382a205b40a7801f0062042c1e388e9035a26d20a7d15b011b08040a782870bfa0a1c0a881f5011a273419a82bf02a6099410c85770df2075a046c287057e0f9c04683690df208621f3c287029e26445a94287857e00c40a8816d089207d40b4814f01e608041e683c70792279c14389eb159a3bc416786d90e6a1cfc3c18b3713ba0f9c499823d075a2e9c2b6868f0d4627643b88b750d9208542f389e1148a16740fb8ee31dfa220426d8878850f03cc4f382bf029e086437a86f913c20a1c314861b1679023615f815102da007c018808d02260b4637b8218857f053c07989910b5d075e1e383cb28e6075a132c15102da08041e3801f00621d7c132853b1366044c50480eb1ba107d60a8816d01e608041e3801f00620b442d781f50b7a1c9420a92a902260da450489b301d60d1415f85771ba107d607982d10b5e05440b68201078e007c01889e713de1ddc4f58725082a4aa44d2811313ae1b7c2ed80eb0ebe4064197836707d627840fa896a8b5f16bc44e42d181e60f341e58fd705a2) (ReplayFast.packedGroup 6 0x3ebc565932f0c72265c3558a11145a0eae34883e91e190ea60f089af06ca27dc11c8a05003e009c01888e3022203a47df864b012e25640418c9686670afc82e8779057e0c44199838b0752439c50143a9857e0c443b18033003e0f2411c915b13520ea47d78acb20664cbca218639262a26344a78a01140e1a440ee83e91d550ea611c831113520e6646f8033003e009c8199443129e025c0ee808319790e2e4fa823913e10cce3bc82bf011a0f2c1e483d113ea3efc31c864b13f22534109915b134e0bcc0ee833313e613b499791b3022e237449a93d107323daa199c1dd05e61b8438a849906661e641c4c3b505850cce2ce86c6857f1d8c073808d057e08e44eb829983c20d944f083d113a9039e04683b101ce1d8c3bd82bf0b7a0d9411c81e1024727f407eca0d07a228d2073c3b101ce292407e8a43024628d414c86190c360b3c59b429981ce292407e83b114860bf40918a350db60a649e982228533039c52480fd16a60ec452182fd024628d414c8b331362285c24786db23ee24fc1c6811d101a0c2e16b8b6f0c9a1aea14cca4307960f2431392c1116222ec43f8fd3044647dc49f91c513a20a642d08a1685330474979820f879a0f241078617166e08541f48b7509c2153448342238d1e1a8c34e8b75166e08540fb412381ce03f452182fd16a60ec4524829902462dbc18583b101fa039c52482fb166e2d4c52182fd0532048c5b782d716660eac351877323ee15342b2893f142e0e341f4811d04450c2e1598b7485f718cc16742d78426084459b8bfd16e9048e1e683c9206a2cdc091821514fa2dd2091ca4316660f341e49035166e191416b862107924cbc09142d794862ccc1e683c9206a2cdc310864511d20b5c50686bf11760bec091c123142d0bee1e48565174e3f8449f8b1d13a10b5e32283cd078e0f2c37d8fc51fae17b434389d103aa07ec199889713690a6607e8b53078e0f245ab40fd83c203f211cc3c7003e0f2c01895150de2439c14c830b047103f60738a4903ea28f451a808d079a0f2c16b864b0c92257c4fe83d1141a1bc47eb80fd13a10b5e0738a4903ea28f47f582d713fa193c17cc9b5146a00cc00f895f0412464216bcfeb146a0234019801f07fe0f4450686f120a2082449441f58c720b3a0d8c64903c903f6a8a88e905f6020c5f7861f04260cc446c40e7879a0f243c380e701fa06c41c4890f17e21aa4a6581e1143e1b243958a1d20a2270c4aa81f5066e0be4109861f0c9227d41e0951511c2020c46c89ad0616042416b8b8f05b10e260d880e701fa02341d481e106ca2ff41d389b107561a8ca6591f70ee61b24389872b0a9a4cf4828838902a60e341db894f140e237c1c58a00876f0f444ac8a2d11c628441c5c2f90426046c1f48222871325344f889f711ba27cc4de89f905f2084c371811b09320e2470241b181ce03f404681b107160ea41db83e706ca07841d343e7811a26c48fb80f30e260d940f0868f07ce25344f889f713e61a743718499257a27e21f3c3e707a2265c159895887cf2634159894e876f02342f5864f074e03cc3649050874f27fc51c83d1141d0e2e3c3838a8363039c07e878703620e2e4c990330b6507d61c58a1d03c307840fa438b8b562554019801f1fd60b3c10489ad2322287a0d8c0e701fa40cc07380fd075206c412b81f506ca02341c58997055e25621c5c3a707a20e2a1d4c3c707961bc414c855509990e9e158898a87170ac44c64313855e262a0fac5eb0c822d420d8c0e701fa02341e38033003e0f2c013803106ca06c42aa88f5120a078455883d1119a24220d8c0e701fa0d940138441018206c40fa85eb0c96125406780ad2a321af20d8c1b112d9078634381e085330f1c1e5853d119907d61b2849503e909961e48cd883eb023400f8027019e034405680972a2a4cf44b786ef07a225da0a9c93b07a224da081c3cd079227e481a894c81fb1e140138441123216f407e8103139a1caca6580c102a506c624a80ad019d054e2de83a70e562d4c45e832d031a407a081c0fd07621e140818b3b03622d4c2de83cd0792054c35483ab03ea25f404682a92196125405680dd0d76034c3438b1283eb16f41d88a7d056a2dba0a9cb53076211040a941b196a616f41d884410d46054e5ba849502a6092c4be4153815a547a081c3b10f0a16f407e893d071a0bec08c8103101e05460a8869d0d462cdc10a8b7482a3083c1e683c90c2e2cdc10a821316ea1c145b741038f0a03f449e8119071a16f43eb81030d46241c154854d17d9040e1d8802708822dd406082951ae103f62de8b5307621e141e483ad076e174c2b68ba71f8e1a8c4e68771142a2cdc5ba8f3b0e32085407e810311ce0bec08d8fdf05be1dac4008863049625f40a88a09092a51520a8c11b0f0a0ec41e386e309321b1c92584df0b3a26cc1f48a31129207fc9af41038762048496a82b316dd03f610a83ad0ada1dc436487850ba6273419b83b70d463cec1e48ba7142a03f4081849510a9040e3c28a0909321b8c07182150e320f3400f80310222239c17d811b0f1e408c43c824b097216744be8519146207fc2f4859681fb038c080810911ce29d44d9811b0205039e3c283b1003e00c40b6834d01ce038c0a98b530b7a19c40a8810b22de043433989cd071206c449e83ad0ada3f1c07e41b1878e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27bc08289a5022e07840fa815113c2278c46d82f502320f4430e89d70de23f5c82889bb12960cf410981628233039c08b814f13ba0544082844913aa06c42a18118829f045c073823913ae0a64046414d8352381a08bc0e7022e279c3c1904913b9045e07389e70f06277408289a505ee1b9404789ef0a9a15942b689d9126604740a789bb0e320cf408b814d11b6059c59981851e9e275c29e8286830b123c07389e705ee023422483cb005a217c432886310064bcc45c900120720c2c92785b513ae0f644f0416781ce279c17b814f137604740b3886510c64bcc45c82d7249e18643108b3c82cf039c4f3811d011e27bc04684e107d2100c4f194a90d3a083a0a7c11d01ce279c04789ef079a0f2c3958fd7238a532c347869d16ea2cdc1ca821510220b7c441886324b63d3c4f086fb13ad0536073808f13de279c3c189dd0aca27642b68933023a153408289a505ee0f1c08b833f13ae3d3c42e885f10ca18649ea92f3059e17d459b41178062112418d816b01ce24cc4f3878313ba04144d282f70dca02341e48903070205348278e17103a201424a900117ce3b2c025840126e9041604780e713de0f341e5915b13ce1b643c189dd02ce06147eb81170ada041208bc0e707960f3404789ef030a3f5c4dd915b13ce1b643c189dd02ce2b3485d87130ce202340d68933047a0eb40a781c10d461a740e188db16ea2cdc08b8303092a0e3c10a876b0b2e231c28c87490cde03720d6c3cb079a023c07389ef030a3f5c8ad89e70db21e0c4ee8167034e04120c2c0e722b6279c36c878313ba059c04684490dfe1bf44eb8549064627820b3c0e7011e27bc1e383c9030a275c0b38b33091e26c44ec81ad0d921bf407989e11266047421480e713ce023c4f786190c9a2dbc180870710ba22c42a6887f04461db20d6c9e7166626c44ec90bb0e26080430c89490c9a18ec4f08b6f166e167418093d517ad059e073818513ae02340b3828e830b0f1c1e581090a7a06b20b3c0e713ce023c4f7808d079a0f2c1e889e105f61bf43228b3721763f5c5b789bb06022b2445b87e902ce236c07f8a4106120dd416c896b03aa0abc2a8898900fe1a8c8e4814082cf19145b782d701ce279c1808619078e020ca5482351266075411e86ad29e905460f089e1011a0c5ca8a89d707a224bc4ea4119934a007c01888db0232275c088852301d237ba08cc1e113c20f1c1e586f10362135482889d501c6252c04182dc820b00c4224816b01ce24cc4dd8719078e240c566904f029a207440f88050fa2061428c852913ae041446d82f9134a133c17b80e3227504161c8808f01ce27bc0a8810481d70e84809408f81ce1d8c15f8a5301d61ddc4f3808f0eee04641cd89b30066007c01883bb077a0d641ad830d061e25f448c895d0406239c08581d901ca36c208cc77713661c5422483cd004e110401883c9139a0e4c1dd811906de24640b4816712ba0c3481a8b3515960ef451d899d073e1a4449e80c1029a0a546b34167956a0cf417982c3133a08440b383bd073e263a0b3c2e1061e239c072913b10022e5c0b38fde85870bcc19e839d17fa2b2c51d830f0426239c072913b100220647ef904f02cf046c49e8a150ace070a08cc777139a2ad44d9833d07261b9438a83cb079225f40b3899d073a2ff45658a3b05c60bbc186830f02320a9c4ae88e710021a3c10988c90ece3f7c2a6811b09e228520b3c777168225f208cc2ef061a0b0c0ec895c811f0afc07380eb0eee279c1d5830506821ddc4e68919077a2ad41cf808f127a239c08c816686830c141cd83570771059e38a83cb07920d040b3854d0ab613a450a40eb81ce27ac075838907570dac1dd4389857e1d8c52983ab091e0e242248c8087570e2450680e713d603ac18282bf0ec6023457283d1146a0ea637e831f863e0ef21c4c76301ce27ac07586ff26920c7e225844907362bf217cc3c7079621d2075c2bf1486039c4f58763079a0f244da82f701d60c3481a8a3d05f21864322864d146a2b9496088b110fe0c7c565899e85f30afc3b183c914a6023410083a881d70afc3b18a53011a03ac1008ae5051f0f2417c40eb92be0afc52189b50dbe0bdc07389eb0ec6294c1e383c90c3203ac51a81dd051e18ec2478a3d0856167403f92650fca1f9c43f887120e616fc347866f0d710a3e4af8a3503ba290c36f82f715ca4b044598803071103ae0758a0d057e039c4f5876314a6112c1e3801f0796110401883c90c66190c37d8a3d15ca134c266853d02160c3c9aa8acb142e267c35583aa84c70b9c13140eb857e290c3b18a53011a0f1c1e480eb051e2d5c31983a8851f0f341e4903512be26d4019801f146a08241e8862903ba27f431d8eb681d70afc3b18a53011a0f1c1e480eb076e28d41e889fd0c9a0a3a1dbc2bf0ec6294c04683c707922d5c32283a995ca0be624a8ce281d728f44da82bf0ec6294c1e383c912be0be45ab8ae501d6125495240eb857e290c36f8ac91166200c45b87e905ee039c4f5855103b225fc07583b5058903ae07389eb01d64cac48e42f9947a257c5218623136a1b7c17b83c7079228d417c81dd0ca2123c215807f258a4992199c0e91b990afe15f905d03c20ccc51a82bf062202344fe83d121ce2832199c1e1057e0c443b1844b08820f243bc8333143a0d948ad89f70752) (ReplayFast.packedGroup 6 0x54e21b4c10306d20bf437c86d707a20c4c383889718b222cc0ea8323100608f4162835101c60764987814e86d31be41b783d113520d0c1a2836912dd0dbe1898343068a25dc1b4c1d906a10d6e4df83d1138d0d4648483d11225075e08181d706a10d6623f8bd886a3040c1a889eb05a208e41ea435193ba1e0c4f3434182060f2467141858c3218b40c241d796a6086416886f5096e0f44501878914110616167818482070d04081835106b2075c073435982060d044fd89d50f1227d21a8c9d513ea1e044ff434186820d441d08f7111ba00cc00f8031015608644b686f70dea1be44f8811113ee082c4d380e903be37321a8c341020627d44ff877d1f6627ea199c0af17b108e637a8218823b0dc405741038472253481989fb020603ac4fe833306a227dc31289d50db60bf43bf89ff1ec2490c10c89351316135c1c6821513e604744064351879a0f2481a84950776166c59a87570d7108e624a801f047227ec07589fd06a227541dd859b06e21d5c06e8bc686a31dfc15989ff2486262a1a0c0eb13f90cce24a86f50d0a0be410c89ff0efe2754a818bd926220eea11cc2270b0a00cc00f8031047207848ad838b01d627dc4d3820913fa077482a81110666237219fca0913f60f44518432391ba0f44471431f8d0a190c2f343138dea1be44d7430b8c32279c52289e10c522cf2182c6f90da90be61e683c70d0a17ba17ac37b14510b7e13a8e7a85bb1acc3af42d9878e0f2c5c942d782021bdc1e383cb0a821352161cfd31e9d0afe347871f079a0f2c921869d0daa25144ad86f50dda08544ac925b12b90a961e383cb0dfe13320ffc1ff079a0f1c3f5429985ca0bac123428f89da04b42bf41858c4a284c4fc86271475039e07380eb13d5023e075808f1491011e023818484fb1134836416784fa059a143c03f259509e612d940c84970a14877423d8dd62f9a11ac3cb15dd088e17a903884230f14422420f80e2342a100c34b165507d63138b9883b30dec3f141c580aa4eba0dfc6ed2a4506b6252869680f711d403d40eb8e6603aa0c2c2791335059e020907882a30b94a184119884e537a082c47f294103ce1e292e481d703cc082811901d6294c52a8fed05c60e849f98151167e25720a8c78312f103ce082811901d602ac52940eb81d603cc1e4848f078e04ee049842a81d704140478033003e00c4075816711d60eec0c2898102760e6c1a0835b077a26dc490810b061a03944b08203038904ee047810501d6059c079848f030a069c04684490062274c0b58c6d124205441ce8acb02760b8c06e82a482a3009c2208150830b0eec0d3932b06b22a644908c6d13a5059e08280ab004e03ac0d38441020a059c0a8c0c1003e2f1a075c0f3091e041407581850ce20eec0b3932b06b606440d68150830b03ac079848f023204140478a4712820e7c1dd83bd065e0c341828961136e058c0c286bd0c32190c44b81dd1471061608283bb01e6123c00f813b284a033a0b1c1b70b3103ae079848f020a023c046801f006203ac4758941073e2ad41dd83bd037e037409d8305284a24844db810b01ca1ef467e413b811e04141de830d12c20b8c1dd8119148e03cc22584490066007c1e583c9249a26dc995835b1302080c39881d90d1a171c31a8eb70c4628fa075c10502760e840758ab502ce4caca788151924e24ac1258930827704140758fed07760c14055838481e7041404784490796009c2208031079203cc1868a5515962ad41de839f07362504060816b27e225a2079c119020a05440b182fb030a25744a6895b0c421b641d083c707963fb455a83bb02ce0bbc1878305065e25144688947042a1c1c45888b3172e200c491813b207215b407980e301ca253c0e186c911e2064426a4185830a02ac0b3831312d906160c2830f1fd906160c28167133a0abc055897c830b007c01380970882061414883bb0156125406980d1177203040d6c56d0b2d061631683010db23fb41dd8305065e059c4c188d30e0e3fec459896310060dbc09d80e511f1059e7f682e307424fca0b1c151023204140478a4715ca258436c83010c5a058c4db816713422b2c1dd830f065e23ac3838ffb11662604401836f027603944904167811e054408c8ae512c2291c36c8105011a08440b3830f077a0c041e5839f0736250457b89d31e7a2864564811d25e622ea0b3c961003e009c04b82af1302125406986872a21058e08283050751054608c8105011e02340a88a47074e28e4572896102c62b2c4d08167136e1bfc18f41678c4e0f1c0ee816711d60cfc4908351112d059e3138b990106400a0b1ca39148e189c4b08033003e0c3c182954111d626dc5cc808323d2077445b86510fd22ff4a8989a082a3007c01381051fda0c3c04b808d0156125406995192a21053e57c8959128e077c4a1414786d2280a08cc105011e046446b905d028d0466082831107fe04647f681e1020a023c046844b08920e9c4db86f106822bf208cc3ff020a0c440f0808f011a0464256814e82330ffc082831103c2023c04681192a2a053e7f683a682330414188808f029e04647f688ea829f0ffc0f083110de20e645024119820a0c4456581e1011e548c82890bb0c3218e4597832f029e04647f68a38829f3fb44b0411985ea020c46c81178422084c4cc4105811e039c04683cd0796)) (q (ReplayFast.packedGroup 6 0x402c32481e10362058c2168feb03ea0824049814f15e2044435e874b25923a5c76582151b8d058e39281fe82730bf409c415381ba292a09cc13901fa054c324900882a704e40668117003e16bc0ef8332827304e406681170c1e16ba09cc0fd026e1a2400f80330d0a081c1ff873308920f1c016844100620f2432481ff0e964b2421681bf03ca3fac3928093021a053c0b18af102a6085474b413589f63d8a066c0cd01fa04e41bb82d90276007c0188135203607640864135819a03f48ad81390d421be408b844b08820b8c17081f5026a1a2431d80dd210a450a0fbcecb20ca34aa09cc0fd022e03347a880310276007c16c810d203a02bc37c8449079a00cc1e58365026a0b5c09b820705b60d8c0b487550f8504de3268b62826b0f341e3831e819b3d4407e813b078e007c01883c903ee033408581370e4a541c48488fb1206233c375826505e2088c07488090f2e08e403f8135027223bc8d9890a82c72bc41be8eca826f0f1c018801f0216541c09b8db9078e03f4018801f0216541c09b80cd0e4a1c4c0b181f70b0a045c1e48365047a0acc15f82b71b6636dc3a7837d138208846b842bf93ce26944dd88db0dba0bdc19d8223100622cc383861906161a1435e42b38566279c4d289bb11b61b7419d904f1016088a159c2b714ea0acc3bf89b718b223aa159c9b3139a1bac162880b209d033607e83c7079210ac0fb811703fe0b5c066816301fa112400f802d088200c4049810b05661a24057837d0e962e92159c031003e03f4049810b03ee045c0ff82d70b0a4aa409b84810d7108f65078a090efe275a0a9c033003e0824578814f1b8d033608b81f702c603f400f9453047a02bc06683a306524b240a940cd83fe009c22080c10656033404a92c926d226e45b4896a847b28cc344823c82c71124018816902c60d9c8c0423d83ea1ae431d931482c7007c0578449006205940b180ce83ff1bb485d41f783be054c1dd87570b35077e1b883ba82a7007c1994117822e07fc38f81df01fa1934321864924864da40a78153047a22f41dd8e2f03ee0f4c4c282af12cd08f60a981170e3e077c07e81ff0c9a190c0a793690c9218641e683cb065e1d5411e8ead0b1a38e211ec973135a25547fd8a2282a70f341e581530eaa166a0a9c11702a6007c3af853f0665045e0a981ff0c321c7c0ef80fd0066007c326863b0c861924104828905ea02ac08b41f7896a252a08bc32f0e3e490c0ef87630e660be408b88fb1226240c2b188f0822f1ccc3b1871f03be0b44197924321761b5c17c82fb22861a3c1598117057e257443f8b67234d045e08b82f3047a2004401887f116607dc3838a30856726944a382b313050bee4d489d7140a158c4a742f99332256c15989e285eb0dec96142b784ca23ec19a89a284cb0d1419888fe82a703f41e383c902a60254215415385a2054a11cc3c9078e10aa09dc3c7079204ea0a9c0fd078e0f2409d823902a61c7c0ef8689029d054e38f815321750856258913d0b1a20c20a9c0310e3e077c00f811103fe0adc3a8875307763acc6e6924302a507fe56e80fc83eb1a2435e4147828e07fc1ea40fd823a085408e86ed01fa007c0139051012e07d207ec0eb023a0c5ca8a870d023a040c37686ef01f9085604788d701cd07fe3c083a683eb099408141d7831a50920a9c4b102a505c665e84051d4d054e4a789d70566263208ec11d02a6023c37a83cd078e1a1417c85e70c8a07d40b8875f03ae4c445ec41d785ea0de49b4417183ea04740a9808f0dea1a1417c81d70a7e08541dd82d7023a054c04786f50d0a07d417c81d70a7e00c410a8fff0e4a489c29d8103003e2f6405781ff022605c406e84011d9635c47038e73063a47ba0b8c3c91c0e36dc0b88e4485af248448c877f120508569938bd883eb04740a9808f0dea0f341e386850bce191417c84950b5e075c3af92ed06da4da208ec1f5023a12540ebc1530b5e023c1e683cb03ad07d60fa81530c8e023a08ec103079233640a982fb0b5e0bec10a81f50dee0f341e586d50e4a054c224801f088200c41e4830326aa0b5c187857902d22fa4565951f023a0eea181c1f5042a1bdc1e583c709a608541a0801f004e025c11f8fef0062042c17ec37307750bee0fa82d904290a6e17988d883eb054c04781f502a60e9c19f81030efe1df41ea8147092a183c35c41f582a60e9c19f8103089200cc00f803103ea08543bf89e107760db41ae837306e205a41a8811312ee082c05787c30eae26e210ac153011d07d60a9808f02060f440a983a7067e00cc00f83c90efe0f543be8147092a0eec1b6837306e202bc4b7820b17b21ab469e41df879a0f2c18241d78eaa0eea0c2c3c707964e220a9c10302a603ac0c282fb047228f4521862103ae0f844da41d787423dc4075823911d20f341e586df249e22cc40181d71fae1bec50688bd065e088a0ebc0ab01d625fc14d8a551ff6257a0c2c15301d60e847b880ab020606144bf88e9148628d418181f50db622cc40183e1136a0ed44ab418582a60e847b880ab0206086416886d70df20cfca0f818506b6075c1e88323062625dc927830301d20ce451241d7935228144b781df0672225a0a9c10303ae1254073924304320b4411c8f610dae054c19f818507aa0bf41b48a05131a0ac44b786890d721a3c34e8a07042a) (ReplayFast.packedGroup 6 0x33c47ae88b50355046e08d8e5508fe03749bd88471eba22d46b8411b8236526c1198e5d1c62228c99394771092213c721800520b21fbc3fe813b84be500493683370579046e22b8409078a046c72e88a3236e212442390590fde20dc12f865928023db48ea824f24d21c5c370859d27f5046e204847f02a503561d982bc802b005490e8e62802b00540018e6301aa046c01c803b1a1a45fc67a411b9cc6005408d40d5810e046a00ace63000600549d88e36802b005401f803b1c62153c6da40158812115c4518847106e49a48db88490cde01941e294770876089c114813b1c6e015c1419327245a4c9470380151cb637040ef935124ce12cc26d865b19b50056703828300ae1fbc2eb82070392005406a82791b6504ee337813b1cb61ab472f413ba6a2499c37385fa800742a4731921d1cc6000c22b83c50276001401d8e7b114646dc42490590fde051c0a7825f20fa4754a008f6d239649b427c84f709f61d142ce82931041053e3f78dbd27fa097c8ea8e4924da13cc18d831d22a2381a0a3ce631146212422b8409078a38e46d8905917be196483e91d51ad2210471784fb028e38ea09dc14f0d1e115c1e2843b114646dc4248e751cf6475427b905923aa50047b684f90275053e1e288a31092211c82c87ef1eba39d473d8e7d116a49e49fc8e07029e0766a558e46829f35a4717818d04be46bc92b91451c75051e97e8e0682771d1495e40039cc6000c08d80391a2d046e22b8409029e345a043c039007e3442001ce63243a000c043807f1c6e11fc09d4003810e398c90e86ad0236051c001803f007638c472d8db522f222947af81871092390c70384552605051e356811b0cde51dc0f08e5a8237395ca4d8e80810f398c90e808682134b3425693430d1a05b42994087828e398c032807f08fe021c084803b023643f475b90f11b81046e72090f11b890426731806500fe11fc08490fd24363ada084d4771d1d021e73a84091146021c4248005000600ec22a87ef1cfa042412b8f768213175496684ad00fe11fc9a180d102da213473b8dbb24f63d7c70393031c8d021e73a806508ae102445191b70876211c4258227042620dc3d09269010e046c17f88a30812115c423883724d2213c43988490fde04241418e36821317549668e7d095a4d0c0b6884d268617549668e37040a129c08486ff0392134432f829704aa125c34a83932315051e731921d0cde398c032814703b207d401f8e5f21fa396a0fac1e11cbe094c72d41e188ae4dec58881e083b3395c74294e11d01051e73181d9028e000c01f803b1c62397c6da91791ebe061c72181ef8f92381a0a3ce6303b2186433781470506078471841479cc610240a381ef1c62397c02b85d7247210ec42482270fde46ac10341ef9cc607bc0ec414783b210240f78e311cbe48e4424825b22c6390c27d814683df186433781e188ae10249bd843b26a2499c8db884710961b9c258859d106e1e842df9269050e21f408d82ff0f89077e22b840926f64d4493391b7108e212c373859d042620dc3d085bf0bf64e0c143887702360b0a0ecc6190cde115c2048e571d0a4dfc01f91b71092213c423884b26a2499c2ce916310e620dc3d086e70cbe0a5c2df9383050e1a5443b811b0aae0b0a0e3c7a3266906fe14f8ccd221906160d381b702aa381a0b8c6cd0a2d058ea4c83b32129053e12e938c828f52ac703413ba2aa1ab42174139852e08ac12c851a826f0cbc1958abe81df1eec077412ba23a43ea091c6fb21c904860ca922d0132142c075411d8832045ea4986032619040e93584351f2d03f625692f481d7007c06c805522a205947fc81c717d60484095916f03de042a073c01f0316142c06c91811ff21d8402a919d0a8e110c2b58beb1b5a071a066d0a5019d02ae00f90af0fb61dc2047c4130911023620d92ba806715cc857403188d6105c1fb94b307e9009e32a88670ce9007e0468027003e039a016d1630f65007e075802d004e007ca908a42803f009c01684ad0e06047424981370276257c4748031030a28d42d48629116222dc459887f10f6200c56e863b147a084c2ce92ef20e61184152802712be28d431486db06021c0c08e83ff0066007c4da820903ba0b1c44b85bf0092223c9338eae8063009c018802d0e060474249813712be11242a38901136a023c9278a530c32188c1678a3c811f009c01684490062151c48089b50e060474249813712be0c041e383c9116e1fa4214842b0c76190c03f8a3d146a07749324031805a009c1e383c92a420474248842b085201fc04a861904c618ec3218ab5077603ac0478a3d146a31fc197895f04260a6c4da402d819a00c401380ab01d600b40f08649024500b6075802708960474326863b0c861a348a186a30059033601888d7023a0f1c1e48a9a8063009c047402d92be267c157897e804f00b407e8fb30dda0864013802d079a0f2c3aa8647092612540f081470205009e37687090c820f24376870d062a456c82a80cd0ebe00b4019801f004e0824018849305ea040c04b814f02e100c61e3801f079600c408584d3092a33da066c02d019a03f6249811c819b00b4019801f0792058c24981030d661a24342900b037e3fac9649263029e2bc474a84031d6d00b63998449078e00cc00f802d088200c41e480fd07fe045c06681390b5e))) (q (q (ReplayFast.packedGroup 6 0x222c423848507fe4f5c7de40f3805a052c0ff80f31c0e0634a55934304ae053c2d592e321f60ffc110414f80d244dc3d990591eda3a440df8e3e81e700b40a5938709f603cc27d80691ec63a420a5c1ff1ade35ec6bc86550296381c0c694ab268635a412b82970422448c6bb8f9f25c6222c9eb414b878a49e442388a51aee53649718d690b5609c4982411b802200b40ff811b029639b47288e6b053a053c0c682a9028e543c7e8886727ee38cc293827f1571053e7368e5107860a7470384fb266e1ee43fa91fc82974e1c89b8f5d108e4d1208dd38703fe35bc6bd8d6d1af2053c32a840126fe064c9ef88491ad21fbc416827f23420a5c00291ce805b07fc6b98e851d06056401694d925c6052c71c4011809a07fc04c8f5f050a50940b6818d1c0e004411e86631cea046c6b7845d0b1a121c424884710d222bc0f18108823745cc04c8d7104ea3d64a3c83ff080e046c7de427588ae13ec04c8dc10b1a101c452889b108e12b445792cd23c236fa11ec011009a50940c68e6303fe45cc9c382a51c0d00b611e8e6480230134a12818d1c0e05b41428f5f03fe00b400884fb056e39446b78db708ba09d42c68438856f0adc15fd4790802101c3568e5a856f35b46ad840110d500b60ff8159005a398a13ac4b1078621a4416883d0a62440432991e6805b07fc7af814f270e0134a12818d1c0e09d40ff814f09f6100472f802d116909d613a8484829f4e1c6b78d6d1ab61004570400f801e053c15b82131cf6398c5ef83ff1f7a16ac72382df0e8e19e48a3888a856f084c7328e8317be0ffc2038fbd1d02177415f414f8566053c731825384a651e2111d47b1c85053e0ff8d6f1ad635b46bc845708021214424905920f9052e2d58271004d003e00f800f03fe11fc068814b0cc646141639173029e39147328d6f1cce39a42c392f71092213c43487fd05a238cc136822d262d053e16391730586007c0ff9185058e45cc111814f22e60ada111c6631ae635ac6ba8d770b0e101c452884910d20b446b48223059d0b4614185e302110b3e1168162858f084c73182c704a7100472a414f84a622940a742c7803e461473a8253266a39da129d147108d084e0ff8d70829707fc23f80d1029645cc731821300d20b1c1ff840722aa3a3c75b8253037d0b1e0ff822084274e1c0ff8d6f1af635dc2fb84072939052e00781ff029605641098e451cda096c9e78849108e1fbc7ae8f77058b002c7c042138426100472f88b51eba211c9e742759092211c4168f5d116a397c89e8dc484432a4c14f4213a26e3d7442392391cf905669c382211cc9052e9c3814b03fe35bc6b98d6b1af635b4200937f109220b489e8d5b030e45e412d85031ad1003e0ff847f01a2003c109815903fe0b147318e0709f635c41638179059e51e41ff840704ea3a32167c17909f6109c73d827584ea1d1c52e42c79c0e115c6b8806909f63d8c76942c582b207fc7328d731d060adc6b994d9057f2ea471c429b915e211a0acce07009a07fc04c82bf053639140ac8d6e83c74784733415988ba05e414a825b063a05640f188471cce12141ff8a64853745cc703829b1ae10b0e2038e7885370b0c14a913704b60c7414d42c395da393215fd17303fe39946b982b795da3a02132c7430b1a435c957421383fe099415982b71cd6381c0ff8d6f08ba391413a8212856f381c27d8457056e01a40a38f63052a44dc48d829b1da50ade22b83c509f635ac21f8d78856707fc008c0111cc9099600781ff1cc6381c0088d71052a44dc3d98f5d08aa1fbc42388a50d5a393412d831d04c9054e7ae884726f5004622b8e571ae6100494f9136801f381c0ff847f01a2003c008938703fe054c7368e451cca39ac6b793f904ea219a0a9ce07078a054c27d8e7d056603ce45a87b301e639ea159cd6b246635e20a9cd731d0a3924741823d04ea4b8c2d58026802307fc0a9400fa70e381c0ff847f01a2054c8b982a51cda3914732865f052e096c3e484fb0022003c88a42a5878a08f427d829f0cbe0a5c8b190ff0f6617dc89b8d76853f35ec5768e8e82a74e1c0a98e6d1ca2391473282790cbe0f0c27d911282a7088410c825b02f20c740a98d7b052a44dc14dc7b308aa1fbc132d30304ab003c126425384a643f4726826d1d6d094e727826d1c8108f66b98e85242a3a0211cca931c8108666b58e4f0432390a111cd6b04da35a2110ce571ae63a1410cc8b510a24dfa10ac72f0655084e00893ca8423097c20387ec83ff030c0fac003195d078614b865524720d4c42490590fde3c549fb41df89524be20d5c01f21ee11f404d83df02ae17442dd90c71be1054e32f84fb063a1f3c108414fa66a3a1a09dcd1b1a31046e8f08e86802b46a403940039cc6487473180150006345a00ac4090072482a001c0031cc6005408d813b1c6e39ec20484571146211c41b9269109241648db85f900ca43f499383cf04be519c8d886e10b8621dc72387390f361274a86413b9cc6000c00a811b0812228c424884f109641643f787fd0f4238dc993814f046651dc0458005007604cc0a98dc3027636ca0a9d22d098e06548f88fb6829f000c73180150236228c42487ef20b246dc1e781471cf61964a008f6d0dc216747a1824e828f097c73d411b828e487408d4147881211fc043920b1a22228c06e843b108e) (ReplayFast.packedGroup 6 0xe5611692f70727213c3fe839184b24c5a191c58909ea49ba077c84910d20c8a023c2c1154a011c07787a8871f0a049b2438d84323fc21aec74d0a2d052e0bf83b30e8642d4412814a85ff198c897835d0d1902de17f80b687170bd47374389836606d43328e0127b24d921bec6a30ae64d9a1b7d35f06dd0dee5e682b5188a530c6234377a3b634721bac517287e12a401a436fa9f2145c36685ec86d302c4065436781b6036428b4365813a036401a4171843205c43ae4363813a46f40c6435d84321d721add43f06ab00d425480e086a711f404d86a301560eb40664351847a007c53d434184ea2eca19fc25d291d0cee00e9300866b2c245744333899245a2197c28128890ca611e80ce82b713fc0ad43238b0e50ba179c66705e50c7e1d682a2862714240c6430ba4e64db2182c0d902210c0e3d387ef29190c0632c8cda83030604a2440fd8b5603f217fd0b90f6d0bf627a858721ae4bda0e8c66305ae11e4346818d06f21d4c28681d104150bee2c5814e85f3064c1668091021d0bde7c48cbe85eb0f9400142d788f20b5a179c50f03190bc623d9464855f0abc5f942db85024c2216cc47f23e50b5e287866b03190b5632f920885a3026c11142a5854a44da163c4790a0a0264109866b032a1b0491742c3a6461fcc7cf884f111648e48d882bf87fe478a15bc0990567141423d818c829f053ca6b42a584b20a5462587b2853f02c406841ff877e534c336818c83eb061c06c8ff903fd071696694fd220d05de14b91ce82b7198441e414f8f4612220a5c26d05821d0c1aa40f3838a438418482d4801f103489f40039cc6000c00794808007000c0a580f308ae0f1412e81f500a60a7c0bb82b30082053c1528dc1114a056c42442a5a0ea3edc1ff85ab250251d4424414f84ba0acc020814f054a39d422b83c51cf239dc30388a4854b115c73c8407091a05b484d88fc82ef0a9412e8177056601046dd8fb70bc639ea0bbc2a504ba0acc00080411b7639ec22b823d0cc6455489c85e307fe12842659281091a211c41b83ef0be6501473a81771c0e145436a42a584ba0a94159c45705864e3214fc1f501e6109c8a681f501e6109c8b980530296000c23e809b08ae39ec15982b71f4a0a7c2c290fb02ae17642e484bf0a72095215bc043008236c2159d0dd053e0a960218e36853f3b3473a414f853e097422b83c51b82101c452920b091a21240028181029d0a7e7408dbd080e0104905401f803e2b02149c01f0d0109d600f915e84ab007c63e41af803e06ba129c01f1e7d094600f93ee843b007c10e412f803e04ba127c01f2a5906e600f81b8823f007c08f423d803e3e2a11cc01f2309088e00f948a8443007c8cb40f5803e03d210cc01f24b9084e00f923c8423007c62f41ff803e46720f5c01f1ef9078e00f906a83c3007c45341a9803e3d120c6c01f08a503c600f80f08307007c0f54035803e00d2001c14b000639f40d48e788007060c0a5800301e632bc213914d04ba39f40c6907521f616ac8d888950f5e48ec9038db0831b097473a8e370086195422b8fa5031a4b6a0d4c40721fa0004905418da0fe45f43d24183829603cc0018caf0306063473d825d08ae45541ff938d090a00044248847106e0fbc0d485f71cf906fe0bb8e0683531fbc3d3948d1d1d06368b98e7a830739ec8b9818300860b0c905418384ba115c7208eb7080e51820add05908fa026c8ea8f6d280213cc2d5873307c6431c868415984e2206a0a9c84725ed053e3f79059280248948ea91cb24da1484149818281e73954079814b801e345a05fc01f234602fc3b040f384ba537206fc29501e500460c780df2305003e00781ff08fe03440268011264e52d4731814f1ae1046e14e923e8023398c00781ff08fe0344008811b0426054ca6c847f01a2052c23f82c31495054e0ff847f01a2003c008811b0426052c0a7ce37175239ea0a5c04d0cc645cc0a58283225245e20a5c06908ae052c71b826d1cf208b403484572635052e7178e4d04b20a5466b411b8426003c0ff847f01a2004408d8147029638dca6c86b6829701a45d481bf1d21046e0ff9173276244dc3da88390f661fbc08d9323053d046e7208a371d6d03ce18e8501035245c43d984550fde09540ad40118022398a016c25b053a09e47cf87f71c4d004600781ff08fe03440088213057e088c0168e5d00d2115c89b91ef2a1e3d8c3d994f70b0a13cc82c818f280d00b6a3d82128023115c0ff8219002200b416f80f3052a44dc8f78bdf0f661edc20090590ffa397c32e93f681e73a4472e8153116900b600881ff08ae08640268295226e096c3d984550fde03cc016828322f248b4992816d1c0e09e418e8dc504a210f486640f3a26e3d74423825b00d206fc9bd8e5e805b08e42008e30802307fc22b82191af635b4200801105be07846bc40119af6115c6b6937f10921fbc10c804d04f24c8c7038d6905064c92007c00f03fe11fc0688011005a03cc1098e6308ba01a408d91370f66416473d950f1ec61474a00411b9d060a545d48f651c72536474040f39cc60acc129868f03fe35bc6b68d79078a115c2008485248221244238d6920b21fbc416883704fe44f46ad8193234200041f781471eda50047cd865923aa16b42db824f0e6e13dc887402d80224e1c016811b029603cc7368e6b23fe)) (q (ReplayFast.packedGroup 6 0x3ce0078153013245dc056823900ee1ab4122850d05ae013423a866301e601648f08a65259a0bfc0d886d5038a087437886ff02860ff41dd831904cd06c604c917700ee1ab4947856f0ac21a240d883bb196a08b47e440f3801e054c056809922ee1ab40ed40ad815a052a072ccd319de103417b40b79916330c1d38cc8815b054c03b809922ee11d400780ad0d5a091405b805903ba1b2439482190b26041407294c128d20eec3848c7b0e864e6c63c40e58b2604141dd8162816f054c04c91770d5a003c21892bb292606b434f88ca815b054c03b804d013245dc23a800f0cc6144c2c981050d5a091417d805906c64b3417f80ad016e050c26880f30dfe0394a60946902fe3242072ca6716d6039464842fb996232ac65a83c719650ab60c383e6843b11d41f983f10ade04a41bb86aa82c70f045be415188ea01ec76c943f025e0d6a026c04d0297003c068404d801e054c04c9177009a01dc356824508ea198c0a58059055a4efc8f0850d259a058c26881430dfe1bc41dd831904ce0ff40a8856f025208743554267a77e11d4306869f0029058e0a58153013211d402c82ad23c20bfc02693bf064a007c007917700ee1ab412281c50c164a3c2b785610d120eec88180ad04ce2a8ca6a8163156d0ab60a9814b00b201dc026809922ee077417d82ad0d0e067c9a142fb82a602648bb804d00ee052c02c81dd08ea086400786ad048a164c08283bb220653545d08b9f0f0a2df2133ccf3041b08bc7e441dd88ea08320a5c00f02a602648bb86ad0296076e98c869f119615c4a93416387762a9c55483371c99052e0a983bb001e02648bb804d0d5a091423a866306de165c1fa81710d1a095c05683cb0b6a33cca6a94af155e1e1c554404d801e013406840f38d0e4b34761859109a21bfc0568aaf160a077456a404d82a6013402c800f0d5a091404c91770a26145428884750cc601dc1b18597259a3ef417f912d07fe02b4761848910961e841e680b709a21bfca6a8ba107762df40458b6b069a3ff205bc0590a26145428881c506ce4a3c79e83c9151101363568153013245dc288800f01e601340b194d5016e0f940a584131b163bd403182fa82c700f4207816304ae0b040ed95010f9a0f520edc40f007a0d142da83d882c7103c01e83cb0b6a099c207803d04561f340b18d84809b0914288804d07e9052e0a58fd906e9052e7628ddd02963bf205bc2c104ae02dc0ed8d8b149e11747c341db88263f640b18d7e816f363c762845d00c60ecc05b404d8a2200f420781db05820134a8087cd1b3a0ed46cd404d881e00f41a285ab0b6a4dbc399804d096210cc94243458b1a4dca160c055030e02ba0edc40f048a00f412b8689079616d40ed8267aa020f820edc40f007a08aca5787cd0e863612079c00f0d5a09140a9809922ee1454288803d0cc60fd420780f302da0f9c1e9840f0b2e0eec122803d07de1a247f881db2a023a0416085b516fe2e6c1a48ea883b716349b982670b6a076c1a243ef82da0eec3468257079616d41158e81068a218455643e780ee11d41f783e687eb165c1dd94d5159e2c7c5be40f382a602648bb8511007a103c07983d38b564dcc9a8858d08b239fa079c40f02a602648bb85110b2e0eec00786ad048a145401e84f307a64dbc3998ff1225a03cc1fa9501058210042da8b7f16da2e6c1a18ea8880309b476b42c18b2e099c5aa8ea905822a121fac58d05fa4dcc93785b51bf90f4e122851104ae02b41e585b507a50fbe28985150a220d9c02a916f1a3a3dcca3843d387a6540479b858b155d0fae7ea8d8a87cf54c48a943e59d8a3bdc0bf8ddc87c31f346ce43d9881e01340bf913d25123612026cd63009a37f21a2c58d1c9a2dac1a28b7c87ab09b46c143d38b1a0f36a6a8aae879753548f543c5a2a645da1e0cba10ef62e8a168c45908ba33041688c8887730ecc2c59096875315d41fe439989f61f1a137c4131f11071e2c6814e82a7003c069404d838e49fa007c04d0186003c756839924aa003c0a98d1504de39c411681cb0b6a3d4a0a9c04d001e0e6404d81531ca50e661cc800f801e38da1cac0411b95003e02680c3001d054e0a983c0801f0e5468b8043000645d43d4882f001e495473c43958006013404d839502a639521cac3c50005054e02983ca809b39bc0268d708173026414283a8809b0ee492a8e7908ba013478f8e36809b0ee4067804d072a3622026c3b90cc6033c04c8ccb009a49540a98aa1296a088c227845d1c62396c7218e59045a09b40a680b882a7033c0a983b88753198c665847507470dbc34682190419054e1ca925502a6396a1cac099009a0f2c1d14153813201341e6804d02a650940b683951c0e0f041d48e5882a702640268153079b39541e5c41b14c9054e1ca8e070746395c78e8e59115e054a1d1c6630132332c92a8071200e106c25083a31db10e563318099199608e41e58e571c620e5472c43cba37a4d021e3c04b078d013e027836487930b948b343c7881a4d7400743c59caa0f0692a8071200e106c76c807b093e090a1dcc38b076f000c73043759aba36340a58d7e841b0dd428b84a504190ed602585b5081a4d3454343aba9ee3b0205cc29501710ea622e858b115e4a6a1d3c45d1e3d0e8e03d82439f96539412182e509d50e762c384f521b24bda1ccc38b1dfd) (q (ReplayFast.packedGroup 6 0x4c4027810901e60682084c04f01a60424007805b01e626541d283ad22820eec067809501224efc95d9047021e165ca71802f04161a2409380ef81de3b2a084c071001e016c23a8209005e00ac8bb810b035a230a079c1b5019d013e331800f00b6034c0389141077604240b681a1013a03640278a1b015a04040a881eb0b2e04f40c193d901e63ed437b832726de4d8a09ec4ad00b601c48a08205012e3ed476182570d120ffc193813f0279054600780d30cc604240d0809d28fa332a0a7c0950099052e06c915302d104fe09f94fb183d04fe09f8347067a304209fcbff066e301209ececb1d9e11641ce848d1a5904c69de80ce8213450409893d900e2016c084413180b6082401781cf021604fc8c4412795562b64569878515b5042606b920f027a049c09840f3a71e04c2077cecf0b160cd2036c05b14360bb48c3920f07ee01b421840a981522efc1008c070672304a06fc0df01de30341a18c3a81df0d3c1a58c0481bf2eec5f08347179102b696392fb216102a61d894e9177d01361c391871db1003e73780030d5a054c02686630132088c00780a91d6e02b41428bb9288a00dc02c85ab01be0b449a98cba81bf104c71d845926a238c206ac25b01bd02b6054800f194e02a475b81530132013411194d51c76104c717825b077102a60078153009a02a40568285177201649c08cb51f1232aa056c153009a003c0548245196a02648bb85070a1202b41ff840d297232aa056c0990446198c9a7822d22ee0854654826d0772328c18e83b307762dc2054c153009a02a43318285288a16ac5dc80590132088c056826f1cb2104c117803d04b248643f0884f150d02b672d822b04b247aa054c14b02a602648bb804d0a0e142405483ff081e104ca5c8e5a8153054c04c91770cc601349a7821500ee003c12285070a12088c056805923760f8c2cc84c50a6e07941dd889f251e078410680a8815b054c04c91770cc601349a78215001e091411180d5045e03bc12c83bb015a53dc07940ad9c962c7c05640f3963e2dc2077c22f007a16d48f5935108b2098476740d582a602648bb8663009a4d3c10a800f048a02a611583bb1c9a381c18e83b316e1013600186ad029601340078cbd009a38e40a9804d01aa3adc209809922ee0a1400786630b1a1224054884f05ae03bc2868793263217cc30594d50c5e1b542d580b98ea61a32054c15301aa165c026858d1d6e104c007824500ee5354079858d050a12244278793109221a475b809922ee198c0548059021207742d586850e5218c45c58ba081531634434809922ee13cc1428f5f0cc60dbc05c868d01521ccc557852b0aa612c46d840f3891221244168f5f03ae01646d8913d1c61035606a800281d31cbc19340d58d5a052c026815301aa08e404c9177001e08541dd80e9197e32e464e874307660c7412d8c130d122f02074c0d502a602648bb850d05ae11d402680e901e6026402c91bb05fd03ce06a8153013245dc00781da81d338e412b80e881ab0354007804d194d0356356804d1c72003c068815301aa03cc04c847500b20bfc0269177001e198c03b8363048a05cc0ee87290432164c1dd94d502c503ce0268e39001e091402681050b2653543448ba10e8638ba06ac04d1d6e003c0798e9f1d2e530475e845926fa213c3fe825b01a903ce00780d101e6054c026809922ee13cc0a8814e82e7161c75a415180ee054c04c917708ea003c3318055055a0e8a079c04d01e638e20a7ceb71c6238bc71d8db10b0e05fc52d40f384ae0134074ceb708261634244884f0ffa38bca6a80d4809b013400140e58ea61b52026c0e9001e339400780d1001e054c02680e501de03a414286ad0cc6026423c818d0a1a13cc16b8f5f26324e049c585f30c161b543a9936f0b561224424884f10d220b43c980f3045a18ba074c04d01ca03bc35680e881df054c331809908f2063428682d7050a3d7c02c912f23765222074c0e91e52104c07783eb007a1e7c6ca40ef82a6013414280e501d2003ca808f290826198c04c8479031a143416b93190be6182c36a875326de16ac31788870f2620b44279131159e1222074c03d02a6198c04c80e508f206342798239009a0a147af800f01de4e040a8822f0f9a05e46ae8d650b1a053ca4c81730016212442588690fba1e84296852f21421ccc074936f0b56079a0bcc03d0b6a0d120a8c1511b1e018c0e3415182a244f4417884b2931054601e8d63252a44ca077c00f02a60394331809908f2076c0c640e5801e054c02686ad048a03bc67682850b2e32d411680e481e7335464d9101096216ac8f2852a81df000c0a9804d001e1ab412280ef01a2165c73a815107fe02648bb86ad09e60a147af866301e5054603b805903ae02648bb8f5f02a103ce115858d268605b401e8b89259e299c73c808f1092212c43487dd0f4204242968f8d0b56002c0f380e91b7503be35680ef1cae39fc22c8f1f1d0103be0a9804d0d5a003c2cb858d050a0914a6a80e584b22d6205bc0ef266902b62099096809b000c0798153015a013400780b700b208e4356809908ea478453282ff07fe095c0729501198e328464681cb052a0c741c890ab0499039604c805905fe095c66282cf19d102de0078153015a03cc356804d016e4e0411c809922ee13cc072826d059e323c652817904c9) (ReplayFast.packedGroup 6 0x1b2037c04f001e005414080570b2e006402884750cc604b427287cb0e9a4cc406686a300dd015e00780150502013c02b40b98cc61d3419080d6815b1a74017406d8f860cd2027c04f001e198c1a880a906c2332a027c00f0bc2013ca9185cf036a01b41d0839f277a1a14761859712d22d3c5a68777169501b60078015050200642f0804f0b2e173c0da914107163b0c55a83bd05c60bbc99482c9061e00ac8bb8685038601fc14080ad25f20cb425284a100d902b60e1807f0da23ed439784eb00db02b41c2819d018625a45a18a5f168a3f9c598404f802a00640278685001e0a040f681fb06fe412c036404f8d0a003c00a828100323ea47618597009e06c4037406da2ee1cbc036404f92e2276c15a895280431d4ca9240198b36006400780150502173c33180b90d1a1d4c3a686d508ea138c286857b199615e4010804e81730064007835101a102a62868a7880f30c341c740579fd63ee410240198b2201e400c800f002a198c069809922f2015c7af80d122ee05b41b98ab528ae4cc40eb85ab0bc615a40f680db07fe02e408280a91ce208cc06fc82b0ef21e0c5d640b98172052a06dd459257502e605c80a9046639c205cc0b926e600fc0248c908173396c1198caa8033164400c8079801e005414085cf0cc602748bb85130a2a454c97c80b88033003c00a82810cc6036c34687530e9a024c00c91770a2e1294250913908623b6400b925900f2208c16487d9042d006600c802b13da081c3ec91ec81b71a1400a80df001e005414080db22ee178406880ed01de01bc0fe81ed0532075a077cfeb0e160dfc170872f0659037e7af80d281b700640158a9513c902a66678ce119be0c8c64a40939fd61c3c1024091874a4ef2037cbcd005e3f241bd82b527361e0c6244015801e173c23a8663002a02648bc828322ee01bc04982390a1a0b5c0cf92f90daa4cc416986f7027e02441ee4093802a003c037914122f202648bb82830b9e11d43318093033e0eec2cb81b502c21784998813f0df202547bc8ec30d3e05fc765813101dd024e00780c300e202648bb828322f211d41608215038202a404981b127d20eec2cb80db012a071476180f30442037a06dc47500e23de403d908f0d3e0ebc8c480f6812711d40389177043201b497c81f301b612940498ed8815302643318171266101be007806f0bc2005404c9177050645e42e780d100ee0d440da819f042a1a141dd80ed038e165c05493e91d96392c01740ed8d4651ac857406f802a02648bb800f00ae0a0c8bc84750cc64cc43998219027e44b47f887d91f72496410590bd00de073c44483dd01d905ce3be8c2681df05cc5e840ed8cc60eec0b6819f03d6165c076817f01de1e243be8bcf18120ce460a40ef84b62f2c5e28331177903b67658ecf05fa3922036c07100a200d40ef9176802b0eec069800f002a03bc076891f0bc2173c0d281b500d903be07680d3001e00542f085cf036a068c9f480ee81ef01c402880971db207b409793d881db0eec0ed80d3001e00547f5807100a207cc1b280ed00db003c4ca80cf01360d440d8806c81db03dc076803481b701c402885e10bc6036c08884a1271e0a4c1fb802b012a080a0edc00f03b600542f085cf036a06820edc0d3001e00542f0868713961c2c077c00f0b9e17840da8687019e265404d823d06a206c410a8597157e03ba0ebc09b00ee0d5411e41c581ee07120e3c0f70441071600d93c0836b02741e241b180e211d434e81e107f904fe344838d040904268348ed8809b01ec0264015802a003c09f80d30122042434482050612406a084c13f002a034c0498faf0b3611d47bc869d034a27241dd810882ff096c5e18bbb06622f2209fc663027e1a24007817f01a6014400a823b2036082c0158ccb012a11d47bc81b102e2099c06741b188ea003c0bf80d3047602547bc869f046e5064067417f827e11d40078689040a3fc410c80190056081a0bcc4891d9504fe00a81a5027d05ce61282b117e905460948034827f0eec00a8151123e034c23a859b027e272406686a3021104fe09f89c90211054e69780a282a3003c069801508ea0eec4e480cf02a6054411d80951ef21a7c34e8267019a165c830814f1d962b0ca264151802a27241dd800f00a201c48a08205012e095c1ff823d0b3608540a78ecb158651341be815082a7033c4e483bb0472166c1a98ec3289905465858ad515be0cf47658ecf08b2120c42487a7014a07dc6944109821251320a7caab15a22b6c19b8ad2829720ac5c58b9e827f01c423a869d1f4e0ff2098c1311da104f623a84e30a1a0ff434e8582808b011481e4131881a3b02093ce19021331cc58d8b1681e73b2c561802e81af143c9fa406f88ea1a744c383fc809f11d434e83a8802b034c0388015009e068406781b50545013e00a800f009e173c0988feb05a60e940a58995075a01b49df80ce80db166c1dd8ec306690056007804f05a6173c3318015034202748a98cca805f31ec9cd8c790ef630e200ac0d3009e3fac00782cb2282005423a80cf019a026c15080d700d90056007914100de265416580cf002a08dc0a74015817a0b2c0388015005e035ca0482ed04ce089200ac59b013602f416580710776016c23a8a1b070e00541fe8ec30d3a0cd2037c2cb00b6027406c8a1b05da01bc9ed404f809e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b840bb8d49039a0922121c2431e1909267ab92ee848704e475341f783ee000a11dc511031908961168224846f096c5d8422583960964a42413fa34a2f22096c12d027d0456119811483ef39ec11090a708fe521c0fb42218172395209fc45b027e0cfa08ed36f0a85038607080590239045601d87b08173045416c400188b6046c000926680cf0a7405c82f508b60f0c91c811b274a50ec427800100ce21cc9a89267115a16dc2d692ef0936509a073c18f22f2039a09fc3ff2921045665780030476116c09f85ab0442103c01f9267095a089412590a6811708aca6b8115011508961248236844354d411d803f081e19bc23f83cf0786116c91c813f24ce212442786e710e6090c12681d5052e197c6a4883d0be6126ca4982210449093609c8e388487103c91c845b109200fc9338243214e3d7c12694ab07860b546d5424d881e00fc22d9267096204e46e642438486092612d8e46848708dc11dc47f0473003c73e4237807e103c33783c308b648e409f92671092213c3fe88730fde4c8c373865f046e126c41e4237852e352415c861f044908be67e84b11a95089632d883d0d2a1a4c38d859d107d088630c8430843b0ff431d83f681c30adc02c8077013610647d88fbd26ae524c95d85c9097e3dcc09184e7006a1c84396821701c1068e10581a2842f4d5c0c793a909ba489c88280230915068e5d985e50996068c915420d8d963fca103c72d040d03be193872d01dd082e2619198821304246bc417f88323ef42e49357013229640bf82d7024507d628881f4840f1cbc0c64193859a064c17c833a8407106c03883fb176e401a0f0c45903c1080613b8790801b117497b84f5001a211a0f6c58b03d907f61e8920c821b45bc46a810c83f71af40fbc00f0d7507ce7d0917481b70a7406d41ed81b6121a0a8c3f7260e05420f5c2f51e1903ce07990be83d3014c8b9841b200e4d0403885df09a2127c0da844707ed079e175824283c311746d041d1853a11a432f825d060622a43d981d0816f4cd4424905910d2161c27a852f016e05b42569343259a095c86041df888e167c84341dd9a22382c72141db847e54da0ebcda51116002c9f041d180023e020e7c60502260ff20b0c3c302c244420e1c1c3001900469a7866908ea142c04c932721ee474c6f1801082f7131c0bd415384ba054a0e3c5871e55070e456855923a1070622c858709ea4bdc7d28849000e47520dcd2bb0abe232a0dac0710946127c10780348363097498b4113a0d24e8c0894159852a05620bdd0f7259a174444f8059013206541249159068104560998114808f05ec02341a988ce17120d1d0c31bd5067e0388fcb025206a4a7241838992130412a417f8832181423a921114b105e620c8fbd26ae4aec2e48175877e048a013c2710b72009a0b9c29d281505c623b841900ee0fe4301946f00b24c3208bc42700a6536c08b416fa3a205863dc9336829f0a5c12e8303215904fe01f840f26a104f6a82876d0e52063206dc84f108e21cc42180da826309cc0ba80a70f5a1fcc13c412d86062262084c00f1b3103ce181884881df03a4192809d031903b63b9876d05c21b2438540118a0e0042072c6af001d036e23284d881af016c9d340d384be319a066c66f03d102e62068814815b196449c4095813a06e2048d421210501be22286a680db1b2c367875c80af1f540b9804f98a630943bf87d4809b2d941578b7c801f0e2c0078e6280571b2c385401997c62f243bd8be0802b315c62a877718a5003e3568015001e412c111400f8032003c00a85cf0cc600ac1dd4019a0960062010c543152e249200cc04d08ea00640079141002a2a842e786631126332c2848507113e4be4998868d036208542cc802104ae01c402b8599009e01b426492b11f5e1c02036c5990336053c2a58afb02de205c256840d2506345a027cecb1d5204c4017804f03ca3ebc958405783060254084404f9d963b3c754817908b221240fb87a71a5205bc052404d801e00542e7866300570cbc99385e1113e0ca200cc015001e173c23a86630032412c4494019801e005433180192662034a010c2d30dfe505a00cc00f0b9e178444f806c802b003c2e7801505020064038804f009a166c0108079077a0e841cf80b91d4a04f40724021801e00ac11d82810cca01c4010809505da139c76c402b801e01441408665071e455c103802b00ae11d403880cf277e46a4176913509ce230a02bc28103a245e2026c663001e00540278057012201e47618597003211d4565806f009a0e7c0664091a2f20dcc998406f80f20a04331820505b6455c7f5901d06ae0dac998936f02d23fb43e18e1880af0054027801900de015c010c07108ea02547bc8ed900421294036d177047a0d82010c00f0b9e1a7c010800f050211d43319331019e03341c4809106fe25ec1c1405788ea003c00a828100de013c8ab82db040a015c7618597003201c4028914101ae0ff426780ad0e9a0de43e591790956033c28980ed00d9035e007828100a2081c01582e90cc613ac2528cca80df0054027801900de0136007847500e24f6411d8663012a3de476c804d09ca1a7c066809929564cc41ae917680df003c00c9141009e005416d80510502133c332847500e20e3c1769157040a015c761859700de0ff4056874d06f247b43e59179242e) (ReplayFast.packedGroup 6 0x219ca87802d2802161405b4027808e009c061c011018635c2013c011015a000c92a8e7d004e01ea05bc7331c0e023e285808e80cf11fc056807b01ba0044001847324aa000c6b880671cf902b623f807b01ba08c42068e7880cf004405685f31ef20ffc03340ad82e6226445087ef0f720b140bb4027804e38da047c18f0a8d01ee0038e54808f0d6402340539eba3e7ca08928c808f34cc003c47f000e003c73d808f008e014c0e08e76808f023c0238011000601c420d80071db201ec92a93b309ce0bb402980b71cf202b471b908f1b7605f408180fd20e102de2c68052815b09ec21b906280a70044001800708fe011c00780531ce9023e0088f01008d014e20d925500a606ac05640478022000c023847f000e033c046c475210e182c038841b1db2495402980991f7a4d5c09181b505ae3f2c99680f6808f001c0088475210e182c92a841b08fe003c029812a808749540564007808e033417a8043000e3c32021c04301a20402021c0430202001e00380112a5611fc029841b00e246d422790072682023c06d84bf03f218dc06785e5264a0fec04c80e1033d010e23f8011019a001c02980f3013e02dc21392e321ba055c2d584ad05ea023402140f38022033405b92e30b560bd407980c31e6a366422e803481e711fc00880cd000e3514046c08d019d02de00880cd01e5011e05b810080873aac7648de90086011a047d1b5200e4d04a7285d1011d040606681ea81e702b40f540cd85ea033405b8007020245549d880f2820300440669173016e3c241128ea68087010c1ca40b7802245cc003805308fe106c03891b5089e401c9a0914101b612fc2e69497019e038404794e50c6e0fec0f38202811f106c02980b7011e277c09282e30c22080a047c07107f60fdc7d58447011d03ce1ff923910921e9c3f7948d1a7d0336001847f00220334a9586b681c30264239821902a20634396821681b7026c23b813f276d03360668e7a81a300440039007268211fc056808d019e12fc87a85c903321d5470485990132113c8da80710836014c239908707ee06347b9872d08a2085c094408da682113c8da80710836014c04d8477011a524c08b818d09ce3dcc31b860908a253940948145190a0bc2066c00700224d042d580ad019a034406180db1b0209a41618d7c81b7116c01a40d18022282c0cc82572a663822066c0112682401c25f841b00e211fc87a85ab089e46d402980cf013611dc0469493022e06347b980cd0e4e114479281290b0a271205bd30723f2083a056d3412976077c88d4007800602dc008914122e6001c7428e81044a38e2003c0ad0022106c029847f01a2027c0039173276e033a003c0d1015a001c7448e91038e03ca068c0ad0022106c02980d122e64edc00880d1228245cc056800708fe078406d81091d1639047478587045a0e4c24340db8022034423f80cf083643ec06d816d0d0e4d0a06dc0d10022401c8b980ad095a45041ce8e87044a38ea068c0ad000e004420d8e891a3e3a440e380c3217e036c6bc40ad815a02de0038e7a815b004420d807108e60fdc27180b708fe07a494580cf01360bca047c2e3049d001e047847f019e001c04781e10022106c7de85ab020a4b9a047c0110186001c047845b28b602b479c408f8022106c00380c3011e04b400380110836030c0478e85025a02b60e08e8a811f524c2f9808f1aaa04ec9e690be811f524c2f98d1b090e213c4398d49090e211c42188490fde356432c830b011e06e2003c00708ba116c6bd8011083601c423983f709c6421c337809b21f6401c2cf86fb0c6e048c26890890a1e086407a8101020e06342d28f73268e07c41c28118800f004405b847f019e004405b8473210e17cc00380ad025a39f2056c65904be34846a4889920b2543433b851d1a95001e32c825f002202dc23990870be601c42438849109e1e9c82c87ef10e619dc6a48d531f4a489405280ad000e0a4441e82f10a4238b205bc41b00e211cc1fb84e3210e02647de93570df618dc2689089020203d410f9342811f0a44a85403b909e211c4398f5d038500d614a81d71ed9004665790a7000611fc0688221006a038423a81f7016e05c4993801104be381c0aa8e471b7600ec18e808f1092212c3f787a124da002c7c7408f816e05c499390f7006a104c070809903ee19bc04784850b0a116473b84750a0a48dc54f90d082ab4c9c345817a816f39d40fb80e102e2055412f8035082608cc04c93ed1c8e02dc83e8e7705ae05e40d18dba82ab39d40b894ab1c0e4ff401a823303ee36ec12f817f1092213c22a87fd02aa4f0c15c417f882652620bcc88b112a3d6c3ff818522160ae20b8c03503ee43e471b4035806a39e209fd49302a23eb417840fb846639e2070c47f03ee19bc35b8035806a429a05cc13f176900d6a9a8221006a209c00140358172395401a81711052038484f83ff090a213c43988490fde416405c82f503ee075401a88290c320732070c03502e2090a01ad0a70442000c01a953528de038201ac0352a6903e61df84d10cda12840c640358442000c03b809908e607dc337805902f205fc20c815728de0f7c10583f90b56172487a86090a1e08640e9818d006a194c39680fb01f24d0c12b82890cea0e0444a83b10ffe0af415d822b052e3aea121c2f5048507360f58f6d2802)) (q (ReplayFast.packedGroup 6 0x10673180691a2e0104000805314c239d2029c06908c63c9c8f78f63063613cc27d91511c49010600080b10242010476e8eed1c3e03545d48ec1264e3a72020c001245a095c05881210786010478380b51c4501060588001024225a4916800301921a3c8eb87b3105a01a412b804119ce38947c980b31d6a09fc7674041a3ae1ed441c87a10f661fbc0348463078602d47b191cd02b6327c27e8005080a4b7493e80412085013639f93bb2249000607280008053032465740019caa39ec0148049000100a63588028809710146a04049906a39e2020c5b7257900a600080b122c1000665780291de200040148041161e3b72020c14500f500a600880011602398a008c011000500060148cd1005233ac02480290002010465e85b90d62046c6744029808200a477892551dde3a74116815880530104024802924aa3ae4a10811b1e6500a692a80411c7a012400081490052195c1004029a4aa38f401480eb028d01260208001009633440208001009633ac02080010096325c02080010096012465e85b90d6201c4674404b819234cc0648d510192012c0648cfc8097012492a8e3d1a9e01c469240018082013403d92550002011c0299421009601c611681228083045c0208051813e0da2020c13f022e05449298dd91de2010496d87ad20de1ff43f9815509ce09dc20f807100a247347b681b1039216ac113809723ea08220aac1a91dd9054673d811724aa0536a1587ad20de4f220a3d42b0f5a41bc2e28f9b08ce3cb209fc1170277027ca3f4117800632bc08b81450276495406485191a9e33f4117813e822f04ec08b8145819234ca09dc0c91aa1045e08b92550275045e89592550192352c282858f0d3a1a6499988ed022d04ee0648d4f1a9a16c409d413f8b6201241eb883320de3e6a09dc467006904be28f8215031902d632c8295016902ce18e80b2825b1b34a19412b892a2e7a094c1e51f524b82093c6592101048e13881cb1e2e1f7c8e6406380c608cc14a814705721fe43fb87fb0fde3d743d08d2f0111047612e914a823708b44f44119a4aa032a08bd05313d9045604e850b031903e6a6980f881670a5405988be816b119c2808f1b016904363fc82b8821343147e780cc820f163c28290cf263904162c782c682032c343aa408d811a4954a5d40ff88f207d2075c2130d3244aa074c01b01fd039e16080e71ebe0324074846d020103a606c818700aa03ac08692b7269603a2081c495024d04067af81f480b311b411d403180b2405c04c8d2708d6105c4378031260e130c0978aff09d503a60c380d902ca03a49cf40ff884654a40ab85c90bb21344251942881fb1254545407d813a01f41b2408b807a022a067c46d019d03de23a81ce81d7061c07540e79ebe039a079c4c51bc503ae04e80ea81c308643ac407d823e01f206dc03f08222b5a068c29d116a46e4a6640cd8b1e1372007ce75001e033468b40cf8b1e431412984dc819b35c400180c90d6603349938e7b053a033c88887b320b2391c16f943c819f32a416f83b3111a50f2066ce37195e480c73d40c38a0a02e62bc818d0e4e09f205bce63015b101472a408f964e241c594400180023c8203dc0011dcd019e0008f2280a70004738404d80023372023c0011c69009e0008d92801f39d40018d17004e032473c868f005a398c007803b995e104472a402d881632ba013ce79004e004468b802d245a534412b803b1ada321c01f90911af20a0c1128d688077095c14e9193195642cc65b8283044a329a016c68f001e35c46578233022a1ec401f8db4801f11ac04c8d2700b200c420b886f260e12fc09784eb001e19ec35a40279cf2004468b8027245a35c412b8f83232632b2013c0111ae23e0c65681151b6d00460648d16801f11cc282818c801b349c018805910de534c0ba40098002351a001ce6f000311fc0168001000604b40088f01000300046b84007809a02e2000c00d08fe003c73e8011004e0144058800d08fe001c0018071019e45e414180010bae08fc0ed820501fe0c2462d814526c2049410e400180f6003401382830022146473c840d0002046c25686570012064c16081ef1c8d001e058847f019e001c73a800d004e02c423f8011019e0a0c8bc800300a2282c0ca803b008e175c11f81db040a25d451086f90b320472023c00d004e45e40c78e0702da117473c8e7705364df201dc00d004e02c423f8011019e45e40ca828300060144239803b0bae08fc0ed8ab3040a139c8fa403b88fe07ea003c00d004e0a0c8bc809908fe004400180b1001e001c72b829d141606540c78e431b6a381c7f18e5908e60bcc15494f7065608da016c2390019009e01d802d08fe00340078e771cfa0044001842108ba0a74013403b801a11fc0078011000601c4239802d08420fe473e8e370be611743f8402d801a11fc007802d1c6e00ec1d38e8e8077089473c402d88fe003400780071cbe38c41128e5a801b003473d402783da0042006c47f001a027c5ec807a801b00340618046801b02b40338027001a004400192551d0a3bac745400d9cee003473a4027804e019c02380ad005a4c9c008800324aa393c745825f01aa0a54a8780531c0e16144459403011d00b60238027264e1174033802d007601ec24383c30b0a47fc44594010e66023c0a68e070a0205ba016c25f1d9e) (ReplayFast.packedGroup 6 0x17c455a802e82a3039402986b1084a32bc0a6ce7b1a2e39e48848e628293345c6dd817d1ce9051e0a38001002211c42ca809b218d051e24883da814f2d645af878316b9004621286b10022105c65780531cf2345c01e914b1cc5004604d86b1014e10947de90c907be0f6c122805d03ca435473c87c30021051612090ca827f000405e94ea805f00bc09f87830efa1e24624413f827e1e043c38c82827f31143bc8c4681b7472406d40b5816a355c5e9808314d502d65e88083016904d6041813482772f545e9877917a104d65348a6d0ef229aa098ce6908223942091d1c90be104860228e74823729bc202825d1a25046606c8e7c8187000404d84710b1e030a08bce5d080a39aa086cf11080a3bea082c2e5232903a604d87750e4e0c4a06ed3950001036e00082e505d206cc03940d78b1239da063ca8f151a1dec53f406f813a0dfa009c05300260004053806f07be0f6c820801723920bc2009c0a7018e035c0008511036e05ac074801281af00040db9493018e232c30493c480df000428880af036e11ec2c1806f238a518a063c00100ee0294a4940138026345a053c0010006029c24a89c48027395432b8012814f026c28881e28027027c01e80011cea000c0638caf014e39ec288823d1cfa001400940a780023d3494187ad07fe1044202906f1cf2398c97f80dc809b026c00080770a220bc424a825129da2712022ce07007206fc27d80a70f5a1eac8378f951cf6013401c81bf014e1ea44178e7b1f3a1e843d6906f001a027c89e916b008a3e4c6dd85ab095a38dc0828e631fee0a1c06d822702660b34146914f038a035a082c0011cf201dc45580dda86e39f2006c54d0a32003406e8e7d052e3e8c00940958002026c23d85050b1e1d5427180b8801b03fc08280010136010c2c7847b001a391c0cb80cd043219b401685a3018e524c657809501e10036000800d0086032c1e784d3021a466a006c09b0da20032086c0010136010c2c7847b043219b401685a32926025435a410b8002026c2c7847b0a0a042405c41059c0e03fc08281078002031c6574105800200fc0628e7d0262345a07fce7501ba39da079c0c51a2d037604d80010446037407a80f3195d03d6063800081e7026c358822301e339e484e8e7a812301fc1458149048a53540488b5a81d739ec9dc8e3681cf089c7fb8e6281b73fdc85b82868137026c00040d984ee408206ac0f101ea1512069c3f90c1603ca068c03908be4dac7fb9117095e4af2046c26b0119032e3648eb08193124c04d92eb29264aec3e08699119615c412840b594fe294407e8a8f07760dcc059c77715190276103832c80b3027402c40b184323e42057c09b08e2063204cc25d052e0262052c09b00b21a94178403d84ba345a01dc6190a32000c06380a50136018c23d80af07fe00ec95d91551a2e04a42718245037e00f457f8b02815f029465780af11960a4468b825d1f4502be0d38e07015e06fc68b40af84660e6468b40a5818a000a04cc303021900b62368505005a02e204ac46d0a0a02e420e802d805a003404a4097a18a127c8e3409589da041c174876e811b1964a0e407d8dda1d62028c0510f0e1e045d7406f88e2026c226806f0052160a03dc47101361d2c2a140718e7e00e4093406988e20002013c47b08da009a031c47b05e5017e47b832d074a030202ac00300a703140004051970a1de45c1400588220012024c6f701c1011e0c4810e8087026c159404184ba0012005c25f001500060008d70806b310461583d11861009e0008026801f09dc02440018002011c058800f008500c669b84051a8500b6368850f00520a3c2bc40298a1e1c9c0c6400d8da619b411a4001800600340008e7b00271acc73c4001805239543378001000601440098e37019232bc88881610f6613ec82c8e0727f20762009c66f0002000c0098050805301440068e790006108c84f8e370cde0004009d20300510036006866f0026034400040138026003430c8051000639540648040802700343378051000600047318469006a349a006c00d00260004006c00d1cf600b472a84031f0500b62fb8469000600c40168f828063528c3f88e36801b1a3c30c80510006146473d80531cc600c4006405380a2000c72a80db005101460238d16806b16ac01a4049814a3d5493b403d882e017401e928a808f0744021c0010027039473e40019cf6000473e4011833a2bd2005c29720de1ff43f991b105723ddc2d59200800b08cc00580052909002e14b8233057252143fd800b20bd002612e803908ca13d48b292e900261e32000c00100a20022000c0090002004421285ab1eda222c44a8f5d1f3e1ebc0a9403d8986055a008c13b001300440048043000203246578e37007a08ac7ea82bf0245010e0088d250cde00040588ba91a7e010c0654009802219bc0008009008e196404c829f011a0a941db40118006345c000917b00be19bc0648e79195e018c119911f01a5000672a80e51cf600040588011013e04640a64011800600443588041809232ba000c0011cc62c0472a40018002039473d40018162000400180411a2e014c0828e631cea381c23180690269014e02a809908de061c06c8511012a016407f80c9015e05a4334835f0216539c0e9807c8083000c68b8041000202c473d8e7701ce3d7c70380d51c8d))) (q (q (ReplayFast.packedGroup 6 0x503c166805b1cc603dc73e400f8006014c00788f31a2d003e0018069001e0474042802102ae04bc55e800d295a1ea4417801112360eac0318f9d0a96013437a86f90dda2b1455d8ac7077616e409b8896809b00843ad400f810a000c0ab800f00d204bc55e800d002212b4264804d0756051c941404d82ae000c0348021019e0eec09d870d01fa2f32007c00300d2013428280cd218a1ccc05d81190006014c68b8011010a008400281dd1cbe003c72e404d87760134165810500ce00840ab800300df014c00880850d620242033c2e105c60b940ab800300d20a9c07480c309de018c5948e7680c71254001404d800601a40978072808701549bc404189264de2010c02100061acc04280551a2e00440518043008239e2021c0e500060214359802100aa345c73c8f0d162a019a010c0030926031407780030d661254008806900aa039403d80430a0a018c0a8804d0cfe19f4352946d0042053406182e704c601ba03dc0c501de000c359849501ca03d406181ad25ae01ea07ac7bf23924572051ce7908220562042c107000501d607a858080d701d4035925910460c1c0a24073957e391a022d0c3015d00ee034807302860b9c30940318a0a04f2006c0531a2d001624a8d17000a048c288808500d2028c08191c527260302002c25d001a00c4002804526e21ea43d0803b1cf240fc731403b807639e2002c25d0a9a03fc0028e8480631acc0184121880a045c73294371cd900c612e800d024100160028e808013104420280311e1e3c640048f1282bb015468b415b81aa05662058edc82af015401e4125824a0c5c91441558c7e086c18a814482a7047c341820482a314142c78043066601ea0a6c0430b1e066c084827c82930c3c9144147882205063588e7880ff01fc0a0414580fe091a09fc07f048901ae0358cae805b163c0164119811e0462085c011021503de01b80f6804f009c09f410980220422064c0bd0191017602e93068287023c355413d804e15e2014c0270051019e03380111de5032e065922309a503562088e7880cb1b9c032845f25ba0fb4409859d09fe216205ec41d0179031e0d281a100b60c12052c0c70af9014602881628137026c06a409d81360272000c0a5000103260648000815f02bc000403b80760002021c043000102c604d80b080c7026c031800080f701ec000402d813600b2014c09b0051038604d80e0825f026c09740cf8136033a09dc09b027904e604d8182826b4ef40004129863e0002055c09b015502fe05f800082472714000401f803e000208fc09b0525047604d82748233026c3604103813606ba039c073000103f604d825281f3026c11a40f58136047a079c2a3000103bea49800081a7508c00040c7a3520002062d2bb0001030e465800081834d6400040bda5fe000205dc09b043102e69098000816b026c10840a38136078a04bc0c1000101d603a8000811f11f4000406b80d60002042c1b7000101de0de800080bf02ec000405d88ee000201bc0770001004e3d680850f51004600080f5195e03cc00880131cf245ec2d58e37045627a2009c11d006e004c73c4037800200442d585d51cc639ec4138118802708cc04f80110b5600f473180131cf6178c4f48e368027000420b92bb007200442d580a30f5a3e8c83782910cea232c32981ad015d00460008425195e004406280131cf2345c73e90d31cc6105c86482251c6d006e73a8d171cfa002473b401381360004211917b2a5211c401b83db018a025c00987330a6e06343598653137202d2009c09b0002108c1ed9529002e11c400980c1011e1094062917b003600dc02e8011027a025c05c80c300be02f435989b8818700048bd80c50d660a2a02fc09b000211c4103805f074a03bc24a93ac817b2f341dd90151632041205cc09b028632bc8ad90e7062a0c441708105022a48844dc828b01722c6491382530a7a04ec09a8051000d02e608a92210ca603bc0ae8733016b39ec83f8d16812f000423880112a52017421183db0d6603e404b40b3818e02cc5488787150502ce3bc87811501025e000809b084611c41ed86b3002254a400b8013018201740628149012e06740af81fe814f2a3c05980fc812f026c000847108460f6c04786b30092004409e8102811f0004a94801708e2004c060805d08460f6c062801105e206f404783bf033a1f0c3b784950002026ca6984710d66012408186f1237e034c05c404981360122047c0012a52005c2388013018206ec212805d0286108c1ed917b018a004465780c30b1e010c2ba9041176e1acc301863d0c72025c4dc828b02da150401780a7076202d2009c0010136004423880bd0026023c98e80292991023e24a8001024602f4212842307b63414008917b018a32bc359829113720a2c0478eb502723cc2091c0112392051a009c001002654a402e842307b645ec008842508e21acc09180f98de203e2091c00129a6048c8fd8f41028a1942009c0012a52017421183db29a60efc05e80c5002211c4009819d0f86532424a857f0afa04a48df81028253128491584bc81f3026c07c406f8136057403740d38942227c268401180a61ac42128caf002204a4072814c802300440a88001013611c410c8077082e4b8406980e5254d051e000841725c217c495d40118002051c0088151082e524c97092bb0d3a) (ReplayFast.packedGroup 6 0x3a240be90b480473a4472f8e4123b23712010c00b00a606743e18aea8037006c021401f80160834003401da02a2b2c04b401b80a6008200bc00b000e409c38f82ab01820b9c01b80250086005c36587590d661854342949e802f001c81380430e3e00d43a986d50cfa03e2007c00b1d06395c71c8e850b720362004c085027e010c359800b010a014c01a801a800f001c007830d077a021400a800900aa1acc9bc4009801e001c18683b1202a021458380c3044e01540ab9379057a01a400887f90ff6025c3d390590f4201840048117211a022401f8d388013002c7a68659223234d4004803f0111003e0018107001e014c0088007044e345c12e90990f521e8400b8e51015a383a00bc00f020e014c68b825d01ce001a007c10700d2001c01b8017001e006409480c90155006609d80c10051005e0aa864f01dd005617382e102890026005804b1a69001e0428009000e0054021801700322eac3c48495174100663c287870255005e0038b8117061e0c24a8b7c802b010c0048007001e01a400a813b01f61acc01a401584660502007c02f092a010a004c0090006014c01080848013000c0298085000e003c9188008801f039400180531a2e005400780850006002c01c81570d1e004473f8e831cae196484e92e907864c2c74087ad0f4a1ea439d8735017a41bc41b882f1cca19d4202911701a2019200ac00300a6345c04280711cf5003e918800300a602140038009892a01040338ab50292013400a8083014d001e00180070012014c083801100d2039435186b10d36055c0578feb001e005c00c918d0121005e03482e1006a02aa007c1290066025a004c00b0012001c083849501ca124c3588051001e055c1198081010602cc0929515018a007492280268013001c02981070622235c03a901515960e6c07980e50046005c012801f089a0374004401f826a0c4435895230d9600ea004c00b00ea0e6c1888ab50776456c0a490e728860444145819d0709001e24a80070762014c73e814f1a2d001e005800700a6041c0088493005603bc00486b302ae017c68b8087022e3d343d6906f0242007a02fc069001e04ec01ac00b00a6041c0088d17010e001400fd24900c500260838493005603bc17080191fd6002407680c1231a535400f8b9116f61e1c5c4401f820e014c0088d17006a04c4869801e8013002c0838493005603bc17082e700a60044028800f0466020c0598125014a002472d402b85c20b9c31c802b0c21001e005810700ea01a4014849500a208cc0088493001e020404180b3062e0494a8a80c5003a006400382b5006a1acc013877b0f0e49241e88c74806b004406a8e5a804f041c0298d170022018c0fe8116800f01d424a80690052041c0288493001e020c05983170032545400e8125045608a41198007186a30fc1e886e7004e18e402f8c42804f004472d40198c821bbc385400780161254034802900ea041c0288493001e020c0599515003a0494062823300a600440038c3d0a46043400c8035080a190478740198016053c69a4007892a01a40148075020e0144249800f010602cca8a801d0dc6049418b82330ef21c5461984990032153409180a5004e0274175800717e601fc1cb80e300ee30dc1e884bb10a6232414b876680ef1a1c32086b4803302cca8a801d0926041c09280c50ef2124c0078053020e004408d801900ee30dc1e88e5f0eca396203bc00b0d0e1904922400f80ee30a40078c2a80ef01dc62a878118c901de3bd890c805302ac014876e80eb0c441de407384ba0964686406781be052a02fc3e90491013606b8045801639d2018c00b165a3b3a016c3b31c8d008600880051ca9007e00880051cbd007600e801f18d61dec634401f8f021e1c637401d986230bc3bc8c2c801f1de4612400b8006004472a815d003a021401f800b02da000c04f80a1000a003a00ec00300d20454329800b031e345c0c58191004239ec6dd81671c8d002e0018067010a0074010815d007e000c034800b022a142c008802d082239e400f8549019602f405b401f8ca600840ab8733003d00b6005850b0006055c0ae9283095a15243998085007e01a408a86530042007e83f8e7a803b000c24a800b0ec2034c00180bf0042055c0ae92a10f5220bc3d6906f010a00fca5e801d095a4b5c94b9283222e0ffc0a380c51e1a3a9c81d8f0a803b000ca5e876100be01a408a850b0136169c09c400b8006004472a800b0006057400e85050b1e042c084801f017200c403b80b4803b055c950800f8f4a0f0c00180850042381c0788e7b1cee196466d940f1cc602f473e400b8006014c68b800300a60084007828b00b60a34166815700e64a843d687a50016007473c841d009a044c062401da5421ea43d0808521c610440999283095a4aaa005c3c30006014c010800f0516016c14682cd010a002c00e80f08017000c010802d00163cd471490671e5d002e0058e2b1e1a0c04798401d8c02016c58682cd000601a4080807b008a0474955801d0b9601d41044045899214d4022407b80d204e42a540738006019e0088e54809b10740778603017a0254066400f801e381c02680850006014c68b8011010e008406680050e66018e0938e5c809b000c0088e55010a000c0298d170042055c1e192a10f5a1e943f08e7701e239ec32c80eb19b6)) (q (ReplayFast.packedGroup 5 0x5740838011013e42649b88a6e800b05740018107000a07cc990400580160034003800100061d7c00286b31d6d00360058001000e1d7c072800b000e00043af800300d202ec8968ff102ba027c00681a1018e016428880db0b02054a006c00b0002000c0ae809f000e01a43af80bb1fe244b4004875d0dda0eec16e8689092a0034575400580060014249800e800b002c000800700d202ec8968ff1020e057401c8011013e1ccc58f83b30822001476780311c9245b427a86c3001238ba007c00b000e000403480bb0eba1bb48078107077608cc007800b0002001c034875f0176041c30c813f0eba1bb41dd801100da039434484950aba0034077815b00ad003e5bf8b810c4e2dea004c00b02da26544e4805b21bd000600782570002000c08380551a2e42643d58f950022021c01a80070e66005400490b5011a3a2200ac00b000e1ccc0938e828013002c00080090006004402a8107010e345c00380150eb21bdc39981bf02fa4ddc0938dc2802b000c03480bb000d003e00380150df2003c0058001000e005437c87590e421c8c00080af0d71005600184930006041c0298d170002055c00387330022021c03180350032000c03480070176002c004801724b20004003807d002a1db409491ec802b002c00181070002014c68b90990f5a41bc0088009002e081400a801f092a1ac42ae805701de048200cc003020e014c68b80070e660004008808701e2018a00bc0030016000400386f50eb21c8439180ae802b002c000801f000e04b4004836d06e2000c0348015016249641028b07012d0056005800300d2001c1b8836d0002007c0968009202a0c3405882048003001c342800700020db4004828100f2496400e80028003000435980028003000c003868500120a04072800d000e1d4c04984950926015c0838011014600540048281092612540038753012601ac072800d00d2017407780c51a0e129401080db000213aa00ac0070cfa02ba006c10700d2001c81382ab0032005441180a9023d0026001805300e60024006800f8016023c00380e501c100360018009000e1d4c0374009810a000c0078007001a002400b801b0046009c02980111a2e00943b28e411cbe4dc43d486b3105e44c474740278d122d82012c0531a2e0264745402380a600f2007c00d0d665352006c6b50926002c00480170036004400394c7092a01a402480e10dda424c01280c500a626e400690990f563e5400786f9025a1ccc0268f3d2732381c0238022804b007c008861704c6013405b804e803b01a400e402380a6004400387331a2e26e400790990f5a1ea43d5906f105e3e5401193f71b86) (q (ReplayFast.packedGroup 1 0x1f840ae8107000e000403480bb225a3fc401c8011013e1ccc27a8589030242d412e8f990a56390c6d9816d0012043c71781330456004c1e8808a801b) (ReplayFast.packedGroup 0 0x200b40028e770016000c022800d0f563e543d487a10f5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31633 : (runProg 6 (evenMask 217) (s31633,get4 s31633 0) p31633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h72 h80 h85 h102 h108 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u89 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u59 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u123 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u64 := (R (R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,Z4592,Z929,Z929⟩,⟨Z1819,Z5595,Z1819,Z1819⟩,⟨Z2621,(R (R Z7296 u16 16) u80 80),Z2621,Z2621⟩⟩,⟨⟨Z157,Z3786,Z157,Z157⟩,⟨Z1139,Z5010,Z1139,Z1139⟩,⟨(R (R Z2032 u38 38) u56 56),Z5862,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2784,(R (R Z7475 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,⟨(R u27 Z1403 27),Z5165,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),Z6913,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2998,Z7772,Z2998,Z2998⟩⟩,⟨⟨Z691,Z4368,Z691,Z691⟩,⟨Z1549,Z5370,Z1549,Z1549⟩,⟨Z2433,(R (R Z7121 u44 44) u108 108),Z2433,Z2433⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z979 91),Z4662,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1854,Z5699,Z1854,Z1854⟩,⟨Z2655,Z7356,Z2655,Z2655⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3825,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1193,Z5070,Z1193,Z1193⟩,⟨(R u121 Z2096 121),Z6773,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2840 120),Z7528,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4188,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1477,Z5201,Z1477,Z1477⟩,⟨Z2339,(R (R Z6944 u16 16) u80 80),Z2339,Z2339⟩,⟨(R u121 Z3136 121),(R (R Z7800 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4420,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1586 91),Z5401,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2523 121),Z7165,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u88 88),Z4722,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1894 101),Z5742,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2684 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z352,Z3873,Z352,Z352⟩,⟨Z1324,Z5093,Z1324,Z1324⟩,⟨Z2150,Z6801,Z2150,Z2150⟩,⟨(R u57 Z2916 57),(R (R Z7690 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4252,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1510,Z5276,Z1510,Z1510⟩,⟨Z2374,Z7003,Z2374,Z2374⟩,(R u64 Z3173 64)⟩,⟨⟨(R Z772 u80 80),Z4486,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1659,Z5443,Z1659,Z1659⟩,⟨Z2564,(R (R Z7198 u16 16) u80 80),Z2564,Z2564⟩,Z3433⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨(R u21 Z1100 21),Z4931,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1970 37),Z5782,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7453 u16 16) u80 80),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z455 u89 89),Z4096,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1379 91),Z5132,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2195 u44 44) u59 59),Z6858,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z2951 57),Z7736,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,Z4312,Z654,Z654⟩,⟨Z1532,Z5326,Z1532,Z1532⟩,⟨Z2409,Z7047,Z2409,Z2409⟩,(R Z3210 u128 128)⟩,⟨⟨Z903,Z4532,Z903,Z903⟩,⟨Z1762,Z5492,Z1762,Z1762⟩,⟨Z2585,Z7257,Z2585,Z2585⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,Z4612,Z933,Z933⟩,⟨Z1825,Z5607,Z1825,Z1825⟩,⟨Z2630,(R (R Z7301 u16 16) u80 80),Z2630,Z2630⟩⟩,⟨⟨(R Z164 u8 8),Z3799,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5037,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6734,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2794 120),(R (R Z7480 u16 16) u80 80),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z504,Z4156,Z504,Z504⟩,⟨(R u91 Z1423 91),Z5175,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),Z6922,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R Z7778 u44 44) u108 108),(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z703,Z4380,Z703,Z703⟩,⟨(R u27 Z1554 27),Z5375,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u64 Z2438 64),(R (R Z7130 u44 44) u108 108),(R u64 Z2438 64),(R u64 Z2438 64)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z995 24),Z4670,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1865 u108 108),Z5715,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2662,(R (R Z7380 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z284 72),Z3839,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5077,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),(R (R Z6782 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2850,Z7535,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z554 91),Z4198,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1496 u89 89),Z5214,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2348,Z6982,Z2348,Z2348⟩,⟨(R u121 Z3143 121),(R (R Z7819 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z739,Z4436,Z739,Z739⟩,⟨(R u91 Z1596 91),Z5409,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,Z7179,Z2537,Z2537⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u88 88),Z4732,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1898 101),Z5752,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2690 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u72 Z392 72),Z3880,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1344,Z5100,Z1344,Z1344⟩,⟨Z2162,Z6835,Z2162,Z2162⟩,⟨(R u121 Z2931 121),Z7703,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4268,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1514,Z5293,Z1514,Z1514⟩,⟨(R Z2380 u102 102),Z7012,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3183⟩,⟨⟨Z830,Z4496,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5457,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2570,Z7205,Z2570,Z2570⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3743,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1104 21),Z4959,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1974 37),Z5800,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2738 101),(R (R Z7457 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z475,Z4116,Z475,Z475⟩,⟨(R u91 Z1388 91),Z5141,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6865 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2955 57),Z7742,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z669,Z4326,Z669,Z669⟩,⟨Z1537,Z5342,Z1537,Z1537⟩,⟨Z2416,(R (R Z7068 u16 16) u80 80),Z2416,Z2416⟩,Z3251⟩,⟨⟨Z908,Z4546,Z908,Z908⟩,⟨Z1773,Z5507,Z1773,Z1773⟩,⟨Z2589,Z7263,Z2589,Z2589⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),Z4628,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1834,Z5656,Z1834,Z1834⟩,⟨(R Z2642 u123 123),Z7310,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u72 Z184 72),Z3814,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1148,Z5056,Z1148,Z1148⟩,⟨(R u72 Z2055 72),(R (R Z6749 u16 16) u80 80),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2824,(R (R Z7486 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨Z509,Z4166,Z509,Z509⟩,⟨(R u91 Z1427 91),Z5180,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),(R (R Z6936 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),Z7785,(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z707,Z4394,Z707,Z707⟩,⟨(R u27 Z1565 27),Z5380,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7135,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1006 24),Z4684,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1870 u108 108),Z5724,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2673 u56 56),(R (R Z7401 u16 16) u80 80),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R u24 Z1203 24),Z5082,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2135,(R (R Z6787 u16 16) u80 80),Z2135,Z2135⟩,⟨(R u120 Z2891 120),Z7542,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z560,Z4208,Z560,Z560⟩,⟨Z1501,Z5240,Z1501,Z1501⟩,⟨(R Z2354 u38 38),Z6992,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3155,(R (R Z7825 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R Z749 u16 16),Z4452,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1606,Z5419,Z1606,Z1606⟩,⟨Z2553,(R (R Z7188 u16 16) u80 80),Z2553,Z2553⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4914,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z5767,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2697,(R (R Z7444 u16 16) u80 80),Z2697,Z2697⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4060,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1352,Z5115,Z1352,Z1352⟩,⟨(R Z2166 u108 108),(R (R Z6841 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z630,Z4284,Z630,Z630⟩,⟨Z1519,Z5300,Z1519,Z1519⟩,⟨Z2388,(R (R Z7019 u44 44) u108 108),Z2388,Z2388⟩,Z3201⟩,⟨⟨(R u65 Z866 65),Z4508,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,Z5466,Z1726,Z1726⟩,⟨Z2577,Z7238,Z2577,Z2577⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3750,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1108 24),Z4983,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1988 101),Z5840,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2758,(R (R Z7464 u16 16) u80 80),Z2758,Z2758⟩⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,⟨(R u27 Z1395 27),Z5148,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2222 u123 123),(R (R Z6886 u16 16) u80 80),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2975 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z677,Z4342,Z677,Z677⟩,⟨Z1541,Z5352,Z1541,Z1541⟩,⟨Z2421,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z2421,Z2421⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z916,Z4556,Z916,Z916⟩,⟨Z1799,Z5529,Z1799,Z1799⟩,⟨Z2593,(R (R Z7274 u44 44) u108 108),Z2593,Z2593⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z967 91),Z4648,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1847,Z5682,Z1847,Z1847⟩,⟨Z2647,Z7347,Z2647,Z2647⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3820,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1154 24),Z5064,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u57 Z2067 57),Z6758,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2833 120),Z7522,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u27 Z518 27),Z4180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1446,Z5191,Z1446,Z1446⟩,⟨Z2329,(R (R Z6940 u16 16) u80 80),Z2329,Z2329⟩,⟨(R u57 Z3112 57),Z7792,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z717,Z4404,Z717,Z717⟩,⟨(R u27 Z1572 27),Z5390,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z7156 u44 44) u108 108),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,Z4692,Z1019,Z1019⟩,⟨(R u37 Z1882 37),Z5735,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2678 120),(R (R Z7405 u16 16) u80 80),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3863,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5088,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z2140 u44 44),Z6795,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R Z7549 u44 44) u108 108),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z589 u44 44),Z4228,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1505,Z5251,Z1505,Z1505⟩,⟨Z2362,Z6998,Z2362,Z2362⟩,⟨Z3167,Z7835,Z3167,Z3167⟩⟩,⟨⟨Z766,Z4470,Z766,Z766⟩,⟨(R (R Z1655 u80 80) u128 128),Z5432,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2560,(R (R Z7194 u16 16) u80 80),Z2560,Z2560⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4921,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u37 Z1960 37),Z5774,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7448 u16 16) u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1357 u89 89),Z5124,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2170,(R (R Z6849 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2947 57),Z7730,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4292,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1528,Z5320,Z1528,Z1528⟩,⟨Z2398,Z7029,Z2398,Z2398⟩,(R Z3205 u128 128)⟩,⟨⟨Z894,Z4524,Z894,Z894⟩,⟨Z1752,Z5479,Z1752,Z1752⟩,⟨Z2581,(R (R Z7250 u44 44) u108 108),Z2581,Z2581⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3776,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,Z4997,Z1112,Z1112⟩,⟨(R u101 Z1998 101),Z5850,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z492,Z4136,Z492,Z492⟩,⟨(R u27 Z1399 27),Z5154,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2284 37),Z6907,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2979 121),Z7756,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z681,Z4352,Z681,Z681⟩,⟨Z1545,Z5361,Z1545,Z1545⟩,⟨Z2429,(R (R Z7079 u16 16) u80 80),Z2429,Z2429⟩,(R u64 Z3267 64)⟩,⟨⟨Z922,Z4572,Z922,Z922⟩,⟨Z1814,Z5567,Z1814,Z1814⟩,⟨Z2606,Z7280,Z2606,Z2606⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,Z4596,Z930,Z930⟩,⟨Z1821,Z5596,Z1821,Z1821⟩,⟨Z2623,(R (R Z7297 u16 16) u80 80),Z2623,Z2623⟩⟩,⟨⟨Z161,Z3789,Z161,Z161⟩,⟨Z1140,Z5011,Z1140,Z1140⟩,⟨(R (R Z2033 u8 8) u38 38),Z5872,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2788,(R (R Z7476 u16 16) u80 80),Z2788,Z2788⟩⟩,⟨⟨Z499,Z4148,Z499,Z499⟩,⟨(R u27 Z1404 27),Z5171,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2299,Z6914,Z2299,Z2299⟩,⟨Z3052,Z7773,Z3052,Z3052⟩⟩,⟨⟨(R Z694 u16 16),Z4372,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1550,Z5371,Z1550,Z1550⟩,⟨Z2434,Z7122,Z2434,Z2434⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z4664,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1856,Z5705,Z1856,Z1856⟩,⟨Z2656,(R (R Z7363 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3830,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1194,Z5072,Z1194,Z1194⟩,⟨(R u121 Z2100 121),Z6774,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2841 120),Z7529,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4192,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,Z5205,Z1483,Z1483⟩,⟨Z2341,Z6949,Z2341,Z2341⟩,⟨(R u121 Z3137 121),(R (R Z7801 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z722,Z4424,Z722,Z722⟩,⟨(R u91 Z1590 91),Z5402,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2525 121),(R (R Z7173 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u88 88),Z4724,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1895 101),Z5745,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2685 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3875,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1329 u25 25),Z5095,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2152,Z6829,Z2152,Z2152⟩,⟨(R u57 Z2917 57),Z7691,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4256,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1511,Z5278,Z1511,Z1511⟩,⟨(R Z2376 u102 102),Z7005,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z773 u80 80),Z4488,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5447,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2565,(R (R Z7199 u16 16) u80 80),Z2565,Z2565⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1101 21),Z4932,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1971 37),Z5787,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2729 101),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨(R u91 Z1380 91),Z5133,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2207,Z6859,Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7737,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z665,Z4316,Z665,Z665⟩,⟨Z1533,Z5328,Z1533,Z1533⟩,⟨Z2411,Z7049,Z2411,Z2411⟩,Z3211⟩,⟨⟨Z904,Z4536,Z904,Z904⟩,⟨(R Z1763 u102 102),Z5493,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2586,(R (R Z7258 u44 44) u108 108),Z2586,Z2586⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z934,Z4614,Z934,Z934⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨Z2632,(R (R Z7303 u16 16) u80 80),Z2632,Z2632⟩⟩,⟨⟨(R Z166 u8 8),Z3810,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5039,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u72 Z2046 72),Z6737,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2797,(R (R Z7481 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z506,Z4160,Z506,Z506⟩,⟨(R u91 Z1424 91),Z5176,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2311 101),Z6926,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7779 u44 44) u108 108),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z704,Z4384,Z704,Z704⟩,⟨(R u27 Z1558 27),Z5376,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u64 Z2443 64),Z7131,(R u64 Z2443 64),(R u64 Z2443 64)⟩,(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1001 24),Z4672,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1866 u108 108),Z5716,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2663,(R (R Z7381 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u72 Z285 72),Z3840,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5078,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2112,(R (R Z6783 u16 16) u80 80),Z2112,Z2112⟩,⟨Z2858,Z7537,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z555 91),Z4200,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5215,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2350 u38 38),(R (R Z6985 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3144 121),(R (R Z7820 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z742,Z4440,Z742,Z742⟩,⟨(R u91 Z1597 91),Z5415,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,(R (R Z7181 u44 44) u108 108),Z2541,Z2541⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1044 21),Z4905,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1899 101),Z5754,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2691 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3881,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1347,Z5101,Z1347,Z1347⟩,⟨Z2163,Z6837,Z2163,Z2163⟩,⟨(R u121 Z2932 121),(R (R Z7705 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z4272,Z618,Z618⟩,⟨Z1515,Z5295,Z1515,Z1515⟩,⟨(R Z2381 u102 102),(R (R Z7016 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3192⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4502,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5461,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2571,Z7206,Z2571,Z2571⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1105 21),Z4964,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1985 101),Z5801,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u101 Z2740 101),(R (R Z7458 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z478,Z4120,Z478,Z478⟩,⟨(R u91 Z1390 91),Z5145,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6866 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2956 57),Z7744,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z670,Z4328,Z670,Z670⟩,⟨Z1538,Z5345,Z1538,Z1538⟩,⟨Z2417,(R (R Z7071 u16 16) u80 80),Z2417,Z2417⟩,Z3257⟩,⟨⟨Z910,Z4548,Z910,Z910⟩,⟨Z1775,Z5508,Z1775,Z1775⟩,⟨Z2590,(R (R Z7265 u44 44) u108 108),Z2590,Z2590⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3577,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z945 27),Z4632,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1837,Z5661,Z1837,Z1837⟩,⟨(R Z2644 u123 123),Z7311,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u72 Z185 72),Z3816,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5057,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u120 (R u72 Z2056 72) 120),Z6755,(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R Z2829 u56 56),Z7512,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z510,Z4168,Z510,Z510⟩,⟨(R u91 Z1428 91),Z5181,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),(R (R Z6937 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,Z7787,Z3105,Z3105⟩⟩,⟨⟨Z714,Z4396,Z714,Z714⟩,⟨(R u27 Z1566 27),Z5381,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7145 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1008 24),Z4686,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1878 37),Z5725,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2674 120),(R (R Z7402 u16 16) u80 80),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3859,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1206 24),Z5083,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2137,(R (R Z6788 u16 16) u80 80),Z2137,Z2137⟩,⟨(R u120 Z2897 120),(R (R Z7546 u44 44) u108 108),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨Z1502,Z5241,Z1502,Z1502⟩,⟨(R Z2355 u38 38),(R (R Z6994 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3158,(R (R Z7827 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z761,Z4460,Z761,Z761⟩,⟨(R u64 (R u24 Z1621 24) 64),Z5423,(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨Z2554,(R (R Z7191 u16 16) u80 80),Z2554,Z2554⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4915,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5771,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2700,(R (R Z7445 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4068,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1353,Z5116,Z1353,Z1353⟩,⟨(R Z2167 u108 108),Z6842,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z634,Z4286,Z634,Z634⟩,⟨Z1524,Z5304,Z1524,Z1524⟩,⟨Z2389,(R (R Z7020 u44 44) u108 108),Z2389,Z2389⟩,Z3202⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4512,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1734 u38 38),Z5471,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2578,Z7242,Z2578,Z2578⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1109 24),Z4986,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1995 101),Z5841,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2771,(R (R Z7465 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z488,Z4130,Z488,Z488⟩,⟨(R u27 Z1396 27),Z5150,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,Z6901,Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z678,Z4344,Z678,Z678⟩,⟨Z1542,Z5355,Z1542,Z1542⟩,⟨Z2424,(R (R Z7076 u16 16) u80 80),Z2424,Z2424⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z918,Z4560,Z918,Z918⟩,⟨Z1800,Z5535,Z1800,Z1800⟩,⟨Z2594,(R (R Z7275 u44 44) u108 108),Z2594,Z2594⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z971 91),Z4650,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1848,Z5684,Z1848,Z1848⟩,⟨Z2649,Z7353,Z2649,Z2649⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3821,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1156 24),Z5065,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u57 Z2070 57),Z6760,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2834 120),Z7523,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4182,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨Z2330,(R (R Z6941 u16 16) u80 80),Z2330,Z2330⟩,⟨(R u57 Z3117 57),(R (R Z7797 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z718 u80 80),Z4410,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1580 91),Z5397,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z7158,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,Z4700,Z1029,Z1029⟩,⟨(R u37 Z1883 37),Z5736,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2679 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3864,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5089,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R Z2141 u44 44),Z6796,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R Z7550 u44 44) u108 108),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4232,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1506,Z5253,Z1506,Z1506⟩,⟨Z2367,Z6999,Z2367,Z2367⟩,(R u64 Z3169 64)⟩,⟨⟨Z768,Z4472,Z768,Z768⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5436,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2561,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z2561,Z2561⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4924,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u37 Z1961 37),Z5776,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2712 37),(R (R Z7449 u16 16) u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1358 u89 89),Z5125,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2181,Z6852,Z2181,Z2181⟩,⟨(R u57 Z2948 57),Z7733,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4296,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1529,Z5321,Z1529,Z1529⟩,⟨Z2401,(R (R Z7038 u16 16) u80 80),Z2401,Z2401⟩,(R Z3206 u128 128)⟩,⟨⟨Z896,Z4526,Z896,Z896⟩,⟨(R Z1759 u102 102),Z5481,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2582,Z7251,Z2582,Z2582⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z4999,Z1114,Z1114⟩,⟨(R u101 Z1999 101),Z5851,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2780 120),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z495,Z4140,Z495,Z495⟩,⟨(R u27 Z1400 27),Z5155,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),Z6908,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),Z7757,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z688,Z4358,Z688,Z688⟩,⟨Z1546,Z5363,Z1546,Z1546⟩,⟨Z2430,(R (R Z7080 u16 16) u80 80),Z2430,Z2430⟩,(R u64 Z3268 64)⟩,⟨⟨Z924,Z4580,Z924,Z924⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,⟨(R Z2616 u59 59),Z7281,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z4600,Z931,Z931⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨Z2626,(R (R Z7299 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z162 u8 8),Z3792,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,Z5020,Z1141,Z1141⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6716 u16 16) u80 80),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2790 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z500,Z4152,Z500,Z500⟩,⟨(R u91 Z1421 91),Z5172,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2304 101),(R (R Z6917 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u64 Z3070 64),(R (R Z7776 u44 44) u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4376,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1551,Z5372,Z1551,Z1551⟩,⟨Z2435,Z7124,Z2435,Z2435⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3604,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z4666,Z985,Z985⟩,⟨Z1857,Z5710,Z1857,Z1857⟩,⟨Z2657,(R (R Z7378 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3833,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5074,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z6775,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2845,Z7531,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z548 91),Z4194,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5206,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2342,(R (R Z6952 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u121 Z3138 121),Z7812,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4428,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1591 91),Z5403,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2529 121),Z7177,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1038 u88 88),Z4726,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1896 101),Z5750,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2686 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u72 Z383 72),Z3877,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1330 u25 25),Z5096,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2160,(R (R Z6832 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u57 Z2926 57),Z7693,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4260,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1512,Z5285,Z1512,Z1512⟩,⟨(R Z2377 u102 102),Z7007,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3175⟩,⟨⟨(R Z774 u80 80),Z4490,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5451,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2567,(R (R Z7200 u16 16) u80 80),Z2567,Z2567⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1102 21),Z4942,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1972 37),Z5788,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2732 101),(R (R Z7455 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z471,Z4104,Z471,Z471⟩,⟨(R u91 Z1381 91),Z5135,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2211,(R (R Z6863 u44 44) u108 108),Z2211,Z2211⟩,⟨(R u57 Z2953 57),Z7738,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z666,Z4320,Z666,Z666⟩,⟨Z1534,Z5333,Z1534,Z1534⟩,⟨Z2414,Z7058,Z2414,Z2414⟩,(R u64 Z3219 64)⟩,⟨⟨Z906,Z4542,Z906,Z906⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨Z2587,Z7259,Z2587,Z2587⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,Z4616,Z935,Z935⟩,⟨Z1830,Z5636,Z1830,Z1830⟩,⟨Z2639,(R (R Z7304 u16 16) u80 80),Z2639,Z2639⟩⟩,⟨⟨(R Z167 u8 8),Z3811,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5040,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u120 (R u72 Z2047 72) 120),Z6742,(R u120 (R u72 Z2047 72) 120),(R u120 (R u72 Z2047 72) 120)⟩,⟨(R Z2804 u102 102),(R (R Z7483 u16 16) u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z507,Z4162,Z507,Z507⟩,⟨(R u91 Z1425 91),Z5177,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),(R (R Z6932 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R Z7780 u44 44) u108 108),(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z705,Z4388,Z705,Z705⟩,⟨(R u27 Z1559 27),Z5377,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u64 Z2449 64),Z7132,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1002 24),Z4676,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1867,Z5718,Z1867,Z1867⟩,⟨Z2667,Z7386,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z287 72),Z3841,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1199 u88 88),Z5079,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2117,(R (R Z6784 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u120 Z2886 120),(R (R Z7539 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4204,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5221,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2351 u38 38),Z6986,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3149 121),(R (R Z7823 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z745 u16 16),Z4444,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1598 91),Z5416,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2547,Z7182,Z2547,Z2547⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3692,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4908,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1901 101),Z5759,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2692 120),(R (R Z7440 u16 16) u80 80),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3888,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1350,Z5103,Z1350,Z1350⟩,⟨(R Z2164 u108 108),Z6839,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,Z4276,Z621,Z621⟩,⟨Z1516,Z5296,Z1516,Z1516⟩,⟨Z2382,(R (R Z7017 u44 44) u108 108),Z2382,Z2382⟩,Z3193⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4504,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5462,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2573,(R (R Z7208 u44 44) u108 108),Z2573,Z2573⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1106 24),Z4965,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1986 101),Z5805,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2748 u85 85),(R (R Z7459 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z480,Z4122,Z480,Z480⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5146,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6869,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2973 121),(R (R Z7749 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z4332,Z671,Z671⟩,⟨Z1539,Z5346,Z1539,Z1539⟩,⟨Z2418,(R (R Z7072 u16 16) u80 80),Z2418,Z2418⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z913,Z4550,Z913,Z913⟩,⟨Z1787,Z5516,Z1787,Z1787⟩,⟨Z2591,Z7266,Z2591,Z2591⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3578,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z954 27),Z4640,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1839 u44 44),Z5662,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2645 u123 123),Z7343,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u72 Z186 72),Z3817,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5060,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u120 (R u72 Z2057 72) 120),Z6756,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R Z2830 u56 56),Z7513,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z511,Z4172,Z511,Z511⟩,⟨(R u91 Z1429 91),Z5184,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),(R (R Z6938 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),Z7789,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z715,Z4398,Z715,Z715⟩,⟨(R u27 Z1570 27),Z5383,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z7152 u44 44) u108 108),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1013,Z4688,Z1013,Z1013⟩,⟨(R u37 Z1879 37),Z5730,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2676,(R (R Z7403 u16 16) u80 80),Z2676,Z2676⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3861,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1212 24),Z5085,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2138 u44 44),(R (R Z6789 u16 16) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R Z7547 u44 44) u108 108),(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4216,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1503,Z5242,Z1503,Z1503⟩,⟨Z2356,Z6995,Z2356,Z2356⟩,⟨(R u64 Z3160 64),(R (R Z7830 u44 44) u108 108),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z764,Z4464,Z764,Z764⟩,⟨(R (R Z1653 u80 80) u88 88),Z5424,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2557,(R (R Z7192 u16 16) u80 80),Z2557,Z2557⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4918,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1958,Z5772,Z1958,Z1958⟩,⟨(R u37 Z2703 37),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z411 1),Z4072,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1355 u89 89),Z5120,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2168,Z6844,Z2168,Z2168⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7716 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z640 u5 5),Z4288,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1526,Z5314,Z1526,Z1526⟩,⟨Z2392,Z7025,Z2392,Z2392⟩,Z3203⟩,⟨⟨Z883,Z4516,Z883,Z883⟩,⟨(R Z1735 u38 38),Z5472,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2579,Z7244,Z2579,Z2579⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1110 24),Z4988,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1996 101),Z5842,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z489,Z4132,Z489,Z489⟩,⟨(R u27 Z1397 27),Z5151,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),(R (R Z6902 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),Z7754,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z679,Z4346,Z679,Z679⟩,⟨Z1543,Z5356,Z1543,Z1543⟩,⟨Z2427,(R (R Z7077 u16 16) u80 80),Z2427,Z2427⟩,(R Z3263 u123 123)⟩,⟨⟨Z920,Z4564,Z920,Z920⟩,⟨Z1812,Z5544,Z1812,Z1812⟩,⟨Z2598,Z7278,Z2598,Z2598⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z973 91),Z4652,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1850,Z5688,Z1850,Z1850⟩,⟨Z2650,Z7354,Z2650,Z2650⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1158 24),Z5066,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u57 Z2076 57),Z6765,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2837 120),(R (R Z7524 u44 44) u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4184,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1455 21),Z5195,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2332,(R (R Z6942 u16 16) u80 80),Z2332,Z2332⟩,⟨(R u57 Z3118 57),(R (R Z7798 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z719 u80 80),Z4412,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1584 91),Z5398,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z7159,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,Z4704,Z1030,Z1030⟩,⟨(R u37 Z1885 37),Z5737,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2680 120),(R (R Z7407 u16 16) u80 80),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u72 Z334 72),Z3866,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5090,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R Z2143 u44 44),(R (R Z6799 u44 44) u108 108),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z7552,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨Z593,Z4244,Z593,Z593⟩,⟨Z1507,Z5255,Z1507,Z1507⟩,⟨Z2368,Z7001,Z2368,Z2368⟩,(R u64 Z3170 64)⟩,⟨⟨Z770,Z4476,Z770,Z770⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5440,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2562,(R (R Z7196 u16 16) u80 80),Z2562,Z2562⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4925,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u37 Z1962 37),Z5778,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2714 37),(R (R Z7450 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z443 65),Z4084,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1374 27),Z5127,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6856 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2949 57),(R (R Z7734 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z647,Z4304,Z647,Z647⟩,⟨Z1530,Z5324,Z1530,Z1530⟩,⟨Z2403,Z7043,Z2403,Z2403⟩,(R Z3207 u128 128)⟩,⟨⟨Z898,Z4528,Z898,Z898⟩,⟨(R Z1760 u102 102),Z5487,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2583,Z7253,Z2583,Z2583⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3783,Z139,Z139⟩,⟨Z1115,Z5000,Z1115,Z1115⟩,⟨(R u101 Z2000 101),Z5852,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2781 120),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z496,Z4142,Z496,Z496⟩,⟨(R u27 Z1401 27),Z5159,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2287 37),(R (R Z6910 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2981 121),Z7759,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z689,Z4360,Z689,Z689⟩,⟨Z1547,Z5366,Z1547,Z1547⟩,⟨Z2431,(R (R Z7088 u44 44) u108 108),Z2431,Z2431⟩,(R u64 Z3270 64)⟩,⟨⟨Z925,Z4584,Z925,Z925⟩,⟨Z1817,Z5590,Z1817,Z1817⟩,⟨(R Z2618 u59 59),Z7283,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,Z4604,Z932,Z932⟩,⟨Z1824,Z5606,Z1824,Z1824⟩,⟨Z2627,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z2627,Z2627⟩⟩,⟨⟨(R Z163 u8 8),Z3794,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5036,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6733 u16 16) u80 80),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2792 120),(R (R Z7479 u16 16) u80 80),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z501,Z4154,Z501,Z501⟩,⟨(R u91 Z1422 91),Z5173,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),Z6921,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7777 u44 44) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z702,Z4378,Z702,Z702⟩,⟨Z1552,Z5374,Z1552,Z1552⟩,⟨Z2437,Z7129,Z2437,Z2437⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z4668,Z989,Z989⟩,⟨Z1860,Z5714,Z1860,Z1860⟩,⟨Z2661,(R (R Z7379 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3835,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5076,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R (R Z6779 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2847,(R (R Z7532 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z550 91),Z4196,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5208,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2345,Z6956,Z2345,Z2345⟩,⟨(R u121 Z3142 121),(R (R Z7818 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,Z4432,Z724,Z724⟩,⟨(R u91 Z1592 91),Z5405,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2532 121),Z7178,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u88 88),Z4728,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1897 101),Z5751,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2688,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u72 Z386 72),Z3879,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1331 u25 25),Z5099,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2161,Z6833,Z2161,Z2161⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7695,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4264,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1513,Z5292,Z1513,Z1513⟩,⟨(R Z2379 u102 102),(R (R Z7009 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3178⟩,⟨⟨(R Z775 u80 80),Z4492,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5452,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2568,Z7204,Z2568,Z2568⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1103 21),Z4945,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1973 37),Z5796,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2734 101),(R (R Z7456 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z472,Z4112,Z472,Z472⟩,⟨(R u91 Z1387 91),Z5136,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2214,(R (R Z6864 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u57 Z2954 57),(R (R Z7741 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z668,Z4324,Z668,Z668⟩,⟨Z1535,Z5341,Z1535,Z1535⟩,⟨Z2415,Z7066,Z2415,Z2415⟩,(R Z3237 u59 59)⟩,⟨⟨Z907,Z4544,Z907,Z907⟩,⟨Z1771,Z5506,Z1771,Z1771⟩,⟨Z2588,Z7261,Z2588,Z2588⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,Z4620,Z936,Z936⟩,⟨Z1831,Z5644,Z1831,Z1831⟩,⟨(R Z2641 u123 123),(R (R Z7305 u16 16) u80 80),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u72 Z172 72),Z3813,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1147 u88 88),Z5041,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2054 120),Z6744,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨Z2806,(R (R Z7484 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨Z508,Z4164,Z508,Z508⟩,⟨(R u91 Z1426 91),Z5178,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2316 101),(R (R Z6935 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3102 u108 108) u123 123),Z7783,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z706,Z4392,Z706,Z706⟩,⟨(R u27 Z1564 27),Z5379,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,Z7133,Z2463,Z2463⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,Z4682,Z1005,Z1005⟩,⟨(R Z1869 u108 108),Z5723,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2670 u56 56),(R (R Z7400 u16 16) u80 80),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),Z3854,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1202 24),Z5081,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2126,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z2126,Z2126⟩,⟨(R u120 Z2888 120),Z7540,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4206,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z5235,Z1500,Z1500⟩,⟨(R Z2353 u38 38),Z6990,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7824 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4448,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1603,Z5417,Z1603,Z1603⟩,⟨Z2548,Z7184,Z2548,Z2548⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4909,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1902 101),Z5760,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2693,(R (R Z7442 u16 16) u80 80),Z2693,Z2693⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4052,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1351,Z5113,Z1351,Z1351⟩,⟨(R Z2165 u108 108),Z6840,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z628,Z4280,Z628,Z628⟩,⟨Z1518,Z5297,Z1518,Z1518⟩,⟨Z2385,(R (R Z7018 u44 44) u108 108),Z2385,Z2385⟩,Z3194⟩,⟨⟨(R u65 Z859 65),Z4506,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,Z5463,Z1712,Z1712⟩,⟨Z2574,Z7209,Z2574,Z2574⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),Z4979,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1987 101),Z5816,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2753,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z484,Z4124,Z484,Z484⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨(R (R Z2221 u108 108) u123 123),Z6870,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2974 121),(R (R Z7750 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z676,Z4336,Z676,Z676⟩,⟨Z1540,Z5347,Z1540,Z1540⟩,⟨Z2420,(R (R Z7073 u16 16) u80 80),Z2420,Z2420⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z914,Z4552,Z914,Z914⟩,⟨Z1788,Z5527,Z1788,Z1788⟩,⟨Z2592,(R (R Z7272 u44 44) u108 108),Z2592,Z2592⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z4644,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1845,Z5671,Z1845,Z1845⟩,⟨(R Z2646 u123 123),Z7344,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z191,Z3818,Z191,Z191⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5061,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2064,(R (R Z6757 u44 44) u108 108),Z2064,Z2064⟩,⟨(R Z2831 u56 56),Z7516,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z512,Z4178,Z512,Z512⟩,⟨(R u91 Z1430 91),Z5190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2325,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z2325,Z2325⟩,⟨(R u57 Z3111 57),Z7791,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z716,Z4400,Z716,Z716⟩,⟨(R u27 Z1571 27),Z5388,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7154 u44 44) u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3337⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z1018,Z4690,Z1018,Z1018⟩,⟨(R u37 Z1880 37),Z5732,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2677,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3862,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5086,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R Z2139 u44 44),(R (R Z6790 u16 16) u80 80),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u120 (R Z2908 u88 88) 120),(R (R Z7548 u44 44) u108 108),(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4220,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1504,Z5244,Z1504,Z1504⟩,⟨Z2361,Z6997,Z2361,Z2361⟩,⟨Z3166,Z7833,Z3166,Z3166⟩⟩,⟨⟨Z765,Z4468,Z765,Z765⟩,⟨(R (R Z1654 u88 88) u128 128),Z5431,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2558,(R (R Z7193 u16 16) u80 80),Z2558,Z2558⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z4919,Z1095,Z1095⟩,⟨(R u37 Z1959 37),Z5773,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2708 37),(R (R Z7447 u16 16) u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z434 65),Z4074,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u89 89),Z5122,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2169 u108 108),Z6848,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2946,Z7719,Z2946,Z2946⟩⟩,⟨⟨(R Z642 u5 5),Z4290,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1527,Z5317,Z1527,Z1527⟩,⟨Z2394,Z7027,Z2394,Z2394⟩,Z3204⟩,⟨⟨Z892,Z4520,Z892,Z892⟩,⟨(R Z1737 u38 38),Z5474,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2580,Z7248,Z2580,Z2580⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3775,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1111 24),Z4995,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1997 101),Z5844,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,⟨(R u27 Z1398 27),Z5152,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2281 37),Z6906,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),Z7755,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z680,Z4348,Z680,Z680⟩,⟨Z1544,Z5358,Z1544,Z1544⟩,⟨Z2428,(R (R Z7078 u16 16) u80 80),Z2428,Z2428⟩,(R u64 Z3265 64)⟩,⟨⟨Z921,Z4568,Z921,Z921⟩,⟨Z1813,Z5550,Z1813,Z1813⟩,⟨Z2600,Z7279,Z2600,Z2600⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z977 91),Z4656,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1851,Z5691,Z1851,Z1851⟩,⟨Z2651,(R (R Z7355 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u21 Z1164 21),Z5067,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),(R (R Z6772 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2839 120),Z7525,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4186,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1470 u25 25),Z5196,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2335,(R (R Z6943 u16 16) u80 80),Z2335,Z2335⟩,⟨(R u121 Z3132 121),(R (R Z7799 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4416,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1585 91),Z5400,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),Z7163,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,Z4708,Z1031,Z1031⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5741,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2682,(R (R Z7408 u16 16) u80 80),Z2682,Z2682⟩⟩,⟨⟨(R u72 Z335 72),Z3868,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1307,Z5091,Z1307,Z1307⟩,⟨Z2148,Z6800,Z2148,Z2148⟩,⟨(R u57 Z2915 57),Z7688,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z605,Z4248,Z605,Z605⟩,⟨Z1509,Z5256,Z1509,Z1509⟩,⟨Z2371,(R (R Z7002 u44 44) u108 108),Z2371,Z2371⟩,(R u64 Z3172 64)⟩,⟨⟨(R Z771 u80 80),Z4480,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5441,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2563,(R (R Z7197 u16 16) u80 80),Z2563,Z2563⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4930,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u37 Z1969 37),Z5780,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7451 u16 16) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5131,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6857,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z2950 57),Z7735,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z648,Z4308,Z648,Z648⟩,⟨Z1531,Z5325,Z1531,Z1531⟩,⟨Z2404,(R (R Z7046 u44 44) u108 108),Z2404,Z2404⟩,(R Z3208 u128 128)⟩,⟨⟨Z901,Z4530,Z901,Z901⟩,⟨(R Z1761 u102 102),Z5488,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2584,Z7254,Z2584,Z2584⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,⟨Z1138,Z5005,Z1138,Z1138⟩,⟨Z2011,Z5854,Z2011,Z2011⟩,⟨(R u120 Z2783 120),(R (R Z7474 u16 16) u80 80),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z497,Z4144,Z497,Z497⟩,⟨(R u27 Z1402 27),Z5163,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2290 37),Z6911,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2982 121),(R (R Z7769 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z690,Z4364,Z690,Z690⟩,⟨Z1548,Z5367,Z1548,Z1548⟩,⟨Z2432,Z7118,Z2432,Z2432⟩,(R u64 Z3271 64)⟩,⟨⟨Z927,Z4588,Z927,Z927⟩,⟨Z1818,Z5591,Z1818,Z1818⟩,⟨(R Z2619 u59 59),(R (R Z7293 u16 16) u80 80),(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31633 ok31633)
