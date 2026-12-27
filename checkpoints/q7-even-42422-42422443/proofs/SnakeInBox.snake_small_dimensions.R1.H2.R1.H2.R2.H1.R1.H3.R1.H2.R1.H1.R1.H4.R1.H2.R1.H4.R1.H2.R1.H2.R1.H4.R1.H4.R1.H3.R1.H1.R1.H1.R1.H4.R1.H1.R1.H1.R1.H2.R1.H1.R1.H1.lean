import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s13640 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288702989) (lf 70925010329693) (lf 3473785)) (node (lf 113261375897743) (lf 1515687) (lf 140203773452463) (lf 954870335869190202)) (node (lf 981871590655615122) (lf 8657575985) (lf 9445872513900345131228) (lf 122054918258696)) (node (lf 88521357631641) (lf 15101255833) (lf 3522841) (lf 8191345248612301635616))) (node (node (lf 2483101701) (lf 130303739076749) (lf 6913040483) (lf 13087752250)) (node (lf 83418980840616371656237074) (lf 16711622837) (lf 137455329886418) (lf 1135023667417153620)) (node (lf 51129505521685) (lf 179226167279622) (lf 70927023841345) (lf 6493974566855176880140)) (node (lf 29140078370853) (lf 6376104027) (lf 3359031) (lf 1802332))) (node (node (lf 11208302727) (lf 16040583343) (lf 1099008066820260004) (lf 878300893853155356)) (node (lf 14429659287) (lf 3959857181) (lf 16443547829) (lf 139654084452478)) (node (lf 121506840682637) (lf 1925315) (lf 141304224686305) (lf 84672327663636)) (node (lf 6912532515) (lf 68725987057749) (lf 3211601) (lf 6912532515))) (node (node (lf 1155085) (lf 132503030833321) (lf 2056427) (lf 1008913530458210348)) (node (lf 10268893321) (lf 8523341883) (lf 16980599003) (lf 1080980469002698776)) (node (lf 88521357582479) (lf 6107603027) (lf 3227913) (lf 130851816718356)) (node (lf 101716705222793) (lf 53332690034719) (lf 3391845) (lf 101716705222793)))) (node (node (node (lf 1204357) (lf 7315234853) (lf 8657838173) (lf 3219847)) (node (lf 5570207763) (lf 1515577) (lf 141303419347121) (lf 1135014320964337722)) (node (lf 1286173) (lf 106115691323553) (lf 1139548161054703836) (lf 140746616209416)) (node (lf 8265006124671624773784) (lf 15101239497) (lf 3277083) (lf 1343524))) (node (node (lf 9463472261) (lf 61026184060943) (lf 15772459235) (lf 14362894422)) (node (lf 117108525703317) (lf 12416524441) (lf 8121131093) (lf 1035951072684589152)) (node (lf 1946329101) (lf 598025) (lf 70926889590881) (lf 120955675049996)) (node (lf 125906229436579) (lf 6107586587) (lf 3391803) (lf 140752387571806))) (node (node (lf 9740205143286557491204) (lf 1450033) (lf 15973802210) (lf 1008913529384468508)) (node (lf 14429708439) (lf 4362510381) (lf 206716776947828) (lf 123155503644696)) (node (lf 1302559) (lf 14832738445) (lf 141303419248833) (lf 8781343814799604269076)) (node (lf 15503581351) (lf 12839492372788973043740) (lf 3359063) (lf 15503581351))) (node (node (lf 9887652997285959254020) (lf 3557072917) (lf 1639378441399468076) (lf 1135014320024813612)) (node (lf 10268876937) (lf 12953575611) (lf 2072701) (lf 7822284277342989189172)) (node (lf 122608365609119) (lf 1531287651155091538) (lf 3244301) (lf 8117288053041151606810)) (node (lf 828759099802157192) (lf 69825364418591) (lf 3506535) (lf 828759099802157192)))) (node (node (node (lf 1335431) (lf 11879686285) (lf 15101321437) (lf 3408255)) (node (lf 14161191059) (lf 4362543129) (lf 1153054011731837104) (lf 1008913531800387648)) (node (lf 15944730714125) (lf 141300197630113) (lf 14093889002893577404478) (lf 130851011411976)) (node (lf 1306097770557636643) (lf 14295834777) (lf 3375401) (lf 122057602613296))) (node (node (lf 11074117765) (lf 12819243183) (lf 64328745918501) (lf 1966275)) (node (lf 7822230220957885309074) (lf 1414197357364863002) (lf 16980582645) (lf 1144037463741677664)) (node (lf 88521223397525) (lf 1695949) (lf 141304359002361) (lf 90169483231246)) (node (lf 125906229436549) (lf 16846135515) (lf 3522881) (lf 140752387571806))) (node (node (lf 900803497552822404) (lf 1369121227842879528) (lf 7449976939) (lf 878296496611885096)) (node (lf 13745439023113) (lf 8389140509) (lf 17249018041) (lf 109962437656616)) (node (lf 34636831121423) (lf 16040714383) (lf 3162371) (lf 6493992585651732906004)) (node (lf 26940786647049) (lf 139103053717661) (lf 3539287) (lf 26940786647049))) (node (node (lf 112161730035853) (lf 134152768102564) (lf 9298240007368016167116) (lf 878307492533633076)) (node (lf 12416393353) (lf 12819325103) (lf 8389501021) (lf 81372987424776)) (node (lf 8191210140627843104918) (lf 14832803989) (lf 3162383) (lf 1261594)) (node (lf 128654538801314) (lf 9371954918371161194702) (lf 3285391) (lf 128654538801314)))) (node (node (node (lf 1597603) (lf 15906218125) (lf 15101321377) (lf 13087604776)) (node (lf 46731190542357) (lf 8120639513) (lf 1666398940121808978) (lf 1116999922857476160)) (node (lf 51129237069837) (lf 1153027619828400288) (lf 1153061709118423230) (lf 81373255860236)) (node (lf 1351717) (lf 16711753881) (lf 3309873) (lf 122057602613296))) (node (node (lf 1543626759) (lf 131403519221903) (lf 134706081079461) (lf 878287699444989976)) (node (lf 2080579607) (lf 4362559541) (lf 16980549861) (lf 1117019164512288870)) (node (lf 121506572230805) (lf 1695939) (lf 141304358904033) (lf 129751902421006)) (node (lf 8412526040113556504708) (lf 14698569883) (lf 3162443) (lf 8412526040113556504708))) (node (node (lf 900812294652502148) (lf 106114751783085) (lf 16846266603) (lf 1116999921246863400)) (node (lf 10330428900450345598984) (lf 11658630516849915559964) (lf 8389615707) (lf 136354475212896)) (node (lf 86441664369572614550798358) (lf 2752584) (lf 3547567) (lf 96766955749396)) (node (lf 92919941079177) (lf 9298167940976811278492) (lf 3211615) (lf 92919941079177))) (node (node (lf 1215997189164187654) (lf 466967) (lf 1957999) (lf 1116999922052169780)) (node (lf 85232590957988797898440714) (lf 17114325167) (lf 141304224719085) (lf 90169080578056)) (node (lf 53328528793629) (lf 14967038163) (lf 3326223) (lf 90170691190816)) (node (lf 1417261) (lf 9371954918370892693662) (lf 3375481) (lf 1417261))))) (node (node (node (node (lf 155653) (lf 7315267629) (lf 53332690051105) (lf 3506553)) (node (lf 927837191354310790) (lf 1515671) (lf 8855513644349823500462) (lf 963877535123947578)) (node (lf 981886983952629915) (lf 8657575969) (lf 1153060609606975724) (lf 1114120)) (node (lf 123708011454621) (lf 16711868617) (lf 3162395) (lf 120957017227296))) (node (node (lf 1409392645) (lf 1062946280693858444) (lf 7181492323) (lf 13087801408)) (node (lf 83418980840616371454885892) (lf 12953526441) (lf 2007157) (lf 1144030866671910996)) (node (lf 2214830093) (lf 179227241021446) (lf 70927023808609) (lf 8117288045344570212364)) (node (lf 55528357437477) (lf 6241869907) (lf 3424567) (lf 129757136912476))) (node (node (lf 10134610055) (lf 16040452239) (lf 134156258156708) (lf 878304192388087836)) (node (lf 10671546515) (lf 8389091381) (lf 16443416757) (lf 1135043458626453624)) (node (lf 121506572181645) (lf 1925339) (lf 141304224686273) (lf 8117261028144852451348)) (node (lf 6912598055) (lf 53332555767837) (lf 3244369) (lf 6912598055))) (node (node (lf 1206980094170578948) (lf 132504104607917) (lf 1941613) (lf 1026927928967725100)) (node (lf 88520954912905) (lf 4228243487) (lf 16980598971) (lf 7084324429206577840156)) (node (lf 122606352326807) (lf 6107619411) (lf 3326217) (lf 120956211920916)) (node (lf 828759099802173604) (lf 69825498701911) (lf 3457381) (lf 828759099802173604)))) (node (node (node (lf 1335429) (lf 59926403915789) (lf 6510321697) (lf 3416479)) (node (lf 1812127763) (lf 4362543157) (lf 140753663541484) (lf 1144021520219095098)) (node (lf 18143888236565) (lf 106115288670369) (lf 1153060609204256988) (lf 122054918258696)) (node (lf 1008911880453079192) (lf 16711950549) (lf 3440927) (lf 129753378816036))) (node (node (lf 10000343173) (lf 61026049777679) (lf 8634112179769926238370) (lf 15033983072)) (node (lf 117110136348821) (lf 16711622825) (lf 8121131061) (lf 131956429316192)) (node (lf 51129237020685) (lf 1646728) (lf 70926889590849) (lf 81373390077966)) (node (lf 99517413531813) (lf 104576584825608357357961242) (lf 3440955) (lf 1933420))) (node (node (lf 9740205152082650513412) (lf 26941189365801) (lf 15503999142) (lf 1116999920441557020)) (node (lf 14429642887) (lf 4362510365) (lf 1693423836756607032) (lf 98966515908636)) (node (lf 18144022454287) (lf 15906480269) (lf 9482770506747171700928) (lf 87970862596116)) (node (lf 8486285992611741450374) (lf 139103322218709) (lf 3424599) (lf 8486285992611741450374))) (node (node (lf 94568470126724) (lf 11363716797751741415444) (lf 139104396091621) (lf 1144021519279570988)) (node (lf 101715631349897) (lf 12953575599) (lf 70926889492573) (lf 8265006135112823734324)) (node (lf 87421577519247) (lf 14832804051) (lf 3260685) (lf 90170288537626)) (node (lf 12550791341) (lf 12913288357932669026334) (lf 3539303) (lf 12550791341)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 141302345490653) (lf 13087473688)) (node (lf 10403111059) (lf 8120705081) (lf 140753663541424) (lf 1026927930309902400)) (node (lf 1946378261) (lf 869299194036617376) (lf 14093889002893577273406) (lf 5682263784414951669772)) (node (lf 1351843) (lf 16711852185) (lf 3457321) (lf 1441840))) (node (node (lf 11074183301) (lf 11879702671) (lf 1603345246266892386) (lf 16644595832)) (node (lf 7822230218758660702340) (lf 12819325083) (lf 16712114405) (lf 1117018065000661092)) (node (lf 88521223397517) (lf 1679555) (lf 141304359002353) (lf 96766553096206)) (node (lf 6641602578041397330052) (lf 14832853147) (lf 3547567) (lf 130857722298476))) (node (node (lf 900812293645844612) (lf 1369129474381430828) (lf 7315742819) (lf 878307491728326696)) (node (lf 18143619751945) (lf 3557138461) (lf 140754200461496) (lf 98967589650476)) (node (lf 52229017165839) (lf 130856783569038) (lf 3195139) (lf 90169885884436)) (node (lf 31338833158153) (lf 9298167940976811344076) (lf 3490139) (lf 31338833158153))) (node (node (lf 918828892453707908) (lf 134152768102548) (lf 8855504637150434525356) (lf 1008913530995081268)) (node (lf 1269787) (lf 12819325087) (lf 141304224768237) (lf 84671522357256)) (node (lf 8191210140077751713934) (lf 1098999269653364884) (lf 3211535) (lf 129752707727386)) (node (lf 128655344124076) (lf 8265145767599913156766) (lf 3482023) (lf 128655344124076)))) (node (node (node (lf 873787397950718084) (lf 97318390243469) (lf 17248821469) (lf 13087637548)) (node (lf 46732801155093) (lf 12953526453) (lf 2056437) (lf 1135014321366990912)) (node (lf 6241361947) (lf 1728707) (lf 2105473) (lf 5903651734897633214476)) (node (lf 24741763391523) (lf 1117015867253227672) (lf 3391797) (lf 129754184122416))) (node (node (lf 122887) (lf 11745419407) (lf 134156258156770) (lf 878304192119652376)) (node (lf 5838675991) (lf 4362559533) (lf 16980549845) (lf 1135033563021803622)) (node (lf 121506572230797) (lf 1794255) (lf 141304358904001) (lf 140747018862606)) (node (lf 1368103) (lf 16846119067) (lf 3195211) (lf 1368103))) (node (node (lf 106507) (lf 106114751783081) (lf 1941739) (lf 1135014319756378152)) (node (lf 10330428900450345582600) (lf 4362592315) (lf 8523833403) (lf 7084252369413516525592)) (node (lf 88521357615255) (lf 2752608) (lf 3383707) (lf 120956211920916)) (node (lf 97318121824393) (lf 9298154428528259072156) (lf 3318163) (lf 97318121824393))) (node (node (lf 95668115988614) (lf 516119) (lf 61030076833839) (lf 1135014320561684532)) (node (lf 102815008792731) (lf 17114325151) (lf 141304224719069) (lf 96766150443016)) (node (lf 53330676293663) (lf 14967038103) (lf 3195157) (lf 96767761055776)) (node (lf 3288703013) (lf 9371950412022486253726) (lf 3408249) (lf 3288703013))))) (node (node (node (node (lf 9518673074317735018500) (lf 59926672416781) (lf 8657838175) (lf 3539321)) (node (lf 1204243) (lf 1564839) (lf 9372022478413690945710) (lf 1008913531397734458)) (node (lf 981886983818403986) (lf 70922862469153) (lf 1153060609606975708) (lf 129751499767816)) (node (lf 864779649745649816) (lf 14430052505) (lf 3195163) (lf 129753110380576))) (node (node (lf 2483134469) (lf 1433647) (lf 6913024035) (lf 13423370312)) (node (lf 83418980840616371656237060) (lf 12953526425) (lf 8389599349) (lf 1135024766928781398)) (node (lf 51129505521677) (lf 179227241136134) (lf 70927023808577) (lf 87970325725196)) (node (lf 55528894308389) (lf 6241869851) (lf 3473719) (lf 1818718))) (node (node (lf 11208351879) (lf 131403384938639) (lf 1892455) (lf 878307490923020316)) (node (lf 14429642899) (lf 8389091373) (lf 9298276040562678857908) (lf 1144050657881211000)) (node (lf 990879889489084556) (lf 1053962173398220994) (lf 141303956250849) (lf 8191048004439824875540)) (node (lf 11745435815) (lf 12839366271999406669852) (lf 3342673) (lf 11745435815))) (node (node (lf 1206988890263601156) (lf 132504104607913) (lf 1639370194860933164) (lf 1035935128222482476)) (node (lf 10805780629) (lf 8523341871) (lf 17114816699) (lf 7084360458003596869660)) (node (lf 105014166282383) (lf 8043744303020015894674) (lf 3178765) (lf 129752305074196)) (node (lf 792726454291169416) (lf 53332690001951) (lf 3359079) (lf 792726454291169416)))) (node (node (node (lf 1597573) (lf 7315234829) (lf 8657838113) (lf 3359103)) (node (lf 10134659219) (lf 3825639449) (lf 1153054011731837104) (lf 954870336271843392)) (node (lf 18143888236557) (lf 141300197695665) (lf 2089087) (lf 9445732839631948070920)) (node (lf 1008911880453062808) (lf 15101239449) (lf 3457315) (lf 130852890460196))) (node (node (lf 11074084997) (lf 61027123585039) (lf 1876069) (lf 15302418532)) (node (lf 6641530511650192507012) (lf 9150449853405299277976) (lf 7852564565) (lf 1117015865977405536)) (node (lf 6241361941) (lf 876635) (lf 70926889394241) (lf 81373390077966)) (node (lf 125906229469349) (lf 14967087323) (lf 3309885) (lf 1949806))) (node (node (lf 110512261243017) (lf 35737416622125) (lf 130857387704486) (lf 1135014318951071772)) (node (lf 7895918115861830975622) (lf 8389140533) (lf 206716307144760) (lf 109961632350236)) (node (lf 52229017165851) (lf 16040845519) (lf 9482770506747171569856) (lf 8117288049742616723476)) (node (lf 1384489) (lf 123709890928797) (lf 3473751) (lf 1384489))) (node (node (lf 112160656171140) (lf 101716973625493) (lf 132507057823917) (lf 1008913530592428078)) (node (lf 10805780617) (lf 12953575583) (lf 8658067565) (lf 78074452492296)) (node (lf 105014032031887) (lf 121510330785941) (lf 3293453) (lf 96767358402586)) (node (lf 15772016813) (lf 140202833862815) (lf 3195245) (lf 15772016813)))) (node (node (node (lf 1335443) (lf 11611185293) (lf 123710025212065) (lf 13087506460)) (node (lf 1220629) (lf 3825541145) (lf 140753663525040) (lf 1035935129564659776)) (node (lf 51129237069845) (lf 1153027620231119024) (lf 141304358887647) (lf 81373255860236)) (node (lf 1368227) (lf 15101141145) (lf 3178801) (lf 129754184122416))) (node (node (lf 1006706695) (lf 16040468655) (lf 1603345245797105700) (lf 16913031292)) (node (lf 7822230220957683957892) (lf 16845856923) (lf 16712114389) (lf 1135032463510175844)) (node (lf 121506840682651) (lf 1794253) (lf 141304359002337) (lf 96766553096206)) (node (lf 8412490009117514285188) (lf 14967070931) (lf 3162439) (lf 8412490009117514285188))) (node (node (lf 7379454317793297612932) (lf 1369129474381430824) (lf 16040960235) (lf 1008913530189774888)) (node (lf 10330320810210796666888) (lf 8389042221) (lf 2056315) (lf 138550008840236)) (node (lf 52228882915343) (lf 22549364808) (lf 3227907) (lf 8191093040436098662420)) (node (lf 10920724719606218145828) (lf 8265136760400524181660) (lf 3195229) (lf 10920724719606218145828))) (node (node (lf 1171471) (lf 1098979476296204436) (lf 9298240007368015970476) (lf 1026927929504596020)) (node (lf 85231410240267290920763402) (lf 17114325179) (lf 141304224768221) (lf 84671522357256)) (node (lf 1318945) (lf 1761367) (lf 3244303) (lf 129752707727386)) (node (lf 128655344107682) (lf 9371954918371161194654) (lf 3506547) (lf 128655344107682)))) (node (node (node (lf 872488965) (lf 130304007577765) (lf 15101304993) (lf 13087653934)) (node (lf 46732801187861) (lf 12416622761) (lf 2007267) (lf 1144021520621748288)) (node (lf 18143888187405) (lf 1859779) (lf 70927023841401) (lf 84671790792716)) (node (lf 55528088969251) (lf 1117015867118911640) (lf 3424565) (lf 130853695766576))) (node (node (lf 9597689991) (lf 16040452263) (lf 129757741858980) (lf 878307490654584856)) (node (lf 5838725143) (lf 4362559517) (lf 16980549813) (lf 136355549569144)) (node (lf 88521223348365) (lf 1925327) (lf 141304224751857) (lf 140747018862606)) (node (lf 3154452519) (lf 1810525) (lf 3260747) (lf 3154452519))) (node (node (lf 122891) (lf 132503030849705) (lf 1958123) (lf 878297596391964716)) (node (lf 84122774184073) (lf 4362592287) (lf 17114833147) (lf 7084360455804573614104)) (node (lf 88521357615247) (lf 22549364808) (lf 3178761) (lf 1212436)) (node (lf 97318121808009) (lf 9298167940976408625308) (lf 3375457) (lf 97318121808009))) (node (node (lf 113260302033030) (lf 1396149973103722518) (lf 69826438291503) (lf 1144021519816441908)) (node (lf 102815008776339) (lf 1581121) (lf 141304224653533) (lf 96766150443016)) (node (lf 53328528777241) (lf 122060220809366) (lf 3227925) (lf 8707655924293503942688)) (node (lf 26941055082509) (lf 1843297) (lf 3424633) (lf 26941055082509))))) (node (node (node (node (lf 1106053) (lf 3020201997) (lf 6510338081) (lf 3187075)) (node (lf 1812111379) (lf 104465954029718) (lf 141303419363505) (lf 1116999922454822970)) (node (lf 981886983952621714) (lf 96718788228421268019740704) (lf 1153060609606910172) (lf 130851011411976)) (node (lf 1008894837821505688) (lf 16711868569) (lf 3244315) (lf 96768029491236))) (node (node (lf 2483200005) (lf 26941189316623) (lf 15504023779) (lf 14228676692)) (node (lf 99516339658901) (lf 16711688377) (lf 8121131109) (lf 1026943873429831776)) (node (lf 6241394717) (lf 1646665) (lf 70927023611969) (lf 1146892)) (node (lf 55528894341157) (lf 6376087579) (lf 3522871) (lf 129757271130206))) (node (node (lf 1122313) (lf 8781505959783715618958) (lf 1612349146651181094) (lf 954870333855924252)) (node (lf 10671546503) (lf 8389091357) (lf 2039929) (lf 1144052856904466556)) (node (lf 990879889489035404) (lf 15906611405) (lf 141303956250817) (lf 84672327663636)) (node (lf 15503532199) (lf 12839492374438441861148) (lf 3490133) (lf 15503532199))) (node (node (lf 1206988891270258698) (lf 1080969475564880040) (lf 1639378441399517228) (lf 1116999921515298860)) (node (lf 101715094446217) (lf 8523341855) (lf 16846119099) (lf 7822284264148849655836)) (node (lf 122606352326799) (lf 1744981) (lf 3195149) (lf 130851816718356)) (node (lf 828759099802173576) (lf 69825498701855) (lf 3457383) (lf 828759099802173576)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 12987084341976450695200) (lf 3383707)) (node (lf 10403094675) (lf 8120639541) (lf 132507124990128) (lf 963877535526600768)) (node (lf 2214830107) (lf 141300197695649) (lf 70927023726687) (lf 129751499767816)) (node (lf 1335331) (lf 16711852233) (lf 3522851) (lf 120958090969136))) (node (node (lf 10000375941) (lf 11879702695) (lf 59930162520101) (lf 15436636262)) (node (lf 7822122132367603810436) (lf 1531963) (lf 7852433461) (lf 1135030264486920288)) (node (lf 6241361933) (lf 181426532859914) (lf 70926620958785) (lf 84671925010446)) (node (lf 125906229502117) (lf 14832853203) (lf 3350935) (lf 2097280))) (node (node (lf 756688309476966532) (lf 35737416622121) (lf 1925227) (lf 1144021518205829148)) (node (lf 1253401) (lf 8389140525) (lf 206716776947768) (lf 138548935098396)) (node (lf 18144022421519) (lf 14966972559) (lf 9482770504547611443392) (lf 87970862596116)) (node (lf 31339370061861) (lf 139103322218653) (lf 3490135) (lf 31339370061861))) (node (node (lf 112161729912964) (lf 101167217803412) (lf 139104396091565) (lf 878304193998700596)) (node (lf 12416458905) (lf 17114341567) (lf 8658067549) (lf 81372987424776)) (node (lf 122606218076303) (lf 16443482325) (lf 3326221) (lf 96767358402586)) (node (lf 102266259734690) (lf 140202699579551) (lf 3309933) (lf 102266259734690)))) (node (node (node (lf 1597587) (lf 15906218149) (lf 17248821471) (lf 13087522846)) (node (lf 29139004497941) (lf 8120639529) (lf 811091) (lf 131954483134528)) (node (lf 1946378253) (lf 1153027620231053472) (lf 1153061709118554302) (lf 8117234002149041668108)) (node (lf 1859747) (lf 16711950489) (lf 3211569) (lf 130853695766576))) (node (node (lf 73735) (lf 105015240155279) (lf 130307497681061) (lf 17047249022)) (node (lf 7822230220957885309060) (lf 137451705688218) (lf 16712114357) (lf 1144039662764933220)) (node (lf 86322065875085) (lf 1925325) (lf 141304358969585) (lf 1163278)) (node (lf 8412526037914533249156) (lf 14967070875) (lf 3227975) (lf 8412526037914533249156))) (node (node (lf 900812294652502150) (lf 1369129474381414440) (lf 15906726115) (lf 131954482937896)) (node (lf 10330428896601853558792) (lf 8389042205) (lf 8523849851) (lf 138550545711156)) (node (lf 52228882882575) (lf 22549364808) (lf 3514795) (lf 96766955749396)) (node (lf 10920724719606218145800) (lf 9298167940976811344028) (lf 3277149) (lf 10920724719606218145800))) (node (node (lf 1215988393071165446) (lf 134152566636692) (lf 9298226494919463764140) (lf 131954483036212)) (node (lf 85232590831888008332066826) (lf 12819226783) (lf 139105067180253) (lf 87970057289736)) (node (lf 18144022470681) (lf 1540282755446358038) (lf 3293455) (lf 90170691190816)) (node (lf 128655344124066) (lf 9371954918371161129118) (lf 3252619) (lf 128655344124066)))) (node (node (node (lf 1409359877) (lf 130304007577741) (lf 17248821409) (lf 13087703092)) (node (lf 83418980732527781374738436) (lf 12416622745) (lf 2056419) (lf 1135017070347386952)) (node (lf 2214830101) (lf 6912925769) (lf 70927023841377) (lf 8117261023746805940236)) (node (lf 55528894275619) (lf 1794139) (lf 3473717) (lf 140749300564016))) (node (node (lf 10134560903) (lf 12819226767) (lf 134155788370084) (lf 1135014318682636312)) (node (lf 10671562903) (lf 8389140539) (lf 16443547861) (lf 138554572824700)) (node (lf 121506840682645) (lf 1794243) (lf 141304224751809) (lf 6493947549655459119124)) (node (lf 6912548903) (lf 68725987057755) (lf 3178833) (lf 6912548903))) (node (node (lf 221195) (lf 132504104607919) (lf 1925347) (lf 878307491996762156)) (node (lf 88520954929289) (lf 8523358271) (lf 16980599019) (lf 7822284261949826400280)) (node (lf 122606352326811) (lf 5839167571) (lf 3211529) (lf 129752305074196)) (node (lf 101716168319113) (lf 1826911) (lf 3514795) (lf 101716168319113))) (node (node (lf 113261375774854) (lf 1564857) (lf 140203907735727) (lf 878307492936286266)) (node (lf 120409073901723) (lf 4362477601) (lf 139104664527069) (lf 120955406614536)) (node (lf 53330676293657) (lf 15101255881) (lf 3490073) (lf 1310752)) (node (lf 59926672416805) (lf 6510338141) (lf 3449251) (lf 59926672416805))))))
set_option maxRecDepth 524288 in
private def p13640 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x213e427881290fb055403b487b869600a42f3c21900dd060601e818102ca05842e9804e8b130a74139427d8bce09f2197c589065d21e6076804e90ef08cc3e940df81d6037a43ac2b70936127c271843f08ed21ce11287d290e30bc415b486f86ce027a436c51507e121ae043811501ed139e273871e818f0a1c06180c70035161e3dc80768aab003c028418f85fa062207cc1f103e6063c15785550b0e03e2434c0ed00ad2196018821500d5208e108806a903b00d43e148118622062a3fcc48507ea11143dec3750649182e233832d078d182600581f08c0f0e9404380f88bff0c2443245f7803a018a2fac3a700d117ce01a80768aa30894408419f833e15422f1c03500f1178619e81f08bbf08a424045db882a0eb41a683f68ba7076c0f0828681070d4404145cf803a1ef2034c02300d1142e107850a8b8f017c3fc40f580be03d207cc05f01f103de02f80f680ef017403b406380b6018a033c05b00cd16ce098881c8b5f0d3441145538b66154a2c0c5b30b0116362ff858c8af316bc2bc45a38c12168a002c60900090eae2ef83aa8b7b177c2e745bb8bbe171a0c8c5f3032116e62f985e28b6f182c2f045a98c1616a22d6c5db0b5915562fb85548b4b17dc2db458f8c0e163a2a8c6070aa112662fa84988757174c1d5432f8b7a0cba2d1c5bb065d163e2dc832e84fb169413e458d8b4609f20c8c58d0321154e2c78190800b154c00245558aaa00122a8c5510009120602e84808fd314ec3f4436586360d92215c31d085501161a880448fef14f43f547d3842e1f4a285c23302ba020419e850a80d3016c08880870fee01a2230c20f0a150ec610781b4875f0ec41d7404381c61c8c0f081db0bde010c0c241ef841e08cc0c981ef0a160cf4230871f010108e61a88238808717bc184825b050e010c03d48678692217a432c30b0081218e27181f4808300fc02048618692050442fc21100e1215e02d88568083010414347bd8be2012414a87bc90bb0d341d6841507e5216e1a4814110b300a40364857803a215a2b1c5af0ac5215e42b80588a0f04d428348578b82159c031405986520d6202bc057000e016242ac4f1078d091601b85f0808b0114122807e90a70a7405643af875e1282428c2690145169e13e85b30b4d1616304858490430854410484f8abe159e3048566909b0c6c1a2484b889a07da424c6910d3a148c34c481d82ba20723b4c4f108cd07b60f68344847f08fc1434723807a00ac027471f85e60ada38dc71b0246043c093871e8e371c8c097811b0e351c8e39181170ed1211e17f8252830f04f40728186908b0854421c19303e9203e22e880e908300bc09b808f0169020e121845d010517b625e88008b2f17b43048596907f17542e0481782de205a41ec5ed0c1217022bdc6090af515f62fb857c8b9717fc2e5483b832606da412c51510491ffe1d687fe810707dc0088082893b127424f8508905700c44154839863a128241bc45d106b08542854833832606ca418c133106201b2200c401078d20c619a8100905f038c028482d807a01fa415c21500e5165e2cb8252902311740fb881103e520a601e88048bab18242ea4827902a001c03e4825882e0fda411c3ad0a2a104c1fb482184861174285481f8976140a40ec08f0a0d206e22e81f6903300f403e4817811e0edc0804815869205040364813803a019211cc23900fd17c600e804a8b1317c42c448118326088a407c19303ed20360c981b4901713c41e44809819e05fc02a81cd04ad201e2748466900b090c03f45998bb616623e2c3470f89200e02d8023023a018a2f7c16102ca0a1a1fcc5db0bdd0fd61fc833b07e9146617a85189003138c2814571814e0a7c1394283809209fe2b886070ab905ce141827f02e51ffe20a83d88fcf01941ab856f8ade16bc2e245618bee1582306c7e70c191ff630485ec8c1f183c30647fb8556134a3fcc3a702aa03da0c1c183062d1fde07b85830ac91fd62db85f70ae91fce07480508b3b17fc2ce41c7838e112a3f8c09b0eb91fbe07680508fdb0dac25047eb855615fa2d8c4b90b611fa615182ef04ca0c522e4c7e70b911ef60ea827d0f7a16423f1c12d0e3d035e3f180d68fcf183c2fc41d7852e075a2c9c5f30b251f9623784428bfb17fc2fe47e38aae180a3f0c4dd0a05075e0eb87df899a164c2f986008b6311ac281459b8b3617ea282c4bd0a0915662ac85b08fbb17342f3c5f30bcd168625b82a109a5109e213844a8b37182c2cd451989ca14622adc55b0b4209f22f2c60f0bc915fe25884d28aaf155c2bf47db89ca12823ecc0e900a91f5e30785c88fab137428b47d388b6142a3e8c41d01ca04fc0c6450b832607c2283c3b30201110e285849b0a0d10f625d8508863310f424e8442862f0c6413f83168f9f057c3e6c08f02011f2e09e87c9805e01b2110c221069600c40374285850a0c523e3c349005e050c03641e9843601ba0f2c1e5050207a22ebc5f10bad1f1622d83448f8708a403c406580b601923e0c037009501e602e80788f7f08cc03f45b58c0e16d23dec60f0b41120601d807885f70bec26e84808f7715943dcc6070ae1037e06f82868b07181c2c145358b0a18242b9435f86be0dda240c3ed0a6a1462226c2f509ca0ada183c2dd02f60c1a0e4c481039211323dbc37d01820e723dac421088d) (q (ReplayFast.packedGroup 6 0x30e03f8339067a0d3c00d81f700f6030c07e445f88be24521f7c3ef0a990ebe01681df075d0b6613482d887f7080c3b4438187f60e041fb48cf869204ec41542f385e6106c27a84fb0fda139a459c34911f5227e02f83a5116e1e0e47085be875f09b40d9432f80be0e9c197810a85e70d2409d841b075d05c602f891e81fb0bcc07e8170875f0f641d783d683630ecc44f41a9836206a21a1c147119e051219ac32b0c4908de19a834308e9059611b816500f51c8e07187228e9f22cc1ac412b8f0604ac3a7491f874e163a48ec1df009d246e01e87bc90e307d443881f09233101c1ad49178b9e018a0b3c34f02ce0202467c08f020d09c626082708223032414340f5822203d245fc4b9087d01a61d3806885430b84150483d895620f21dac28f119d0d961da83648c0f04543034609869222fa2b8c45b0c1110ae22f842a86f312f42b8413982720de248ac4c10875230620a83d4905f10241ad432386520c8a0b6c3ad02d91ef6015882e87e711143de83f28adf22dc2b788c08fdf00f43f748f78052208a420c101067601f241cc21911ed139618d8838853f0d2445f8143005e023c1d98841015e0f6c25e829f042a09c2085c10b09c9205e09b881688cb119402c4913804207440f04911906e1202098c3b702611b9e22d81f089cf0d2437340ff81fe139a2f7c1d10bdd243e2038356921b0e842c74239807a08e2468c23511a1242e1f280da92130a5c2654907853223d2482c4a50995240e14d8901897a09c226dc4d70a250a8626d851284eb0a7426081ad04e909ce150827291ff0a8425b8270906318ac00d400f82ba04cc418806d001e0cc403e47f380561fca47ec4b30ff523060928066917b07ec4234889804a222241bc225106d09462ca8250916f102c1ad48ab868212120f0c03706520782413c34f02ce209a422c29f04dd20fe15788448bc320fc1e34355917a0d520a7c2110bc100e601c814f00ed161e2c38048914f00b41d845ef806a07861ac85630095076e01e81e103b617bc03d415b869204ec42c40938126056c0804875853a09ba412c34d104921562e788d690870ffc1ad483d851e09aa0a8c1510be5182610b8842877700ec3dc85b5077601e22f0c2330c1201bc003800b0bc201fa304c23306620cdc30488aa907708441a5845b00de002c0f881f5046221d23efc2ff04ad100e093840307422152232c83d08c91ba641680e1914e0382191c03706450d7e102806484f30eb41a388b681b702f41af40d581b609e406a46e580461b92373c13b11811b9647780628dbf21b402446dd8fbe075236dc83b0445026637286db0132025c37446db8db61b7404e86de8b37166c13546e58db61b9404d86e691f700c447cc21500dd23de1a4814100e123d625484ca91e70f2c25d850091e3010400d4283806a0a0c03c4241847a090414348ef8ace23b62e08358818b031400d43af86de0eba475c3e306bd2276255889c90a3021c42848e98042239e01a804a91cb00cc05645c78a6a171a02ac04100a9238e004800701992386228858e91bf08340334119840a119a07bc119074a03da46ec3a10b450f7601d832287af0f5c19a83dc81f7138c07d40e180a2014c0e280e091b700a4451486b80760c823e4c3a510d5178e1a587c88b9f15bc1ad424b803a00d42f180770be2012417180b9049606f42e748d9841a019246bc0230256018a46ac0370641228e1a588a28a2316840d944e1838a078a26fc4df09c20d12172c2e50a21234e1a4814107a9234622e8460919f12ac26648cd89ae14423eac53305f211fc3ea40fb81f61c7a465c3590af201e2200c3a1080123261d6834d0689142e1ff835483df142c0f748c78ace170402c45a58b4a016245bc41b116d23160e585ee83d300c40f448c3826a23061d983d4917f00bc0a18072911b007c44648bb86d60dbc22b47cd826e1f32436c56306ad1f3e1a6886c8b0f161c2ae413182621f3a2e2c40b029622ec1ab45798af2171245ec58f0b7d22ee2df87b90be522e620583568ac7158c2e248b789fa0f4a2d2c5a50b8522d62b78062916715bc03248b1874a168a457c02300c916563dc8594915b003c02a45e78696179a455c211046601bc03f8337002207c2454c03b00ed229e40c82f710591efe01487be913b0a3c26544e5810e227217ac4e505ea145a452c34f02de2062451c21f00dd226600f8035111a15743dc88989143084403947bf842201ba0b6c41107a505ae0b5816d0ba60a1c073872281e300f43df40e181e20384143423f875a1f1211dc23b047d227e09c808f020906a60d4801a913b05341d380f69137106c1e945bb8b7612623ecc02b0fb122660a58076912f054c03b4379811e00ac1b880e9015d0d961bc8364912b00ec0a5810d112701dc3dd80629123114423243b183260ec2447c03500912236069804891170d2c10c8072911307f4032442b832e10aa0cfc19f014501a60aa8068898702b426180ae910f059c1a78818808b0d4402285ef1031221601e880586a2201222cc3710161115e22c84570941220e05680af098609c2439c1b3036a10e4139484f891213f423a43bb864608942228482856b0eec15a8104848b07f40e8884f048902de3dc8873090102c605b80090161220622d821303e103be077818c90ff090c3e9484d89fe13dc1d7884d0941) (ReplayFast.packedGroup 6 0x136e26e84b10a62140a13dc3e30c1e1f5c26d827b11d513ce2718508895312cc21d42dd8532035c25484cc817302e416e855a84e714fc139443d87a210f2187c02b061d137e4778066895b005440d43b58bf60ed221ac1c30e4902fe0e280be8833173c444435f8b9e0d7a13fc215032609fc40642eb85360a8c0db42e98682006417482eb03ed074627984f909c900d60e8802100690fa619488b8877f137c40f4073869201ca053c0a710890306060837c86ab0ffc1d0835482c710640b142458426213c3e2413786520912062c1370bc500fe062803e84ff16240dc40ff84321b9a06ec3bf01fd00d601a88e704fe1f0a019c03301b90bde25483e90b92132a139c2a709a5031e17b80c6817f0bdc05f40d981760362065c4b704e5031606580c4825712b409584350b72167a394c03b045209422cbc4ed0602165c234472585c602e42ad44cf8a52133a391c25f11011c7e199834108ed0b9e1f382e709b51c6619c88aa8e2f148c264860d8c1a0a82389c0430e6d039607284588dbb06f436e43e987d2036a2ffc771022e1c9a2e9c4ef09da1e8a239c3290e05116622c84730e26046c38b447382261f8a22cc1290e3d10e609781290eb506a60d48270861f015c22c8853061d10de22e826a82a7054c2c343b98f76225a119c45b042e15c40c9847308ea10e421b85f309c6139425083b90689052e0a5823300ed0dee014806e86130134154825d03cd091e25384ca82d30714123416390d20c240b481630ba50c2643480ed031617fc184805106f6174a37bc1a50f1110a61b884288dbf057440c4119806e04622ddc36f02d9169614e8900822307140884595835623fa2bcc90f0af2225a2c7c2110c11158e44b8579123114d601081d10f8112be0e8878881df107c07740b186e202c20c8c4150a6904ae257812a819b10940c8403f807e033207cc05f01f1067e013819e8aab0d343fc43b78466177a0b7c3b702de209229ac3ad11a505de3dc85b502ed145e02e858e861f015c22c8883035602b2077c30f01dd138601081d10095122e2c5815889070744474446586b2158c447408186a2020208cc3290dbd03fe22881188103201422e82430022004c1a2808101fe206a22cc0090aa9115623f82f90a2d044617b811084b7096c15188e484a3094403c43eb84ba13821ebc1550f9214d44544369826621621abc7d1027e0a5c48183d6851b007446c426b869a121424185150929057e0af85068477102c45b823b0b8103760c980dc82570a3404d826a82430484095872482430484394811d0ec5048609081250e310cf609e8858856f16941914297827e039422c426786961f2a11fc455068e232211cc329111905f62ca80fc82c30074194816111de0d5c0be85f6829b0ca40a642338f7216fc45b41db880e1e920cac12311bd05960d281a111210216042886e821b053c0b280430dee05940ca810d041a081c3c288770ef106560b28724821b00740864181908e16fa0b2c16500861c0a0b2c14f02c905ae228846482cb1c9c0918856829b00dc02c856311190436194874e8217053408583a707d503c62dd836881bf0d3c11f40c3852e075203dc4bd04ed010e02181ef008600b401e82330326030a021c14f01be01ec015803d02ca038c3de87230086174c0ed818104b603341bf818a80f71c9c06f803d046601ec01580c3032a05ac078834f0fe60c9c3d2877f0f121dc4012810d1239037e408803d02ca08e40788233067a01ec0ed815d01be21e400587dd03ee122c15b8267093e0c2c22488c49023053c4084863881a0d6a427c33d0662213a408c8110e4e1d743bf87a5123e200a408c34f01e11f7611988808bb30c74199834108ea22fc23943eb8b0a17641f5474381da107c408471f822e04bc3a140f5810e03d21b6c5cf00c902461b68091015d17ce431887088530eb409f88c0880313bc200431184c209740f8417d82f205f42c342ad82a622a20e5c20f03ba00b4453819303660ebc260843b063a127c214887103e2023c11888f082ef0f7443588a90902070c3da87dd121502ce47f80b282c317042df85c30ace1ee42b085f70be605dc44740df862200f403d816102ba20b419e816504721c8c43c800b03ee1c7c24f80df0892072a06fc28701be013c00584d103ee0ab438f849b04ed1b7614b86dc82cf08cc0b349258b4206da453c1dd114d248e09f83d68b0f00d42c3483f81ca04fc1b8883f07ad248619381dd10d11fb61b787ec81d700f4075804487af10741b883d6832307040c840b181ca107409f83d70312240c05848fb811a0df2471c0e506e223ea1bdc37b11c5247e2b385c112310eae25c8440873b03a41b8839c8113022404383aa923b22d44874915881a0d72420c02d0fdd003e420800e900f201c3034841800e00240ae8133108123ee09f80ae91f3057428340eb805a03ac48e48e585d60c5241fc9010161201e227883e893311442d143ab8756126211dc5d50ffa08ea0a1c609028607e44034835866e20d23efc1cd04061f7a423c05f108d119e2288466901b00c410a880c8c17113c41a423b840613c4093c1270c15050e1a4814307b5039e073823a908f0e9447041df8052077a3b4c1ab10e9077e1a488f883b3077c0ec8286817f02fc143423b84da239207ec203108d037600d808d0475033606e808d0199))) (q (ReplayFast.packedGroup 6 0x4ac33c82eb03eb0b3436141b381d61ebc3d584ed025603ac12a8263049e0baa095c0b301d60064006812b124a0c74254412b85d61ebc1a0831d00320c6c0e681b305aa14fc0958595096e07d2095c1b305d6073416a80b305f204aa0d9c0b305d6098c3d7833f06661fdc2d087fb036612d413083d3083a057a0d9c019001a06cc0dc40b3816623fc05982eb04c6095407587af0c6614ac127c6350f5e0f3c25e87e1060902ce07587af0166093c3d5826509da1b0a132c0b304ca10b4127825504c61ebc175825b079a131418e831b0a56149433d82c70d8d093e05982eb04c609543d783cf049e1aac145c52f0d79093e3d782eb0166095413183cf07a20994075824f0a5e19e414581a5034e0c043338261044605040af428b860a0ccc18182b90eee1a1c461844c849f1ebc18284dd09ca128c3ea86730d5a19b41458655034a093c36e428b8faa19b426e84e5094603ac18e81c70d52070c18e81c70d520a2c26685f90bca1ed4164847905de1982182c3050d62149435643058a5e149c36243018caa14bc32c42d58fd6195a059c0b304aa098c1e782eb01d61ebc109c4b109ca136c271855b05721a14293868a8167099421682d50cf602cc10942c78fb60b1a17cc2cd0ced0996175826304aa03ac3d782f9063a0f3c13283ab0d4e14bc359426584ca1a9c29384db0d6d0be617582f90d6a0b3433a42f981d60c62177c26109210bae0c1862285d3148c34e42d581d61eac27687ae854f0be423f8168854b098424a429b81d61ebc34d84ed0f55098e131825f0c690a06260844081671fec0068017096a1a84140863f01661fc2140c31d07320e1c0e3859f0d3d099618e8264825703ac18e84a90332006400685a1036e0c743fd81c7096a1aec0958399070e164434f412b8d6a1084350867b025618fa132c4b30881097e075844284ab0954075825f04aa098e07585d30f5d097e221864c84ab060c32287af067e005c12a82630c9614bc29286490c9e0bec26e810109ca113425e825e84c7060c322825501d61ebc13186490a4e136c32742638306191412a84b1001a005c1e58397015e139406584e304bf190415c864284ab1ebc19f833307b219341ed852b0716192a119c3ed0a3107c60068017015a0e3405a41838c62060c13183410032097c0f8418381d618c411987ab0f5e00342468255044a11fc47282a70536060c3c982030c36165c21686da83070c5c3d78333001a01b440a818308860b5212ac0eb0c6208cc006801306820ce4246831d0502112c24282ef062a0a9402787ab0f5e00643c9870309da186431a84af09ba16c41754233863a071c11982650919084e32d86b50dee19ea075c25504260c5c07581cd05af0034009887906690b5616a82d70d62147435742d78a4614a436342d58d861b1428f86ac84ab095431142ab837e075a142c2850d8e149c35742858a5a1484358425b84b61b0c29786ae84ab084c3d781f786021e4a0fac7db03e9079e36285210d85057e18083030ef503ae0af80eb04261e4c3d783010cae0a8c34b415f84261e4c3d7815f03ee11bc23581e70602197a0fbc15f03ee1c7c12a88fd076109563d782130f2603ac2e785c9053a0c0433882d50cbd07de0af80eb050a118c3d7846d03ee0aac14e85b904aa1b0c35a867b0956108421985b707690956075815f03ee0aac3d7825504b61a64161c5290d21096e295852d0d5909563d7815f01d611b40fb82ab053a084c3c9831d06360c0427786990ce21e8428e82d705861a74322867f079a13143ed41f784261e4c21f87ae82bf03ac151861881d70a1410987930f5e03ac180815f08de11ac0f386510cbe1994119825b0fd21eb432e847d0cd5079e19c8333063a0d0442682130f26006400681fb0f1206e42b884e30a09057e3d782130f260c04174869681d71ebc075847105d21622075c2850a22124c119849304261e4c3d780eb08fe079c3bf83010d361ebc1a08019002e07dc226851902be13bc3d041e7860a1eba075c51109260a1410987930f5e1c641f581c503ce0954075877f060b0c143114255844a1e4c39b803b00f215dc2cc830104a9124e10984928b9f0c0434d451184261e4c3d782e9087f0c0432942e984260ba418a4285888a084c3c987af050a0c0421f4285863a112c140c281050910fe18e82c50d290aee26e84e48467096c3f487188427006411985cf0466084c235846d0f5e0ec421f82bb0a22176432f852b0cd1176618e831b0bc61a2434d82c90a4a19ec2ec86c68bc70c7418d82d5059e1474338867f0d3a176626087da8a23144433345c98b92196a288c6c3059e1a6221fc0190e450ec618e8019001a1444259843e842708cc2ec800d11461c9c10983b10f12081c30d45d98032173e12e88808aff0e6402742338666084c2ec8339046506ce47e81b288e30d04199857f09a612cc23845b98b721aea2e4c6530a5619622dcc6b90a561a522cfc6bb0b230c7c35245898d7e1af429586968ab719cc293867c8a7f1b0429086be81c30034009833901c10e0619f8339070109f613e8446858b071c32942bb858a0aec15f8668858b197c162869a899707c411288ca83ab1c942c881d4866b11cc19a42c785721a2206bc6450cfe0b1c34d40bb81760a6406b84ca8a6304a43ae43b98772200a154c46f0a7a110a05fc2a9017d) (q (ReplayFast.packedGroup 6 0x14c02783910c4e011c19a800d0026013c029809707220cfc199889b0c6a02cc1e087a08167011c19a800d0026013c02983950c55029e1ef83e3009a18a203ec1af00f902761f3861680fb0c7414040478c62011c31a4051851e166c44e404d863603241be4047812e146c00c800d0026005c03e850d013a01440238175083e15341c783831062189c31483e30782060c2ee840e808f0144026809d00fa143404b833f0666006400680130672005c023854d106201fc1c7838307a6189c31483f107820f8c3c0404780fa027431182df00a20134309832b008e025c28d80c306820ccc2a2837f071218cc3148627094a241c05d85f9012a026c307861f119a1da413a847908ee123a028c07d063a071c2868341001a004c19c862f0c4a0cd402880a7017e121430e847d0f59029e317850d06360e04060831f0c51027603e84d7012e146c18e81c70032003400980170a8e1524053833500a218bc3198831094a13242fc860f021e027430b80bf0c39029e04b85490a8e0a8c03e84d70a360c740e380c300320034009801706560134023862f0c6620c43098299099e17e4301860f0aae043c04e86170c3a0bb4088862901b205d4189409d88fa0b9203ec097034a030c03e862305fe1e4a03fc019001a004c00b81b8809b0134195407d80fa18dc04b85370a7201fc195804d008e00640068013002e18cc31188310c260a4c26782cf059a180c30d861f0aae06ac14e826f012a035203fc0b901860034009833500a2188c30e8793049a0b44166861b0c2a187c0d580a680fb01f419c801300fe038419a407d818606d419c801300fe071403e80970032003400b80eb0656011c31b85370a7211fc0d1839b091e02cc2b881e3051202740db81b98c4620c40bf8612836f06dc34782bf0d0506de06c863d057e18ea04ec0970a3616043028905013a1a62059c34106660c7418d87db03d602ca0dac097034b14ec31b41a3812e0c6c064837d082e0fba061c0c30c6206861a080190621030e06181a30c65030e31a80c3012e186412484c7094a06cc2a581a5034106ce30c8249063a121c22483350c5e011c15540c38346030c31941a3801a004c19a857f00a5030e04b830d0a36186412484a5121218042c980c304b218740de81a183ae011c19a40c38c320064006861b03421e2406181b5037606fc213862e834306640d081a30c3e09c431641a5863a06f40df861d039218ba0c1c51f04f5043e28f82e681d7071418440d7896209ca05cc25d054d02d600585e6816712fc23b40ad85220c7405c8435037a18bc0e38618813b0afc34340978f5e03ac0c180b3021202740d980d7015a025c0dc80b50f56043c36384eb0eb60e2c095410f8f5e025c17580b301ae14840d240b5850a1a7434d851f0d21025e06b809d0166060c07587af0962025c27284e3042619fc1608670812f02d412f83cb013a0e5c25880ad01ae02cc084818301d60cfc00b850309c6041404b8741021e1d2a05ac41d04bd026604c812902261c7204cc741022e1c5204bc10901320af433780970c7502b606b809d016604240068017016a0e4c05641b3830606dc0d9829a836f027425882ba836706dc0d941b9867e0ccc1ec838b07b506de16880b2836702cc06b81a5859619ea06bc5a1013b035c05981a503ce035c04e81b7037206cc25e82ba836f035c3d7852b01ae02cc0d282bd0d11035e0598109034a060c06b81830d32027415d84bd036d06e60598109001a005c0fb81f0813b005c0598109067e069408281830f5e07d434c869d0a3a1a6c1198255013a06e422c409d830607d412a86710d321ebc34e851d0d36093c0598109001a005c1e580b5013909563d7818303ea1a6434e851d03ee1a6a119c0b302120ccc006806c83eb1ebc05981a503ea02cc0d281e7857a1a1a0d2c0b30212060c07587af001a005c119824f034a079c27185ed11e602d40d982cb0cf106963d781830466093c059810901d6003400b86990d3a147434d84e30bda23cc33880b50349093e18288488467060c3d7831d06361f6c119824f04b61a64161869a849f02cc08480eb067e0ccc25d83d5088508ce0598109089a0cfc00b8105046604020f3c1e70a56149436341f781d617b405981830f5e188c25e82bb03eb149415e868a836f02cc084800d002e06dc0f8c0b506e206e60598109001a005c05a84bb030603ac3d7850103e2137418282e90d2106de0c180eb036619c40d2c443013b1ebc075818301660424199831d001a06dc34e85230d2e1a441e5868d013a0b4c160865f0cfe07ac27185b10d2610743a581230e2a228441584910ea61c640d282c4836f1374084833f0666005c27284bb07aa0bec08082c1089a19fa0d9c7af063a0c6c29281b309760dcc1e5830509ba1fb20d9c25f016604243d7833f06660f540d9830305960af43a5867d0cde105428c41b382120cfc00b812b05f6040422682bd0cde0274340412b8d46027433e40b3836604ac17580eb063a02cc21d84b9036e07d433c41b781d61ebc059831d087612e4175852b0c6902ce0d9812b01660bac1318255030603ac3d78019001a06dc0dc824f03ee0a942c441f78a5e0f3c355826103ed093e0d980b3003200340dc81b702560bac13182550f5e0d04199824f079e0f4418286ad09ba0a2c22a826102be230c425424f8366) (ReplayFast.packedGroup 6 0x57c08586fd062e1bcc08f81fb02761b8a075c2190c120d2405c841101c21cb413b873b0dda0c0c134840d11b60c5c37540e5843218243bf8329006e000c075810701ca103420387b0820f00dc194879f122a170c2b080fb911a1d5a001c2190c1202e407d872d06ce22340698269023e157c2bd8002820b1034203887b0e1903ee208834901c2086422d816d09ce13dc2f98015032e0d9425040f3883613f41a4821f091208dc23a88bb07a503ae10f8609065200dc086872d111a15842e189150e79039643684e081c313fc2dd40df915212040a48225095a041a062c0c50f561e843bf8789041213c420588b70b8217543fe812681bb1efc3cd40cb8f26053c39b403980b20ca401d8579004201742df85c30f7216d42b084810072054419188d511ce070c0e985a70bd617441bb849706c62384223407d80760d642df88cb0f7201f445440c58196031446d872681b3002445640c58f42032c393877f0f121c0c086840b0652008408c80d30e6e1d742e280c50ee1032e065887b0e4d03562ef82290aee166445e40cb8f2603263c489130e05031e02f88b0818709a427880bd8d9e01ec365405388a200ec02e8359014e232c1aa85c10b7e08b424c87b90b6a0e8c4548321017a014a060c225088a10da05fc149044a1552006c00d077d02ee00681a88173003406f40b7801a232205ac00d0f8902ce00683448037003400d40af816e1592019c00d007a064c10b87d3075e00ca056c00d047d02ae012874e8153171c43e40a783020d62052c8350f7d028e11488ca814316fc3dc8910813f0d642e085bf0baa1ff41e483c702ee11a201fc00d0fa6064c1d7823d0482031c01f409d8b82089430585a2813700341a4837b069e0eb40f6882c812f02d407f4095806e0eb42d784130f9e05241ba80770fea235203fc05d00420ca42e085bf0f7216d424088a9064623540f0822b08f608b405e81d30b46243403f404b80ba008401b83290b8216fc2e187b90b6a158424088a90646235402581c305c602f40e9858d0b4e162c2f584470846168c46e83a502b101fe2c683a5091501f615b81c306520784232829503a9014e0ac858b0b960dda028c00d0489000e05280030141013e45a8862809b003417a823f0a31011e19485348033016c06e88e0802f08a40be85de8027027c051817f02ca095a006c097001a011c2a08630801b014c3118019001a004c00b8831009a011c061852f013901363d78047009a13d427d84e4809b011c0068333009a01bc0368053067e006418d80130672005c31188310c6211bc15487e50c66146c29980510c3e013c44e84e301f607ac2fc843d0c2e0fdc30e87d70c4e242c05686290c260e143db4051809a18c40238333001a01b403787e50a6618dc0298623055218cc28d846f0032005c0098831097a0de404a85090c26189c26a807f120d0136023804d00a212c403e87af0a7a18c2028c019002e0034009883100a6188c1248047063a18cc29787af00a2187c25e82bb0a9e122421d862d0342129c0d9405180a6188c31982930a5e011c44e86050ab20c1c15c86170c4203ec1658614809b18c402887af009a026c023853d0a66036405380af00a6011c19f831b0672013c07d818b07ee02a406086330c6e185c31380ab0c51013e00c800d0026005c41886330c6e1884027861f0c1a2272057c053008e0de42d2818b035a03ec00c800d0026005c41886330c6e1884027862d094e1c5a055c29305ed029e16b804c812b02ac053407f85be17e4307804f0a25014602980510c4602fc3154051808e12c403e404d80a2013403ec0c30c5501363d7804d008e18c429e8632809b014404d8053008e131c05787af00fe0aec2a78145028e02cc02680f3012a198434886b108de0a4c16f84f30a12088c34284d503320ac42d5859d0bfa20f4123867300fa1a9a026c051015e1ebc03f80470166186c04d8147028a03cc02880af0f5e01fc02984c7008e0aec2a780b9067e11bc27985090686135402685a90c420b6c158404d852618442fd88f501761a2c16f851307be0f8c02686828177184415c80bb009e0a8205dc67d01561a8a05cc04705761ebc029833f0d3a051407980b30cbe11bc2798509068619fc26a82e1056216a430882a107be013405d40b381661c840e8820d0ef902ce0e882030f0902be26380c880ff011c04d805300fe0de43158623008e05ec30f861701f60ae43104051808e12c402886330c561ebc029852f0c45014604d8051008e12f430f4051808e051c2588633012a011c27c851b0972128c02980510332088c057866305921a4a057c1a70c35026e0298047001a005c05c807f031a02bc25d84bd0986048431c86470c82026c3a540af815e014c05c818d008e185418e831b016502be31587af00a602e40c6807f008e003400b80d90a5e0384057809d0a4e011c06482bb0196193c351812b01a903863d780470976030a06cc0530c4503561e1874c8193014c02382bb049d030e0298623008e149c15d8636817f14bc31940b980a6005c05c82b50c46185405f82cb0c3d02fe023831d063612f425040b98172039430a40bb8d1e0f8c34e40b98e361852059c4a1067e005c27184f5020a1c6a054c0a90976029e18d83d106e50276258863280a7025c02385430c61013e053809c808f011c19a800d0026)))) (q (q (ReplayFast.packedGroup 6 0x14006c17500a5001600883490efe050442f800500221dfc42d802700be001c006801f074e1e444138732803f1e5c3c1804c801b001c00280110692020439940058076011c043802700be001c02c801f001a1e5c1ac81e100fa1704002819b033a05aa006c059008e021c008877f000e009c231800d022602a43cc405980221dfc42d80070df5011e008877f02820d2442f8046801b05041a4800c808f001c052400d83220d3404a800d0ffd009e0088027008e0d240ba806103d2000a023c02702ea0184001800704421e52013c0110efe05041a4885f000e011c3ca4007802222cc02980110282216c1a4800710560282003c0590022050442d8349005e001c013882b0109009e4898026800f017c02c83590b7e004442d806d0dda205441380070e0220141d388e10e0d01b61ac85bf0b6a1ee401d80a3115221ac43e814906ea01b438040598f56011e41c8010804f007c01b808700be01642e085bf0b860adc00285b50ac2235402480d1084a070402f80cd0aa617342f5844708a212640b883a906ed00463d087710022011c017802703d20cdc10d8031032601fe438849b093e10ec13f40278106010c39b805d0f12009c108803b00fd020e02e8703006e007c108807f874a0174043811500fe00bc3d580a70f1a0824278826900f71b4c03d86d480ff08d422e80f880bb00bc3ae404780220d2c0f4883b0023004402e877111da161440380c680231e4c3b8807f00ba027400887370f56029c44287ac8023011c37c878b0e62029c15b878d088a11741a8880504861214008884a808f0d6406085c10b8616142b087c90c0e011c0a482af0e0a020c05387068183244c376409d90f61c0c0f2832b095e1b4203fc05d00fe027401d80a30ee61dac0ff83590b821ff404fc12d09e20fec196809e816f114c13e40a18de6244c3b5409d90f601fc02e87890dea009c2f7409b89061e2203fc05d009600a42f3811507ae0e9401d80a30f560d6446585c10b7e089c2ea8585018e16d43e4845307ba21ac22385e90b7a036c405404b8076028c030803502ea012c381405d80fe00bc3a0805d044200bc395875f014e20843b0405d805e1d1c01d805d074a0d6404e88ca80ff01fc04d887b005e02dc3a380a70ec22214395409b805e1d6401780858de20d642e18561008e1e2203fc061006a00ec017807f0142026c1ac802f0eb216fc2da83dd088a1ee424082250b820284231802f010a030421b87488183118c063844f04d61d9a042c8a9005e03043aa874503f60e942788084818300bc0aa874080ff05d403f409b814e232c114873e80ff026c017804b06b216fc3dc881d00fe1d42025c35900961e2205bc02f0ec902a601d80a8814b00bc3ac40a1805e21ec3b2409b805e1bc2048c09111f500be3e3802e812f20ac029406d90ba1c1a029c061000500e621480b102e620fa017c061005e00e41938035027a11cc071830f00d500e6029803900c200d43d0813d01420cac39b86cd001e046c3b840538f4200e40308035027a026c09e802f04ce1eac39b8793001e244c3b8806d0e06029c19888290f5900e63d0809700c200d401c80a1067a008419b833100a61eb41ac85bf0f720eec45484950292107c0c3403980c200d409e802f1046018401a8097014a1e243c9803906b216fc3dc85df0f5902963c980a506b216fc2e187b90ac2177c2418710814b05d423c80a506b211e42df804b0f7216d4385848101820f72052c1750a16012c38140a1827a23da04dc8650f11025e03082670069014e0ba8052810b046c04f404d80b21bea01ac003006a1c9c3d0877f009a028445b404d91a21dfc3d080170476208439a4039807620dc4654035800600d401c87270efe1cdc3d0840b0f5a0edc1ad85bf0f721204112804d014a1e4a026c40b06b616fc3dc88a9029201742e08499073e170c2b0803b02961dc43e6870304721d7201cc003002e1c9a00dc041003500d600180350e4e1dfc3d08017081604341ad85c10baa100c11d8790806b000c393877f002e00d400b877f006e1e841f485c30ac208e43d6875d113e205c3b840358f5a1e84381889f114a1dc2010c34b0f55005e11087aa80071c9c06280030efe008401d80170ac61e92010c78900421cdc44287028043244c06540178692117405b4003800603143bf80210f5a1e2400b803906921c0c3df879280431dfc3d6878900421f1c228875d006a0cbc39b870301361e9201ac70302b61dc2010c913029a0084086858f0e5900863ac80590b821ff42288371053e050c1cf849900be1db2001c0c50efe000c02687b306921e24010870f01aa0372010c03b065200d4010879b0b1e1d9444c888d01a6157c2b085870af6170c0a4835d02f21dd404281530f4d021609d83ad0822139c0428100809b0314001804d0f12025c46d8702812f1dfc3d680d50f250136001877f0f12008404b80f308b6087c304832900761d7444680d30aba15840a98587050616d42e18149044a21ac48a835d03e60dd43d483fd009a0fd204bc329012e00d43c9409780761e74270855d0f721204112809680071eac3bf878901ca000c43d8702800708640798609065200dc00180eb0ac2170c0ed835c81d700dc194804701f503963bf80e501d604143bf80e501d621ec07282190c121dfc3d687010dda1c24377850f021a) (q (ReplayFast.packedGroup 6 0xc61a980b4802700342988013001a1d74011802f801a018c2b385c10aca1ee40128347000e00b43c985df06b21cdc193801f0efe013c48c87af0f4a09e41d680e1069e0dac22b80b28027004c21c800c8057001c00687130eba008c057806280270034013877f0eba008c03185670b821e84018884300261cda013c00d0eba200c2b385c1116e1e82012c02500561eb2012c7ab005e001c01683470f5a1e4c43f8737004a1dfc07680390eba04fc01384290122238a01cc00d0402001c05788ae804b001c43f87370076003405687a507720092017c7ab005e001c3d687a1004a00c60068007015e235a012c0250eb900be3d587ad000e21fc39b402b91a2001a013c41d12460a5c1b884fd09fe09b4269839a804b00b410b803e800f00343c4802b000e1e840128031040e1dfc01280650aca159c3dc85c1005e1cdc4548149004e11cc055402780ca15ac2eb87430f5e10243f3832702c6009c3d2402f8086059c239850b0f4900ae003802f0efe00e401288950ee20ecc0b08703007604e43ae811d10060ee444985670292170401587ab10c601443d7402b9006159c2e085690afa15b41fc87a50aca04741de805b0416218c01587af0b5e1eb201cc007005e043439b402f804a00bc103874e805f0114003832708e6010c01c886902c61cdc3ae88750f4a081c0174045808a081c0554045800e0c9c19487030f56010c434816304161cdc1ab88750f4a1d74017c06904d204a43b881350d95001e003879280572384448846709b210bc21880470112067a003c00d0f1222242b287b9008a177c2b385c103fa032439b80070f4215bc421877f0027221c3d24007801a1e2444480450aca1ee42ef87370192159c2e0835b07fa07f4012874f064e15a42be8137000e004c3d5834701721e9448c84050efe1ebc00f802f123613f4004833b0eba0f4c1ec88f906ce0424428877080270ef444485650f72177c39b803d03fa00943a783270ace17041ad856d0b320fe402d846308a223844488467091e13642178431008e012c3d288870efe004c3ae837101d200ac40486e080971cdc48c81710efe1dc400f800911f1004e0fe88890ada0fe44488431085e119c26c85670b8224641ad85690afa1664012811d0112004a023c36101e1011600387ac807304e41a3891b007100c62058125122d003e10285df045215cc2bb85670ffa1664033846705a2094a002c0230009001e0038003001a1e243c98737004a04dc44481fd06a21c0c2b68567007a16642e0800f0f4200bc3bf89190f4a02b43d5835f000a103419387af02de16bc0a480310eba00d63ef87d880631dc43d58793111215942c1856d0b3203d4157855101f900be38186df110e20643b887a502920d5c2fa875c801f00343c987891112159c2e0856b0bae15942c180070e6e07f409b882f0f5e003c3818351008a1b7c07688871032107c26880ef0ee21e940a48109074a03dc1ff87c9078a022c36482dd0db1003e2b7877e800f1e24007803b001a1e4c09b888903fa1c0c2b685650b5a1ee44548149000e1eac05687a5055a21f43bf8771083a02c407683b3026a037c3ae8189055e0bf409482d8800f1e4c09b88890aca1ee422e88a9029200ec03c82250b6a15b42cc870303fa009423c846306be0ff400387a5075a0d341f9826a800f0ff43dc88a9029200ec03c822705c6001c156887d039e1dfc3b8825701da04d40c7400f801e1e82014c40d06d9003e0078792804f04bc200401787fe2152007c00d001e1e2444480170aca1ebc3d284170041002e28a800a8043145422e800a802f07f4012801188120db2007c00d07fe10643c4400d80061c9a005c03b0f7216d403c80bf1151001e2da803b07c20f940ab8517016e0c92002c2050e9d000e0038349000a07a4005800700c20504001400b800a219c0034005800e0184002885b03be000a002c473000a002c3bf80110019002e0058017000a003c39a4017800e001409d801710b60d2404b4017800e001409d8349105600140308017001e000a00bc00b01821cc2005c00b000a001c09d8349043201c2005c0070692001409d882b00150046467800680171eac003800502760ecc01d83590b7e1ee403b81490202002403981f9020616d41ee84450b821ff40308003069210741ea83d906de13a44008469085a10ac1794007800e005c030803508c6001c0178865026600c410a819300de0cdc03f40078f42018400380350016004423988db0f550046193802f0022010c3c4875d004204cc39b877102c60f5c3d24021825a030a008c329005e1be43778269041213c4108807a801701840038035001600441938029003f1fbc39b400b800e002c23980290bce1eaa005c79300c2001c01a801108c600ec193802f04061e243ae8269025a13c4076800b00ae1e940e688750e52094436b87ad044a127422e81c704d50046239800680170e841ff85e11085001e0028061006a003c39b8061006a001c002803b02660844038806b066e002c26540078022001c3c78005026600bc3c384f10eae09a409680bc80231e843c4800703fe01741ac85c10ffa00ec051809e800f001c00281330f261eac445800b01fe089424085750ac2026a003c021000a0da437e804b0dfd00160038011069207a4002400780a600144308010800b001c3b780111166) (ReplayFast.packedGroup 4 0xc9c03385670b820d6c1fe85650efe218c48c801700ea003c0084017840a019c2b685990e6e00f401a4013800a005c00683bd0025005e0068001040a15bc3bf800b00ce0c9c2b685650ace246c1fc85c106b620bc42183fd0032004639b87af0f4a00843d64005801a14c4002400b840a137a002c001001a001c00580110076001419387930eba003c10280230f5a22bc449856502921ee42408225101e005c3bf80ed003e0ecc09a850701260acc0ec80d8803f1dc422680690bb61e9200bc023077200a43d285af0f5d00460008007005a00340028327003e1e4c3ae87370efe008c01e835f080e1e941a786e88017000400680250f261e843ae800f040a235c01180170f5a21542b280110f4a11741fe800b0f5d00160068793000a1d72012c007005a009c3bf8025003f0c9c00f400180021eaa012c00d0dca1d72009c12f0f4100060038001043a0774009802d03261f4c4538231045e20cc1d78041050e023405d40018f260004009802b000604e42ff4001804a00ac003801308f200bc0008033014600e2015c013004a11e4003802b00670c9c074802d03261f4c2b8821700660ebc178816900a900ae006802b007e04bc3c7403f8026009400383590b7e1ee42ef803980661cda015c00d0f26080426f401380261d7400681290055))) (q (ReplayFast.packedGroup 3 0x61418588728023048c006400f800200342fb8005001e1ccc091811702521dfc3b685b30ead003e000800d0402204a005c12303de1dfa002c7a1001a0004097885700190006381800b0002001423181cb000d002e0068531000a0034000800700161dfc106892109bd002e005800d0002001400381dd08c600b40ca85650f7212041128461041e229c22f883280171c4c002c793000a001c00180130016042401687a1032617fc0d8808f0566039c00d400b802600340008205000a001c0058067064e15942b387b90b820d6c1fe800f10821cdc45481490f4203a41ce8923027e035c0c4400f800a003400082050016) (q (ReplayFast.packedGroup 2 0x158412540038002231c000800d000e17dc409800f0006002c39c400380020ca41ac81f9000a003400385c30ac20024091877f0006045c39783b3026223440184003800a000c2d985fe801300041948037001a007402480cf0be207340848005000e000c04c80110efe0024094872a801323e40ae8009002a) (ReplayFast.packedGroup 1 0x6231c0004003801a00041468001118e000c000832906b200344098329000e06642df85c30f72)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13640 : (runProg 6 (evenMask 217) (s13640,get4 s13640 0) p13640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h52 h56 h72 h85 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6553 u34 34) u52 52) u98 98) u116 116)
  have u89 := (R (R (R (R Z6554 u34 34) u52 52) u98 98) u116 116)
  have u59 := (R (R (R (R Z6555 u34 34) u52 52) u98 98) u116 116)
  have u123 := (R (R (R (R Z6556 u34 34) u52 52) u98 98) u116 116)
  have u35 := (R (R (R (R (R Z7737 u34 34) u52 52) u98 98) u99 99) u116 116)
  have u40 := (R (R (R (R (R Z7744 u34 34) u52 52) u98 98) u104 104) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u39 := (R u40 (R u37 (R u35 Z1959 35) 37) 40)
  have good : Claims4 f s13640 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u30 Z1109 30),Z2438,Z3862⟩,⟨(R (R Z350 u69 69) u72 72),(R u91 Z1380 91),Z2850,Z4480⟩,⟨(R Z666 u69 69),(R u30 Z1621 30),Z3205,(R (R Z6843 u34 34) u98 98)⟩,⟨Z804,(R u108 Z2256 108),Z3439,Z7474⟩⟩,⟨⟨(R u1 Z38 1),Z1140,(R u57 Z2490 57),(R (R Z4004 u8 8) u72 72)⟩,⟨Z482,(R u91 Z1424 91),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4616⟩,⟨Z684,(R (R u35 (R Z1787 u33 33) 35) u39 39),Z3268,Z6934⟩,⟨Z894,(R u37 Z2278 37),Z3572,(R (R (R (R Z7755 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1189 85),(R Z2592 u98 98),Z4140⟩,⟨(R u91 Z548 91),(R u30 Z1506 30),(R u121 Z2981 121),(R Z4720 u56 56)⟩,⟨Z712,(R u101 Z1899 101),Z3304,(R (R Z7178 u34 34) u98 98)⟩,⟨(R u27 Z951 27),Z2341,Z3690,(R u27 Z951 27)⟩⟩,⟨⟨Z247,Z1240,(R u101 (R u85 Z2746 85) 101),Z4344⟩,⟨(R u108 Z600 108),(R u27 Z1566 27),(R u121 Z3137 121),(R Z5025 u56 56)⟩,⟨Z755,(R u57 Z2070 57),Z3353,(R (R Z7255 u34 34) u98 98)⟩,⟨Z1032,Z2386,Z3776,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u30 Z1113 30),(R u40 Z2449 40),Z3868⟩,⟨(R u1 Z415 1),Z1394,Z2900,Z4508⟩,⟨Z671,Z1640,(R Z3209 u94 94),(R (R Z6847 u34 34) u98 98)⟩,⟨Z826,(R u108 Z2260 108),Z3446,(R (R (R (R Z7527 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z62 65),Z1158,(R u121 Z2519 121),(R (R Z4020 u8 8) u72 72)⟩,⟨Z498,(R u91 Z1428 91),(R u57 Z2949 57),Z4656⟩,⟨(R u30 Z688 30),(R u40 (R u35 Z1825 35) 40),Z3276,(R (R Z7023 u52 52) u116 116)⟩,⟨Z918,(R u37 Z2294 37),Z3591,(R (R Z7762 u34 34) u98 98)⟩⟩,⟨⟨(R Z163 u8 8),Z1201,(R (R (R Z2641 u99 99) u116 116) u123 123),Z4164⟩,⟨(R u91 Z557 91),(R u30 Z1511 30),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z4744 u8 8) u72 72)⟩,⟨Z724,(R u101 Z1940 101),Z3310,Z7186⟩,⟨(R u91 Z980 91),(R Z2354 u38 38),Z3716,(R u91 Z980 91)⟩⟩,⟨⟨(R Z272 u38 38),(R u30 Z1324 30),(R (R Z2779 u38 38) u56 56),Z4364⟩,⟨(R u108 Z606 108),(R u91 Z1580 91),Z3158,Z5599⟩,⟨Z760,(R (R Z2138 u34 34) u44 44),Z3375,Z7301⟩,⟨(R Z1041 u116 116),Z2401,Z3791,(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1124 85),(R u108 Z2462 108),Z3882⟩,⟨(R u65 Z441 65),(R u27 Z1400 27),(R Z2909 u104 104),Z4528⟩,⟨Z676,Z1652,(R Z3233 u59 59),(R (R Z6879 u52 52) u116 116)⟩,⟨(R (R Z852 u21 21) u25 25),(R u108 Z2264 108),Z3508,(R (R Z7647 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1176 85),Z2559,(R (R (R Z4036 u8 8) u56 56) u72 72)⟩,⟨Z508,(R (R Z1473 u21 21) u25 25),(R u121 Z2973 121),Z4672⟩,⟨Z698,(R u101 Z1889 101),Z3291,(R (R Z7085 u34 34) u98 98)⟩,⟨Z929,(R u101 Z2310 101),Z3619,(R (R Z7845 u52 52) u116 116)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z1224 u8 8) u56 56),(R u37 Z2703 37),Z4256⟩,⟨Z567,(R u30 Z1516 30),(R u108 Z3097 108),(R (R Z4789 u8 8) u72 72)⟩,⟨Z732,(R u101 Z2000 101),Z3317,Z7203⟩,⟨Z1001,Z2374,Z3724,Z1001⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z1355 u89 89) u94 94),Z2800,Z4428⟩,⟨(R u108 Z611 108),(R u91 Z1590 91),(R u30 Z3178 30),(R (R Z6760 u52 52) u116 116)⟩,⟨Z773,(R u108 Z2156 108),Z3382,(R (R (R (R Z7358 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z2429,Z3823,(R u85 (R Z1091 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u85 Z1131 85),(R u108 Z2468 108),(R (R Z3988 u8 8) u72 72)⟩,⟨Z472,(R u27 Z1404 27),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4544⟩,⟨Z680,(R Z1658 u94 94),(R Z3260 u123 123),(R (R Z6913 u52 52) u116 116)⟩,⟨Z883,(R u108 Z2269 108),Z3550,(R (R Z7678 u52 52) u116 116)⟩⟩,⟨⟨(R u1 Z99 1),Z1184,Z2585,Z4052⟩,⟨(R u27 Z518 27),(R u30 Z1501 30),(R u121 Z2977 121),Z4700⟩,⟨Z704,(R u101 Z1894 101),Z3298,(R (R Z7134 u34 34) u98 98)⟩,⟨Z934,(R u101 Z2320 101),Z3661,Z934⟩⟩,⟨⟨(R Z193 u72 72),Z1229,(R u101 Z2734 101),Z4304⟩,⟨(R Z590 u44 44),(R u30 Z1521 30),(R u57 Z3111 57),(R (R Z4886 u8 8) u72 72)⟩,⟨Z747,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),Z3339,(R (R Z7234 u52 52) u116 116)⟩,⟨Z1018,Z2379,Z3752,Z1018⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R u27 Z1365 27),Z2806,Z4460⟩,⟨Z643,(R u91 Z1597 91),Z3195,(R (R Z6796 u34 34) u98 98)⟩,⟨Z781,(R u108 Z2197 108),Z3390,(R (R Z7407 u52 52) u116 116)⟩,⟨Z1095,Z2433,Z3858,Z1095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u30 Z1110 30),Z2439,Z3863⟩,⟨(R Z352 u69 69),(R u91 Z1381 91),Z2855,Z4484⟩,⟨(R Z668 u69 69),(R u30 Z1622 30),(R Z3206 u94 94),(R (R (R (R Z6844 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z819,(R u108 Z2257 108),Z3441,(R (R Z7475 u52 52) u116 116)⟩⟩,⟨⟨(R u1 Z40 1),(R Z1147 u94 94),(R u57 Z2499 57),(R (R Z4008 u8 8) u72 72)⟩,⟨Z484,(R u91 Z1425 91),Z2946,Z4620⟩,⟨(R u30 Z685 30),(R (R u35 (R Z1788 u33 33) 35) u39 39),Z3270,Z6940⟩,⟨Z896,(R u37 Z2281 37),Z3575,(R (R Z7756 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1190 85),(R (R Z2593 u98 98) u116 116),Z4144⟩,⟨(R u91 Z550 91),(R u30 Z1507 30),(R u121 Z2982 121),Z4724⟩,⟨Z715,(R u101 Z1901 101),Z3305,Z7182⟩,⟨(R u27 Z954 27),Z2342,Z3691,(R u27 Z954 27)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z1242,Z2753,Z4348⟩,⟨Z602,(R u27 Z1570 27),(R u121 Z3138 121),Z5091⟩,⟨Z757,(R u57 Z2076 57),Z3359,(R (R Z7279 u52 52) u116 116)⟩,⟨(R Z1037 u116 116),Z2388,Z3780,(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1114,(R u40 Z2450 40),Z3875⟩,⟨(R u1 Z417 1),(R u27 Z1395 27),(R (R Z2906 u104 104) u116 116),Z4512⟩,⟨Z672,Z1649,(R Z3210 u94 94),(R (R Z6874 u52 52) u116 116)⟩,⟨(R Z828 u72 72),(R u108 Z2261 108),Z3463,(R (R Z7528 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z63 65),Z1167,Z2537,(R (R Z4024 u8 8) u72 72)⟩,⟨Z504,(R u91 Z1429 91),(R u57 Z2950 57),(R Z4660 u56 56)⟩,⟨Z689,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z3277,(R (R Z7043 u34 34) u98 98)⟩,⟨Z920,Z2299,Z3593,(R (R (R (R Z7763 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨(R Z164 u8 8),Z1202,(R (R (R Z2644 u99 99) u116 116) u123 123),Z4180⟩,⟨(R u91 Z558 91),(R u30 Z1512 30),(R (R Z3074 u52 52) u59 59),(R (R Z4755 u8 8) u72 72)⟩,⟨Z726,(R u101 Z1941 101),Z3312,(R (R Z7192 u34 34) u98 98)⟩,⟨Z985,Z2367,Z3719,Z985⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z1331 u25 25),Z2790,Z4368⟩,⟨Z608,(R u91 Z1584 91),Z3172,Z5601⟩,⟨Z761,(R u108 Z2144 108),Z3376,(R (R Z7310 u34 34) u98 98)⟩,⟨(R u85 Z1070 85),(R Z2406 u39 39),Z3792,(R u85 Z1070 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1125 85),Z2464,(R (R Z3976 u8 8) u72 72)⟩,⟨(R u65 Z443 65),(R u27 Z1401 27),(R (R Z2910 u104 104) u116 116),Z4532⟩,⟨(R u30 Z677 30),(R Z1653 u94 94),(R Z3234 u59 59),Z6901⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 Z2265 108),Z3512,(R (R (R (R Z7648 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1177 85),(R (R Z2562 u34 34) u52 52),(R (R Z4040 u8 8) u72 72)⟩,⟨Z509,(R u85 Z1487 85),(R u121 Z2974 121),Z4684⟩,⟨Z699,(R u101 Z1890 101),Z3292,(R (R Z7108 u34 34) u98 98)⟩,⟨Z930,(R u101 Z2311 101),Z3620,(R (R Z7849 u52 52) u116 116)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z1225 u8 8) u56 56),(R u37 Z2706 37),Z4272⟩,⟨Z576,(R u30 Z1517 30),(R (R Z3100 u116 116) u123 123),(R (R Z4800 u8 8) u72 72)⟩,⟨Z733,(R (R Z2009 u99 99) u104 104),Z3319,(R (R Z7205 u34 34) u98 98)⟩,⟨Z1003,Z2376,Z3739,Z1003⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1356 u89 89) u94 94),Z2802,Z4444⟩,⟨Z618,(R u91 Z1591 91),Z3186,(R (R Z6769 u34 34) u98 98)⟩,⟨Z776,(R Z2168 u98 98),Z3384,(R (R Z7359 u34 34) u98 98)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2430,Z3830,(R u85 (R Z1092 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1133,(R u108 Z2473 108),(R (R Z3992 u8 8) u72 72)⟩,⟨Z475,(R u91 Z1421 91),(R u121 Z2931 121),Z4548⟩,⟨(R u30 Z681 30),(R u101 (R u65 Z1703 65) 101),Z3264,Z6917⟩,⟨Z884,(R u108 Z2272 108),Z3564,(R (R Z7682 u52 52) u116 116)⟩⟩,⟨⟨(R u35 (R u1 Z101 1) 35),(R u85 Z1186 85),(R (R Z2588 u98 98) u116 116),Z4076⟩,⟨(R u27 Z522 27),(R u30 Z1502 30),(R u121 Z2978 121),Z4704⟩,⟨Z706,(R u101 Z1895 101),Z3299,(R (R Z7136 u34 34) u98 98)⟩,⟨Z936,(R u101 Z2322 101),Z3663,Z936⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z1232,(R u101 (R u85 Z2736 85) 101),Z4308⟩,⟨(R Z591 u44 44),(R u27 Z1554 27),(R u57 Z3118 57),Z4910⟩,⟨Z751,(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),Z3341,(R (R Z7251 u34 34) u98 98)⟩,⟨Z1021,Z2380,Z3756,Z1021⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R u27 Z1372 27),Z2819,Z4464⟩,⟨Z647,(R u91 Z1598 91),Z3196,(R (R Z6819 u34 34) u98 98)⟩,⟨Z787,(R u108 Z2203 108),Z3413,(R (R Z7424 u34 34) u98 98)⟩,⟨(R u30 Z1106 30),Z2434,Z3859,(R u30 Z1106 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z1111,(R u40 Z2443 40),Z3864⟩,⟨Z406,(R u91 Z1387 91),Z2858,Z4488⟩,⟨(R Z669 u69 69),Z1626,(R Z3207 u94 94),(R (R Z6845 u34 34) u98 98)⟩,⟨(R Z824 u72 72),(R u108 Z2258 108),Z3443,(R (R Z7483 u52 52) u116 116)⟩⟩,⟨⟨(R u1 Z41 1),Z1148,(R u57 Z2503 57),(R (R Z4012 u8 8) u72 72)⟩,⟨Z485,(R u91 Z1426 91),(R u57 Z2947 57),Z4644⟩,⟨Z686,(R (R u35 (R Z1791 u33 33) 35) u39 39),Z3271,(R (R Z6942 u52 52) u116 116)⟩,⟨Z898,(R u37 Z2285 37),Z3577,(R (R (R (R Z7759 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z126 65),Z1193,Z2594,Z4148⟩,⟨(R u91 Z554 91),(R u30 Z1509 30),Z2998,Z4728⟩,⟨(R Z721 u94 94),(R u101 (R Z1904 u69 69) 101),Z3307,Z7183⟩,⟨(R u91 Z967 91),(R Z2351 u38 38),Z3696,(R u91 Z967 91)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z1245,(R (R Z2776 u38 38) u56 56),Z4352⟩,⟨(R u108 Z604 108),(R u27 Z1571 27),(R u121 Z3144 121),Z5116⟩,⟨Z758,Z2112,Z3372,(R (R Z7287 u52 52) u116 116)⟩,⟨(R Z1038 u116 116),Z2389,Z3784,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u30 Z1115 30),(R u40 Z2455 40),Z3880⟩,⟨(R u65 Z434 65),(R u27 Z1397 27),(R Z2907 u116 116),Z4520⟩,⟨Z673,Z1650,Z3211,Z6877⟩,⟨(R Z829 u72 72),(R u108 Z2262 108),Z3483,(R (R Z7529 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z64 65),Z1168,Z2541,(R (R Z4028 u8 8) u72 72)⟩,⟨Z506,Z1446,(R u57 Z2954 57),Z4664⟩,⟨(R u30 Z690 30),(R u37 Z1885 37),Z3280,(R (R Z7049 u52 52) u116 116)⟩,⟨Z924,(R u101 Z2304 101),Z3603,(R (R (R (R Z7764 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨Z187,Z1203,(R (R Z2646 u99 99) u123 123),Z4184⟩,⟨Z560,(R u30 Z1513 30),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z4758 u8 8) u72 72)⟩,⟨Z728,(R u101 Z1998 101),Z3313,Z7196⟩,⟨Z989,Z2368,Z3721,Z989⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z1347,Z2792,Z4396⟩,⟨(R u108 Z609 108),(R u91 Z1585 91),(R u30 Z3173 30),(R (R Z6738 u34 34) u98 98)⟩,⟨Z764,Z2150,Z3378,(R (R Z7333 u34 34) u98 98)⟩,⟨(R u85 Z1072 85),Z2418,Z3811,(R u85 Z1072 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1127 85),Z2465,(R (R Z3980 u8 8) u72 72)⟩,⟨Z459,(R u27 Z1402 27),(R (R Z2911 u104 104) u116 116),Z4536⟩,⟨Z678,(R Z1654 u94 94),Z3245,(R (R Z6907 u34 34) u98 98)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z2267 108),Z3545,(R (R Z7649 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1178 85),(R (R Z2565 u34 34) u52 52),(R (R Z4044 u8 8) u72 72)⟩,⟨Z510,(R u85 Z1493 85),(R u121 Z2975 121),Z4688⟩,⟨Z701,(R u101 Z1891 101),Z3293,(R (R Z7114 u52 52) u116 116)⟩,⟨Z932,(R u101 Z2313 101),Z3642,Z932⟩⟩,⟨⟨Z191,(R (R Z1226 u8 8) u56 56),(R u101 Z2729 101),Z4288⟩,⟨(R Z587 u44 44),(R u30 Z1518 30),Z3105,(R (R Z4811 u8 8) u72 72)⟩,⟨Z739,(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),Z3321,Z7210⟩,⟨(R Z1011 u52 52),Z2377,Z3743,(R Z1011 u52 52)⟩⟩,⟨⟨Z300,(R Z1357 u89 89),Z2803,Z4448⟩,⟨Z639,(R u91 Z1592 91),Z3187,(R (R Z6775 u52 52) u116 116)⟩,⟨Z777,Z2170,Z3385,(R (R Z7392 u52 52) u116 116)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z2431,Z3840,(R u85 (R Z1093 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1134,(R u108 Z2474 108),(R (R Z3996 u8 8) u72 72)⟩,⟨Z478,(R u91 Z1422 91),(R u121 Z2932 121),Z4552⟩,⟨Z682,(R u101 (R u65 Z1704 65) 101),Z3265,(R (R Z6922 u34 34) u98 98)⟩,⟨Z887,(R u108 Z2275 108),Z3566,(R (R Z7683 u52 52) u116 116)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1187 85),(R (R Z2590 u98 98) u116 116),Z4080⟩,⟨(R u27 Z531 27),(R u30 Z1503 30),(R u121 Z2979 121),(R Z4712 u56 56)⟩,⟨Z708,(R u101 Z1896 101),Z3301,(R (R Z7169 u52 52) u116 116)⟩,⟨(R u27 Z941 27),Z2329,Z3666,(R u27 Z941 27)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z1234,(R u101 (R u85 Z2742 85) 101),Z4316⟩,⟨Z593,(R u27 Z1559 27),(R u121 Z3132 121),Z4980⟩,⟨Z752,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z3351,(R (R (R (R Z7253 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z1027,Z2381,Z3758,Z1027⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2824,Z4468⟩,⟨Z656,Z1606,Z3198,(R (R Z6825 u52 52) u116 116)⟩,⟨Z790,(R (R Z2222 u99 99) u123 123),Z3415,Z7431⟩,⟨Z1107,Z2435,Z3860,Z1107⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u30 Z1112 30),(R u40 Z2444 40),Z3866⟩,⟨(R u1 Z411 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2894,Z4504⟩,⟨(R Z670 u69 69),Z1631,(R Z3208 u94 94),(R (R Z6846 u34 34) u98 98)⟩,⟨(R Z825 u72 72),(R u108 Z2259 108),Z3445,(R (R Z7502 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z43 1),Z1154,(R u121 Z2516 121),(R (R Z4016 u8 8) u72 72)⟩,⟨Z497,(R u91 Z1427 91),(R u57 Z2948 57),Z4652⟩,⟨(R u30 Z687 30),Z1818,Z3274,(R (R (R (R Z6997 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z901,(R u37 Z2291 37),Z3579,(R (R Z7760 u34 34) u98 98)⟩⟩,⟨⟨Z141,Z1199,(R (R Z2616 u52 52) u59 59),Z4156⟩,⟨(R u91 Z555 91),(R u30 Z1510 30),Z3052,Z4732⟩,⟨(R Z723 u94 94),(R u101 Z1939 101),Z3308,(R (R Z7184 u52 52) u116 116)⟩,⟨(R u91 Z971 91),(R Z2353 u38 38),Z3713,(R u91 Z971 91)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z1252 u72 72),(R (R Z2777 u38 38) u56 56),Z4360⟩,⟨Z605,(R u27 Z1572 27),(R u121 Z3150 121),Z5139⟩,⟨Z759,Z2117,Z3373,(R (R Z7288 u52 52) u116 116)⟩,⟨(R Z1040 u116 116),Z2392,Z3789,(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1122 85),(R Z2458 u44 44),Z3881⟩,⟨(R u65 Z437 65),(R u27 Z1398 27),(R (R Z2908 u104 104) u116 116),Z4524⟩,⟨(R u30 Z674 30),Z1651,Z3219,(R (R Z6878 u52 52) u116 116)⟩,⟨Z830,(R u108 Z2263 108),Z3486,(R (R Z7646 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1175 85),Z2548,(R (R Z4032 u8 8) u72 72)⟩,⟨Z507,Z1447,(R u57 Z2956 57),Z4668⟩,⟨(R u30 Z691 30),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),Z3283,(R (R Z7058 u34 34) u98 98)⟩,⟨Z927,(R u101 Z2307 101),Z3613,(R (R (R (R Z7765 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨(R Z188 u72 72),Z1206,Z2700,Z4188⟩,⟨Z565,(R u30 Z1515 30),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z4766 u8 8) u72 72)⟩,⟨Z729,(R u101 Z1999 101),Z3315,(R (R Z7198 u52 52) u116 116)⟩,⟨Z1000,Z2371,Z3722,Z1000⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z1354 u89 89) u94 94),Z2794,Z4424⟩,⟨(R u108 Z610 108),(R u91 Z1586 91),(R u30 Z3174 30),(R (R Z6754 u34 34) u98 98)⟩,⟨Z765,(R u108 Z2155 108),Z3380,(R (R Z7339 u52 52) u116 116)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2427,Z3816,(R u85 (R Z1089 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1128 85),(R u108 Z2467 108),(R (R Z3984 u8 8) u72 72)⟩,⟨Z471,(R u27 Z1403 27),(R u57 Z2926 57),(R Z4540 u56 56)⟩,⟨(R u30 Z679 30),(R Z1656 u94 94),(R Z3259 u123 123),Z6911⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 Z2268 108),Z3546,(R (R Z7650 u34 34) u98 98)⟩⟩,⟨⟨(R u35 (R u1 Z92 1) 35),Z1182,Z2574,(R (R Z4048 u8 8) u72 72)⟩,⟨Z511,(R (R Z1496 u89 89) u94 94),(R u121 Z2976 121),Z4692⟩,⟨Z702,(R u101 Z1892 101),Z3295,(R (R (R (R Z7133 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z933,(R u101 Z2317 101),Z3645,Z933⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z1227 u8 8) u56 56),(R u101 Z2732 101),(R Z4300 u56 56)⟩,⟨(R Z589 u44 44),(R u30 Z1519 30),(R u57 Z3106 57),(R (R Z4836 u8 8) u72 72)⟩,⟨Z742,(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),Z3337,(R (R Z7228 u34 34) u98 98)⟩,⟨(R Z1014 u52 52),Z2378,Z3746,(R Z1014 u52 52)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z1358 u89 89) u94 94),Z2804,(R Z4456 u56 56)⟩,⟨Z640,(R u91 Z1596 91),Z3192,(R (R Z6789 u52 52) u116 116)⟩,⟨Z778,(R (R Z2193 u44 44) u59 59),Z3388,(R (R Z7401 u34 34) u98 98)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2432,Z3854,(R u85 (R Z1094 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1137,(R u108 Z2480 108),(R (R Z4000 u8 8) u72 72)⟩,⟨Z481,(R u91 Z1423 91),(R u121 Z2939 121),Z4584⟩,⟨(R u30 Z683 30),(R u35 Z1773 35),Z3267,Z6926⟩,⟨Z892,Z2276,Z3568,(R (R Z7684 u52 52) u116 116)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1188 85),(R (R Z2591 u98 98) u116 116),Z4116⟩,⟨(R u91 Z544 91),(R u30 Z1504 30),(R u121 Z2980 121),(R Z4716 u56 56)⟩,⟨Z710,(R u101 Z1898 101),Z3303,Z7176⟩,⟨(R u27 Z945 27),Z2332,Z3689,(R u27 Z945 27)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z1236,(R u101 (R u85 Z2745 85) 101),Z4328⟩,⟨Z596,(R u27 Z1560 27),(R u121 Z3136 121),Z5003⟩,⟨Z754,(R u57 Z2067 57),Z3352,(R (R Z7254 u34 34) u98 98)⟩,⟨Z1029,Z2382,Z3763,Z1029⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R u91 Z1379 91),Z2841,Z4472⟩,⟨Z660,(R u30 Z1620 30),Z3201,(R (R Z6842 u34 34) u98 98)⟩,⟨Z796,(R u108 Z2254 108),Z3437,(R (R (R (R Z7449 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z1108,(R u40 Z2437 40),Z3861,Z1108⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13640 ok13640)
