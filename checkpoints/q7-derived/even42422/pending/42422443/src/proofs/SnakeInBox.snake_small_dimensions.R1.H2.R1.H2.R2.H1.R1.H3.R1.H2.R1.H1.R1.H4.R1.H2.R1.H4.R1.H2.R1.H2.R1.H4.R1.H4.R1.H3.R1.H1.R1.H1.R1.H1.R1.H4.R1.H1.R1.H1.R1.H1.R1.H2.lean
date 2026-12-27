import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 14228488276) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436399625) (lf 1044933529370951694) (lf 5436399625) (lf 5436399625)) (node (lf 1080992019110461608) (lf 1044916486001197076) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92368171745412) (lf 3211649) (lf 92368171745412) (lf 92368171745412)) (node (lf 10994736881380318601226) (lf 8855392002071987912728) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1098999269653364884) (lf 16577822828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946257) (lf 8191345248612301635616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838725143) (lf 954855489308098600) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 8412670153098246389800) (lf 516153) (lf 516153)) (node (lf 8265136760400524181660) (lf 8191291192222633558024) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1121531563521933496) (lf 8781695117560772362300) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572181645) (lf 1135024766928781398) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557138589) (lf 8855446067257749012544) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 8781316789903305113614) (lf 15504007331) (lf 15504007331)) (lf 70926889590849))) (node (node (node (lf 1138823) (lf 3342667) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 138550545711156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794253) (lf 16577200160) (lf 1794253) (lf 1794253)) (node (lf 1126030764565946594) (lf 8590278682) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049810447) (lf 783720903631814684) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167513) (lf 1112518865097424988) (lf 5839167513) (lf 5839167513)) (node (lf 16175177937) (lf 114360215797796) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214797321) (lf 123158389948512) (lf 2214797321) (lf 2214797321)) (node (lf 2023575) (lf 954865387127341114) (lf 2023575) (lf 2023575)) (node (lf 123710025195679) (lf 846753699786342412) (lf 123710025195679) (lf 123710025195679)) (node (lf 2072701) (lf 129757136912476) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 1117024662070427760) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 9150611997831264501844) (lf 4362592303) (lf 4362592303)) (node (lf 1062977070778040484) (lf 114358739402766) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3293535) (lf 2483134469) (lf 2483134469)) (node (lf 15503515783) (lf 131955623329876) (lf 15503515783) (lf 15503515783)) (node (lf 6376005711) (lf 2023466) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590605) (lf 1071971067906097178) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206178758790) (lf 1008913529116033048) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16174817455) (lf 8486457122796149047324) (lf 16174817455) (lf 16174817455)) (node (lf 12691900407449786155032) (lf 7674512142180183867400) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1859795) (lf 1044938474622779434) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 1080971125033140276) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 1026943871886327904) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051105) (lf 9395585036) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104664395965) (lf 8707854103567829532742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 35736342749209) (lf 138548666662936) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 9372026978707803340900) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 720657306387431444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293461))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 15637749927) (lf 136355548954736) (lf 15637749927) (lf 15637749927)) (node (lf 131956429430988) (lf 13288128563) (lf 131956429430988) (lf 131956429430988)) (node (lf 110621361578709332299202606) (lf 1062937480237760544) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516071190675) (lf 1008892084880957468) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466515) (lf 954857689606422558) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861204) (lf 936823494652805128) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547861) (lf 114357799878698) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537319477269) (lf 1035935129564659776) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026781) (lf 8412580084404233699374) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010214945) (lf 8560181039900245147660) (lf 70925010214945) (lf 70925010214945)) (node (lf 1148555360443678910) (lf 1044956068419797084) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 123708011454621) (lf 117658348077086) (lf 123708011454621) (lf 123708011454621)) (node (lf 581699) (lf 1112516660436992008) (lf 581699) (lf 581699)) (node (lf 62129454227497) (lf 9932455956) (lf 62129454227497) (lf 62129454227497)) (lf 3326245)))) (node (node (node (node (lf 155655) (lf 3277117) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 16107536496) (lf 99517145063587) (lf 99517145063587)) (node (lf 860241) (lf 12013699092) (lf 860241) (lf 860241)) (node (lf 1925227) (lf 10737680410) (lf 1925227) (lf 1925227))) (node (node (lf 106507) (lf 10470121500) (lf 106507) (lf 106507)) (node (lf 15906218149) (lf 9150548914451132366872) (lf 15906218149) (lf 15906218149)) (node (lf 6376054855) (lf 2023552) (lf 6376054855) (lf 6376054855)) (node (lf 70926084186217) (lf 8707863089876363362336) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429659287) (lf 1008913530189774888) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 8855473075661373751336) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 8707863076682223829000) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615675) (lf 127556637229126) (lf 8389615675) (lf 8389615675))) (node (node (lf 990879889489035404) (lf 1117015865977405536) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 139101174472861) (lf 9150666030031676768320) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430971941) (lf 1044913185855062030) (lf 59930430971941) (lf 59930430971941)) (lf 70926621089889))) (node (node (node (lf 1204363) (lf 3293521) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 131953878499386) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925315) (lf 12013830180) (lf 1925315) (lf 1925315)) (node (lf 1639371844329750628) (lf 13288128538) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 918828892453707914) (lf 15033172035) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16040452263) (lf 954857689472204828) (lf 16040452263) (lf 16040452263)) (node (lf 991319) (lf 1062977067421630568) (lf 991319) (lf 991319)) (node (lf 2023669) (lf 129753378816036) (lf 2023669) (lf 2023669))) (node (node (lf 88520954912905) (lf 131954482970736) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825639449) (lf 1026926279700283456) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 990868890009681932) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492541) (lf 129757271130206) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606352326799) (lf 1135043458626453624) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 9372081013107238862932) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 129751902421006) (lf 1892455) (lf 1892455)) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 136353804124246) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731143) (lf 129754385449002) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368016167084) (lf 120954869743642) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161191059) (lf 1144021517937393688) (lf 14161191059) (lf 14161191059)) (node (lf 16174817449) (lf 8855446047466539712540) (lf 16174817449) (lf 16174817449)) (node (lf 6376087579) (lf 936823494652674056) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 14764703786) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 878307492936286266) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 1035953270164340836) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329681) (lf 8117414146134136815628) (lf 70925010329681) (lf 70925010329681)) (node (lf 1139548161054572732) (lf 8191345275000580702288) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 87046201075363972919820312) (lf 11544002588) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 11806492703664705601592) (lf 9372063014101892137072) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454243941) (lf 936830091722440724) (lf 62129454243941) (lf 62129454243941)) (lf 3244315))) (node (node (node (lf 11208351879) (lf 3539315) (lf 11208351879) (lf 11208351879)) (node (lf 15637749925) (lf 139654620758136) (lf 15637749925) (lf 15637749925)) (node (lf 14295916691) (lf 13959299123) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 8560136014899087638560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190661) (lf 1080971123422527516) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 1080958479173025822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441811996) (lf 7305757404690416893960) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1040503) (lf 127551939608618) (lf 1040503) (lf 1040503))) (node (node (lf 51131384602653) (lf 1144021520621748288) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 9371972905825460846638) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890896033) (lf 8191291194421656813580) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841401) (lf 8781713150650979549278) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1008911880453079192) (lf 136350046027806) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1728707) (lf 135799081615372) (lf 1728707) (lf 1728707)) (node (lf 8121098345) (lf 108861583835156) (lf 8121098345) (lf 8121098345)) (lf 3162411)))) (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (node (lf 95119098552453) (lf 125356003328046) (lf 95119098552453) (lf 95119098552453)) (node (lf 745551) (lf 1466394) (lf 745551) (lf 745551)) (node (lf 7449960491) (lf 1062937480237678618) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155211) (lf 13087604776) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 9150666008041444212760) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951430) (lf 1044943977214443590) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192107241) (lf 8781713116566119088160) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429708439) (lf 1116985075893731368) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 1026916384095633454) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 666609712409772044) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 120960238452816) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615890572) (lf 1035953271707844708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100905906333) (lf 9372062987713613070400) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108474425509) (lf 8707583856803861233678) (lf 128108474425509) (lf 128108474425509)) (lf 116061638510497148659695712))) (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 125357211287616) (lf 11342766243) (lf 11342766243)) (node (lf 1053962173263921290) (lf 936847139790258212) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 132507057873125) (lf 15570108442) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9961593097067773902854) (lf 16107266160) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 7822203199355556839452) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967253) (lf 6051162634893771505672) (lf 8120967253) (lf 8120967253)) (node (lf 2007219) (lf 8191291207615796346916) (lf 2007219) (lf 2007219))) (node (node (lf 6789122479188201341064) (lf 1080971124630487086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825541145) (lf 963886880033259604) (lf 3825541145) (lf 3825541145)) (node (lf 1008928926708973726) (lf 87970325725196) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 68726792364093) (lf 130857453863016) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 855771900802154638) (lf 86871619387416) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114341567) (lf 9298240000213807661152) (lf 17114341567) (lf 17114341567)) (node (lf 128108608643271) (lf 8117504219226196017166) (lf 128108608643271) (lf 128108608643271)) (lf 3244303))) (node (node (node (lf 738671712145571973) (lf 3260781) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10920940888539839889416) (lf 136354475212896) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731087) (lf 12617441340) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007367613317292) (lf 127551939608602) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46731190542357) (lf 94568469520412) (lf 46731190542357) (lf 46731190542357)) (node (lf 131954281660588) (lf 8486529180390187106332) (lf 131954281660588) (lf 131954281660588)) (node (lf 14967070931) (lf 720650709988802568) (lf 14967070931) (lf 14967070931)) (node (lf 7852564533) (lf 15972810794) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521691) (lf 1116999922454822970) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 1117024660526923888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838173) (lf 120955675049996) (lf 8657838173) (lf 8657838173)) (node (lf 2089087) (lf 8707863116264642429008) (lf 2089087) (lf 2089087))) (node (node (lf 88521357631641) (lf 123155772080156) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691421857) (lf 98415417835528) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642343) (lf 7305631310497920057364) (lf 66528037642343) (lf 66528037642343)) (lf 3178785))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 12416524425) (lf 1008900884732313624) (lf 12416524425) (lf 12416524425)) (node (lf 1744981) (lf 14765416540) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 122056528871456) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 6641530511650192507012) (lf 1135014318951071772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 9371909846634584522782) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103322218709) (lf 120955406614536) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089207) (lf 120958896275516) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569869) (lf 1080980466318344259) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 8855392017465150701620) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714698912) (lf 8707854071681992327180) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023808625)) (node (node (lf 11208532131) (lf 125355600674856) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 990890333708189708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 127553281785876) (lf 136904835916005) (lf 136904835916005)) (lf 3309867)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 123157382692916) (lf 99517413499013) (lf 99517413499013)) (node (lf 876611) (lf 135805256138778) (lf 876611) (lf 876611)) (node (lf 15906726115) (lf 344090) (lf 15906726115) (lf 15906726115))) (node (node (lf 147335430619140) (lf 13087653934) (lf 147335430619140) (lf 147335430619140)) (node (lf 1062952877763625100) (lf 7822176177757792567324) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798001593970114710) (lf 1062963873282097232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194345) (lf 1062939679261016100) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214797335) (lf 107214464712756) (lf 2214797335) (lf 2214797335)) (node (lf 1564823) (lf 1116991675178090548) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664121374) (lf 7674512144379207122956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816699) (lf 130855843250256) (lf 17114816699) (lf 17114816699))) (node (node (lf 18144022421519) (lf 1144039662764933220) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401632412) (lf 9150593983432754987092) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705812644005) (lf 936826793187688462) (lf 134705812644005) (lf 134705812644005)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3342685) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 139650862661696) (lf 11745419427) (lf 11745419427)) (node (lf 15906611405) (lf 103366105989162) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 1044943972181000218) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 783713206178758790) (lf 16913031292) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953444525) (lf 9297996768450533867548) (lf 12953444525) (lf 12953444525)) (node (lf 8120868889) (lf 8117197971152999383048) (lf 8120868889) (lf 8120868889)) (node (lf 2023603) (lf 990882086565675044) (lf 2023603) (lf 2023603))) (node (node (lf 828750302635278472) (lf 878307492533633076) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 1135023665873649748) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 8560009903114404757516) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 15972958318) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140627843072142) (lf 116558433779736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 8855473108646722584676) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 8707854072781503954958) (lf 131407143526599) (lf 131407143526599)) (lf 3178773))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (node (lf 11342766245) (lf 131956697071716) (lf 11342766245) (lf 11342766245)) (node (lf 132506252353741) (lf 1112510066856788028) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438291503) (lf 7674584212968361459744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980732527781374738436) (lf 864776894858919964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483379) (lf 9298239962830412316700) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 6936714436824497684488) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 990906273405468714) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025421) (lf 963877535526600768) (lf 33537051025421) (lf 33537051025421)) (node (lf 137451571470514) (lf 1144050656337707128) (lf 137451571470514) (lf 137451571470514)) (node (lf 70925010313249) (lf 130851279847436) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 8560289170271767347292) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863954585) (lf 138548935098396) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953559201) (lf 891811141637423112) (lf 12953559201) (lf 12953559201)) (node (lf 66527500754985) (lf 8781370836397368541204) (lf 66527500754985) (lf 66527500754985)) (lf 3178789))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 9371810764144247308312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 134155184283858) (lf 15570722920) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144045712696983726) (lf 10738466848) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 1116999920575774750) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 1035922483570327592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053717709) (lf 130851011411976) (lf 139103053717709) (lf 139103053717709)) (node (lf 8658034793) (lf 130854501072956) (lf 8658034793) (lf 8658034793))) (node (node (lf 103914654638221) (lf 1144030866671910996) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187765) (lf 9372026955618059157562) (lf 106115557187765) (lf 106115557187765)) (node (lf 6778806307) (lf 666610811921399822) (lf 6778806307) (lf 6778806307)) (lf 70927023743041)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 12013649934) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 7674737328758622568468) (lf 136905372803301) (lf 136905372803301)) (lf 3473717))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 15033794656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 860231) (lf 1062947927880466446) (lf 860231) (lf 860231)) (node (lf 1117020816129425576) (lf 8781713109969049321492) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 756688309476966532) (lf 3277185) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 10994736881380117200906) (lf 9150539907251877609496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134155184283796) (lf 15973376110) (lf 134155184283796) (lf 134155184283796)) (node (lf 70926084202601) (lf 8560280130087163756576) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268893331) (lf 954870334661230632) (lf 10268893331) (lf 10268893331)) (node (lf 466983) (lf 8486529186987256873000) (lf 466983) (lf 466983)) (node (lf 9298167940976811344028) (lf 8560226073697495678984) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 136905708437688) (lf 114362497499206) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121508719730837) (lf 1144031961552699403) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472885) (lf 9150593972437638709312) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 9529671694) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889525345))) (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 105565599039546) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925325) (lf 891811143248035872) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 12616957978) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 14228217940) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026049777679) (lf 810742501396086812) (lf 61026049777679) (lf 61026049777679)) (node (lf 794711) (lf 120958292590684) (lf 794711) (lf 794711)) (node (lf 16175145169) (lf 120957285662756) (lf 16175145169) (lf 16175145169))) (node (node (lf 88520954929301) (lf 125357413204068) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361316282518) (lf 1008908582655885370) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 9395453964) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889607277) (lf 130856648556636) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88521357582479) (lf 1135039060579942512) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 9150666041026793046100) (lf 4228341791) (lf 4228341791)) (node (lf 1099005867797004452) (lf 120955809267726) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 136353669906516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 108863664209962) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590573) (lf 999920069864292378) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 1080971123154092056) (lf 1204243) (lf 1204243)) (node (lf 12953428137) (lf 8855392004271011168284) (lf 12953428137) (lf 12953428137)) (node (lf 1794139) (lf 8707529810309797806088) (lf 1794139) (lf 1794139)) (node (lf 1859763) (lf 1071960072789655594) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 1116999922052169780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 1080987067414872160) (lf 12416524441) (lf 12416524441)) (node (lf 6510338129) (lf 936825693676060684) (lf 6510338129) (lf 6510338129)) (node (lf 139104127525053) (lf 990900778263347270) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53330676293663) (lf 139648178307096) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862583841) (lf 9150666050922397696102) (lf 70922862583841) (lf 70922862583841)) (node (lf 9076870068535266164902) (lf 81366679240724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326229))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 138554572243056) (lf 128104447402121) (lf 128104447402121)) (node (lf 16107962577) (lf 13289021510) (lf 16107962577) (lf 16107962577)) (node (lf 110621361574202983892762670) (lf 87969520500768) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117108257235091) (lf 1008913529384468508) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 963864888861179934) (lf 1482805) (lf 1482805)) (node (lf 12839366271999406669852) (lf 1044909887320309768) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547829) (lf 1062970465587003434) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521685) (lf 1080971125838446656) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311931) (lf 8486367060699206123566) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025212113) (lf 8781541968785162420236) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148555360443547838) (lf 8781713149551467921500) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123708011454617) (lf 123155906297886) (lf 123708011454617) (lf 123708011454617)) (node (lf 680003) (lf 1062947927477813256) (lf 680003) (lf 680003)) (node (lf 8121032805) (lf 1044916484390076436) (lf 8121032805) (lf 8121032805)) (lf 3375401)))) (node (node (node (node (lf 286727) (lf 3309885) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 16644407416) (lf 125905424130211) (lf 125905424130211)) (node (lf 663561) (lf 16577101844) (lf 663561) (lf 663561)) (node (lf 7449976939) (lf 936836688792256538) (lf 7449976939) (lf 7449976939))) (node (node (lf 122891) (lf 13087506460) (lf 122891) (lf 122891)) (node (lf 12684992653) (lf 9150593950447406153752) (lf 12684992653) (lf 12684992653)) (node (lf 122609976631495) (lf 936857586157355078) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129722695761) (lf 999887086797176864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 1026927928699289640) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 9150620980841263448104) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 999873892657643528) (lf 1826911) (lf 1826911)) (node (lf 8523833403) (lf 129755660517446) (lf 8523833403) (lf 8523833403))) (node (node (lf 990895282853224596) (lf 1135030264486920288) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 103915996946589) (lf 9298239982621621616704) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918501) (lf 1071934784021938190) (lf 64328745918501) (lf 64328745918501)) (lf 70926621089857))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 11006828580) (lf 1925339) (lf 1925339)) (node (lf 1639378441600868458) (lf 13959299098) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7527046286980775231620) (lf 15033983072) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226767) (lf 1080958479038808092) (lf 12819226767) (lf 12819226767)) (node (lf 712729) (lf 127555362357352) (lf 712729) (lf 712729)) (node (lf 2056437) (lf 130852890460196) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349909) (lf 136352529481848) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639541) (lf 1080969475228827712) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 999876089398640652) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889361469) (lf 130856782774366) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122608365609119) (lf 1144050657881211000) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 9150593984532266614870) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 130851414065166) (lf 61029942616135) (lf 61029942616135)) (lf 3326221))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 139652339056726) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302181903) (lf 12013535274) (lf 5302181903) (lf 5302181903)) (node (lf 8855504637150434525356) (lf 1044957166320730138) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 756690508633669660) (lf 14161207443) (lf 14161207443)) (node (lf 105564794618024) (lf 9150593952646429409308) (lf 105564794618024) (lf 105564794618024)) (node (lf 14967087323) (lf 999873890375385096) (lf 14967087323) (lf 14967087323)) (node (lf 8121131061) (lf 14898937898) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236565) (lf 954870335869190202) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 1117018063457157220) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 8560136003903971360780) (lf 53332689952801) (lf 53332689952801)) (node (lf 1139548160517701820) (lf 8707854109065387671632) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10625756967207516225564) (lf 98966515908636) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11806492703664705601568) (lf 9372081028500401651824) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500755045) (lf 990873288056193044) (lf 66527500755045) (lf 66527500755045)) (lf 3277083))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 139654889193596) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698602707) (lf 13960110160) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735727) (lf 108862389141536) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136316053) (lf 1116978478823964700) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447589) (lf 1116987276192055326) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218715) (lf 8560136001704948105224) (lf 139103322218715) (lf 139103322218715)) (node (lf 974951) (lf 129750962896938) (lf 974951) (lf 974951))) (node (node (lf 33537050976269) (lf 1008922871206674499) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 9150620984139798331438) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709958095056) (lf 8560226075896518934540) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023841393) (lf 1071986462277091436) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1008911880453062808) (lf 138549069316126) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1859779) (lf 846775145632071692) (lf 1859779) (lf 1859779)) (node (lf 66528037642281) (lf 114359142055956) (lf 66528037642281) (lf 66528037642281)) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3440961) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 136351119769646) (lf 125905692598437) (lf 125905692598437)) (node (lf 876623) (lf 974874) (lf 876623) (lf 876623)) (node (lf 7181459499) (lf 11006148634) (lf 7181459499) (lf 7181459499))) (node (node (lf 1171595) (lf 1409163) (lf 1171595) (lf 1171595)) (node (lf 130304812884133) (lf 9372080980121890029592) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951382) (lf 1062958375723958342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507192107217) (lf 1062937481580478496) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642887) (lf 1116999921246863400) (lf 14429642887) (lf 14429642887)) (node (lf 1466535) (lf 837768498280611892) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 5903624713299868942348) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 122059750096976) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 1080989267981631588) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 8265105231896812109908) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681061) (lf 90169483231246) (lf 130307497681061) (lf 130307497681061)) (lf 3162371))) (node (node (node (lf 1597603) (lf 3244381) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 131954281152576) (lf 11745435815) (lf 11745435815)) (node (lf 14832771277) (lf 1112503468176310308) (lf 14832771277) (lf 14832771277)) (node (lf 139104396091627) (lf 15838576666) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961593105863866925062) (lf 16107724912) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 7822230220953321111580) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510256153) (lf 76974940848136) (lf 6510256153) (lf 6510256153)) (node (lf 2056439) (lf 8707800041680603316260) (lf 2056439) (lf 2056439))) (node (node (lf 720660063086346376) (lf 1116999921649516590) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120639529) (lf 1008922876307046484) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479582) (lf 7305631306099873546252) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 114852675792889672658419772) (lf 15570305128) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999887088878010510) (lf 92369177608216) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819325103) (lf 9372026976508780085344) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 8191291195521168441358) (lf 131407277777095) (lf 131407277777095)) (lf 3260687))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 89464347826474012186542088) (lf 138553498501216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1712209) (lf 16577429564) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1071986461069115418) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 107213927710748) (lf 46732801155093) (lf 46732801155093)) (node (lf 131954281660584) (lf 9150611967044938924060) (lf 131954281660584) (lf 131954281660584)) (node (lf 16846151899) (lf 87970057289736) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 1048618) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 1135014320964337722) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222637234) (lf 1135039059036438640) (lf 104466222637234) (lf 104466222637234)) (node (lf 6510321697) (lf 122055186694156) (lf 6510321697) (lf 6510321697)) (node (lf 70927023726687) (lf 8781650092559614853200) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 106113677910173) (lf 125354795368476) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575585) (lf 846775145363636232) (lf 12953575585) (lf 12953575585)) (node (lf 7584161895) (lf 8117288049742616723476) (lf 7584161895) (lf 7584161895)) (lf 3211553))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (node (lf 15637881001) (lf 1116987275789402136) (lf 15637881001) (lf 15637881001)) (node (lf 6241820693) (lf 16577691740) (lf 6241820693) (lf 6241820693)) (node (lf 1080995317913796782) (lf 127554087092256) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822122132367603810436) (lf 878300893987373086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460757) (lf 954857690277511208) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709890928797) (lf 122054918258696) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023655) (lf 122058407919676) (lf 2023655) (lf 2023655))) (node (node (lf 88521223348365) (lf 1080980471888609364) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658630518499585720348) (lf 9298113875234985246772) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 123709957996704) (lf 8560289126291302236172) (lf 123709957996704) (lf 123709957996704)) (lf 70927023808609)) (node (node (lf 15235063971) (lf 126455112319016) (lf 15235063971) (lf 15235063971)) (node (lf 126458200121538) (lf 1044933529236733964) (lf 126458200121538) (lf 126458200121538)) (node (lf 136905372803303) (lf 129752305074196) (lf 136905372803303) (lf 136905372803303)) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (node (lf 876635) (lf 10737836064) (lf 876635) (lf 876635)) (node (lf 16846266603) (lf 114354578341914) (lf 16846266603) (lf 16846266603))) (node (node (lf 147336437276682) (lf 13087703092) (lf 147336437276682) (lf 147336437276682)) (node (lf 1433647) (lf 8412471988117571960860) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 1044956071842349148) (lf 6510272597) (lf 6510272597)) (node (lf 16175194321) (lf 103365099356196) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143619751945) (lf 102266124656698) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023615) (lf 1135006073687605300) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424395685918) (lf 8117234002149041668108) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16846250171) (lf 13959692368) (lf 16846250171) (lf 16846250171))) (node (node (lf 34636831121423) (lf 1080990367493259366) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298010295745849426076) (lf 9298167936022699835476) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079461) (lf 103363622961166) (lf 134706081079461) (lf 134706081079461)) (lf 3326211))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 117661971955796) (lf 15503515811) (lf 15503515811)) (node (lf 14832738445) (lf 417834) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823949) (lf 990906273405468698) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86871016292486) (lf 17047249022) (lf 86871016292486) (lf 86871016292486)) (node (lf 16174669997) (lf 9371783744745506291740) (lf 16174669997) (lf 16174669997)) (node (lf 991329) (lf 8559919828922833928200) (lf 991329) (lf 991329)) (node (lf 2056419) (lf 8707863092075386617892) (lf 2056419) (lf 2056419))) (node (node (lf 828750302635262088) (lf 963877534721294388) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622837) (lf 1144030865128407124) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 720652914783420428) (lf 6510338141) (lf 6510338141)) (node (lf 139105067049149) (lf 8191291226307494019142) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 999903581552427150) (lf 117657945423896) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325167) (lf 9150621013826612281444) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 990869991937769486) (lf 131407143297191) (lf 131407143297191)) (lf 3195157))) (node (node (node (lf 2617368583) (lf 3260783) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 136354743648356) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429430988) (lf 1044938479656304700) (lf 131956429430988) (lf 131956429430988)) (node (lf 110621361578709332567834702) (lf 846764694902751264) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 83418980840616371656237074) (lf 878307490923020316) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1482931) (lf 9372026939125384740892) (lf 1482931) (lf 1482931)) (node (lf 53332555767837) (lf 90169080578056) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 1044949469739221034) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069837) (lf 1008911876090257472) (lf 51129237069837) (lf 51129237069837)) (node (lf 137451705688242) (lf 8412526041208705155118) (lf 137451705688242) (lf 137451705688242)) (node (lf 8657838161) (lf 9396289548) (lf 8657838161) (lf 8657838161)) (node (lf 140204578693311) (lf 8707863122861712195676) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 123708011454623) (lf 11544018974) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953526433) (lf 1112497968739041288) (lf 12953526433) (lf 12953526433)) (node (lf 7047274537) (lf 720657312829931540) (lf 7047274537) (lf 7047274537)) (lf 3227941))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 32438747488291) (lf 7896161310237346398232) (lf 32438747488291) (lf 32438747488291)) (node (lf 120960574963860) (lf 16577790056) (lf 120960574963860) (lf 120960574963860)) (node (lf 1974385) (lf 8117504229121800667168) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309060) (lf 1144021518340046878) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 1116987276863143976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053717661) (lf 9127854088) (lf 139103053717661) (lf 139103053717661)) (node (lf 113643749955258445950943288) (lf 12617515068) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506840682637) (lf 1008923977362178134) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021045) (lf 8855392024062220468288) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 81373390077966) (lf 15504023779) (lf 15504023779)) (lf 70927023611969)) (node (node (lf 55528894308389) (lf 12081004596) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 9530433550) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 8191291198819703324692) (lf 136904835899561) (lf 136904835899561)) (lf 3359031))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (node (lf 10773348927599102173188) (lf 15302230116) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 581641) (lf 98415821193230) (lf 581641) (lf 581641)) (node (lf 1117024664621465768) (lf 1062930884510711828) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 92369178402950) (lf 10201096216) (lf 92369178402950) (lf 92369178402950)) (node (lf 12684992677) (lf 8265105198911463276568) (lf 12684992677) (lf 12684992677)) (node (lf 1761367) (lf 16577839214) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 8707854082677108604960) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671562903) (lf 963877533915988008) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 8855464068462118993960) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 8707854069482969071624) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1121531563521933496) (lf 120959567364166) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719730829) (lf 1026943873429831776) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557073053) (lf 9298167925027583557696) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 891790796242763790) (lf 1876069) (lf 1876069)) (lf 70926889525313))) (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 123157785346106) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679499) (lf 98417296883748) (lf 1679499) (lf 1679499)) (node (lf 68727060930667) (lf 990895278289027098) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918820095354028164) (lf 14227767363) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 61027123585039) (lf 837764099160358940) (lf 61027123585039) (lf 61027123585039)) (node (lf 8120967255) (lf 1044957171353976926) (lf 8120967255) (lf 8120967255)) (node (lf 1085498367919587536) (lf 122056797306916) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84122774184073) (lf 126456924831846) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 1116994973712973882) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 891789696731136012) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727732019293) (lf 14764998748) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606352326807) (lf 1144046255204073539) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 9298239993616737894484) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 122055320911886) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 114361222430762) (lf 5436465167) (lf 5436465167)) (node (lf 130307497500845) (lf 1044956066809085978) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1812111379) (lf 1116999920173121560) (lf 1812111379) (lf 1812111379)) (node (lf 16174653609) (lf 9150539909450900865052) (lf 16174653609) (lf 16174653609)) (node (lf 6376104027) (lf 8781316786604770230280) (lf 6376104027) (lf 6376104027)) (node (lf 1728691) (lf 13288128554) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 1135014320561684532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622825) (lf 1117015864433901664) (lf 16711622825) (lf 16711622825)) (node (lf 8657838175) (lf 1071933684510441484) (lf 8657838175) (lf 8657838175)) (node (lf 1139548161054703836) (lf 8781650087062056714310) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10625612834976808796184) (lf 86871887822876) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222010401) (lf 9372026979807314968678) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076870067985174806694) (lf 846758097832853524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162395))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (node (lf 12416524453) (lf 139654083887216) (lf 12416524453) (lf 12416524453)) (node (lf 5839167571) (lf 13288529990) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090855) (lf 103364830920736) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626131) (lf 1026927927893983260) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661720085) (lf 1008900885134966814) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492374438441861148) (lf 74775380967432) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 120954869743658) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477261) (lf 1116999922857476160) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 8486529190285791756334) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212065) (lf 891789700623810572) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148553160883421374) (lf 1062970466929311836) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 864779649745649816) (lf 125354929586206) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 811075) (lf 806222408020246540) (lf 811075) (lf 811075)) (node (lf 66527500738601) (lf 103364025614356) (lf 66527500738601) (lf 66527500738601)) (lf 3457321)))) (node (node (node (node (lf 548871) (lf 3326269) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 16912842876) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094281) (lf 990890334245060628) (lf 7047094281) (lf 7047094281)) (node (lf 8255283307) (lf 990879885126008858) (lf 8255283307) (lf 8255283307))) (node (node (lf 221195) (lf 10603749406) (lf 221195) (lf 221195)) (node (lf 15906349229) (lf 9371954879332323426328) (lf 15906349229) (lf 15906349229)) (node (lf 122609976631447) (lf 990900781685899334) (lf 122609976631447) (lf 122609976631447)) (node (lf 70926084186193) (lf 8707908125872637149216) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429642899) (lf 1035935127954047016) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 9150666016837537234984) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 78074720927756) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 130855172161606) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282853224588) (lf 1144037459110920259) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139100905971885) (lf 9372026958916594040896) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604255219359170596) (lf 87970459942926) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 70926620958785))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 3154452519) (lf 138550948364346) (lf 3154452519) (lf 3154452519)) (node (lf 1794187) (lf 16577232932) (lf 1794187) (lf 1794187)) (node (lf 1639378441399517284) (lf 14764703770) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171471) (lf 15301959780) (lf 1171471) (lf 1171471)) (node (lf 16040583343) (lf 1116987276057837596) (lf 16040583343) (lf 16040583343)) (node (lf 8120885273) (lf 135805256335464) (lf 8120885273) (lf 8120885273)) (node (lf 2007267) (lf 11006902308) (lf 2007267) (lf 2007267))) (node (node (lf 101715094446217) (lf 138551552737404) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 1116998272247857216) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 1044912086343434252) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727329366109) (lf 14899216478) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218043535) (lf 1144052856904466556) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 9150666042126304673878) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118569510) (lf 9530507278) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 125359358771296) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 12616958003) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368015970476) (lf 1062971565098647578) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 945853788350218387) (lf 756690503801831452) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1080969475363537064) (lf 9298167905236374257692) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14832853203) (lf 1044909887320178696) (lf 14832853203) (lf 14832853203)) (node (lf 8389566565) (lf 15570108458) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 1008913531397734458) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064422427) (lf 1144039661221429348) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010329633) (lf 108861046964236) (lf 70925010329633) (lf 70925010329633)) (node (lf 9335178535360133824700) (lf 990906275821486160) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625756967207516225560) (lf 102265050841116) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11806492703664571351072) (lf 9372081032898448162936) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 7047274597) (lf 6936696429023057936404) (lf 7047274597) (lf 7047274597)) (lf 3293467))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160357) (lf 7822122132363240767512) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430134419) (lf 13959618640) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 114359947362336) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339626117) (lf 1116978477548462108) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447573) (lf 1135001674701570078) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709890977949) (lf 108860778528776) (lf 123709890977949) (lf 123709890977949)) (node (lf 974935) (lf 108864268189756) (lf 974935) (lf 974935))) (node (node (lf 51129237020685) (lf 1008922877850550356) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311925) (lf 9371981913024715604014) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714698912) (lf 8191345237617185357836) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023841377)) (node (node (lf 1335331) (lf 139648580960286) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 12013633548) (lf 1630279) (lf 1630279)) (node (lf 7584161833) (lf 120956211920916) (lf 7584161833) (lf 7584161833)) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 102266661453876) (lf 125906229469349) (lf 125906229469349)) (node (lf 647179) (lf 2023450) (lf 647179) (lf 647179)) (node (lf 8255266859) (lf 936838887815544858) (lf 8255266859) (lf 8255266859))) (node (node (lf 1155085) (lf 1409091) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 774706007795548188) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108003719927611542) (lf 108863664685126) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16175194349) (lf 11006197796) (lf 16175194349) (lf 16175194349))) (node (node (lf 7895918115861830975622) (lf 1135014319756378152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466519) (lf 864790096044884020) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 6936642381429482881036) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816747) (lf 127557308317776) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022454287) (lf 1117018065000661092) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401697964) (lf 9150548947436481200212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081112293) (lf 7674584203072756809742) (lf 134706081112293) (lf 134706081112293)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 136352327729216) (lf 11342766215) (lf 11342766215)) (node (lf 15906513101) (lf 1044933530847346724) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639781) (lf 15972810778) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9961593105864873598986) (lf 16643981379) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071961176664227982) (lf 9371756723147742019612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 991317) (lf 7305541231908302716936) (lf 991317) (lf 991317)) (node (lf 2023651) (lf 8781587017975575740452) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635278484) (lf 1135014320159031342) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 1026937274816561236) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621446814) (lf 7674566187574735667212) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 114852675792889672658288700) (lf 130857722298476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581619609750) (lf 11543969816) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325087) (lf 9298276029010826690656) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 8781587005880947834894) (lf 131407277777063) (lf 131407277777063)) (lf 3293455))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 139653010145376) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7584096337) (lf 891816092325429308) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574827) (lf 129750962896922) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801187861) (lf 878300893853155356) (lf 46732801187861) (lf 46732801187861)) (node (lf 131954281644200) (lf 9150620974244193681436) (lf 131954281644200) (lf 131954281644200)) (node (lf 1126021967399051474) (lf 8560009900915381501960) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16712114405) (lf 936857579513495594) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 1144021520219095098) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004373065261234) (lf 1144046258291196016) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010313297) (lf 127552744914956) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634747966) (lf 999913475076243536) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954589) (lf 131951865233436) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953559225) (lf 12013600776) (lf 12953559225) (lf 12953559225)) (node (lf 62129454243881) (lf 8560009907512451268628) (lf 62129454243881) (lf 62129454243881)) (lf 3277089))) (node (node (node (lf 2751668233) (lf 3219847) (lf 2751668233) (lf 2751668233)) (node (lf 15637749897) (lf 9371756720948718764056) (lf 15637749897) (lf 15637749897)) (node (lf 121510330785941) (lf 14899634270) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144046262788374702) (lf 129753110380576) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230220957885309074) (lf 954870333990141982) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 1008900885806055464) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218701) (lf 127552476479496) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023639) (lf 127555966140476) (lf 2023639) (lf 2023639))) (node (node (lf 103914654638229) (lf 1117009268907638868) (lf 103914654638229) (lf 103914654638229)) (node (lf 11658900736126696767516) (lf 9371954894725486215220) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 123709823778976) (lf 8781695091172493295628) (lf 123709823778976) (lf 123709823778976)) (lf 70927023808577)) (node (node (lf 15235080355) (lf 131952670539816) (lf 15235080355) (lf 15235080355)) (node (lf 117661100425350) (lf 1112516660705427468) (lf 117661100425350) (lf 117661100425350)) (node (lf 132506789404841) (lf 130851816718356) (lf 132506789404841) (lf 132506789404841)) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 131953475846196) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328519692063621130) (lf 12013797408) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040943843) (lf 127550328487962) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206980094170578948) (lf 13087752250) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 25841409253391) (lf 8486258964412544385052) (lf 25841409253391) (lf 25841409253391)) (node (lf 712789) (lf 1112516666074136668) (lf 712789) (lf 712789)) (node (lf 132507057856721) (lf 7305757420083579682852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214797333) (lf 107214867365946) (lf 2214797333) (lf 2214797333)) (node (lf 1368215) (lf 1144013272942362676) (lf 1368215) (lf 1368215)) (node (lf 123710025195735) (lf 8559955859918876213260) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846119099) (lf 122060555403356) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165839) (lf 1117019164512288870) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808193998979228) (lf 8486529211176512684116) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008067021611234) (lf 8781496933888400261134) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 123159530176596) (lf 11745419399) (lf 11745419399)) (node (lf 15906480269) (lf 1466410) (lf 15906480269) (lf 15906480269)) (node (lf 132507057823917) (lf 999913472794427418) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95667109314694) (lf 878287699444989976) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953444521) (lf 7822284264148849655836) (lf 12953444521) (lf 12953444521)) (node (lf 8120967193) (lf 78074452492296) (lf 8120967193) (lf 8120967193)) (node (lf 2056403) (lf 1062939680603734052) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 1008913530995081268) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 1008923975818674262) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051153) (lf 90169349013516) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527069) (lf 8781587036667273412678) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 9150666049822886068324) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394310) (lf 8781713106670514438158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227925))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 138553766936676) (lf 128104447402149) (lf 128104447402149)) (node (lf 15034097868) (lf 1112516663926652988) (lf 15034097868) (lf 15034097868)) (node (lf 110620845065368920025317422) (lf 10737762336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980840616371454885892) (lf 954848888547205148) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1532083) (lf 9298275991627431346204) (lf 1532083) (lf 1532083)) (node (lf 68725987057693) (lf 7674584199774221926408) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 1062963868517138474) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569883) (lf 1008913531800387648) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 7084387489496965791790) (lf 1548349) (lf 1548349)) (node (lf 6510223393) (lf 7674737324360576057356) (lf 6510223393) (lf 6510223393)) (node (lf 140203773386943) (lf 999920072146010204) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677893785) (lf 98966650126366) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194305118368) (lf 936847137911209992) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642341) (lf 90169885884436) (lf 66528037642341) (lf 66528037642341)) (lf 3260709))) (node (node (node (lf 756688309476966532) (lf 3408255) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 10994520702000933650442) (lf 8265096191712208519192) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1098999269653364884) (lf 15838576691) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946281) (lf 8191291205416773091360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 107213927809064) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 1144008874627416104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053652125) (lf 7674737322161552801800) (lf 139103053652125) (lf 139103053652125)) (node (lf 136905641238713) (lf 8560181066288524214332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719763613) (lf 1026938375871692886) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021037) (lf 9298113881832055013440) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 8117234003248553295886) (lf 15369789603) (lf 15369789603)) (lf 70926889590897)) (node (node (lf 10773132748219717271556) (lf 12483657786) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 663623) (lf 16577052686) (lf 663623) (lf 663623)) (node (lf 136905372803241) (lf 8560280123490093989908) (lf 136905372803241) (lf 136905372803241)) (lf 3408183))))) (node (node (node (node (node (lf 548869) (lf 3178813) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 15436447846) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047012361) (lf 98416223141908) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621449384) (lf 846764694902669338) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 92369178402948) (lf 13087473688) (lf 92369178402948) (lf 92369178402948)) (node (lf 11611185293) (lf 8855401009271242670104) (lf 11611185293) (lf 11611185293)) (node (lf 6376054867) (lf 1466496) (lf 6376054867) (lf 6376054867)) (node (lf 70926084202577) (lf 990879887542419488) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893319) (lf 1008898684836642856) (lf 10268893319) (lf 10268893319)) (node (lf 1515699) (lf 9150611973642008690728) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 990866693402886152) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 136905708339384) (lf 122059079008326) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 846764701413179532) (lf 1080987068958376032) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139101174472877) (lf 9371954901322555981888) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930430972003) (lf 990869989521309710) (lf 59930430972003) (lf 59930430972003)) (lf 70926889394241))) (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 125356808634426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794243) (lf 846775147242684452) (lf 1794243) (lf 1794243)) (node (lf 13429788193594314408036) (lf 1044938474622779418) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 918828891447050372) (lf 15033524320) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745419407) (lf 864785696924631068) (lf 11745419407) (lf 11745419407)) (node (lf 6510272537) (lf 135804585246814) (lf 6510272537) (lf 6510272537)) (node (lf 111830139851395718072385586) (lf 127554355527716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88520954929289) (lf 131952938975299) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639465) (lf 1135009372222488634) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 936825693675929612) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 127558247841886) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105014166282383) (lf 1144046259834699888) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 9372026969911710318676) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611172) (lf 127552879132686) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260685))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 123159664394326) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 127555362160682) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167116) (lf 1062970465587003418) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 10134659219) (lf 10134659219)) (node (lf 16174817453) (lf 9298113862040845713436) (lf 16174817453) (lf 16174817453)) (node (lf 6241869851) (lf 9127018504) (lf 6241869851) (lf 6241869851)) (node (lf 9224480056518695862450) (lf 13959299114) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957988797898440714) (lf 1144021519816441908) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 1144037462198173792) (lf 16711622809) (lf 16711622809)) (node (lf 6510338081) (lf 103363488743436) (lf 6510338081) (lf 6510338081)) (node (lf 1139548161054703804) (lf 1062958372301406278) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10625756950164884652056) (lf 92369446043676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862567457) (lf 9298276037806919712880) (lf 70922862567457) (lf 70922862567457)) (node (lf 1908841) (lf 9932324884) (lf 1908841) (lf 1908841)) (lf 3195163))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (node (lf 11342749833) (lf 138555109113976) (lf 11342749833) (lf 11342749833)) (node (lf 14430150867) (lf 16577511494) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 8117414157129253093408) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339658901) (lf 1035935127148740636) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 1026915283644481566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492372788973043740) (lf 103363220307976) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 991351) (lf 1062971565098647594) (lf 991351) (lf 991351))) (node (node (lf 51129505521677) (lf 1135014321366990912) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860085) (lf 9150611976940543574062) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025113761) (lf 8117504218126684389388) (lf 123710025113761) (lf 123710025113761)) (node (lf 9408965512754617893054) (lf 1071977666184069212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008911880453079196) (lf 131951999451166) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630403) (lf 98415686270988) (lf 1630403) (lf 1630403)) (node (lf 7047258153) (lf 8117414150532183326740) (lf 7047258153) (lf 7047258153)) (lf 3522857)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 17047060606) (lf 125906229436579) (lf 125906229436579)) (node (lf 860169) (lf 98417028366362) (lf 860169) (lf 860169)) (node (lf 7315742763) (lf 1044923081459761178) (lf 7315742763) (lf 7315742763))) (node (node (lf 352267) (lf 13087522846) (lf 352267) (lf 352267)) (node (lf 15906218125) (lf 8855464059666025971736) (lf 15906218125) (lf 15906218125)) (node (lf 122609976533143) (lf 999907980940656710) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084153425) (lf 8781695102167609573408) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10671546503) (lf 1080971124227833896) (lf 10671546503) (lf 10671546503)) (node (lf 2023609) (lf 9372026945722454507560) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 7674485122781442850828) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 13288603718) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651824268) (lf 1144037463741677664) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100905971869) (lf 9298276011418640646208) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132963) (lf 7674566188674247294990) (lf 130307766132963) (lf 130307766132963)) (lf 70926084087873))) (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 123158187999296) (lf 6912548903) (lf 6912548903)) (node (lf 1925259) (lf 891811143516471332) (lf 1925259) (lf 1925259)) (node (lf 1639378441600868452) (lf 14898937882) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9961448981879698046982) (lf 15436636262) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16040452239) (lf 1135001674567352348) (lf 16040452239) (lf 16040452239)) (node (lf 794709) (lf 129754385612908) (lf 794709) (lf 794709)) (node (lf 2007251) (lf 8117504231320823922724) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349897) (lf 139651064365182) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 1135012670757371968) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621479638) (lf 6936696424625011425292) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 68727329235005) (lf 129757942218856) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 122608365592719) (lf 85772107743256) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 9150666047623862812768) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777123) (lf 8191246159524894654478) (lf 131407277777123) (lf 131407277777123)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378440740) (lf 131956428636256) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6375989263) (lf 12617932860) (lf 6375989263) (lf 6375989263)) (node (lf 9298226494919463764140) (lf 1071984262045827098) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 878294296783290396) (lf 1220629) (lf 1220629)) (node (lf 131953073684648) (lf 9371954881531346681884) (lf 131953073684648) (lf 131953073684648)) (node (lf 16846135515) (lf 6051252706886319079432) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 15838576682) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477275) (lf 1080971125435793466) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 1117019162968784998) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321745) (lf 114358605185036) (lf 6510321745) (lf 6510321745)) (node (lf 1139544861982818492) (lf 8560289163674697580624) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10625756967207516209176) (lf 116558702215196) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575613) (lf 806225706286743560) (lf 12953575613) (lf 12953575613)) (node (lf 57731273498665) (lf 87970862596116) (lf 57731273498665) (lf 57731273498665)) (lf 3326235))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 954857689203769368) (lf 128104447385737) (lf 128104447385737)) (node (lf 8043744303020015894674) (lf 16577593424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 120957017227296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 1116999920441557020) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 1144008873956327454) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053766813) (lf 114358336749576) (lf 139103053766813) (lf 139103053766813)) (node (lf 2040055) (lf 114361826410556) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569877) (lf 1026937276360065108) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 8412670159695316156468) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095008) (lf 8560280119092047478796) (lf 123709958095008) (lf 123709958095008)) (lf 70927023841345)) (node (node (lf 2885984291) (lf 11544100904) (lf 2885984291) (lf 2885984291)) (node (lf 6912925767) (lf 16577036300) (lf 6912925767) (lf 6912925767)) (node (lf 8121032745) (lf 122055723565076) (lf 8121032745) (lf 8121032745)) (lf 3260715)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 105565196386356) (lf 125905424130181) (lf 125905424130181)) (node (lf 745539) (lf 135804584968218) (lf 745539) (lf 745539)) (node (lf 16040960235) (lf 103358119886874) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094170578948) (lf 1597612) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304812884109) (lf 6862900449926877265948) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553853078) (lf 1044949474772582480) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507192074449) (lf 936838887815594020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 1144021519011135528) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 1008905284121002036) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 81373255860236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816731) (lf 129756331606096) (lf 17114816731) (lf 17114816731))) (node (node (lf 52229017165851) (lf 1135032463510175844) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697948) (lf 8412724220483030745172) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307766132901) (lf 9529802766) (lf 130307766132901) (lf 130307766132901)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3293533) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 138551351017536) (lf 15503532199) (lf 15503532199)) (node (lf 14027432077) (lf 98417297588260) (lf 14027432077) (lf 14027432077)) (node (lf 130307900350637) (lf 1048602) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 81605370723245044522893318) (lf 16644595832) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745468585) (lf 7822257242551085383708) (lf 11745468585) (lf 11745468585)) (node (lf 696345) (lf 7674476113383164837896) (lf 696345) (lf 696345)) (node (lf 2023635) (lf 8707854084876131860516) (lf 2023635) (lf 2023635))) (node (node (lf 828746454143238280) (lf 878304193998700596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622761) (lf 1117009267364134996) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530088606) (lf 8117288045344570212364) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067180253) (lf 15838740588) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581619609742) (lf 102264782405656) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325179) (lf 9372063005305799114848) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 936826796409225230) (lf 128108608413863) (lf 128108608413863)) (lf 3326223))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786378424328) (lf 126459138850916) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1513271053890756686) (lf 990895284127760444) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856897071) (lf 90170691190816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83417800140907063963435012) (lf 878304192388087836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434227) (lf 9150666010240467468316) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 8707583853505326350344) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 1044943972181000234) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237069845) (lf 954870336271843392) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004373065261234) (lf 1135043457082949752) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555735073) (lf 129751768203276) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138711704186634616894) (lf 8781713142954398154832) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677910169) (lf 136349911810076) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171361) (lf 16577003528) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032807) (lf 8707583860102396117012) (lf 8121032807) (lf 8121032807)) (lf 3326241))) (node (node (node (lf 9740061028098481635332) (lf 3375485) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128105521160329) (lf 9371783742546483036184) (lf 128105521160329) (lf 128105521160329)) (node (lf 134705007206549) (lf 16577708126) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144046262788341934) (lf 130852622024736) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230218758660702340) (lf 1080971123556745246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 1026915284315570216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218653) (lf 129751499767816) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 129754989428796) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 1135023667417153620) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900736126696718364) (lf 9372026952319524274228) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6913040483) (lf 1044912087954685964) (lf 6913040483) (lf 6913040483)) (lf 70927023743073)) (node (node (lf 1017911383462019235) (lf 136350717116456) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 126457193447558) (lf 9529876494) (lf 126457193447558) (lf 126457193447558)) (node (lf 136904835915945) (lf 9933160468) (lf 136904835915945) (lf 136904835915945)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679555) (lf 10738393120) (lf 1679555) (lf 1679555)) (node (lf 16846282987) (lf 130849266024474) (lf 16846282987) (lf 16846282987))) (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (node (lf 34637770743823) (lf 9150341751067296202780) (lf 34637770743823) (lf 34637770743823)) (node (lf 8120885333) (lf 1062970470351863900) (lf 8120885333) (lf 8120885333)) (node (lf 16175177961) (lf 108862657576996) (lf 16175177961) (lf 16175177961))) (node (node (lf 1677893641) (lf 107215270019136) (lf 1677893641) (lf 1677893641)) (node (lf 2023591) (lf 864793394579767354) (lf 2023591) (lf 2023591)) (node (lf 140202833862875) (lf 720652908340920332) (lf 140202833862875) (lf 140202833862875)) (node (lf 9372081034554964132026) (lf 127558113624156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915351) (lf 1135033563021803622) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592315) (lf 8855464092651374805076) (lf 4362592315) (lf 4362592315)) (node (lf 9003074085041039229092) (lf 108861181181966) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 126458065109076) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 974890) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091565) (lf 1062963868517138458) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95668115988618) (lf 878307490654584856) (lf 95668115988618) (lf 95668115988618)) (node (lf 16174669993) (lf 8265096193911231774748) (lf 16174669993) (lf 16174669993)) (node (lf 991257) (lf 81372987424776) (lf 991257) (lf 991257)) (node (lf 2056371) (lf 12616957994) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 1035935128759353396) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526425) (lf 1144031964640034902) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 7674584201973245181964) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664527037) (lf 8560280150977884684358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53328528793629) (lf 131951596797976) (lf 53328528793629) (lf 53328528793629)) (node (lf 9371810785588751483038) (lf 9298240002412830916708) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266394278) (lf 1062927585975828494) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277077))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 11342766217) (lf 131956831289446) (lf 11342766217) (lf 11342766217)) (node (lf 16107839692) (lf 1071960077420576828) (lf 16107839692) (lf 16107839692)) (node (lf 110621361578709332567638062) (lf 1044923081459843104) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980840616371656237060) (lf 954870333855924252) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466531) (lf 9372080982320913285148) (lf 1466531) (lf 1466531)) (node (lf 68725718556701) (lf 9127149576) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 1071971067906097194) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 1026927930309902400) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026805) (lf 8264979110216524578862) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838113) (lf 8117459182130410602508) (lf 8657838113) (lf 8657838113)) (node (lf 1148555360443678942) (lf 8707908158857985982556) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123705863938201) (lf 102265185058846) (lf 123705863938201) (lf 123705863938201)) (node (lf 1597507) (lf 990890333439754248) (lf 1597507) (lf 1597507)) (node (lf 7584161893) (lf 7674584206371291693076) (lf 7584161893) (lf 7584161893)) (lf 3309861))) (node (node (node (lf 83572078723204) (lf 3441023) (lf 83572078723204) (lf 83572078723204)) (node (lf 10994736874783047434250) (lf 8412670144302153367576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134154714497172) (lf 15839158380) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084202605) (lf 936836692013875232) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080563219) (lf 878307491728326696) (lf 2080563219) (lf 2080563219)) (node (lf 9002857884217955877012) (lf 8412499016312405999656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9298167940976811344076) (lf 8117504215927661133832) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 136905708437736) (lf 8560280145480326545468) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 103914386137229) (lf 1080981571400237142) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557138605) (lf 9371900858127027437632) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772475619) (lf 8707529813608332689422) (lf 15772475619) (lf 15772475619)) (lf 70926889590881)) (node (node (lf 10773348927599102173218) (lf 12886310976) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7047094343) (lf 990890333842407438) (lf 7047094343) (lf 7047094343)) (node (lf 9150666052579048063144) (lf 8707863083279293595668) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p33227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349a86cc29b032602fa86bc375028a3e2c40350d582b2382a869c5850c51434621b845ea19f1d6436350cd820a0d0a865c1970a8e432609081c6a18f20c4412484f909e21d441250c5886e11723ddc8750f75430e3d387d5039d43062b1843308b942fe34b845a892b14bc37a811109291ef643587bca17b071485dc7c510e61f42821c4cb208542e602f804501011f5e40787d690f71bd443d50b78c3e187436340bf812602fa849d093069a1fbc3e58144a16b011c0414f3d9e8a3cf42268f3a9e8b110c2208f44a167031406b50b182ee1402857c75d0a6542b6024812f04d6021a855c4330ad21172277c4ef08610d563898354a1530fac36350a7808a0292852c34d06e9428e29f84e4a12710542099092a1431fa44265031882a1044818509f8a72118284ec47101ed202642e88088f57203c3d5509b80be3f023eac85d0fa942660b2814f1a4920c643a8830a12f1bd424a50958126421400b80baa1270d341405091899614ca847c4451b3d423636e8746a10f0244843508b82d21392844c093210d41fe01c907ea10f017c05d50858876024c841c17b0149420601c8098a0ff104c835507d8dea1bc429b507b8dea1bc4297507986261b0c2df5077884616cc34c8672a0eb05f40f55073829a025c062902e8f9721743e55071869a3972837c55d1a6141b603283f6a0d7417404c5069850a0b2a833c73102e218ac7c2809aa0cb18ac831c853106d418620f842520bf0b8416f8034a0bb3e14315505b8a9e157474050598b660fda82bc1a90a61415682a90570a86153c7ae5057a0aa3d3429d8f54a0ab15142ad85511e91414e7bd83f6a0a309dc0968082812f022401f815f012d0d0e040807f068604d2827c1a3034e0c8a826c03f013a3e1431448539086214a825c42b0a61412608684929ff71bc41db8ffa8ec71bc43b1504785b6039c19c82fa86a70b741a95045861a0c240dd50438aca1412410c821083941063d5880f10550d4e1da83528e071bbc381503f807e02623cfc86b0f3d1c1e37787069f571bbc7d5481190220ba281ec3471f5540ee2fe870486a30b6409e8350a0730b641a85037861a0c240d843c986ba0f2281ac81107911c163778704a06713240d08142a06303140a1502f828640b67c587a090f7119c24a480190f6200219ec15b1b8d08de11b85c085f31b6c19e82db0706085417c502b9b9e345c0a68dc6a05337bc6e381a11af5409e2c786c69feb1bbc1a28ff4a04b1bbc7fa50238db618e43a2502184660ad280fc5fd10c940761dd867290db1b6c4364fa1860a3e843f1501b8dbe0bf280cc16f1a510ba616b82e8a02f1bc4386875ea02b0b6c1c183350dbe0bea3f2c8630fc9404e36d874885ff0b6c17f500185ba4002808c70d0e8d21c63f2886310e121b631c87468fef1fdc43641b7875e06c20d9c1b3063206da807c1571a3d40360e3900b8f4621d43e950098db618e42ce90078d761d126e2cdc502b6379a802c6df0e91400e7228d6f029a3a0a800c3ab06a5212e431884a9fff1bbc36a8ffd06161c02432c6ef0db20cec380479d8f3a21943534ffd8af61702408c8110fef21e43fb4ffb8e321d8a3fdc79d0ff60c127fcc66905693fde11f86690b853fd636987009b83059c6e04ff38d7e0c8a7f8c6e305f93fbe37883bb0ec61d9435f82a906453fb63868745051a1d227f5c15b029a374a7f4c2dd0de21c643634fe785b60be217ec2db05f90d3e38482d9069d3f96307862a9fc71c343b04fe182ee07aa7efca73096229ba7eec109026d3f6e0f882428f7f21743df474f88ce11fa17bc2db05ed1d2e3a786ab0e95244616e871306b1241e37786d50e09240616e83528b4f241c48884b112011686379823b0b0216fa09dc5a10d5a169a099c13b061a04ca7eccb8717661e2c5db4fd786120c5c13c4bc797122f1c3b78bc89fab1b842ce4fd387621d8a7e8c139026e3f3e0b98fcd8122012c0524fcb81220a5421e804d014d3f2621d804b030202921fbc3e707ed3f1e37783450e0d2a263448bbc89072a2418c876488f711ec35784829f8b1aac35e847895170a1c0534a898de2124c35e875e950b08dc2e14705868a1c12541ca8515062a2424d8a8a9f870d1c3834a8594f62a1424f8a7c94f712942588a7a9f83024c05e4fbf847e15ec2df4fbd8daa1bfa7c1c0911f0509fe047827e8fd321cc3f44fbb866a0f7241ac7a70fe3217441a47998f321fc27dcc61708613ede09480f09f6b1a8423047df90861f7a7d9c4d10d8d1fae43a87ea9f6302cc7c3cf870fd53ebe1228f8180823e0404c4fad8d2e117a04cc08901313eae36987028167022c0594fa9804a00747d3c2750101205e43988169f4b183c3144fa3860a1fd47d0c87b0ff53e7e1d682b49f3b099c0404f9b806600942d983f69f33046c0e34f978fd221cc3d04f9580ba02ca7c9c26f01013e4621a869308bd3df61de870d1ef93e3e3d087ad90e61eb27c6c12706453e2e43987c49f131f1c7c3c8750f5d3e1642988430f513e0e21b80a69f0308043d287db90d61f6a7bfc5890c513df637885270ec53dee379823706450d5e1db871906ad3de619f81dd02693dde378866f1eeb08fc2e24f739ee62f0c2f08b0a9ee717242e78b0c9ee308dc2df4f6f8212124a7b6c27304c20c8a1fdc06d07f50846192835f0791081e10382110069) (ReplayFast.packedGroup 6 0x7440d381a3235321ac03e48638f521e843cc87ad10c5469e7c680849fd70a247f551a58f5e468e3d1809aa32f07bc8cb51a18fd245fa8cfcf8f013946761db87190ecd409e2ca9026a33729ec209827ea33311441508a7aa32f02748cacf9704fd464e05d8067064546462338492a31f185c8c6c6950c95462e3e5841ca313185c348864a9f3b012402f8f9ca30f132441087cf02853fae024869504ce0b3c88182d505523e347f55185898a138a7c6c12f1f19460e2478114a2b713148ad51818f5602728bfc7a1013945f637c8b98a2f71a7c2cb864aa2f31b743a45177809a0a1c051517584de01f28b9c06500fd45c60628157028545be14d827e82170c8c085810f006945b63d680b0a2d71f2c3d980b0a2d303140a151678cf60914169516588fe141a8b1c0b722c33e1c13f515f83de09fa8aec5b307e5456e29d84e2a2b33e2405b515780ca00d28aac0cd0069005630781ef002a20828a7d14f04fd454e41784e2a2a3440403e514f8fe620828a6c5b30c013cf60f98f3ca29709d48a4c1290109451e35e9096a28b09d41695143854209fa8a0c5a9090a0e7a89fc1f1006944f62638144a27705b401f809ca273106c2725137824e21aa89ac47309c544ce2d4839ea26321ac0425119809e4462892c129224944be0328080a2573e2c263912b028521fe182887ea25b3e2c2638147225700443fe5129898e449e0628146a24b099c04251238092099c03e510787a6441a890c039013942d609490b4a23f0abc7e0507390d60202826c5b30ce540ce2648846a05f01540584feba20e01f27a2c12302560c8a79ec5910b5e160a545c2af017d29ee02a80b2910701ac06048798b6a090a43ac1a1102a21ce00480b090df01ac82c486b84be09c4191486980d602ea433c0550f421eb405948638166002c13f485d811a41ca42bc0892099211e01f902e902b0234819475782a63faa241c6f109051d560488a8a8dd712f453d427d811e09f2141c08f050516b637585ac8503023c14046fb8dce1bea374c6e90ead0fc63748754873f0f841f84141811a05020a3c08d028d05160468144828702340a140b5811602d2173c2d705cd02be04580ae816f022c05b40b1811602c2108c39f0421026e044809a813b022404e435585ba0d52407cf3d087e3d12402c81510091f9e40a87e6860b21bc1824015901e0052406c80f10191fce40787f28fc3203c3f047cf901e1f3a3e1c80f0f851ede40787b6903321d440c484390c6211a41dc87910cd200e43c88029017210c405482d90ba220a3cac86b0f29207e435882c8ffb21cc3fe479390e61e4a40ec87310ad206e439883a8d4f21a4353441d903a107240cc81b08391ffe40f841c8ffb206420e43058ffe0c123cdc7fd060900563cd80148f2f1e5c00a47958f2a00523c9c79300293e56225808b1f2940f6377903c846f1bcc11b504988da41227f1c6f11fc53fde3798ff69fff17c47ff4ffd8de63ff27e9c6f11fa53f0e3778fc29f7b1bbc7de4fbf8de63efa542c6f315090fce1f383f28183024c06043fb87ce0fea3afc6f10ebd0d6e16e835a86b30b741ac47678de21d9a3b0c6f10ec111be1f4846e8153024405440ab812202aa051c09101451c0637787008dff1bbc37f47658de21d92066c2e101990bee16d82fa8b831bcc2e04f758de63dd22e2c6f30b8916f637985bc9ee31bcc7b845bf8de616fa2e1c6f30b850fe61f383f887eb0f9c1fa458387d6160a0fbc2df03ed02ee04980ba814f024405340a5812202927b7c6f51edd124637a849089331bd424c44938dea124a24bc6f5092d41e635c9078920f17ec483485b8cbe146442d883f90ba20fa817c08902a60314817809ca23b019488dc0491f394466191812b05de03c27a9c7531791133e2678f52a22f1be4530511580ca444e0949111808e01fa05cc12921e209c412f904f01720792887c2a71fb54436153832290bf210c42f510b8ea6197a82bc4cb0aca415a884c2af0ce502e6827809307a60af419180670171441e1ed9100a20b013c111510180c24402881c3d3055a0b4a880c0630645420e048843b210543fe305865ea1fb132c2b28530a14f024421d817b214d021e13a8085810a005c04350938e621392828c04720a1105620a8411212508a61368322844308a400e8220817b024c03482b101793d4e26686c69e7b3cf422384491ea543ee85b8670a1b709dc19150d5a1b6435469a50f98f321f323e3c8750f8d382e87c815d02d2382a87cce7b029e38ea712c6070c0a15ec2e24e078fa6073a591c34d164534867038d2f1a4205446a44e079c0e05340b38e249c0f399c0ad8e068f4721d43d14c5998ae31641914e438ace11726c3c3e9086135f677887271df535e66be815d02de35e26becd7d02aa361a1abc2dd06ad35b626585009a57390c6b6815d1a55390e0ac81711c8543de38b8762a1eb1cc431550f38ace118a878c05f21693f260488fc89a3f347c0b2814f02d234a268fd0f102e2057468f50f19a6e056470650d7869a435a877c43708c143b62ac84e4a1d70d3473050e98e521cc46dd50e79a0e101c7b050e58d8e42dc1f58430a1c71ca43988e868f8b1f1406c88730f71349e693815902e238ea693cd6702ba349a870c4071ad5219e43386a6a1af105420890d6a1bf101467f50dd804a088a86dc165029e)) (q (ReplayFast.packedGroup 6 0x4cce19f83dca663042484b532f86320c2409c532d83f60dda900c01724014cae0178224a653480403e5327823a26e2992c0570f254c8e0d0902ea64310ec0bd80a8965f13c436e8744963f149c1de8764962b364c6d485891b4d2c4e21d818501552a9e1fb909695472c4c58a8aa306be2a9a58acb1306c20d9458a4b13954a2c4c1b58b1e964f05f41cc4b1ba6422cbc58d835f164d4c869908b1f06ce2c52990c36306da2c4a98fc40b080a3c0a985c0eb2615041e2028f088207041c0818034a63b1114059531b98f210345ea531993e217ac52c5317807a30a298ac5891aa921d67c587ad089e21d2989c2e51af54c462c784cea61f043401a530d8f961e9c04e530b8dca0bf2984c44501694c1e2038f02a60b3c4c0d08da0a4771b2c91d45e9900221da2e9c5d30bd217b458553039c62369c6aa8f2723a237c2980c42b25ff1bcc3788670a5fb056404d52fb80da0fda97cc04f01e133f606380f09507100c204840f19f91bae2c48c28895b3e2440a44a7950612b437584a709422e62375cb9509662eaa256c4b90dd612b45c952f7a5ee4be42f685df160d4be697b8b0d0bce2ef297bc5e90bde178c58252f588e64ba2979c60b08861ff28b6c05522da1e82978c193090a146a977c1930a614bb64398142a5d7056c2638142a5d305b489d92e7906a138a284c06507e9140e28184210a114b9621b80a4a5c714e40e352e182b62742962c7a30f5a4b1404e410f821e041403f52df808a48da96ec7530a314b6e0c2828b01514b663e6879905014b5e3d58860a0bb417404e52d587b20b42969cf8d235145c62639170a5a311cc8ad52cf8f9e20e2966c12b07b607aa965c129008e0f4c1ec83db238a440406391a8a593410422b52c7825a0bb407847b58f521ed404c92c5800202c2961c60f050547a608d814b018a03643dc87ad1f1647a291bc43d246d19463b2875f06121aac38146498c92108c32846698cd24b0611f85bea57f148c7e986bd1edd4af601a905f04720c8a387c70f0e2210c295dc34702710fc61d483f0a573005c0128226a56f0acc95ac1a7017d4ace0329058a56310ec0bd8500a4c301042c49260a55f10cc2b48460a55b1c2c81c52ab80d63f02954c3bb0cd63f8a953c6670ec94a9636f9046a547185c32652a18e1a1d8a94fc69d253b10d422d50a3898a428a94dc4cb08614a660208098a52f000404e52958d2a19ca949c28701554a461de8766a51f1824390864c8eab01343aa504ba09614bc1de8760a51b1f943fc51b78d3246da945c42b0c954a262158500a50f012c0c080aaa50b00e4941c16701394a060bd91d6a4ff056c26384e2827f1fac3d180890c1e206404d8099027e0014141527d883a1fc4270527b8dde17fa8e3c6510c961c3c8e3527984d20a2416a5277835202ea93ad15b098a48b2939c1a903cd3e3e7c79198a4e306548b68822a4df1edc4154015818a131c00a526d832a02c2935c68b0c1e162431492670fc31f8442a5269899614ba933c1ef04014996820809ca4b3447c0349258a4c700e4930c6291f0a026292fd041013149762638818a30f03148c3525b83522a2a92cca8b055e413c1ed82650595495e0059240a4ab0ce409a52538c2e19d2928c4890a2d493e046860f10421f3c3f9923ea49b44340d6c1ad0175492e3e387eb247f48fc0a1524990a61ffa923c60f0ff9491602e844b016147d609091f4a10f06bc84352438a2e12141fa52418c1e09fa91fc00f04fd48f6393855909d148ee19586faa47303149074fb19f62450a91bc28f014d48d61e081c8a4670a848b15231833a15048f9522f8f862082916c7f1083948ae8a18f871f2947a602a91e8a35b1f1c8d650cda19a01fa914c195205d489e8f780b4a3eb01548fa4581847616040fb522380be44344359222a44b0c8c911c12d21e1436e13190daa2a7131c90785411f16454a910c44d0ff9443605d910d1f81487e19c82faa43b1f0c41c521b88ea472290cc4a1038d485e0d681af064544361dc910ca30b15048c2448d899613fa237c48d08dd48560c980c0a4270324245846e900b083c01a46a7900a1a9a908c3090369483e0cb920d8992050a905c61104fd482603380690645481e85d81c6a40b131c0ca916b0285480e0969100a403009411242558ff61f8c12a51ff8c1e0a0c7cb809aa3fb3e1c05a51fb895e47e625b81c6a3ef0f9c7dc51f5833a151c8f9d1e323e3071c8f7c7d50f6547b60378322a3c7113c8f151eb826626ba8f4c195206202c28f3c47123cb031406c51e3833a02c28f0c05d089606540a6919fa33e02c28efc4390e7a11dc28351dd867204e28edc53f09c1476602280a4852b10f414a804d0155475e21e828f015147563df87a6a3a71ef43e451b98db246e28e8c1a1108d45d60249174a39f113c0d080b4a39b03c437280f2a39706a484451c98c36471e30c86c69ea71be47a951c581e203cc3728fe6a38703140a98814a383087c111859b05f5450e30881ef228546fe26786c70c3610c28dec819107946ee30b8691209946c622791b0a3730cec3815105805e088a07dd10505f503d607d801b01e946de54582af017a069c0d1904f1eda0f6c16951b58872191c6c3c73d0e6e133c6c386c6a3670ecc1aa516982a645a28c6c617051246328d8c1a1016146be3cc87c0a35b20f428b51ab80be) (ReplayFast.packedGroup 6 0x513e3ed87ec9f6b10d47da544d81c200d2275c4eb0861512e7b682d4a89301548f150a987d242a291cc14b2471511e08d91e582964792935c03d24d5511636b86fea88701dc0058200a8831a6c22f543f87c2131422387fca4d70934935543d889e490aa1dc7eb24814ee60ce844f0a8213149dc5439889e02c2a1bc04b015550d62b1845aa8671a8c231543183b201faa17c4c524415076305867d0c5148ee02f911ea3e706748f951b383ae4cca1bec37d23651fdea0e87f7247550b621e80aaa6bb14f4979882f26b944fe1f3806f227d50ae0848134a8531d947fd83b107311cd63848734a84f0244690cd1f1a41509637280eb243d4a9607392a4a8470ee415a41bb822206eaa10c7a901310ba636782e8a83f17f47e3541d8d960b9aa0dc33528331b7c7f3541786823eaaa0ac2670445504e36986fea823078c16a540f87761d92a06c39728170ecc1ad5409876619d2a03c6d31fd950160d281ab235116b62ea85aca2db11148b69120802b010c00a53878fd23e2c140827d0836003c0a351fd88a247f48a1502d898e4e1c816809a8e170c7415a46e98e161ba2a01c3370dc6085417e53f9a7f2050a8cdc7a10f5a1ea43cc919aa8030cec17d53ff86761b647f353fd885e1094144864ca7f71a6c95753f9882202c27c7cf8f22414fde35d859c909f213c31553f58d3619d2952c091030e077c952818ea7e71d0c32653f183be13fa9f7c00d01654a96073842d084a0ce40be82fb254a1b9427f423387ce0fa4998410f877201fc040810f219a04b41198322a7db4ebc79753eb9f863f1c04253e988063cba9dcd3b90a2d1ede3db8844a4a3131492853e788e637ca9f2c18527a14f8e1b98f16a7c31d0436353d989964f629efc06b05363f029eec55526fd4f6e03583f6a7b3158c2995323889e4c8a9e8c04d27a14f5e21b8fcea7ab155c22b53d3809a0a440535359898e0d349c9800f26b14f4614880aa9f33058c7cc53cf87820e729e6d0bb22e14f2e035886907ea064c2428516a12b06a484a53c986720bda9cfc11d038d281e33d939f1e2e281c99d83fd08123e7402f8f0b1e5e3aa4955869905360fdc79a8ecf0b52110c13fc61103de1974430827e8cc301ac414866110be106c32d4a07940e4e7c99d4a07a73e3c5c6d48445140e4e7c78b867b08ae4e7c78b855b1e6d281e5038da8a78301248974a0790461eb441287a3273e3c5c9e48d57088a281c04c903f010a00046f98129278239d29e4d39f1e2e281c022808100ca0dce1fe8f0a838305040e08372a18f431c27253c782ce026a9e2cf0b1e6a4f0e15792aaa7834ea4058405980b20664058539fa73e33dc35193a0a1bb005c86e53bf804a16841fb53b18bde27ca9cfca07273e0212430c7f310c14e7e3518a07273d4e9e2bd85bca73f3cdc7978fc308061be47858065010201244fb813b0bce296a503c2c5140e39d49d38f170d463cbc79b93b11e424e7c2078cf7142604a46ab8df31f8e11ec0b685510df211cc9decb9903be2b129cfd3a71e2e1a8c797939f2777103c67b53b9908a1edc058539f990231fc5038e75057e4e7c6d482671d524ec479093a71e2e1a6c3518f2f058a4ebc5098d571e6a019403f80471be644ec76793b78f524ed63cc9142a767450c7cb913aa7634e9c78b8a07215639d29d7c4031e154e9e9d38cf704ea4eb62048f2ea74f01c4229933a94230b945104a07940e3c5c33d82bf142233dc9d38da9088a3cdc2b0845710461eb481793a9832a38ca9d3c40125563c2a508c267140e3c5c16482c5057e4e9c0328a111f8236a42ae8ea90cf6115c41287a30f8e4a646ab80450146029c21d8f2127523bdc4ff83c71e6d4eae263819502894ea60bf8e331be6065406293609423111450853a784ea3cbc5038f1707fe3c2a508cfc11b51281e16282bf0d461a6c7978f3514223c2c54285ab140d4e9600b8f82942701147c14a11a55636a479a8f2f274233dc133806502760fdc7b886ad0e0a3b3c1508a110bc6284a9d1c2a11d9d4e862078f2ea73f017c138825f209e03029cec4c7108d41d61ec9074a737105c008841927260d349ccc7cd272f1e64141539582f20a2c0515393869a05740a35391866e0bda9c7c17901454e36178821ea717096c0f8821ea713031c09280f6a70f056c0a15385906a026a9c1c26705a94e062cd85930d8d216e05d8fc103260a6c42d537fa59244ea330c8291046217c40d85190a2a064c24280c107f20a6c2d48660a6fb0754434537b8a7a4de62208456a6ef110c2208f2aa517108494553758e62182c82e5373867203ac09b537188861a0422b536f88b6148c8ae536d8d3a10d422f536b8c2e10e494d90f708614da6046860f069a10743ff87cb0f32051c00792c2a6cf10f414b80a8a6cb017c8669088a6c710dc3aa5361898e05440a1535f82d215049aec4c521254d6e0b2809ca6b33e2c3f4814521b209f2921c4c510361eb42a091e3033a014c9214633887210ac3198506a6af044424953558b2e19229a9c07f07ea04241a1535189ca46068c08838a69f1b043568480a69b06a4434534b87aa4d2613282d4a68f059c973d2e701354d1621b91d8a3db01b48f653438d46181a9a0c6d30c0d4cfe0ac887496672d1425c8b32a67b157c2a28e88a67733dc2058f16a6730f9c218533782c237ca99ac06b07e9))) (q (q (ReplayFast.packedGroup 6 0x55d62b484330a0955ce3788676aae3019403e5523853616a4a91551785e2545aab7c02f003a03e2ab6c67f0e4e298aab5c2db05ba0e4aab4c3970531559e33f8a62aa2f545c9c6556586962c9aab1c67f26e9558633f860b2ab9557e8dc8224aabb1ca40b5905caa0f19fca835429850a50a2aa8c3d92aa1556e0f5810503cd533e14294ceaab3182c340862aaaaf182c3408628aaab0a84431c8630131554e18582b49fc304a47f05551850a0b529bac17126e9553eaa586db0c0d55362cc86df0441552e30386050af61692aa4c34d02b24e1c8bf46638b52198aaa3c41f08c155162cc85910d8d53de0b390ed8e4e43b29c4c04700be426c087c10f2111123621985630919119e0a9809c822b045424886af08ce53dc9c481751fcd550e0a9952922fd486624d9218aa8305340e3553f869a4e1aa9ec565212154ee0bb8502aa7305b4a9bc72720b954d622394aca41f0534986920eaa670fac0f98034aa630b6c07b520f829a483aa97c60f0c5954b636d85a4aa47110ca91552b866a0c8a980d30120f94e3e026938eaa531134a565527823e055c06c5525819211e2857c565099642baa91c60b0cb95486831862eaa3f064c434538f85224e3aa8ec6f50de214d28d3c61103de453a86dd0db234d491e04792469a8b183c6a2551b8e6205742725519a84a0bec36f8502a167053c08d82e5216542f60cb90bd2471545e01792f8aa2b182c22487fcaa27182c2248818aa231fac3e954df823a537aa87c3b10ec94d660ae9358aa1b1c6c1ac550b832e132428c54a7829e0d34a53550982aa449aa7ac44129e948860479220aa070234a8155078c1618aa3acc7590e3d53ce09694f2aa0b0e2c1125503898e4bcaa80c4c526d1461e0469186a6bb13149ae52d9898e453a438d2d902811bee43886faa9ff000c9b054fd8f7a035aa7dc17f0145454e0019152a9f30b6c16f86b10d86167411254f7808e049406380f2a13b030c84e54f58c1652b2a79c2ef25f1045609280c7022953c6307915ea9df131c0ae9368a9db04440da54eb805e087a159c1af0566220aa74d0490069538626394e0a9cf183c93394e58fc218b2a71c80d10a953860a884e28453097411454df82c2073a7edc5b51fb51f1608d9239029603143e24517832e132428b54dd811a13248c592388f37200c3cd54ad811a52b2a6dc2f1026953660b281caa307185c8c14e0d878e072a6e0c2ab017e0ebc16847578eae37040af816d1c1937063ab8dc11b95201610e8804a9af088480a82d4a20b006c88254d584ca0bbc11054d394ae29642e88a5a835b019c0d654d1898e056c27254cf85e205d4a66c3d90739532e210842b0c995326034910ca9770aac05f527b80d621a40d1910c9ccf1bcc37a806b07f1374e144869f0b2e09a493d822105b652ea319c4390c9218cc3274dcd9ba605c40b68dcc9ba7399c0b58dd2a98f119c23c41a78556069c06054c5a9660212a61d2ab05560a9c9a6806b29660fdc1fa80850de653067b786c51f1952fe1ec8efaa97752ec15382ab209e52f61ed827305a952ee7e080bf059e019c0d38f6ca1e304a487854b98e861922745c53d0aaa3a2a6eace8302da3752a5bd4b325560aac153886907ce017c0498047290643c482f812d24465244a5ac6f307f152ce95582ab10d248ec02f827504e20fdc1fa907902223deaa58c28d27e5482e0f7920aa37f10e48df54af888252b626487fca573088495c82bf1f814886262861124414d5634f9354a92b0994a4a54ab898e131471e54a980be4932a53c4c9032e0512a52c05f2947011c7d3439b85b60b741cd4f5d8a9615847ae53798a964de2a50c421293f10ac327549d88721d0c283549ba5920272a4cc1a9017d525e00f8033043d52561758220a9271b8c7f3519386b60e52827d04f2325524637a81110645523e35586bb0b4549ee379927aa30716cc8c1548d88721d0c0be9042a2171134885548b8b561a0c3a98bc4a9131b6c2d1548787aa0b52a42c7db0405520e09290f0a9031a0ca3fc75314c951c60828134a8530bc4110520582a24812896c08d225944ae046912aa757405ca1451fd854247f2816c15b2059474626491d0a2a705448a950678112419a3fbc28928e10cae19587f68b5b08bc2d65393898e4e4a9cdc15127554e2e009939aa6b700e49ad4107881e041a8f4c03b23d14c1e2069306a58f011c96352798d3e49e28c1c2af252901b60369182a2f70a248bd51b3875e46ca9c4c04727111ba6024938a874b0e9437452db88764b6aa3ec43701514aee08492baa55b0e94956512982ae44a2943c43b250d4f9621d93e4a8370e0ca0d530b86724c2aa3dc10910f53cf630e8f3ca0931bd482454798c220a0a828d0510e0551de3a98a6b94d228e43c08a6aa7e710e49f9547587b20b527c9c0491f2503ee07d8220a8e309d434f80490b2e088c324802528e2020aa39c5671f6951c681e8606a8df09bc042546d898a145aa35c53f25b951a63b18674a03b4074338541580925052a08c0870d4609d4a088462a8cf132c2b28500a71b013c9c654658aaa115aa31c6a308bd51863cc9420a26f518403f913701015186031806122633e34898545f886a5176350845ea8b704a489154598866117aa2bc7030d5a1b542e28600a8ab0d1c38154538b562ee2a28c55d273d4d4e022806526a5) (ReplayFast.packedGroup 6 0x35f46a38e65029a2abaa29d63f01092a3e91d909b054e170c14d94530b1219f45dc963b151e16ac08e8e6aa8a735546f88e7302be58e4a29563fa11251c41a38339020a0cac84d829b25ae48ec15385c303260aac311813b2c7e06d296bd6290c163a9c69e8e571bba3a7c33e815f089216ac04e92d70cb958feb2082bb2b7e58fcb218563162d56fe2c495beac8739cc2af8f32ac8350d4b1e963f9aaa37c478f939d1c6158f62c4867d160a2ee42ec8bbca8a7182cb1d9453013a215c3d485890f32457c76654539aaa353498a9452ac7737c46f4858928a558e633e867f1e6558de7399635880639aab19cd5508063532b18cdf1080637a2b12c91903f6248ab05c6bd0e8d530e2c4960aa7c73bd42018eeca7c33c546a78e6d1d4237ac85cc58902be582a195c27521720caa5a0c04302c24f8258bcb1715ea07ec5a053e185ca035a31bc109092d0cae1959591298618dc8d08d4e8c6f18dc19595912396530c305962927c24f8c1fe8de8a7c7472ca61805f27c657de1fe8f06a7c74f8c14d80c1032640ccae253e3a7c657161fe8e28a7c7054caa1809d07c21ea43cc962ca7c337ac7898f032c4a38aa195c63700be583c1958d4f0d02110c6988d3d1a2e04742ae8d5b213602ec6918d410536064c0a5920b0fde1fa43f587d5109a21640e495590ede43fa8d0c3fd1a990caeb0786372c520cac75091a11bd54a9e0f79478a343583c3058e6d02be02743d4879921365714763432b8c6e58a4afb82752c5218dc9f0808506ba1a04b07860b0b8e4f8c95394a921360f5419c8347057646840af89ff13f6282c4f7885720ba1e040fd832aa54f110c2b98dcb00be58ac73c8e7125560fdc3a9854905560aec9538b46a7c74f8c8d0d1a11cad4f8e340860b02be025c42b87a90b0a217c9f151a1a136382472e829b02a607bc8d09240ac5f15cc5d953e1ac524f84afbcdcf2083157404c904126e14f86340844327c255840b5809d0f46209473c95238aba4dc29f1c275010a1a04afb95230c014f867328dcb8aba4f8231bc6372b22530c6e593e2a73313240aa834d03de18449cc4dcb84ea1a7c6e58086a7334e648934dcb80be069c7c682a71b9518deb0786371be63c5c73a8d5702be025c3d387d5023a15740e3819307fa21a4785561785ca080a31bd617054e18dab16ce9f24163b12b15c3fd1cd5521e1469486ac53589c68b80431a79589e020803f1bb958961f09542a9f70a2ca7d5623808e43c40b9909b056e028aa80c1572a01588687c8140ac3f011402f8a13268a426c84482b703a201f2b0ec7f125a143360c5856303692fa602f90cd01812f9e5f48be7064552261f5841f08521934a44864aac370124ad456198f8e20f428c47dd8f7e1f72b0bc2750d3e57dc0425615a7920212b09cd4b029e34e2adfcb4915ee17645a5548382ce56fa6e5c05f0182075c1694dc59b8a05640b88dcaa44b520c9125611a92650643245593820a06d28aac1f722a95296092807e876b0ed41ad463784ea1a7cad5805f0102007c04294a52476024c05d81050c6e04d499a9592ac1f426c153945f21123e7491d94a504ea1a8c042960108c60414adb8e252a964cd4357960d8a4a124ab05c60b0cfa215ab04d603012d581e0af9605813a580e7cb920aa7c34b2404b473b8e764f82b00c6ef0de61aa435a95829ebb155c7ae4f498ab23d227f9c6b31fe557fe3a395fd8d5a1882afdd2c9013157e614c82ca8c6f041434f8135067e0d1c16a86070c6e1914218846b0a56124aafbc05f01820b4c08295f5867e04d2af9c17505e20e4a858c439216157c62d080faabdf05040a2800f08360a0aaf6c3c70abe072aaf5c3c706e957a61c580f6abcf1be45d055e58ace079aaf1c26504b20c8a439c19510e64d82af0c4c709cd4ede9db809cabbf0c741858134a9af0a24a6b407383fa002403980d6a9af1a7c134859729ae4d52aeec2cd2baf0c2caeb55db869a5752aecc28d0c65575e18482b4abab104420995d3828e003c14155d1863e0ad2ae7c2750d3e0a34a3a55cd8e56428aae5c5631f6957262158506aaf304a4abc92caab8f0eac1695457ab5610cc7d694571c49571614d915eab870eb41ee55c18e5613a2ad9d2ff2b6535b62b18d6cab7f05347234e859d0a056c70855bd8b2e50a2addc7430872193aadcc29b048a0b3296ec4510992068496e54b98d3e52e2319c7430c65480e023808124060212adbc347026956d68dc87030daa0892ad9c3232b4e0b4cad8c3b10ce956be14c82ceab4f0aa4ad3553185c254c2ad6c3cf220156ae37986ef0c0956a616d82df043d569e1568322ab4b3db416755a3849a499aad0cfab0e061b5c283559f87aa0b4aa1ac433286954ae16d952aa21f01ac12c85bb221d567602782f128524e3401781f31faa03e2acdc1210abe0534805c1c71fb7402c04e406980d23f6aaccc34d2586003c0a055978e520f1c1bb5595a44205c48bf5593868e3892a83c7292a0d52561429494a0d30f6483455918d46422404381d908c5563e2d9915d25f619c480e84930d7a1d8a80dc39920360e4aac6c7272a0d562e14282ccab1307bc8b155878a4619c2ac2c3d902fa0e5aac1c5a50c055606371921eaaff1fc4273518b811213248c591c2a78309a49e0557d8d7a1d12abdd1ed091e0fe2abcd107224555de305867f0c4d)) (q (ReplayFast.packedGroup 6 0x1c9798cf30992331ab04c09b02ca339a926d4851e064934b04560f800e0272b04c0b919dd58160358e6704b20994b0455198fa2071a926d6051a9d421e0b490868b23060c0358e6704d250a414282f12a32164423a873b073a0f549265609a42e02ea833c67d20cd57ae090928502ce154c3d387d52bd5581e1a68ec6ac0b00e4715814d013a1e9c3ea81211e36157caf5d51f038d56f62048cbaa3234644283457f8afe16faaddcf4d0a823d529e7c40919e9372e2068f088b6316c4340844301724f3c6598dcb197d4f3e20585b1817216c4677515585c64f3a2d8c5b114e7103c78a45b1a90a3c0c6a780b914e601446f580970f423e2c71592391e2601ac1f38093266a0fdc247848b0b6e16c48aa4a73817233bc6a7931f2b7600e404c87a50f7a37ac0af8deb023601ac142826901720fdc71580c501b2035c1718221026617c425a8a72ab7702e46778eef21aa4c7c6a78ec71c5600e49ad95490f521e8414d87991f16220c0c99598a623165498853a78082336a542ca85274e16841115591881a3552abbc14d1c595466027828504d20bc407c802f2719540e02594faaa0309a4ade54e3a6aa165c30394d51f5553766789503198d20260f7808f101152de67784071e2952ce4168850a95f0ce4a8c54a9a02a0b32a52c19724721324b0c51ad82c20b9439491ac822b152c08a5485a90a1004911548581724f861fe8ceea713158434384569683356c3a98d52901303141a687950fda4a9a0e0c7ed0fde1ef43e5880903822d029aec3c105a94b664fd93c913694b5e1a692a6a4d3131c0a890eca477563479652258e5257aa911c0b918e5472e3939576a35b565ca71862ea3570a6c898d20b19bd00560478014a1e305bc843c73109d1417e23989b89f3b10146694c73880a33ba05ccf9d0171314e04e87eb000a4902610d4291dd921fe8e495ba878b0f1443f4105ab520a24a7c40b98172041491d8c84820b02e47338c6707c204146378c21239631dc82f8bef25be0114b1190a7272a32046208c0b18e6314c60a808f02ae4d7282fc0b9184204146378e6718ce30b48438041239631dc7338c6707c209d48788c0b18821844aa18c14984302e40828c6f1cce319c22483e1185a0c3c02f8c2120be2fbc96f8045190231043058681011e07bc84d80bb182a0a6c13f914f0b56131c63d8c7304ea3f24a38807ca10f0ffc63d505f817230b4020909b182a310414d814d2c09041605c8e6718ce0414ac8960e820b100c63d40b9a47604146418105210e02e491d8f0d1ab252cc022912e8173421c08291310172472c91d8f0d1e5637d4434819320bd44c6843810524763aac7868e7710d24aaca5b8ed103260a6c6fa9131012d469e3f08628a2d313248d69168a10f041491d90871bea02e49c45087a476041475583e1234e356496f80451e6a3b448d58f19087e421c73b91cb214e4e547958f231df2540471a51aba4763b440f792df1e6a0114021805f2136284c7d3829b05163cc4a788ef90b121fb41729484a10f48ec76892df1e6a01141f0805f087e46ac79581ad210e426c05d886b1c6a0a6c0c9807d018a052c92794f1022e131c3f68f230f7a4b6c5a08ef8a35710fc30783e129ba38d28d3d23b020a3aac8448193234e39dc8e5905f1e55469e0af923b21363b4484481930536010c04e91318f521e648af841b108e38d282fd0331c6919560b6913b2c3a1e9a082c05f01260414614865518c60f9c955905f187a0a6c01b804527c22fb232acc2907c2112432a909b187a0a6c047861103de44c45f68fc918e24b646085131853630a402093e08cab19541fe8c6a8cab302461483130d8648ec1f685c50d620c5402f909b0caa2fb496f80452c3e284c63f85a51f4e0adc15d8c7900fa56dcb1e4655a13630f4844819305360fb435f83110d8a0c5491d920b0fde1e6441f87a9227631c46438761212e146c63a856324d1146e22487530a8a122428d427182b22fa208ac4c9032e0534044844d241e027400887a10f46206ca5788250a3219549bc40b9a262011ca5b805f034e43c405c886b04e246ac08a5131835a52a4184922297d3010404e4105820a017c7e0804700be0a9c1559225294a21aa082c05f020a069c84d9089054e068c898432b811e469a087d6391e290416082804500be043c5f44105820a4b5c195945f1aad0cae96b810506565316a2f8ea886574b5c082832b2c0e517cb04909b05560a9c8448a0702763c2ca599335298a4bdc1a39490ac13517c79756078656581c2018e72ac0f426c19596290536100c76696071be121163e788449ad7100c6b554618ac2115aa29d12b105d4f86308946122bd4b5e19592d71d4e102475052d786564b5cb2092d706564f846aa83ff1a994f8696b832b00be3f0414d960907fe37a4735962d1f2e025a96bd6291a9e39b46f5815f25ae4aac763829b2c094b5e195910d1e05499e2f081fca21b100c78a4a8f8bbe17b49334105ac52188c195813b00be4f8413894b32136422414d82bf221a4b5c0828a8ea7c30caca2993e12c7e5906955829b081258266aa8df11d4e39ccb048eccac7f514c19593e12c771024b1cc3fd1e11514e311832b2476426c84482a70556514c8369335298a16fc08494910d821ab435d833f0672124c292835b08c6117415d843303121d141c98aa31c46) (q (ReplayFast.packedGroup 6 0x2cac0f0856708b209d409d93eb165a2bb43378482965b3fe45968b5116961de42ef8f329ff312d425f8a6e96a70c54362849296570afc2314ae9a0da08fc379806507ea445421984370842049c0ef8f791f1a5304231853305b60b749548395031d06ee05c906d047e1bcc03283f5222a06ec0c98ae9165653042b38ff908c52cae04282bd03c92ba6219847b086a0c241d683bb07662ba417b81e703ca2a8c2b384591ede3bec3a586af0e062b9c5758aed967612d45ac4aeb8ee21de45964ae796562d4c3b78b54837702e40dd8ae695d30c241e883b3203506ee836823f0de601941fa941107b255acaf2869b055a118c7c6856703760792573c0b90866445423d906d00ca0fd421a941102764fac3a595e50d360ab4231856703762b8454a8aed15ce2bac57484df0bba3c7aaf2c23f056a16fc18c83ad07721b04af28492acc3353402e8d0cacbf2d242eb8b4aa73f151c9cf565d834245c47c49244acb7131497a466d8cda08fc2bf5659a996141294ec6932539595ea478646acab1f1c3d68872aca705fc7e656518f9e2082b27c55b08ad593644a87fca857149499a528d832a491289cc09b0f521e9c42987f1227218b25dbc047226d2e462fc8700867f078c19f942a84a70b9c946825295af17e47de4ac995b62b5c3b98ac8970f2e1c5c88b830ef22eda5c8c7770f1e2e425c3c78b0f121dc45c3564b809e0bc411356498ed228da2c1c6190b0550eea1d87aeac8f1c9c8354dd59f820ee405d4d1d9a3a375469c4d1d9a3a35bc0af8dfc9a3b058c0b38d1caba7012499454398a3e10c2236c15b01390436236810d01994a4e026929294930154a1c42779e523c2c24495d3080a33dc0948085137609dc25b84bf14762924b22c6d70e05574e78584970226444c3f9c40519ed1f3e3e787f32ba559062718c6aac7b0ec41d5871eac5b102463c961f2782590209fc7450729001e3d18099000e04fab11c0dd0966035ab0ec7c7028558660258fc902e658729efc1752b51460e04680c503de1e543e4939297b3138c16d8c7f17d630f45f68bd92c7e02e46148bf9008202643d487df0f32450c6418695187231e41ff8a8f18c6287450488b12c320a34b118c0897b3138c5f58bed187a0b6c5ea931b17b200e4a988c2901321ea43d087990f5a460c641919924164f7c5fc4beb987a0b748eb828f02f227f45f58c4eac3b1ac436282db05c211e407c51838c2e1a7c8c1904d17f20a6cb0bc44514f53ede0238fb6ab530b7416d83d9051a0e4aa98c28904d2165c11054fb887a3f3a9b0c17926cd4b1630b84392535455e142839298870b7416d828b1885317e2e885eb13e5315e15a82ca98870f641c94073801601ca425c84b0ff130e69599640986b0a4c1ca4c2580f601e401a4c0f87fe31e2606c43903061d0c2658506980f05646074bf180ba458a5f5c34d18212f960a5945094471f2c8b84a17942e288c1b38a3697bf310c1ff8c4697a730bc1ff8c3497a31b0c35882df05b60a1c0268bd30b3a089a271d62d183a2f442718bf8911b02444464bd3850e0134ad449df904a4b1441144e389c630440a6809b2c3e11140ca87a10f5a02c4029809b0f4e1f542ae8409038e045c4ef8c79008e09d404149dfa8a230224eec2872c3518960f780432c2d138e6088445032a2f4c2718bf102a2131cb22961c89c70c4418a81b1032a11140458c7f09c6052c0628c710aae131c9029361001a1f2c7c58827083a20bc31293d4911b01148ab44e398fe02440ca84450d7e1ac416f82dd05b60b842718045111e22344ef89dd006a014c05887af0f5a208c5e78c0d29f61d345f28c56979f20c4222808b0aae054426393d51032189631284e489c7138c6068be7179d138e0ca84450096102c5ef855702a2131cb2287d1105e071c271811708e254c25f3c445032a40bc3d688230f5e20c402a808b0aae0544263920527aa1394008862510312f961b389ea97a70c4418a81b117da10ec5e992db17ca3f246034be5832a0b6c4ee8755184a0b9461c4bd3a5b62f4c1a68c4e97a7065416e89de97a33074b16963d18222f445f2819506220c1c18a831317ce06c416e89df069a591c5f54bd197f205341888315036211140ca8bd117a60a3404d87a10f5a3e2c05a9245016200240a08c3d05420d3462f8c552566102462d4bd3832a276a1cdc18307352f460a6819522da0c4418a81b105ba2f444ef834d17a6591e14689daac8b1eb47c58872ac870a843088862ac830ff4631563f8512586ab1ed2df2c3d56a613495a8ac37099cb0d439b8e860e6a296c6990b660fd4296867697b32f64b1cc40118c558b605c961eac470b94627561f88162f52b0ec5570fa220bc0e384b709c54a56157861725292f661fe8bd8a2af0b7c17083e722ad58661f382df05c2011c8ab4211864a0d7c4088210ac130a34134859726aa0e3c11051c78872471c39e8648aaaf0a143a19354aa4716548df54dd84d20a242cb93550442181c39e94008b2352142c894dca9d33e14aab54dd8172493698f8cec8b23164492680b925e7102c9e7504180d60f9c0499335277e53a22d8c40d1e4d16462d8924d0b22410405c8cb2a083102c92645918172410420585912a46209441187a30132001ca6e4591881602e4a9188250f464a64b048bd50b22336a820c40b2a46208c04480b92082) (ReplayFast.packedGroup 6 0x514674d8e13069a3a529a5d34b1ce550de36086bb09a950c601e95a2a1d7183c0f7862d21420a0a838d0711c11384677b90eb1c214de61e3812103914d562ea8b0697e30a845f84b05a6aa4de458285cb16114de62f285d917714d562f585d10bba2c0a9a5ce750b12395a25fc4bf1f92540c02592370e954c560838cf4a5633bec728834d1dd14aa648083b32b8d12fe21b92a914ce12fc22f52a9809610dc7c1950326c64ffc510926f255227e4162845ea553117c94b8ad714b94a5e2f3927b83f63a9a937c43728c527063518706897f012c7c18437014a0b144fc86a3246e4d8c2f78ea7097e28840fd813b14b912fe07384bf13812bbe0bf8aeea4871f3c42a52138fc23e92399c7cf107117a62b381a9035a02fc23085e90e66425a5d6c44f02ce2eb2903d32f2b2545a60d091689f13470c7c49322979b0314263803b179940e636e874e9c8710dc7214b3f823a479259ec05d00292bbe21e8297286d2b960c991708e671af42688b9d0a6517a6298853509a62e721e6c6e109021b047ea43cb8e121ccc2f4903886030f3418083ca95c72b8c59e8ae50a262d1a571cb3f15c614345774b3f8a1e144459f4de7a3c649bc9bc4b9582ce057c6f34467832e2e52103c751040d097601f846680d30974034514f851a52e28a6c697229944d61f095348f8b00ec3e24e8b8aae3a2a899c285269542be733927a975715945d545838b26160a5c8c3411721310e0bc8c42a0c310dca204bd19f962f42603c165180d414e2689212a09306ac85750298dae531a80dc28926a932665ec8c9890b7113442d5007811e453a330c44d0cc13fe658f940f017d3dd62a992e68beb41b421b804508be17d48974bcd88e62f1c90e9526978f153c89a4bada4864ee43d092969757132c9584ba9889e022c3d687fd001a478a5d3c0bd256e413a5cad2390a96052c08d920696ff0f84a8a4b7d82b611440ca912b0f424a0c000800324092dee1fe8eec965b0654a284aed904a5954411458f8b1e548a2c1c1f30b72160a548c17322ed2a1e88f8067055e1a646e095a48c6f29847e389f489c319c480e90f6895719fc305964688b311642558b7f0f0a2ea2255c76b0ef22df222ccba516f61dbc5d3405fa112017ca184277825205d40f2413f95da09dc54884590ace04fc21a8433086e12ac270840318f231ec78f8d551e663cbc33f8f31055a44dc02386551be113867948f270d123cb2255d3eb0ace12ac23d8a87165a18dc2448dee8957138425484aa950f4fac2b38ba3150e100c2548f1f1aaa05b431b4b9388063552596c47316592a1e5618ba303be12fc5404637a7d613842018df089c3444c0308497025212ac25f8a8684ef2bb42b38539027e10d4219843709c2355c7908f292cb609dc6f944e195222bb42b3813f0c6e10cc576856709c23c7421b8d510172368c578d1d11c5913865488aed08b2159c29c813f086e108c578847309c205b432a8f2d0e4e2d0627488390f5644ea270cd5b1aa61c9c2628447091213844178817103651b428a81930ea22d048448d592cc244cc3384af195222bb42b3813f0c6f452c04380b91bde30246058df7024e04bc0ec863709123fbcad38df520521d4c5784a9195da11642b3813f086a10cc21b8d4d1e0a3c2c7838a910caa452c6f44a919e1e3c149f58f090df21a24255847b1bd211cc5d144ab8252444c54880610956125c5d64aed8946118a574c17117d12b9e37c8ba289470afc2514aa3aa0a088a251caa3009200743518435027e10cc574812908f60aec5739415043e1b8c2ce86c12662128c257849d096a2eaa551cae9025e04fc21a8421057e2e4c5518697172a1c0c5768f752b052bb636086bb15d92e5635786ab15db4cc45ce852e954710d409d813f1fee2e4c15f8ae9025e049c0948433140e2a8c15d8ae72c6211cc75195bf1e3d2a8e219847b1fee10d409d8a0715da10845ca90970d5e1af417e8aa295db3a8c5768f1e954704ec3a28b9d0a660ee40e881d705760e741ad8aa31df63a6c2a88b16973b19ac1dd8760972b3f0c2514b93857e10cc574812908f604fc21a8437140e1a8c7fb813b2c622e2c2398b931e4e3a94576c58915d92e4e239853b0caa2e5c5c7d3151a792e2e7828b2d88063c7a573c6a31f85128e57384a309762e52595c6db200e1692580c01b0046020200ec025003a0202576cb010bb62e72575c16d29852b9e5c984a91731120e6a884731a2d08262418209178d19a61038a6a8413120c5954207840e2f1c2418aec840f1dc43bc876b171d04fe836806507ea10d4219841f084a04fc7c98049215a01fc0409061024e414c1d683b907760ecc33481df0ace11649f590491ede081c01a86af0d7a08243a2839d1546283c77d8aeb15cd19a621084630a6619a40ddc6c11edd04fe09f81bb056e0212595c7851799120e3c5877509052bb63b887691715120e3c08bca837704fc836823f0de601941fa9115086a10cc21b812f090606ec2b3833f29823dbc1d986af0d7a0bf43a295688907077c0ddc2bb08c504fe03283f520da10840dd848306320c241d683b907760ecc09f81df08c614cc7b786c1282219a209fc06507ea445421a8433086e07a42b38493031e1abc35e82fd027d120e0dd848303aa07442318ae9857e0212241c1bb0866445423d806507ea41b421a8ae9010a))))) (q (q (q (ReplayFast.packedGroup 6 0xce43818267159a1814567cb03059d2b36133821b0e06181a564cac92c2634b2564cac91c4e05947074ac982b205347344aaf9c623bd40ac8d54952f165c3034a5f8e96297c54b8aad955a35f477b4aad8e561ca47904a9795b22b743b88ade94bf1d2c77d8f25155e3cda3b5cac914be1e0c3b58ace94bf2b743c48acc89bf137c7348e2702a23bfa26fc4df1c1e05747414a3f99ea3c242008f149197065454b45d39dea51b4552457b9c623c7c0ae8ef489bf05a40a78e448057171c432802a84872be42e985d70bde2c22015c243155a00ac51f420f8a0621b431c93f68057137c01585c70af62c2c88d820f0b4f0f4c997420f805650942e388cb09be15ec37983390dc60bec10e820f14be0b1c1218aad0b4e392454286950b39169e2f785a696171bcc120952b0b820f4c032932e947f175c9d848cb89be0ce412194251196078c99983170b8e04e40328ffd096a175c51f48cb83c60ce4015911b0271137e52f88cb09bd2c1e37883b12a55297e52f802b155a0b3c465821b2632090a52fc243155a0b045818b070bd6176452f4b0798be27d2581c3ad0de608fca954af98ba62f0c2ed8b0c8487090c5054ad587a63482121caad0056086c1214aad8056099c8ee802b042a0b24465833905b60f4c7bd94d291970ce416d88cb05922ab41e98f7b15a92ab6465802b04ce47724f7c9ef155a34440ae8d1a955b055480c49ef82d63712465c5e70bc627da456c16b1bd9090e16392f68057509419c82db2792524c7f393ff2836039c35489ef004200ac212842d115a141c5568af911962c14a1382c107a6090c7a24af9955a27bc19c9493115a4ffc1648ad4955b5094a0d89ef084a4f24073842d0a0e0ce4a4988ad085e3f9c35693ff0b8e0b6c55682c9057a3decad88f70955b039ca1288cb284e078c2f385a6919723ac2f288ca93df2ab44f74af795ee17342f385e316152bde57b85d70bb62c1a57bcb030bde2eea57ad4d315ab17342ef85e3178527be19c8fe70d5a4ffca4993c90b8e27bc1618ad52cbe17342f18b4e95ab0ce413c80790b820f9c56a49ef86724ffca4989ef25ed2b562c0823493df0b1c4f78b4b0bde2bda4f7c5e713dd2ab69e480e901ce0ce4a4993ff01c20b6ca12900128363f9c35486ad1a3e08c411d8b05058e0c5c74e8ad5155a172c2f28af8955b2d5c556836916492b56163933303c64b2c77d8ad51dee1a84777855b15ea17945a24ad58b12103c66c4a9f95aa173c54f4e9d960a137e1638a04847708ec26f4d1f862e107c21384290a0e3adc16482c310d6191c7e68eb912460f9c74e8d1f11153ae61f381e32a8e2a0a75bc033004e3adc12182c116093ade01383e70b8e08fc2de8eb70d3602045414eb78852107c3238fcd2b5d2c165828f73177a4d545dd4e4986720b6c1f391ed0469137e120823489bb137c26e8a3c955f1cc455744d9948a274426c89ce948b276452284db14a508d6074944c846308d41184e47807611cca934dbb832a21d4a8c4d079f161f449cf4d058aa21c9ca684ca18e4e428a64fc055277102c604587ad0ffa02c426192ee98fb40749504bf18dfe3ef43698646979f4a140b390c296bb11140ca9205016200443d787ad10462f3a1ffceef1dea0ffc776483b93ae12d44e74231846200d2397c7150ebd1bb630793968d3b110c34293d48c270b940ff452181263ee228fc423251112fe1a095a0840b00f403b41ff840a00140ff44878b123c7a13ec69d08bd07260258fc9097e52e40e487290e6209f4243851f1dca3e0c1a681ef25861fb43ed90d10d460b147a18f61225e1624a188d068a3f4d8c7514487890e09f4a5c84bf03921cc439493d7009648dc7e490e326c6434434d8ee51b763ae47b381ef032a112c5f84487a97212fc0e487310e523f2405c848721a21a8c8734487a97212fc0e487310e52012c7e48f8321a20aec9558f4288270d34a5381ef21f24b0a13ed4b9097e072439887291f9239220e4c04b246e3f2425f94b90392391c3958e548393012c91b8fc9086e02940a484bf29724f5ca818f8321c63b8c209848703de09f43098f5b0dda36e40e481930a3d07260f786ed1b7202e4682834d086e02440e4829b05764e1c23087d10a724de47b241c9817234140d68c9f194207bc05f8fc1035e009c0e48f63254e1fbc3ea84071ebe1a8c7b6846105a614e4090923483931a6c2308f650a7214841e38431024218240e4951105051bb60ca844b00ba18548308f628c2b18449194613869a10dc39584c70c2a05143e68799254e184c22f4615886e064c0ca8dbf0a3f02fc15d845e84fb3b8c21b80910a3e09f40c981950c2a1cac6df88691e8d18567a088691b71147e1a684c3098e3d0499c950d08be1a6c15d82c71eca3d8c95583c71b720a845ae427d890e07bc1a68437012205143e68799254e09f4141829b0c1218547a08f5b1ec64ce434d86750a3e118230ac72b21a2184e34d8f6a890f4d8c75b872b1d79104ea5c804b246e3f2425f93d721c64d8c7718ea90a8e529c3e3883d0f9a1e642648197069a07bc953827d05060a6c20986090c26185428b85190dda121c3a8872f27ea3d8a397c72b0e5e0fc443e8c7d10753b8e771872b1dd52fc63088bf0a1c7438c73a54b9809648dca818ef7097e3f246be4e9d9dee162466c84071d3951b6766834d1c61) (ReplayFast.packedGroup 6 0x12421781b784b606da217c02b07020e0c1bc82db160e10bc0eb83d11f1a1436a8e850c885f00ac1c083831162140a1e5c02b06fe0e041bc838305b610bc583873510da0f2c4588632879700ac1c0837f139200ac1c1837f085e2c1c4e882db067252841bc83810e6a21b44518fb5079508d617881f70469228e1d794910a5e06d21e5c02b07060de41bf842f160e0d744e889d910ca188c45190550796278c1d18a2493b31a7c32443cb93c6294c5288a2514aa04f436487690795274616d802b07060de41c0837f085e2c1c39a886d0c921a842ba44dda006137469681671c1d22c619c80eb026922ae227918a89bb137480148a780924374040486d83c6075c1e88f8d1146143239ac42f160e00ac1c1837f07020de48ee81e303ae0f44451952b0a1b1bbc37a850d182e329c45888aa885f00ac1bf833907b210bc17881f1282a04c226cc31f299110be985802b06fe0e0431983830c924d9c350869f07b210bc4e4857509b2400a217c02b06fe0e049858633070619249b3869f10ca1a841ec8735085e229c4e8823b0aea21b426c89d79aa255dc73749d1867200ac1ec813489bb05440ad8d3889b3137426c48b19162275c09e89d10efe27624ebca2d0efe2892458c9e30efe27aa455c9d7145604f44f4442f884a10bc32748a7883e10a432748a38a1e527c299489382da44ec8ea80de8e6b00ac1c1837f059219221a8c3a306a10da61b4873490db21b454f8ad290db21b454d85cb153921b62ec85e515a120ee57e85e5169914d6777853519cd178e52e85e314cd1d262e385c115ed1aa62a1905a89bb052426e8a448a273bbc0b7815d1b91143e21085328a1b144c28789ed0a1a27822bdcefb1de61524777450f8a1e144452544a983ae11561d781b4841f05940ac8e08836f07c411140fb93de2832051c0e1026900ae0519425084a4a9421680911112228c07d845f116200ac28088a709b6115471d8eef02b2359a015c02b0146509421292a5111203ec21680910672078ca138ac90a0e506481e8a4681f70b1c44940a3a002509419c81b7058e028c7f3904701f6083c8ee81e32372282c25d8a02841f0b24163911b21ba01945c8883b0af6282c43686bd266204de25a84a9147503ee0519047036e0ce47f3802b284a03ec09b81e31df62e448bb86a91a96083c7138eff0aa24b82354c6a31dde156c52884b5147904de19c80a305f603a40db82c11fce411c8bb82c900561aa477a869f0d32351c7778137225e2dea354c2c70d462b244e441379dee04dc67380391df23afc6cd85a788a2182caaa4137a55604dc777853588023bb209bd48519d103ee19c80a3036e0b1c7f382c9005603ec0f8801d026e169ca9541378dde1bcc3018c5c814700ac29a8ef50a6a06dc35486d90dc61d2409b80e9058e039c05182c90d46180c4558d21139122ae7778efb03c60f4ca95823b0ab622aa29ac1b70d521b643718749026e03a416380e701461aac35782c913922b54a958d2114be078c0eb86990c0616dc3b093310a6a2b8c6954a5f836e1b8c09b802b01ce03a416380a3155e272209bc2c9058e0ce49e490dd223604da506cef11a8e232e0b68de48e931b8c0db82c9058e0ce43a493c91ef252bc86e81e3223604c23a4c6e3284a1b6436f86ad036e0b24163802b067203a40738fc90a06078c999831713922b2434c86030b8a44bc09c44df884657220dbc02b284a0ce43a486df0db21b8c0db93c901ce137c7e4883b0a06078c564860704ea04e22bdca0d06d227f226fc7490dc606dc9e480e70db21aa401582db0af6118c26f83d32596174c3b5d2f31e29174e7b6860689bf15ec0db93c901ce03a43a486e30db21b7c01593330762174c161860709be1dac799457b8e921b8c0db93c901d2039c36c86df0d520b6c2bd860705863db42e9c64901460ec456a8a5e8af706dc9e4857b0392078c2ba457b836e00ac75381e30a720f0408b8f1f1dea3554739817121862fa20dbc7490db200ac800833905ea2b345238f7922ee15ec0f181b68af71d2435486d905ea0b6c19c9001148e2b3401588cb07a6578c2bd8b01026d15ee16d8339200200ac3a486a90db20bd45668a4711960f4ca9595e31ef22b6456782b90af6174a567d11b08c60b3c10c8ace95b30b6c19c90010e921aa437182f50db23de40158acd148e232c1e9952b2bc6118c00b806321ba0a2456f48cb9ef245dc0dbc1311a3a02e40db88ca959b00ac8008339148e3de4a57917703c604c405c81b715b11d26a12833905b63f9c17d80e901c22b340f183d30e921bd411995e32a5607c489f8235266208f435e82cf05122be43a3953a8e930ce47f38acd05f646e4523904703c6118c09483d301c203a4015942505b62b7414487492a7642c439b84cd25164e043798be107e64c7a3a4cfe7148e45dc5678b072a563fcc6568c9d18322fd43a4815b0ed52b7656e8af9959a0ce47f382fb2372291c82381e308c604a41e980e101d200ac56fcadf159e2c1a56fc74b148e2b3ca958cad193a306462e815d0ed52b7619c8fe7159a0bec8dc8a4703c6118c09483d301c203a401594252a761d1c7f98acfa27e28fa566c339159a04e2523c2690c0e181410d8ace8a272954523851313c52b3619c9001208e3f9c01580b922ee06dc5668ad99592232e7188ef51ce6369ca3688ca959b)) (q (ReplayFast.packedGroup 6 0x2c645a785cf24f50e960d880b906260c1c16d92b904f20c4435f81f50ec20e945a68b1d15fa20ec93d43a5836202e4189830705b64ae413c86b10e0207d483c83a50c1619ec3a987690ee62f5457b82db1d4e2fcc652803d162e41742b3856309b906c61d281f50d861afc3588311060e14340d886a30d4241e43b087010952586c2cf8a07190e0e9c5a48b4d169619643ba8b1105822ca2254c1b10a1a07d4351907920da0c1c358870106221afc3b086a1074a0aec16384a9180632bc6548c930b5615f41508c488afb2d8c5b6877516d512a60d886a30952143435086b10d86167c1d281f520f241b42be82c5060e1c0418987490b0112a616281b10a1a1a8c254458198020a84623457d858a0b1c15d81b10a1a07d4351907906221afc3b086a109521b0c358859f074e0c1c358870115fe2d845b38b6916ca1dd42ec8caa836306c46354529a2863e1c8cc452790ce4202286c50d074a2f545f68bf921021e843d69199187914360d885030d4631aa281c1f50d861ac4189830720f231ac63c86a126c61674380827915ed138e5ee86a117c506c628184e317a258646218bd90c46114c35f86b105b61d1c0d88c87181230a43948a108a070e945ec860b09c607d433d86bf06220b7416d876109be2fb4643804120d6140c39087292b0a313a281cbd925321e8c41293710f521e6442980410c1641ac271831306220c1c18a85032286143465187290f0e1db462c83d9147114365ec958d1895140e5ff958d1809137eb168c288953012408244a38b3e2bda217d07927b50f4684d84a308b90e9e3758c78874b07d464143818d620c1c381437f845e094a1bcc43727a50d46b0f8c6a85c30b6c1708fb684771e9c3f88bc683eb1a540fa869b193107d634d96410d320c1c358870103ea08ec36186bf0626310c5e8874704f2167c1bc83510b120dfc61b8c270e5227e21a8c2dd05b6286c5138a0514ba296c163836706a228c21bfc2dd05b617942c48a2b143e299c1b38c2686f30b6c6558c5b1d4e1ca44fc8a2103f629721b4c58913e10d463c08efa83eb1a6c11d869906a2303c34a8c990d861a64189823b111a17043588307192e2774380859f1862162452b8a0514b60b142ec81f486a31a5464c888d008a1b0c35f86b11922322c4ee84e3192a167c61790a7272a1624646874518aa1cac52e42c99f0e4c7211dc23b0d361a6410e423b8d361a5464c86990cf62fb411d82c9192e31143079261223a30c2164d62d18f230a4930860f187908ee34d8c990d3208ec3078bdf188908ee34d8c990d3219ec635962d17a6498463c4231809253e2115cbd918d5087698d8c6a83eb27dc4f985cb13e1075e2eb8994836359046218c4e826f0f842258b3c82032f54b1c8c6a81fb28841af8a2c81c30e9c07e87fa814715542ac8e6c80f314a487b402b8056028c03c81f506fe4dcc09b40a38056028c03c80e102520ce47f8821d28060f440eb838106f20e0c16d808100c64404583850c81c300ac19c94db01c103a66f98d5702be39d2070d30b047501e605186e300560e041c181e31162040410a940301d2038416481b1046210bc03c822b084a107c01a857d1f52167a115c507045508c60d880a30202500c07080e9042a1b8c015842d084e08c42d286b50e6906c6015838307020dfc0f188b102020b2409c81b100560e0c1c0837f03c622c408082c9027208ae22f8574836310d42ba413989be4fca080c02b06fe0e044e481e3116207d4015837f070604045ab84b5167104060fa802b06fe282c25a81e3116207d4015837f06f20d745798b3716420ccc384810116761da409c84d703624ab40a8815b02ae34eca818dda8363200c43e83a50a1615ba080c1e3116200ac1bc837f16420b640fa8b370dce0d7458392bf095208ac5988ae107460d44080879a8273078c458802b06f20dfc590870903ea2cdc364835d06720da443b880106a204e40d88ae08953149c254433f8eae0cfc6948d1b029634da23ec7171f6503ae6918d5102ae345a051c23b26e600ac1bf823b261603ac37280a306720b6c0db813507a23e3435b847c836f01240db43cb950628fa19fc33f201e344a19fc16302a23442179d4831d09096e01f8892847700ac1bf81f5141612d4500423584ce229a0fac6d906721c0a09bca03141612c450040a38672096c0f188b103ea00ac17987030146132c2668f6f06fe04da0fac25b03c64952051c02b0706096c0f188b10702141c20f86330a06137c19c813501d2038417881b1014601e41188c25160e274411a85810d822a9a051c02b07060e0412d81e3116207d419c8503036241f409a91b90a0e107c0518633079e54ac11d860283630ebc05c81b083eb00ac1c1825b03c622c41c088a30a0d028e12d81e30672028c12d802b07020e0c4ec81f50ac610cc7b7846b232107d619c802b07060e0412d81e3116218cc4ec86f504660cfc074886d06f20bcc43292bf0a06137c1e582db079e15cca95910103ea147411d92bd0e3e19e436386a520a62c1408749d98056096c0f1833913b20bcc09a49d98056096c0f188b106fe0ce43818137826e282a4e8c4310a6e228e219857283eb0fac16d952b220207d401a486d84621cd61e7952a8c67109421685068a07096c217c1e323b9096e01583810706140c9b9802b07020e0c281930b06fe) (ReplayFast.packedGroup 6 0xba2467c8cf11aa07ec4724a1fa056229c698814b1a452846091802a847f19c411f86749417058c0b48d1494070a2c5094a01816a1edc28c49f9888a2bb422b43a1874208b4196825493ef185c348867093e711d423b90e490ff3c842438ea28a43131c0ae952109c91336266852082731d0c09c46b7852621fa09cd3f30d6e04e24f0c4452bf5229e0a989e1114e331a4f5cbaf17621e045c048a793d6229c0a98e2a93e31a34222855b2bf5229e0a98e37029205ac0a9815f1c1227444f880b9007e156c45389f30d1a38ca4f9c0990f46209422b83fd13ee11149598d84914f02e44f980990f462094453845693ef115c22284091b1127ce22284431b1527c621c8e230e8652341ec95cf051a228c1ce8b27233a21944f88e4b1c9e51dc72849f19c6e1be45358a670ede28d24f7d2c9253127b62048e3093d705b44f581531c590f461e8846293d7054c0af90ab1c1127a671485c3880638c2120c5c31fee09047e049e193a2102c0af81531c1242ac71549dd8dea1bcc1f949d9880a38a24e8c15302da38b2458d4bd215d229e71986811c69228e34a92a291271af4355871d22c9223631a8641086121f63a1813890ef57a407944cd899a10b42c747398e721932436c6dd08f1219e2d589608e731ce439f90a89077131439391da90431b7c17d48038e1e4232400ca9506a62a92295c52b26ad039e07393c88ff708b4127479b898a113493e474d9062206494784e48e930a3ca164735a1823bca384d083255e4c84375c01705763f02373c2a124551b8e1338235003a021410f86e3208d098e34c82752206098a372c60b088a0a84431800500020b2492046798c1619e236cd1b9152d0e161c283dc8d934c8c0d084c9018a58743d746c589160fe2361c4d108611ae623593808d6f10ac8ef921a8b7737540da406f80de16ec1fb46b5886e3eb2081c10302691ac630790f48d4b185c34a94b08cf319f49304659a92a485a27ac73126a113ae27a84ea8c670d0438045e586825912085c3b902150b9e367836d05cd175e36b94548b8b0e3c802459f8db250022c0c6d906760bf2089c113261d15f639790170c991436221868728c9140e02284fd84ea44ba240c297030a1d0cb2c439781e603dc178818c86a3171c32986830ea6405c5e285d70bb62f243828b0e84c7098c031806121b5098e03f808104c63e3216ec1b906a213f463f86bf0d621b1416d82dd17da07249b18c43181230a462782e5072e31c4240874d0e6211cc5b9439782024aba16ec101255e04041cb8c7105ba313c0b881b917aa00e427e8c7f013a1e9c3f88731098a14ec27242dd82020b741cbd0f318e90b766388c1102b613140dc8bd5007214ec16e872126a10b761ec82dd05b60e5c0ba8655181113f60dc8bd50c462f64635947318ea2fac5f684fd27be56a46048c111f123ed45fc937d080a318a27ec62317b231ac08084fd255e31c227ecc11187a2fac5f68c4f03722f5401c862317b231aca398c7502021afc188938b2b2a5524641829b0c2e51a226fc6470512168a24cc08f0c22112441043a78c161144410438184d2088216fc2a10463010443141b98372194c08083130d720b7c88e826704620e0471242df89322fb416f80b917f206e461483a718fe10d461e827d22861fb43ed82a1008211443298c7920f241b463185ab151e09fa1d3c1b90ca6040436186b10c46169426f83a718f241e433e906d177216ac63144df8d62040413a83812a95126616f80b917f206e432981010d861ac4189831105b6277496f888d142607242d28c2918fe17141458c09187a0ad462782e505422d6c1d382750c010b7e6358bd90c4606e434081010d861ac416d962d09be169452c8a1d074e07ec13a89f48373320c24c8101037243445f641b98a0604043118c3d0d861ac418381b90b4a30a427e81ef074e31e43808faf25ed06e62818101037250d463882df05b6586c1338049044a0a148798585189e118c60387310a7244e2281cc8317b231fc7c88c6a89fb1ac418382750e064d0a0dcc1b91906126624c81010d861ac46358bd90c4630e42d283a718f21a2c52c449983f2137c63541b98372320ca20813f0a1906e624c81b909fa323a118d63f04ce08c20dcc50309320c5405c83110372040436186b119062fe4631819d223a4acc4f385a318f2177c4f2450da882108c08086bf062251a2281c499184613f60328b5307e9126660e8c750d8a0c541f6849901720c440dc84fd01722fe227ec19d09122782277c7272271138e2b384608953037425b80d689471e943de842f818a391a0fac5ab04fd06c633f906a820306c405c810117b2138c2518c990d3e325c9838101094632640d881f50d3e10ba251c1b103ea1a8c83c84a927b6128a254c6a302021a846548bd9036202e420384e2894704045ec8c8b0d42324a1d2c03920d508762d4827e820b15940d490908203041435181b1017204040d88623012607d436186bf0d620b7416d83e725560b0415d8621043a0e541c9874509fa13ba10ec6230d7e1ac416e82db0e8e2c6c627410598f2087418386b10e020b140fa90790c461b0c251821d057606c47e08017058a041210ec1b1017208740d880b908a6140c31186c30d62167418386b10e0206c40fa907901720c4c16d92b904f212a41d28cab2b7e30da254cb4b15f6))) (q (q (ReplayFast.packedGroup 6 0xeac13a88af28be171420f8adf07d610a4016822d1b0e028c390869f0eb6190c55285751312261c4c289090f164cb21d5c8af28be171420f8adf07d610a4016822d1b0e010434f917b07ce16543ad8703078e0eac669475b8852107c1f4864b15ba1c34813470381321ea44058721012a190c552837706ea0b8c1a588ce8b2b517c2e2841f15be0fac214802d045a361c02080950d3e45ec9ff86d321521c4c107809d0f52202c48c891d153e190c46740a381463c442b08e6e875739ac2008e6c845b1714a2f8adf0d3e10a420f917b115e0fa432686470b2a409c1d582ff0efe2b2411643ab915e109c00f83e9004e0f9c1d5827520a218d42b9896700fa4cc499991b30eb614da1d5c8af003e00c41f3877f27fe0eac3818309068e03c4480931f159a337c1a68cc6959310a421383412c7a0f721d5c9a312820d9c1b68371129e258c47483ab1591259e4b389a313421e044b14af3804e0ae47e0477f959e22ca31ac77f1312262c3be89868b8b0254a2f8adf0d3e10a420f88af003e0fa401385c50c8e16548138af3145a09d403e8703025211fc31a818f067a23be47888e90efa23ba31ac427083e4fc431a4af387ce2bcc46b4af987fa33b2579c3e7263d1dfe3bf89a30f1226a23bfc7830efe2682576d31f11af4f8467645c5a8be107c56f83eb085200b46c38721008222bc552809d0f4e1fc42e28ec91d8e1554a688e188b8b517c20f8adf07d610a40168d870d3e45ec4888041154a02743d387f10f52202c04a83e70b8a235c1a68641ab8a38aa2e2c721115e007c01883e7031e171448c891d06ea0d347158e2d0c8211c407b8129263e331a48ec8af06be24744a787790f162554a03895092331c84457891906ee2504571c7790f16251ca0389428b8b1c8445782e30b8a506c9ff83770e1a2b644d3877513412b8649e877b128d2b7e16e964095bb24bc494877112552b6656c87790f1626aa46dc8db0ef21e144d648db934e1dbc4d148cf831a235c46d94510586233a56cc9690ee2259256ac075118d259e56a89670efa259256ac78b0f0a26a2569c78b13112b464578acf916e1df445c4acd915e254c3be878512a22524564c34107092a965528aaf9de22a9e0ad8e22954b05c40ac8e2c953f06344694a9b8f8e1facacc4a57869a57ba2f6c5ed1f0117ae1fe8f1a8bc3171c1f58a9b121a17842f5899114ae267254ec7a326b52a6e1f585d10baa17244898a5712152a5633d84290ce6267415b85eb1219295e36a8a3e915f295c54788b3152a295c1f583e70d461a6c2de88af1e6616ac79c4a9587ce3c3a547c67b09792a0e36f822494bf236c1b8891112cd296e013801f010127e62058cfa8fc7155c4fc422d914222e41b6889a81c308b407087e3049d1ce6214869525fe0fac00f802707ce02047f5823714b51bee214841f051a1ce2199c3330df5296e33982b7291118d621386ab0c69295e78d83e714a70ff47874a4b88123cca523d1b901ed27460bc92e4897b107c22f4219801e002c7c587ad09790836106821900692046357960a8e6f131c0ab8bc68d7315947f046418aaa570231ac4390d7a1cdc8b244cf81ea549407844bd832a4fe219ec9d1067a37b2115c217003e006400b85970c6a190431c8a4b148e08ac25e8307062640941218ffd086214741fa44bd8c72085c523822b0b2e18d43208a5314ad0d4625e881102ca05a40b08d1a845708ac523804f009232fc60484070d7237a2115ca47009201341158cb317da101c35c8d4c8457291c11580490b26165c31a86db0c72133c11f85bd14b6101c67d8cf306a233e252dca5f1e0d133e5258539099e00dc00c86350c821c8435c933918e2130c52d4a5f8db608fc2de8f0f06a23c3252bcbf1048508fe11f8ffd0ce1291e52b8a4b099e013c026801f006e00642cb86350c821c8452f8a83151e2fcc5fa8a46951f3c5429c85670862347426193509507133c024859719361ae498a4a5f9496133c027804d006e165c3908a5f1e3d1ae600c80170c6a190435c933894bf14e46aa8f271be2131452dc16d26a1292e2cb86391496296c2318f1494b7292c52bc0490b2e102c67a4a4b8092165c32086391495294e379801f003218d43208a4788621c3c26893808d731ae41fa44cf8092165c3208639148e133c525c45b25e61c462078cee899f291c2c985970c6a190436d86390c461c44379801f003210c422d8a4b099d1c4600b83f70e21292e5ec8c968e2301242cb931488fb11f43888b470ee22d12523c01f003218d427547118eee1e245ac447d96a22d543b98b42845708ac38686f10b26165c31a86410c8618e43b183110e224e02115c01f0032164c31a86410db6188ca1c8a470eba4a74115847c948f18d4320801f00321c343788fe306221b0c9c0471187760c5c00f80190d8615f438885c10ce51c4600c801707ea11ac8fb447da542007c00c86f108fa10c235cc6f50e221ae2522c0f710ee4ffa51fc5a30512167251dc70d0da61d1a518c2dd183912f66e688111a2605bc69b44b39fbe12cc25e8b36945b0c241858307061e0c349694a0b926a1e04499426b84d60124042801d0672087a408c811172a282c6a448119b9a34ba37dc6fb04ad0ebe1d783ad017d0c06408830094570444b064a25920e1922510c4cb0a0923968f683f88653482406042e98652) (ReplayFast.packedGroup 6 0xb42e7842925fe59041f583e907060e1c39d85750ba10e0e2e488af005a173c25e842925fe59041c285c507ba0c341c182b90cea1c343a386db0ba50e0e2e285c9115e00b42e784bd07ba09cc1c283830b9a553a2e8c9210f1224aa1c1c3831f750e161c291b915a117361349496897b10a41d695b0870b22bc56785cd0b9200b44578341097a173c44b8429070a0ae4ad844bd8b9212f22e7c5cf0d1a19fc78c45cf9e2e1a1c79a45cd915e173400f80310b9e03e42eb8ace8b9f171400f80271f4e04ca2e6c5cb005a22bc213841f003e00c40788ad1143e23c446a88bd0bca141c46f80d31bda1c9c6f945cb883e007c05245c58b8a17261638896862f0fac1f383168b8b00b4457841f1166117c2dec5bd0d121a3478a45bd9e5e1a3c78b45ab922a265c94b894481d70cf407543039dde581c7154257827a388a128c2570606094218dc31b13521e344c5459593561dbc4d444df877a3f8a1d5c3451f550e2645788b3116e1dc445d43278f0222da18dc7810f0e262218bc6670b790c4648a876f122d0b9e2918490853f1bc438690a884ab0c9417341d78b9a075a11fc0d31bb9028e45c88b70f022282016c02d014618f444b422d853a2452051c02d07ce028c1f5823f0b7a0954116899106220b1414f431181460f9c1f5823f0b7a00b412a822d12490a7e2f3890c84ab1a841f38535053e225c15d8898845b00b4214841f045a193c16285cd0bb6242a116c02d0c7e1734491402d81460c6c11f831107ce0fac2de88af0852107c016838904aa192c8da864705120a3c18b822d064e264c2e585cf13423fd448743278b9217842e88ff5132908b6457838906223bd47988ecd1d4e3c7c6aa822d02e2195cb018be8862f10a420f80a3063608fc18882550c960a3c1448647115e0e2401683eb236a0f9c2de83df1336264418b8ef51e623b347538f1f1aaa1a1c02081711e2a56544738f2728e6063218bc5e10bba3fd44ce431187ce0fac2de88af060e0c4416e8a31189e318c63c8c8307ba0f1c43342558852107c45780a3047e0954326838906360c9c18b438987ce0fac2de8c6718f632142d5868313350c5e05188af047e0954a4483170066007c4328355920e087a18bc8af014608fc56e825587ce0fac2de8a3f0c861b544b3859505862bcc12a829f0bc226844cd85d9121d0a7e7988ecd0542369a12ac93112661df449a423f8636028c457842907ce1a5497f83ab071231e412a829f047e0c9c26f89670d563f4c1d883dd28e61ce41e5429f84aa028c1d5838918f20f9c18d8ef508521a5497f841f07d600b432591b5231a191c14794191d4e1c846aa822d154a2fa43d4880b12320b946f8829f0b820c5c1aa891d28da0dd214fc8af08524074339867106aa0ae414f891d0f12259212ac0a307560e2463c831b1dea10a434a92ff115e107c1f5802d07ce0c2c2e08673221219c414d8da71d9a137c2ca83271b0e1b7c325918d051e0ae415b8ea71aaa0d2411681ef154a09545f482e5233637c40968cf48b2b10a420f864d0572259a26fc429083e0fac854870d09be19321d5c4290d2a107c5f8438988521a541c485a90ce60eac2ea85d112260adc49543ab8d2a0e242d484290ce626842ec890f056e24a21c4c69501460fac1f38389151e0eaa29ac0b907950eae1f380a306362b7c1d584290d2a4bfc29a8595064e08fa2cac41f07d610a434a83e70c962a5411b92f68a6b22bc0518acf07571a541f583e7071326844cd82370bde243a193c429083e0fac0168d870e1a404a18dc28d112d03fe07f899e853b23fc3c0891281ff26743c08960814722bc214841f003e45ec34f80a329620a34325864d0b0a1c8407f86fb146206e45ea9317185231c42ac8c3d246e07bc5f68167250a234c3d48f8126a20e243cc8245083645bc16640ff851a1bbc3788adc81471a7c4578429084e517c051830f06361bbc3788c6f25fe321434389a713421d4c3b9877518ee261c4b1907d03b60f72051d45f003e028c07f92371a9d03fe051945f0d3e10a420f88af01fe0a3c14e864711660f9c6a6801f004e0c9c4b385fb0102100465943278d0e356421482b90ce617c4567429d814622bca2f80ff051e351c214841f22f634f456f869f07d600b46c386431aa2155411686871ab20a7415c82c324a64d047f6429d9a8e34f4214829d04aa0b9468b829f0cea0df415b891d11fe07ec4af429f803e00c4386835722f2247407b80f912ba077c0c6429d915e40149ff870d15b109564578ae3127108b64578993045a258c12a89a10eea269c3868357200a24744a04255a7fe1b4c4a090a90e262472116c2c32836243c0fd894081ff2b7c34f89290852107c34f864d07d2192c813870d0d0e03fc4fb85f10eb503fe1f38d591e1a4b7c2008cf88147517c45780a31dde10a420f917b1d36010456f83eb005a03fc3908d87154a3bc404e85550f4e1fc4a688e2281ff3afc1f38429083e45ec74d869f0b8e191c2c2853503de01041f38eed18a2313404483df00e202e46cd805d01323e043d487a10fbe1eb43c982031f2a491407f8327053a0a7c12a40a3a8be10a420f917b01463a841f38e9f0802336c13a8a5a81470104a1088af28be171420f8adf07d610a4016822d1b0e028c34f917b10160eac9ff86d321521c4c1078919123a15d4a0b895c8757)) (q (ReplayFast.packedGroup 6 0x7ec162822c853b0f9c0be8183030a58a4162829d03f63a7c72b8e131a7a47846c942e7843622bc16bc3310f0222e210dc02706620b0c44588af09ee086c1198ad3130d08ce3c7878d1341086e4578331004e222c16184f705721bc427d80e107d60fa4080873b04661e344a182d703f6086c162892a85af0ae474d835f06ae2542119c96d131212e424f88c1046625ea15cc2b9131e1dd44c442b98f1a1dec4d5421b92121e34489402786620b0c445802d115e009c27b86d3043608fc51d824f207624243bd8916849f222c16184f7066222bc1d5824e84a3269c3bd8986849f243c3c78908847f1bbc16183eb07d21cec1838faa8437009c369888b058613dc0708585066200b4457821b0d7e30a43a383912c49086e36986ef07d60fa439d90a914761c4c57081fb1d360d7c4a6877b12a9009e070858506620b0c445802d115e086c4a283250da2094448a85ab03f6179c75480270be6267c11785770b1a21243f3824e804f0f9c48a81fb1d3e16141f5802711b6268c300878f0d1a3ddc4c5892d1d423f04279823f0ad2158c6c981171cae3a9402e91f284a30cc4161888b115e09442798977283e236c17382b884a322bc213841f131613fc3c786d72076268a10dc0e106620b0c445802d115e086c16b88af005a281c39480e106620b0c44585e711361b341ef83e703f63a7c74d8255030606143fc8ddd1c2658a469e88430fca0234062809d0b1a09443d0857926490b5e36687870f0a0f9c46d8941130e0b9c16b81fb09e625fc7548c2b1d3e09544b984650e461fd43fc879d0fca161c202825084370cc445787870f0a0b0c445821b11b60c464c382e709e625fc24e897284370cc445787870586222ca0f8909062213cc1738903093a2412070c3310586222c01688af07120fac27b80e12a5a26143c6899481c30fac1f486ef043626143c7877b132603844cc438986620b0c44588af0712265c3c3876f130a266427982e712de12744be4389805a086c45b88af005a0cc41f585a50dc20e1e3c084b512ed0e0e1938fc686e312d44ab42c385860cc606988a0864f00cc00f85f90bfa2a8a161c88b115e00b41988aad05860e2c193828506e10c9e19388ae86e322bc01683dd07061e1c3c2872107d60f9c10d837111b6261c4c9894105ce25fc0fd890f071208dc1c343dd9d521c9c75143898bee0e1e1f7899a87070f9c78587271e090b9e1f483e705cd0dc6016821b115e1dbc3c3872107d20f9c50387271e0a3a8ca0f837110fe17cc1c181fb0622242448683ef05ce24121c1c3e907ce24f44a3893f07de0b9c49d437187ce3c141f489851332242c1b885f313220fbc173897c86e3007c0138f1f1f86093403e8cf0858722bc3c2802d05860dc410d83831252281c2fe87271d46121c4914383925200b44578a070e4e3a8c016821b11fa46e4b1242c3915e1e041c1892b0066007c1614383915e1e14019801f06e2241c113901f12510dc6457878112550cc644588b9005a1d2c1c8889685b3009c05d8fc10cd62c7a15cc49d130108fe463801f006225dc522823e84370fac15c4083805a22bc1f5801f07d2009c16c821b120e1b544a289150b3a17e446d8fe912a60d7ca2a8ad501060a1467342d98066007c8dc8225068a59144bb82d9096e231a16cc2691f850b0e8dc821e85731b542d240e182021cec51d40d3915e109c20f85c90706034c0f083710762038415c8565097e4a8447742b981c20e0c06981e10ba200b4457874b155a23c2070c38301a607840ed85d106e20d5c20f801f014a078c2e285c7005a0ae444b889d1132223c44382c305320b6409e889103f2304c19880e085730ae444b43718706034c0f0841f0ba21724016842706e21d2c25f838886e30e0c06981e10062107c00f80a503c617442e4802d115e0dc455689a311e226b407d877101e617944d4437183c2107c21385070bca2b3c4d089a70ed2268a069c5c9115e0dc41ee838708fa10a40698987134e13ec3b689a288fb0f741c385d10b9200b4457874b155a268c4c587771359034e1c1837103a6109c1ee83870a6607742e885c902ee167c214898711ee230c4b98941134e034c2888dee88530f741c3841f0b92118401688af0a0a173a1eec5c907060dc40ee85d1005a22bc31a874b09f60f742148989118212e44b644298f1222da1eec987134212c44b943878ba200b451d8341083e22bc213964509fe2ab445c43718706172401688af0852107c00f803106e211841c385cf25fe0f7416d8335142203cc8e690a908fa1c34b22863488fb17142e488af005a107c23083870b9e17441ee833500620dc41c18a11003e4714134842900660f9c338867508fa3ffc15c822287bb22bc016841f0b9211841c385cf06e20e0c2e8801f006203c407c83dd0bae1b743a3870d08fb172423e88ae86e317440168427083e0fa41b8874b0a02173636e847e88fb10a433a82b908f914162e484290cea22bc15c89210eee24ba1b8c5d10b9222bc213841f003e18d4282859f014a173447489a312820dc450645d187b20e0a2e6c427083e141407588f10f06238a25ecc090e750f76457801f006203c407c81e30bae18d21c1c383070f172445943838b92107c22f8382870b00cc00f86db15050e0e1c285c9005a22bc2e784bd07060d041ee8387112d0e0e1c285c9115e) (q (ReplayFast.packedGroup 6 0x485c1944355851254c480d869f04d20d5415794a886f71c9c3c8437182e2424a1b5c68d0e4e155483f845686cb007c30b8093087213348da42c985420b248a14125824a00aa1aac6910c2e54c415786750e1a54048024331880a3572197c2a126110c9e6fa8de1228635ea18dc1a1089e056c8cf4317898e217218ad12d10450c463988520860f4dfc20892e881bf1dbc3ba8a6681b7037c00180da85fb0174225920500064782173c4850a110b8693280d2842b0cdc10a949285b3090c7df92f685af0534161d1a525190ae63f98f0a85633c142028cf0853f4ffc0ba8580853b40dca384257a12e0444299413daaae04f2129c42b20950946170957881e70c54079405f80be4d9210cc14d0431093e1f486c2847f0cb43fd423787c21262119c0b919cd017e02f83d081ab0f0406a422f82ae2f32116c03f2ac1089e1a38fdc843710cc6b64069856201a2109c6d30c650826235852a840f0ec47f14073800201ca0ebc1d5219906d601f954282a73e2c9ac413d8d3e537207fc03f2ab903e601f953881e70c34abd40e1ab56389206ac2070411034e221938881a306f42c840a5807a42ca051c14b2179020e1f0951280671a5c9b74031ac7e3faa016c1a11c11009e29281b4803f00b400f8027029200c40518082803f00cc01680310dde009c0a48427083e0fac00f83e92b420294183873b015702ac4538d4702aa348a055cde51b8e056468b403381fe00c6019802d004e052400f803101f2175c07840a3884e107c1f485070dae11fa019d1b9005b22bc01680d3014500b601388af0066034416d86df053e03540168775057202ac075815309e2232425c8978815705242e5402d85b61b7c14f80270292034c01688af083e007c4b4877312ba0384055838d0e96487c27888bf0972255a070c0d3115e0b6c36f829f12d21dcc4ae802707d20f9c0758a1f02a613c42b288bf12ae1244250895881ab00b4109802701a622bc070874b071a03543ba891e81c3228416d86df053e00c40a4841f003e1dd415c895509e20d84079833901aa388c10d8fe703ae23ea06ac2db0dbe0a7c1c6892e81a3009c0a480d3115e007c01883e701a203e407886dd28f6035427880e10f1a1e2c15c89870de21c3408090a881c32564252895c81ab009c0a4801f006203e436e83e908f1034606980e11272034423d837081a322bc0698027044e052409e89690ee62574278895701aa03446f2836514be2522113cc091822052c518413d8e1a1bc41f583e90e7642a436e895701aa37941b283571291038645783e90eea1e2c2e680e101ff020c01340e1804e05244578427083e140407f80e11bca0f1c1b583611b9e251c49b85651ff503860708f7d06ae04f410d893701aa252a10dc36104ad04f647980d511e903fe213841f029214041f583e90e82034407086f11efa3fa439d8101182223dc09e894e81c325e406a894681a30fac1f48c0b097900ce013814901a622bc1f5801f07d200c44b2803301c213c44ba80d1128603e41b580d51816302410d40d1915e009c0698965006613c44ba802d07d60fa416d821312a20d8407f8153118a0344605821b8e7637920a9c6df05b6052420f83eb07d20ce490f82fd0e764f4460a8c0b02a62fba07fc149003e00c407f80f284271b7c389837b0e8d03fe19c86df0066052420f895106c203fc7f38e23027a23e40ebc1d91cca4a4c0a68d4681c30fa4436802d0e96009c07080ff871a24aa070c149003e00c407c80838292107c00f80a501d500ce0a48427083e007c01882b913121bc43868233020242a436e86df0a0203e44ba894309b603546f64027915e222c1618331004e020c01980e109ee0ae4378870d01fe26241198101215209a41c240ff915e222c16183310106038427b84fb0f1a12d44b640e1863613cc1c388b680670384041802703f20cc4069802d115e0fac019859d0d561b6c4b381d7128626a42ca832504aa0c5c5ce87f901fe282c3f2821b045a084c495421b8bb61fea0ebc02d115e00cc1f5859d0db60b5a019c0e10106009c19882c31116034c4578033003e089411381d704360b144b3421b8f161e3427b82c5130d075e07080270066007c113822501060cc4161888b115e075c27b8989058a08ca0ebc3eb07ce009c00f80e10066089411b8083133a26542bb89430da207e419889a904aa1fe442181d70b19038619880e10107009c0168033003e093c041955f07d61b542fc859c810708fc19882c3111600b4457808309ee28ec128878f0ef2263a041c24f004e07e4198802d115e0fac019801f07ce46e410d822501061b547ff87850b3a51544cd89411186243c2e3822f064a0db4367807504a5093e8dc88af283e0cc4122824f11b6009c161888b0436020c3c28787062108fe19888af047e0b6414e941f11b50b6619888af111608fc01391b90436020c3c2835d03f200b41f58033003e0f9c55186d51ffe1674a2a85c7064e230c4a0890f133601d419786cf06fd0a76013888b07060cc4457888b047e009c8dc821b01061e1c3c283110585086e019801f06aa089a013c2c31116009c10d93ff0306160210dc02706620386161888b005a22bc45b8781117222bc27b838f0dbe404415c402786620b0c44580d3005a22bc07080270436259c18d8a0705ce26a44a185950e5224ac16c829d1d36) (ReplayFast.packedGroup 6 0x368421c83548063063401886fb07fa063430b917b087239b478882fd1c5500c61fe803118e506363b486170d2a0634a58828d07fa0fa41b286fb15be1a541fe8617089601741f78ea100821d1c3d087ad102e49147ca877f03260a6c98085750ce616a41cf84850a6210b421084d10f390fbe1fe8e7b1d5e1d6c71d43e98c2e1a540c694b10df62b7c1fe95cf0bca368486f83e90b6a1e84677803908da38aa1f4c3fd0c2e1a54a5886fb2b9e2b7c2f290df00ba1d2494c87a10f5a1ce49224365a4463682161c54d1c1906363c983fd1dde1a541b283e9031a382c1618d431ace34d41a683ef1a1e0abc929835713990fbe225805d0e450b0e34a836507fa3bbc1f48e0b031a0b0c2488eef1c161a546ca8d990082552414d925306ae0fba161c3fd058639b2248c2af0172494c1ab849087d30d9437d8adf0d2a185c2f283e90ed2185c34a8adf0df617941fe8eef02b217146d88d951b32131c94c8041069a55243d487a10f4e0a6c3cc8f8b102e1fc433995d5272636dc2d480090e560e7c272849b09cd171637d83fd0b6a1e842e843e987fa3bbc2e28d691a86359c687844703420d340ae805d07d117161fe8eef0fca17122f2d2ff236d17160ac83fd1b6636c46ca92990f4e1fc4ae68db68b6b1eb434a861725fe2b7c1fe8f95053619cc92985b50eba31cc29acf8d010d12463b783ef869a27321b2c3ef0c2e10e41b2847901261a5497f83fd1dde14d46a18d0f069a124486a8d35032a171494645358c2e10e423c80930d2a4bfc1fe8eef02b212442e887a10a6a36822e8c09d00823a8229ac3fd0f5a4a3473644918c6a31ca1f7c61708720d9423c809307fa3bbc34a853502b20fbc2484535811a0f8469f8d191a86343c02180c5069a07bc2e843ef88f2024c1fe8eef02b214d404e87a107de368229ac041007e377a248c18711110fbe22585e486cb0ff4777849121aa0d941f78d691a8634d4a5387cb0dc21ecc05c928d1a1d0fbe1f683fd1dde0fbc29a8d8f1b2a36cc6cc8041261a529a1b2c3fd1dde124486a8adf06ca1d046b48d0f1a8634d438194a68e830ff46d083ef87fa0fbc758875b1cf912461fe87e7092238ac1fe8da107fa35ac1fe8eef02b20fbc3a044918d2a024c15792b70922494a3f3c2dd07fa0d946d08e2b07fa3bbc3b487e587fa056478983ef87de21d4001917e8f3b163c81391888f2f1f549cf476f87fa1dba3c9c3fd1c5500b60ce802c8f0f3c4c9829032892f044c24b477f80ba0ff473691e31e251dbe2028ce08edb0ff463944cd8b1e13323b4c3fd1a9d1d6e02091e08e93337470a8eb100720c6a3a3c46d250638223a0c4031e9d1ce69828e2a8e4706541f4470f8aa25342381c7cb0f664a3237dc3fd22191bc60b38f7489ab523ca1b84d50d5e168a377d1d322e11b861fe90e1196d13ce279840719651b5e23d8483139d1b460ad8cc68d9f0a141348699059d1b3613390688d870a14ace46bf85e205d497c46b99e3e05c477a4671829a38ca335c171154d199e23b921a80d30abc34c806904d2562c1ea83cf07120ca2018c6950c2e4bfc0184657898e546a30dc01b2655169630d85a48c9f05d4963464d87b209da31fc193273918f696391008c6b05dc12886b88bfb0a3496a45fb8aaa1a344f045f9a286337a130c26104e60ca22fbc699055e0e248db4465811250bc23245f385ca4b622f8c68d28c117be3c281ce8bcf0d2c96145e580ba1eb440b80b3248a0a6c0c98673228243f22f0c40b196517760b895cc8bb74cdc77b45d982ae27222ebc4c50a7a431c9bd45d588f611cc4e744b5896a410a2e9ccf3291a339a2e8c05d0b9217363cb841b272d172e66d858919ed17260aa80c5011a07bc1a687950f92449a1f7c05d07dd171629987ae8b5f06541a6814f2bdd147e2b2851e8b57060402587488b4b134c218459d9df23b44a778e348b2b2ab4792423782ba08da2c8c3bd24a5163e269861f0861163622983ca8b0f0b246a045798a0a336a2bbc32d19ed14ce3e387eb2bdd147e265907b0876024423c861f030227cc28f452b8876024423c446788ce38d2290c043101114463468727109e4f52283d5b701c1141605c8d92865b02e46d4423f865a3e8411f45018e62422a27dc40519f113ce2028cba89d70b94239811d01b5136e0218b3e899b4bfc7d98430897f053c85244bd811a4972106c2ad059e0b4c1e78298803f007c10644b9803e223225ac01f100512b600f84ea8217007c0854113803e044a081c01f0205129600f92c48943007c2c7449f803e201224cc01f237d124600f936a88fb007c3874479803e4a6a218c01f086100d600f803488d7056c704441f8c1e53c4850841e88cb208c9bd442ba20221e2214ce8b1d0d04960929150836f099c05c82890d3e165c93c82cf036e3e7a213d3912c29107e3458f7e8833499c31243918c1e0e42208d143214255620fac2a103e90fbe25691b08403004c20c91a704010fae286872b0aaa431a1f4d16b22790f9e05383ca87bb0d341ee43dfac424b0a1eec0c510e10f4638e835887634e2ca7743ab84e6567a1c8d4e50c490e3641987bd01b50e2e63e89f6846f1844263834d0f9e08da1c4c6f32ae5029e88f80170d322a1c053842325fd0e1e1458b1286cb185c34f929525fe16bc1b243858a52397a1c1c5291cb90dfe08f8dce8653)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c47244d189a21c44530877314c9134652a8a510ee2293a1abd50d06ad0b662e382d8873705346dd4139873604e218ecfbd0eed0c4e189831c8973187c25c442d887e10b2065c4d101950e5e02783968273060c09c4301864a0c02237c0490dc50e9e04583a6863b0c7426c422988a21852093d34d0bd100c60ef80848043008411485970d2200c41378607045200842cb803104de46e49008f92806300c4093924c8197032c237426da3723eac136822081cb186c072859e871721947e38fc32ba50b6e30d92f8845316d4093c021024e1e0411482db2a6108a62d989f70e1a1a4430b901d25fe165c2c1838b01e608a42ff91b90da6480436286c687171a4430b85b307151e06093901b00411dd622791688ed32ccc538407980f21da43ba8f491cf91dfe3bf8da51ce20654717477f805a36340cb8d82824f138488e80208057049c01586e91f191df65258f1a8b7316e43be87850f16299a3beca350efa28da3bbc8651f8e088203cc0792b7639fa3bac54d0a7e39ea3b7cad701bd1da62b08e8b0a923a023accf110a7e3c4a3a3d2f31bd636846a78cef1e263e247154719945e293c3bc8a54876f0f641ca83b70e321bd2388c7890eee29a237ac3d923251a562048ecc8c8b006ca75436386c619143c5877914d11916530877514c916ee0358353017516e65318a610f0228ca086c10d006915562aa85491e390d5e1ab94091201168e4f585a3176a1e2c5c245a38f0a1e0c3be8b8282173c6c0858f3289c34bcc388876a81bf29ac06f9649146912e62698758894b1bd4a5a436d825255c21b1ca33146a1dc451c402980523bba07eca1701fa0d8c1b68a14893f349c77743b9877a0ee433a442983a60b5214bcb871fb22ebc3ba8b80805300a4673410b881a33ea063c49f1042192203ccf5d085100a62068ef480430084063810a80430084048843d23ee185c01486910b6627dc80e807922b900a601480c719de00a4207876a818f00a4063803119da4c7c063c0210122031c252843d23ee13843a340c78c462f6406384b900420a5c3a3843d0c2e024421884d10d224bfc3ce44b9805200c42d184b919d9168e98f84b9804212e406344e18c2e1a442d984e08973024421e91f7052e185c34a918f1146138439f85b30b72168a063c4b9018d01ce3ef87bd00e512e601080910c2e1a5421e828f23ee532c23e90130c950af62068da6856f103c7534021804216ec085402180421da456f86910c2e16cc80e92ff20b24bec8f68f6d290d00863b485bb1dde1a4430b85b3203a27dc97f91bb15be0d5c15b905922ba180430291ed00f246e41a0802109724ce43228b1a856f09cc15b82bd2c2227ec4fe835f13fd1c3e395870e8ed316ec0148cef0b7629ca3aec19d02ca0b0a2ddc029081616ec66d4749881a3a9a2e2c0410b891ce66638cdf0536552467345bb8812102c39c85bb0082031c0148cbd088a33d48dd829b01321e843d6905900a602ca3a3c02925e51ce606380290d4b21bc97945ed890a14522ddc40b005232ca063c0290062102c6764029817200a2001c003205901b62dd80ba80534b7c0368029018e38ac0a68d4e80db01b40638da080db17b43528029018e3bbc7158d4f1d8e01b42e845eda5be17b2370c4c70de117b601480c71a9e36847158ea11e2206540b3804125061e9c3ea87f10aa647e4a704029818e00a473644cd8fa61f443e387ad25d9031e96f8739088a031c37092b3099a17b42048e311d4e3b340ca814d00821ed404e87990f423e2c2d786a51de91b8637087398e72031a3a0d283287a1e82370c0c725661c0c06384cd256617b420484451d4e4a643d087ad1f1621cc71845ed8bca031a2e2c1ef13c2177c2f644cd818e4acc01482a9881239ca063c0c7021700c478140c7a5be00c474f8031005216d43488617018e52c46cf84452c563c146a6804102ce02743d087ad1f1621cc71440c7806200a46cf80312c563bb484c8ec51a9a010404e87a90f421e647c585af1c5101b63d487a10f323e2c2d74029a5be00a2017c4091de900a606386a500da17140638adf005e00a46a78e2b0f0e37aa063c0c700da17149598f151e361be4788855118d631bc34a828d0bfa51d420c82a91f8e21ac7c684cd0ad62d12063c06d1a9e3bbc7508f111e3605c42a8872b17d21e9c3f894d11c5501b637086a50b8a188c5ec86e1005200bc95984091c624c0c2648f2680531a540328617094a41240148019018e049c0d2806c818f4bfc839402f8c2e1a5497f8065008e04a40bb90b5145a097c8e28029005e031c0854739a5661c8a370c5c50dc24acc0328703081238c4263854f25ea444c6f847238812369a381c4091e3d14de34789e0899b185c97f80f3034a123c2dc866f00da14dc014842129961cfc26646e18b8a179695985cd881235522e2c5b515be1a540c645b58062164678184091e11126e186849289231024753442d888211146d7442b851a0f541684123809e0bc40ba812319f9106615683d305a10fbe7158f13206637aa085c129008e1a5412881e5021616448d443e983de0b940218418873f054c3d04365811e010c0f7834d0b9203142e643559e223a846f58e2b23063b1a0c6c2751f52021c88195ab024e04bc7c695a70855028e1e380a2806300c496f876c80630ff46a7818d07fa00c437d861722f6) (ReplayFast.packedGroup 6 0x4d841098335017232c219ac62317b20cd2109d36105f234f4038862317b2084c05b42f9804202dc11e8753089a1524343838b015a0be421c857907d70a242be8b5485f30be411e86870a92113405b80ad071615e405b823d089a1524343838b0112113405c828919be339c6788611098a1774493922c871700e4afd4335817217f414b8dd3281e1bcc7338be129162f6a17cc02105b20a9e11e86870a921d4c010856b02262ecc1e090170ca2168a11ec021047a3c6214bc5fd05560a9c899904e847b02dc010854904420a5c11e407385ca13242e4834d02aa449c3e680730f910a5e22080b9250233e46ac90810f420ff440d8f0d2796132471a423d804208f40fc8f231df23b4414b8d5929f6475c71a8df502920d3489492cf2b9908f60108eab0512374c798868f14110886010828d07b217f4a0789ff141e1de45044213a266374c85783ca82272ecca878b8081fb01044f040b7804203f494092df02261d647898da11e3233bc7638e2b00aa0a8405b411381fa48dc01b843d00420a3c2be91d71f9e4b7c9b0928105ba00a408982131b4a3cac679823d1d95084e17c8cf91b563c8c77c8ed11bea38d402a84c527161722089c1491d363a8c7528eab098a0faa07ec0fd1a9e03f4010811305ba00a41108212847b0154164422185b2354c6ac8bef0d0e1d4c110838b04ea126c19a812902ee094485a914503ca08f4a1143359a8e345c1728b7705fe0bdc9ff873d066a19a21c5cd591a1a32cc02a85868443354c6ac87530872355426886f917924ffc7e38fbd16ee2c3c0fd8bc0842703f416e80291a7903f6010811305b203f416e80291e26368478c87530442084c2a2849b04ea3a84777808722964f246f582e502d62dd40188ab484270b7401480fd0425088678980211e321d4c2288ea104160a4c76340fd80420b7401484b3004203f408982d905ba00a42a484f10716088413a8ef9010e452c9e48df505ca05ac50c8031139513c62a4937709b21a1c4f78d9319b600e44f044d9881633e207ec02105ba00a407e84b39b4a3cac75292990f521e648a18eca81fb03f42a4838b044212ca268c72f0ebe405cb2b44b3808236ac29b8f3087173aac110c6870ea6088207ec0fd0b6233ca16cc743296205f414683d9299a1cbc8dc866881fb152407e82d90082278415e8cbc85b31d2466d4217881a3cc2089c2171a9e085c0898f1285271844150914310c2197a110c2d914c9044e10b82dd00523c44750811305263bba10bc217004208841c5449baa1e503c8a2438b85b2354c17c8d588443085c16e80290042044c16c838b1e561a1c22185551e3a3a94335822087170a5c17cc68728fd0b66a87875f202e503c8a286ab0b721c1416942979e463aac77c8293a53220d42ee4113842e0b74ae78112816f11440d092dd0f6e02da136d323046b1edc96e4217842e0b7401482138042084a10bc02126ee155411a845710461eb410b8cb31a1a356402a931d04870a846a0421780420b74014855526ee08d422b88250f46208c3d69299042d08d601082dd00521a1c7958f231b5633e46ac8eab007a0154115c31b1c690886020949a842b35542068cb2842733bc7508da11e3214a47634113842608541ec8021202e044a10bce951d56364c8cc8cda842b0f64146821300420852109c02900420a341ec8649291e1d7c7de866880533f2c01441e389661da2015cb87052e00ac3c6877b179100ae14b8b87171a1dcc5c4402980520a24015859704d209b454b410b807233ba015c28903c6126c014822b03c60a2401082130056042a109c24303c700a410b874308720a24010838b0426078c32582350c320a4c10983db04421daa0f1c0290716084c10b82890042405c115802b05b20be426884f109ee078c07a874685b30a2401082cf05b21daa015c3d304ce00acae882ce871700a41448021202e08541b142939ee22bd43b542178526085c144802904860e2c24dc235021508861108b050dbe57c21c5c2890456404c359810b00570f4c1ed802a84870a241214293842e0a241ec8243a706042a10bc029042e008410990170525085e0148021202e0a2408982159fea5774812420b9e2a1a0c78c4113a0aa15ac14b40fd8d1e1a1c7984029a03600a410b83db01fa0f2c144804904ce00748a491c081fb0a2401486490b260f4c1ed93fd004227748f68113048500a63be85b900523ef41c540298042082c10b821510ca10e47de86470052543407e43ff9452298c1b38a1c84170084105950f051219242cd863307fd00ae133802a87ff1df4149c56b09a1082e105821709b20a4c1c5c38b07950a4e432859b0e020c2448080fd07fd082e14489dd0c92164c105802105264ff41e98112852719242c9802104160f6c1e991ed04870fdc96082ce842b3ef47e388650092019411285a10dfe1c1c1fc86af0935082e14486490b36085c010938304161c1410a810b0cd2467458d857b0ad6168a105c6490b36164c01082cd281e4b0410583090e0219a4121420b80421924166940f2706166c149820a8487090c79944d98b7217ac78743b782ea04a4a8b4293aaa61c02015c02b22a1085e14986490b360084a6783d92706085c3b286ff0415085e1ec864906121c0410b82cd28060edc105421786120c641ec8fef041719a40854113841609947b895e3042e)) (q (ReplayFast.packedGroup 6 0x18e43188c350dea168e38e843089b3114c01084d88b3f05f426590430aca41ec39d459ba48e45fa2c3c4e7095e13922c1c1a1018a4b74422920c8af7429c2e64579804235622b8c3fd1e0915861fe8de927ba3c3a1dfc34b077d08d611a91ce8aab0ff478645379f8646e47e38fbd2651146637c8589177913c61fe8d9e89a305b4393913b01f21e9c20d957e816f04a405b802322e90c1e239854f060d0fc62048df0821b0fd49df810c834f1cc41f084c70ffa20bc0d3436d808e0db21e2c12909a10ea66fa86551e4502d605a88ad1de102d60b888ca80b742ec7cc4059889e1504262935f00b220bc3058ba880b30674262935f02d220bc41c87ad10362ea43eb91e300b202d428c860d0396016c1f883a90789082e105902c89a305d40f543f98cfa4dd21dec06b0b66220c1fc8677077a53b20edc1db0c5d12ce71494f51e19126e1fe85e51a9912067338c6688cf58ac776814f1c5110560d9877f13cd0fbe99f87a125f90fae2068ecc871738d432b8ef886fb102c66f436f853642dc82643618366276a1aac47110ed0cd6661811d19ad0cc608f8dd6865704744df42d9882a0ec2153c6ef085d08f60b8938506e1083e217921d25a1082e0078f8083ff3c9c2c48ea483b71f840ff41c5808215744f041a78cae12bc273411381ba042e90e84e6816f04a435f4073807a01ca03cc313209d00ae05b802b00f210e4085828f250e044c73e8dfb034e3bcc1e38e7d1de6058496f8d01023638f40ed81c51cfa064c0ca8db3290a21a479d41db8fa61eec05287551d61044e08592df016e102c679410b816e3c4c05b802b004239c40858ef3078e15846a98f2b041e0b840698039105633cc3eb80b90efe5362085c021016e01e40158e71051a354c63b8f2b1c5e04e40a68def007e0b8203cc0b71e2602dc01580790ae200840ed8f2a816f042c153854d016e008478c8753089a044c147928705b1044e0158573016e0a9c2a6810b00423c643a9823d1dde0f1c21c811304160cac049821314a90cae6a781651b421d7419887d319de1e8c3fb85d0847b008478c844d18de0a3409c82d882170a9c05b832b1dde0f1c01585710a9a008478c87530226042c21e828f04790cc60ce944923de0b0a195c02b0ae20a9c2a680b700420a3419583310ea63c62198c11317660f0480b940f0b462894166432b80560a9c2a680b700423c643a9844d02162bbc16ccdeb294a38aa085c0211e2215c47638d4f02ce02242628f19089a1d4c2a6861105b202e4677810b250a4d443d087850ffa2634a87895a85b311346d0819d05422802153c0b7005639b211ec57d168d084e397875f0e2e10c20d3c573054d02de01580b70ae6084a05bc1a7016e00ac010868704790a9e21c8480847b356473b92df051e33e4943822188ce37d20d3c02b0ae2069c109c549149d069e0158571016e008434384410a9235647918e77087a4b7c14784c5246e33e4054857d1da2012c0a48719011e37d4454874d0782046c70340b7834e084c05b84410a9200ac01080b904421d4ca42832b08ae209441187a3103608f4198806b054e0b6433043319dda4d6c676423d887208f2195c75308821524b15806b08ae208c153866110360b6614d85a911064bc41fc42219cee321467c8039293605940af8ef91bea0a3409c41a78d0e069c109c02b016e084c1108753087211042a4802b05b20cac22b88231056206c3eb83311b3605943bf82c286634b743ae8e22865711040108457104a1e8c94c83eb1cad0b663a984390a9200ac11ec021051a15f4b1742218a92008473b8dab1bce00044f042138d0e1a3c05b802b004239dc6d58f31033a084c77c875d02ca1f4c8b687a319f22fa43fb8eaa84270084642828d027237d48e88e34816f00ac2b880b70a92076e3438a4e816f02dc0d3c0210172136205bc02b004202dc2208e771b563c8c9bd819d02ce277a05bc02b0d1e008473b8dab1e463cc41fe819d02ce3c348b68cf904ea1d0400080372462045cab8402b80563c4c01580b7004208847798f2b1c5e1a1c05c8ecb19e60d342008a290b763c1a015c1db06aa0b74109823d0ea602dc01082d900560cac198402b80d642bc95581a707b6503c015432b842600840ed82d9016e02e411e87530669076e0ed82dd042608f405b80b91e060caca5b41db86aa08f40ed80b6867701ac42d41db80d61d4c01081a70eca2992015cb8d1dde24040ed8b7900560d7c19d8b76866302e49408331196d0d5616e8213047a1d4c05b8021041602e419582d92502353c19ac335263e33ba19aceef255621a47158303281e064c1a9815907de05dc55d432b817233bc6e98ea1007a3b1c2268f11098a0cd478183e100ae0cac77795951a9e53ec1aa432b9d8e17f414d832a866b02e46778dd31d4200f476390af255609cca5e8e2b0536521c1478eef2a92353a153c06b0d0e152422687531052208c330885f103616a488583f9083617b20edd37d255621a456d81db171a0dbc1b08b5517960df45bc4213854e102c10980b7004202e416c92811966010446b82f981721ce49554213816e02b4109857904260be405b8fcb0172374cade421384260be419a838b250234f21c5c23d0d0e1d4c0108d3d1d363a8c21e828f0e5651442be8bcb12222de219ac2f9016e3f2c6e9959084270be411e80b70042) (ReplayFast.packedGroup 6 0x1c9435340158006114c56f8015081633e465e8021088a33dc1178cc704c2339c1d88cde84c30a2c0bc95030bb232fa117ccbd19a6331c1fe8ced08a6008467b87e316ba1a2c029905919e908861d88ecc842f0d34399405787623b42026c1570d910056229804d19f2337c010911f278633dc0298ced07c210fc02b8cdb198e0054a778cbf2a06339a02bd3c308a60a1c1f3404d88a6013402b837d07fa120410b82211e1a3b1415e8a8b055e02f49358193035e485c7848e290d3209840a883ab05a63bb41e0873121ae0ec2110c55727864aac4348ed10536064c71a84c702a2088479a9237009637d49e68f988443183c92587d32191085e1fe848108a6085c7868ec5057a49ac7848a87051608ba10bc37d0aae07e49e18ed11e56085c79a828f246e012c6fa8221023617cc77c42179e5613140f792ab05364ddc26b84530c1e401c2b688a880af013402b925b269a49dc786801700a60f8421f93950b3a0be202bc04d08a6085c02b840505790be67688e351e6a4d84a7d8ef906ca37d215ecf0d00424f1202bc21700ae447c1578017272a08bc1f0843f057a46dc34c8388857b0fac9358e3129de3bd2117cec51e0e38a477684410761015e7868ed126ee38d41f080570b3a0054a818df4842f0fb49e192ab10d23b4479593771c6a0a6c0c9853d042e4f14a7883b10fde3be43e5950322e237d210bd3c31c6a3b444349361051e475c77c835326fa2c8a026c2bd07fa0be41be83fd0aae0a1c7e591770292085c9e2804d014e3c3443481931c6a08bc0908df5038e05fc3e98831071501361fe8287009a372c9e192ab2c0a4f6c2d08fbf04450df673b93c32c55085e7e5828707fa4f1410b80a71da23cac73b9377011e183c26282211df24d7cb26882e8443540c110421788a60f2c9e18216857b100415e82f99d564f0c74f42bd89023f2c9c78287278a49647868ef91da238d49a693770761000e00185e081af14a476540038006102c66d80d7197a0af467c82e1808202643d487990bf10af666d804108a6008467b85fb19f5035e1fe8ced01ae33e494c87a90f3246ac95540d787fa035a034ce9f0cf23c22001c0690bc2102c0018cbd088a339c0b882bd19f20b848d18824857b339c22980210579000e20583fd19da21a417c8cc70326000a18ac12123d50b862868cfa857b33dc13dccdf042b0ec466340d7a78633b2034c0d708a62b7c13d8069042a32cc6a08d0d00aa0af46ac82a1263a1eb441180d31ab50af610a8d0d1966114c13d80211aae2f9c691421584f6085415e8cdf0b6254049e742bd82ce4a1401c87a105c21eb46d691991da50856229827b0816337c65e8cf9088a008467b860f0a2233ea034c45315be035c13d83fd057a35046a680691ab2110c06886111aae54046aa869d1046348c0a8951f225501a61fe8d4d04f606f4157821500d21a641de42bd88a62b7c06b827b057a034422992f32a024cea15ec27b02ce155c1fe82f1009e102c6768cf900d60abc060819301361e843d38f8b0faa1fc40e38117198e538484e92ea84f70a1426b827b196634c4a6783d92be61c4c1be959084f709ec18a8cd31cba36341c08e770dca39d4a8082bc870336342228cd30072114c0108e750c1e103443185611ce50c5614284d708a6533c1ec87212be60d2c389837d0816337c65e8cc719ea11140ad838119ee008467c8cfb0c220c5428643818c1e47fc345800520d50df614282692a0255343a2427b87fa0a1413d8cd319da533c1ec95f30e260daa13dc2f1050a00e413d837d057a54041c08e750b0a53a404c437d85e20a1426b94cf07b257cc389836b0b1a09a41c090232aa10daea0592aa84f700e41fe845304f639dc0108e7501321e8c412836b1cf10af62068e7284f7120414294cf07b257cc92c871328164aac786423b8ea6216a06bc5e109ae08ec0de833f01ae09ec65f803905c237da13dc4d7037a0cfc01f82e113f1035e06b827b08a644ec3d18825057a32f466f8cf9088a00849ea85b919ee1a2c67a42bd88a60df46d58d970042136415e437d8aae046c5e783c122761e8c41287a50f3e1e843d6803f00aa1114b0b807727aa0a6c8b340d789ae06f419f855707fa0a140c480d704f7102c65f40d7a2761e843d287a71f161ef43f880d7055e0df40c9888304f63b121bed13b0f4e1f5418b8f99198d09ee01f8089110603047148053018a44a44688aa104f61e5206bc03f19f238d408d80c529a22f3c06b872122a908ee2f0828508a62b7c11d837d088616ec23285b48b77135c0758e751cba373c7048189207e131c46892470f4111961fe82850b7637cc6f48de10c1e1a049a6889508ca37ba2ddc3fd22761e8c412850d1e1e16ec71b437d87fa0a141be85c91bd24f0c6fa45c98b9258ac73b8e0900d60abc2639215108d17261fe848124b20ff47868e350b7718fc434437d84760df42dd8df31af632fc01c85fb1bed16ee97985b9807e136479a8dab0bf63ce22dac37d081616c665e86e519ed158614d86ce89b344ec3d087ad0f521e64367829b081632f467b8297a4ae4c7211dc4d701d6136414b823b06f90a5e66991210f4620942868e788477110c14b856122761e843d6823b198e46646c145619af63e3c65f423b898e08ec89d429787b20ff4142809309020a5c33d8561215e0c2417594950c76))) (q (q (ReplayFast.packedGroup 6 0x20a442f82430cb902060dc804709d50026040857b052e000c022843b012211e430483870b1e0d648ec81490eaa02e420f849b2566000c21d8755008a0e1c05c813b0012366c6c18d97162a0d3451340098006011421d91d902920e1c34a802f088a1024a3680091c61126e1fe8eed1b3e3b142d18e28883f000c732962b20e24acc09d934b144d0a5e040849b000502060018081052e01141c3407d84ce012403e8135050a099c05c830b06120f5462b434f83061b0a040c0030102019414b8091008a3f2427e810c852f35642bd8003017241bc6869371104635041508296810302048d082c988761d5214bc7ad0fd20a5a040c0030172107c13a91a1008a3f245bd855500060204029834f07fa0b2220fc003017213c42aa83fd1d3e3c2420f8ec4869f367c6c98d7b1b2e0d3c6c145b59b264c4c6cd457b800616d403284a503721594853857b04ea4f0483685b70a6a0f4c0d581e7212205f41dd95f883e307c4a0a95810dd115ee2bd80028b730c6438545b58006429c8d0423388e60474119873689d70f6413b8175025206ac27594048b6306fc31445ab832a55020dfc44510aa214c3d588290f6a026c0df845689d7008c31e43e987d21f74275407988e60b9408e80788b47111400545a1818a0554b11459d914e530a2a4d143289e1892299c7310a5b0b942638043018a11cc089441f8542107a27bd3c709ee218a295c3d52b5913de0029194896b1bdc2604221844238c21becf3f06fa38e203ac075135d128633684308507048408f8dd880170d34004c1950a661ebc936800b0012588414144118f960512014c69f0051102e24585b321f50aae15592b486ef06ac1ad42fb8d3e512a10bc60f042d03be077847a852b0abc035852d110508ee21d809102f6045625a8baa81bb04cc4da400782fa519a001c003081633c4003843b01ba1d5466f92db1f92336c6738cbf022a33e49e1911f19da014c1a78cc6822b4b6c21d875519b604546798fc9197e07066738cdf2732331a08accdf19ce3f2465f82e503de42542958cd30c120584663834d018a070414140dda5e6102c003800319e2045465e8453004233dc06e8cd31f9232fc222823b0b1a331a11dc453004233dc3ea88270be233ea06ec43b25b6420c7e78ce70eaa00dc65f8cdb19be331c0f782e5069a03140aa92c30fda1fbc3de87cb01ba20542388bab19e50456205800319e2001c2298cf90476045467b869f005633ea08accbd022a334c679819d0a964dc441187ad065e337a11dc40b197a000c678800719f20454669843b0122132c218855d047633dc2d58cdf05420ddc66d93e5052a54c480d8ce72a1a1b7c17d84f7198e0d34aeb8b5e86ef04546698cdf198e06548fe423b822a334c2ae843b26e220ac3eb823b19b60a1c94992870292331c5968cbe84770454669855d26e220943f585f8822b10ec94092db02f63f3c67b8ce70eaa32fc66d8cc719be0554062914308221fbc39087cb20862054679400788162be4205800319e2114c56f81150d4a102c659845315be000c67881150816337c65e844508a6008467b8007104a33ec118c68d2c9d04569798cf9196608c411d8cf7022a336c6e995312036555c66982e30e42339c67d83c702ca034c1bb880d10550456659845319be010434f823117ae16746698cc7022a09c46798ce70942453a11dccf9046201ac22980d10d02182c669934d19f6331c67984c90a9208ea118c443196632f41188cbf007e590c66f44cd8e9e0fd2118ccb3197a110c5eb8453099a10e434f8cdf0c220a841188cdb051245ec2cb91c70cce33ec829802a8b3b32cc67d802b0a16174c66f8271198d13362d88cde84e31334138458d832a2f922b0c0c50342050c42292dc8953031402182e502aa20543e487bd095114f66e78de11bca14f46e34557a87602ca29ec14f032a49b454d87ae8a2302948d792d685933a7c1648ec48a1b06548f892288a0300f401d8ddc8943024c250848b266913660be83d90aca49ca1c1c3831cad13367cb92d6897b590c74a44658a523b221f5c6851d4d00b60168a48842f054426382168703056c263808907d501660b4838100b110363d187c729fe4a0a200d12b249e1e84b0743eb8c220d349c59650800f001c66343cb899a071a16fc61105bd0ef630582a103de401c006916287271eb415093ef24410e3638d85a286630484198438b87260ce40f543899fae40821c0c7270d1a175a1beced707623bf21a7c3e106c90be6ab7964a857b0a14a8b4217842e14020edc2e503b50986a708233a43a479203cc163071a421a00ad5b900ed000e2298adf00060054221840b05f20d3c66f8cc70c22098467b807926c2336c15e823284c3331c66f83b104c2339c14d9395002e3f021a7c003002a102c17c8cdf197a110c30882a1198e098467b8fcb26c2336c15e8ce684c3131c1d88ce705164e3c0bc950319b632fc0f7815704c10be6221845319a60be4a428cdf19da18444348193198e0544895882f06fa33dc91b804b069d0df6229948519da21a40c9844319be18446638cd302a244ac41785570cae339ca81834f8e6e32fa17cccdf19a632f42218611198e131c0ca8151065e1ebc3e384bd0022050a15ec4c70c22023c96b879927161ffa03ccfcb050e281c6408dc100f20f6c9a4426191a2401a117c34f0e5a) (ReplayFast.packedGroup 6 0x11140df8eac833f067c00492df0005067e0cf80b481fb07dc01a40b5801200dc2298021016a3aac22980090042000c96f81c51ab102d605a80fd038a00da07ec037088a157422b88230f5a00dc74a832f032a384a05ac00900064b7c8d08065088a0fdc6a085a9054206d2055c19d23f900de01b80fd088a114c00480211cee395c043c2df1cb900de07e80b5035600dc0208453000609d400495cf07fa025401081fb1e1a3be41b69299015638d40438df50f4a031408b82e529f907ee2228687037f0b7c769403788a6000c0d58037001106ae0048453004206ac0df8f310d1e3ce20dfc4450d0a0b7c76641ab88a6002401083eb1d5502d607e81ab037e000c004869f2b9e11140fd8041229611ec05a8a41095e526a0fdc00304ea0ff47518e9f060e0db46ee41bf801210e422980030d3e09d44fa95cf012a02b43118bd9004206fc02080872296109cad58117143a07ec04c89e1141229643d487a50a72190c98887990f7a4aa427f83ff064e02ac8f38e22837f00242298003006f0ff422280211d563a7c27e8037097906ae07e8491008206aa040cc15010106ae4f0855b149503f607e80090006114c96f80211ab2067e3438d5a81fb111407e819f0356000c03283f70b6e16a425280090c462f6496f82750d3e14d41e982d3053606d62298009004234f46a0827f1ab106ae004800325be34c20cfc00300124b7c2e640fd8006002496f91a080b301149ca40098006002407e8e750aba01c42bb83fd1e16111402c819f08ad0166001800901fa39d402c8d5700e215dc22286712752277a07ec00900060ff478580652236002400180591aae0ff4785806501fa3c840d58f290caa444c6f941ab801203f4790854f000601646ab80710aee0ff47858c81035602046f9819f060d06ae00480591aae3aa402083fd1e161114335819f293503f60048ea907fa3c2c07e819f9e6e000c22985bd2566173a07ec00900b2355c00180710aee067c794854301f9067e00480591aae01040018a07190218d42b28df3149e38cc453825d13aa1e940be87bd1dee0b942d040598012000c022805909fa0dca017cea91dee3c84503802e80b300249d6402f9be611ec9f382f705ca2dc2004c059046200bc00185050012067c1fe92990f4620940d580b900061c8c2ae92b326e236aa0d5c0030172367a0cfc009005e000c28281b900e2016412181bf0172171c13a92b306da2fec5fb8bfd1b5635ec221860b0d020aa41ec8d970356369432a8da302fa360c453903f036a40cc3d488d9119a067c3cc83a1241506ae1ec806507ee40fc2d485b70f5209fc29a885f0f320a6c0d5865b254e1d441df42a9800602e49598dab04ea0db46bd8d9b045a36b2121c003017236320dfc02f000602e43914059805e0164001402f805e06fc118d11d000500be0df80090462090c00192b30aba0aa41fe844500020104017937124e2384a154c9f113c21a0479c42438012090c0208490846306fc001806500121114154827525660d841b6962701321e8c41282311e721b9476943619cba1b9473b42a98552000c88980092c4e090e4f88a4a837f000c12181b9001258ec1b0962b07fa3b14307800304ce294c34689f10b6206fc7f2803f0b0a1ca46108de886c30ff476286e51e1a319c001804904c5090e00483fd1d3e01044f88f0e805f000c74f92b31d55002601782430012000c02284fd00b302e42784009848600bc00480030172011427e841f081210b40de819d07fa31846328ec50c1e10fc78280591dda0a2c1b0443f87fa06f400180b9008a0e1c233849a885b000c02284fd2c56000c02281b909fa0ff463382631e19107e00180b9008a13f421686530d02102420f962b1bce152c006805d08ae12cc411441f8d02000c02284fd214e4e541fe8f051dda150c2aa86571c511026001804509fa57da1f8c52b05a909ae0bb94f2848700bc0048d5300060ff46a693c11a7a000c05c8d0d08824acc6ac8d23099206841de8d40846711ec5cb422199423bea017c0090b9a00bc0018221003a114c2b680030d5202e409d8a4d26962c540ff819d0366278a110c02f000601149ca80b90466102477a82211e3d08ce22084451b4900be21d8003214e114c05c8755027606cc3bf89e5269615742b989e2803b0a1c8bb8267008a0244135846f010a0074a8181028013090c0048233000602e401793c1087e107cb1584f107e20ff43468f0e87e31f8cae2402f887e15c42a78003017200bca81857b07e21c8a2bdc68b0d1a3cca1f8c3f1088a115c41288310e6e27b22b8c00322ee0a1c1ae846e887f000c38193c10ae1107e0018297850e45dc022939508dd08ce121841f087e000c02284fd07fa3a7c2bd962b052e3bb4a818e29046637a214bc3fd000602e414b8ec5076238a22bdc003008a13f49ca8b7b000602e402284fd052e15ec3468ed3076238da2bdc54f0006011427e85550cae57122aac003008a13f441b88530d620ff4762443f8006090c022841f09fa00242b8441f84860024381843f083e102477a8e731d4e540c71882331be110fe0018045272a1c0c09d841f1dea3a6c2c4874b1df61c9c52e441f800602e42048da7088a08821acc47321e108ce0218232852f10fc847424387fa000c05c80091aa234346a684450a9e17349598d5920da182c34093710b52)) (q (ReplayFast.packedGroup 6 0x12a4213843f21560e161c28cd4887f12a421384d7034a42ac21f85290cf2398221fccd70b12507442687e922863342213c4d7034a109c1ffc43f0a520ffa213c4270a5219e42b8442799ee1624a0e884d0fd2450c213453d8ad23ed2254cea70952103c66744a99d4e42ac2078388876b14f47534271835621343f49142825f152413884a9025e10e4a2e82a8825f0a343a1843907b205f4a66839911260ed40f2812f26163fc4aec45838a4214142c1846e8953135c0d285d3095242ac27844a9a15612f42ce853484e3152426b81a504e2382415485d32b9639946e784a91ce1174e7398dcf143e530c73a4271a15611bc2bd82710355152672b90ab074114f62018e9e838b002410e80e7038a14f40e4853d037a04cc2a444af824212bc8f44549837a1a8ca1a81b30a9216d6090877f1361152665f811d136206740ca8cca8a7b11447e4853c801711bc00581aa8a7b126c25e854f08de47a40a584af895e143224dc121023a126a0e2c0e7037a194c0e283878bea16a20e2c0e70a060e8429586e70355039e16480e728be4b7c27040e7838a369c0738365881e32f2073c43b008a47641c38fc9162a04ec2da836501ce286a1b2cd7b023a26f20e2c1c509c24b6c0de81c90266178409d81c90a923cbc22881bd0c16174c02a8121110a3bd429e8ecd06ca38c22e9c5d919d515269dd867d0b1217942e98ce7197e15248d68ce48bcb162450245e19d4e103c66d45d988a233340058ce28ba7048412689bf058a26ca0e2c0451f920e1c2e981f1038a3a9c76686e71e11071622885d70c22071477b800b1c6507162018e9f1bd2071477645d788063b122e9c57b035613c425e83a1038a14d22e6c6a304d2012488e8fa91f4e51bc03180e12b6a1bf4a2a421d843a3542136c2a11f61087613f821d1a1a173421985d70ba61a8c22d8cb30a72354c6ad826d1a45175e2e485d38b9a0bda079c0f3064517463348b1b1df5173632982290b6f447413380490d463e9ca3780630b6d08a688e9632843b09fc004821d0451053e9b682f68017053c00542299a1a17346598055045234f22e6c2f70b931a8ca1a44f389e632d42078d60843b087468645c58ac628822ddc0470a1241b4032912f222243040ddc1bb1ee1087613f843328c608722dbc0e1068e515a114cd410452354a10ec27f08662e4ca2e821c83eb114433e81f4843b11446a68d3d1a8235546ab906d054219f410e422983de06741144009801206942db926f03b900c6351934504ea00c423145b79aa2069600481a51a6249bc15445b19f3a39aa2d4c6a30392011413a8fa7010a141e03180610a0d06962d490ab0b62133402e80550876420c3aa8fcf0356005c1d0846f03de06942d082288b63429c57645a9a15609fa24fc49f1965137e1d0846f273206aa24fc4051a99081e2b4957509be081c0f340038006127a2d1c00329550c0e00183028a27000c28945a180064c122c7c0031c1516360018f568af7000c7774579800634d22bbc0031d6515c60018edc8adb000c7a8456580063d2a2aec0031e99156e0018f548aab000c680454f800633ba2a5c00318d1150e0018c6c8a6b000c78b452b80063c0a290c0031e2514160018f1a89e3000c78a44cd8006368225ec0031bd512ce0018c6e894b000c6fd449b80063302248c0031e3111be0018e2a88cf000c70d4457800638fa229c0031c8111160018e148887000c71e44418006332221fc0031a0510b60018f4e884f000c670441f80063b62204c0031da90ffe0018eda87fb000c77043f780063b7a1f5c0031bf10efe0018cfe8743000c7504389800633721b9c0031cb10db60018e9686c3000c75a432f800630ca0c2c0031b6900260c28e6f030a3c7c004818503f506d66b7840f197100260c281b50ca635449eb810d030a00240da42c78d06445a0c2c1b5058e34c40c2817a860f103c66941859f924d140c2936325be06fe9a581be85ef3554165c40f196508d62a28234858f42ac0dac1dd036a0aa60018e6c836b06d413fc0031a9d09763418f52821b024402280650219090e0fd8f1e84634d8c8eb86a11f6a0a3c0f082d507120b420fdc40f19e107c621b80451426117c162912e83bb000c78841c58b1215220dfcdcf1b1a395c73285491cb905ee669840f1ce50456957856902f64c84048843325b64a0416381eb03ce556c7e88115208906d6853876b081e01720d5c0031d8d06960bd843b1756410c36e84cc81a752341338289224607740e881f11f1a0b2c1dd953c80bb000c8538cee806f101c78f40099e0a39bc9a2817907c24d8c6f68da31c5a3bc47518ec900ba1482003c5630866132c9ec852f034a21ec84b800710221232001c0d3006e114c0048021000602e46d540d3800602e401b81b51b1a000c0d58037037e00243fb85051b5a010492f80d2836b00dc6cb81bf0356114c00480210006573c0db8d9b036a14120dfc003017200dc004800325be34320dac2711b0506ae00180b9006e1c8a05ac16713ad00de2298009000600dc01081b7223a58ea01bc1ab08a6002401080b51d56010401b855d07fa3c340018ed10b8a026479887a704ea1f540da8df5008e55c471a81170b5506d62298009004202d401b8eab0356010404c87a70faa163471a41ab8006002496f80b508a615e20cfcb7d1c2502d60cf80b50d0e) (q (ReplayFast.packedGroup 6 0x182c27885890cfa09c4314437b88a20ef21bbc3d707150cd622883928627010425542df88a20b7a185c33106690c0602485368597111c928426f82b2295a116cfc307fd089e1858312840f3e4401041fb8d260082058c60b1a8900fe01f84e128e602c467a8f2f1c6200e423687a70fe2341479940b1816251cc2b3845103f600e40f382070a4e0fe49d141e7850a0f64a6781752be61c4c1bb81e6840f11441d38ebe83f7114467b8cdf198e1b4433e82a10762339c14281750d862a8415f8aaa816351cc2b384d708a211ec0fd8cf51be23cbc02a8473023e182c89d8a3d114a26e425d87a10162089c52141fba8e6103c67b8cbf0cfa11cc2688cfa827f1e843d69199035500fe270803f218207ea07cc2a10355034e2018ef4807f430478f40078526021c518800701a6194c2e684d700921144045865309664f040db852b0a6a182c01f84eb08de15ec00181a6807f194c0db8535097a00fc0b6809d0f52214cac6850481a7194c2e6826f0ca612cc0ee81b70c6a14d425e846f0c1600fc0d582a10596552433d95510af5001e0438293000e4494069808b223a04fc07c8f091be200fc0b6809d0f422dfc2638e30827f51cc13384d708f64f9c6f98a071d9e05b42719551054204fc0c78ab081f34474305867d080637a407c8f0e81a7135c02484f1224a12f423d847302da12a403291230a6e14142a886f92779001e14980871462034c88e8267040e45240034207a8e63c845039434800f2e2c31184510ca6132ca1a867b000e1d44103814902fa08b415090ff10b21e8c629422d9bc23b4c1168ebe81a7012427884b303ba449425e84a900ca06ac15083010a6a0a240698439291a14dc282904306061be44888b248603184433e82cb807e11bc453903f2a9241743d0857b0e424e1c14283d92ac90a4e14982f701d609fa149c087223a021c32996330b9a09fa136c60b0cfa43d20fec473023e04be398816f09ce20bc41987fd0f7a004406c410f88a209b2043c08101ae021c72b40d79a620206087812f05960204149837b26da1a8c2328487019e0f8c06b853b070614a476784c500821144045860b210212ac11e85270f521e84a5f829b0fbe50bc1698013113e09147c081fd0b160c021c1c53b08a233dc1c18cfa87c711441f1448788ca11ecb1384870caa37cc2558df6890f33cc6f7816d08e6047c4e789b903be50ca232c6a32296589c2318539067a02743d487a710a61fc423284c50caa13946f987271bed119691d8f2886f70a4c0408f1d1d460dec2328cf086f7452c5788dec85270204075c6a321e5020607580810526517c1bd43a38afa520206bc0d719e50dee243837b1e5e3c9c1d18f09222a33d42948ecc874713140458b7f109a0e8a1bdc5490ac20dec5038f3719ee1a0c37c824d0c6d0dee29d860b0b1219f4a0e926310a233ec41686f90ea60dea2b0c53b222a100c7858f0f0b1219f437c87530e4e472ca5987908a933ca430585890cfa498c679911508063c1a243c4511d4e100c74f911507c7336c74a83a78542149a193c6830df21d4c530865114c90206075947307c60c9c020947301023cbc718815b013a1ea442983a3ab1a3cca040d47321e6010433d8a0726ea182c2c4941d24c621543d5809d02b62abc04086d0864f3a9c2018e9f222a1782075c0eb28be0a4c09d8487074e0c9c1f283a708f61a0c37c851927ce37cc5d1840f27d60e8a28cc7270a321624a098bbe864f194c33d8a070c16563407c884d0fd20c9a243cead1d4a37742a884c502da158470943e59be2195479342939d46114478f8f1d1e4a1a0c3a982931d910f8e7518f210cf23c7a075c0eb21e50e9e1f28f3681d70e9c2b394732c4e11ec33d83e3090e281c305872701d64172243ca0707cb3ccc5758df687c73a9c7568a071bba154437c872708e62e6ca098b98874f51cc7928ea31e4219fc30584871bda229c42b43a388e619546848d0b0cfe13421c1c753074e56321b6c40f1e3d0b2e087836d28be08741c182cb1aae0e8c228860b1aaa50cc29c8d531ab619fc3a987270c560e9e262884d10a2206c3f88515093a20ea1d1c56728660bda1c1d14b222a58ca1b9c1930c990db6087945f025e043c10e836d1aaa1a8ca1990f31aae14e423d84830116182c6a98d5b0cfe1c9c4b8879a86db0b2c2e3848308f64fac2e3813b1aae2e3caf38d5a821f043c2bc808706e5043e1d0827f070604bc51883a3074e043c278836d0a9e0f1602384fc821f0e9c087914b15d90e9e1d384b30b8e13841ec804709d615ac1e243a78af62ba43d48799228606aa1d1c12f03b90806305803d08a2022c2c4867d049a18b41009248845f182c2398451085e131c3dc87bd0f860e9c896912b10660f941f183a3045e139a1c1c12f04fe0e8425e81dd276606aa097c549070a1524097859d070639cc3298cd30b7658d22ced0ab0a9316742a483728b3b167409785d906da0e822ecd14b0a9d174e03884e08b3b0aa409784e10b23444c03284a98df616421ffc865288a03d21b6c5290355069630584512aaa0db2097c12f070a12f41ff84d7095206922a4c4d7034a021e22880868953010445393b70355109e2b4943287ff04bc1d083858866518a097c427025e12a42a483ff0a7a0e122a4c427025e1524207853d19a5152609784e0887f1d4c4e14427825e) (ReplayFast.packedGroup 6 0x43606b81bd015a00c404a8081224a153a06bc00d037a02b4018809501020a24003865301ae043421a86a126da15f40188029000e08dc32a8df1290237da086c0d703ca00a206bc653000e003401881bd015a0254040828901ae10d435080e126da15f46798031005211440458cdf197e33d467d861108e605b43a98683134a49d206bc0290ca6001c00681bd015a00c404a808109ae11ec06b853b08a2022c0d584bd0c2211cc0b692750ad625aa06bc4d70aaa12940db8473085a0c042b5905522fa156a018c00d006201c40b580d726c6053a06bc00d02d606f4056865301ae49bc086416b801a05ac7e5827e82d70034003827f26c253ec2bd84bd09be1482086d2df046100c6086800d000e02b40b59363196600c46a9416b801a043400381bd015a035c9eb92df26c233cc65f81c119b50436006827f25be153a070c2890d42099ca3a9383059e0f6c1e980df28b6034e03182b48053001c00681bd015a002404a8081009a00a421a82890a7a09f435084350ca63c7c1d18f24807f33d42018cec80530134014800d000e3c746798569081e00fa026c0070a4203e423782350a0900a60de80ad00120254040800d000e013401480318ca600c421a804905121a84b1f826701a62a149c19551059e15f41ed83d301be516c8838c6718f6522c64440df84ce0a240248239238100a602681bd015a002404a8081001a001c32981dd15be44941448029063a14142a280e10e860f640be93ab01bd038625e857b02d6160a026c1bd015a002404a8081001a001c32985211e3a00c42b48f07080600fe94f8f26806301249e080e0801b00fc00381bd015a0034018809527ae00240868cf71e5237cc0268e32821b00c401f926f0062003401f936302760434089c179051651f2086d363015a06f404a800927ae001c045810d022613140d08e9b1dea3bec393820083431404305845101161cc40fe8ddd040237c2089c4d708f63a947798def03fe11cc08f82e514fe4f245b7410d8c1633cc6738cbf19b61cc408940318062001c7948d57001a33dc01f82511e4200e402a831b1c6500c601881bd015a0204006803f000e09a43519551021a068426b81b100721d2c0dd84c50a7608f4ab68efa83773bccab18f2c8363001c0dd8cf28343043401f81bd015a020401882690d465544305800d034200e42138f250b2a06c20d0c6a3255e33c2086c03f037a02b4040803104d21a8caa880091a8e135c3988d5b0e96559a018c03109ae06f40568081001a001c08681a107b20a1418e824304da00e42d386551bc205d4149d4cf05e257cc38987450dba1b6c17c426d8a7613143058451011633d467d867d0e4e1d4c37c8791110222d440c424399e608de2078f2683430434018800d000e0684262853b037600e42d3823d1d7d06ee67d8ce70bba418ca8341a18c163c9c8338ef2821b003417b4031801a00fc8558242801b00fc00381bd015a003404a93d7001200c408685f503410436018800d007e02b40de809500124f5c0038653021a06867948df31c6659747854031807e003401880ad037a003404a8009007e01144e890a727ae001c329810d0c164d140a4845101160684262853b27c61cc42728837105e214ca1f862b0cfa0df20d0cf071c5e3bcc11b8eca81c30194284906d225e06ec03f400d837a02b4040803f0ca64474069800d27d9034e133911d00920382006c03f0526182c0de80ad0102099c88e800708a2034c366828505360edcb18800d0341034e01f80d30526182c0de80ad0102447426b800708a2022c0d084c50a764f8c1b88837105e214ca1f826d06f906860d08f06852706f4056808104ce447402486531a9a100c6aa80e19f4e3ea435190ad00c656d407040d3807e034c7908251940e4aba069c1bd015a0204133803f223a0024228860b04a2034c3668285053650441db9631001b00344f440d3815a06f401f8081223a194c1498ef11dda16dc0694293807e06f4056800904a20fbc0de80ad010244743298e2d1c5216dc2e14251837a02b4040911d000e194c78e8f070b6e06862018f26807f068401f854f0a6a02b40de8095001211441289503052615ea128c0ad037a025400481e5800e148425e804d08dd068605681bd007e0254004800708a2148429a860b03420e848bb8a91029211bc25e92d10b42514a0d0c0590af602b40de809500121cc430580070a421314259808b022612f4094817304a206ac0f2819306f5044e29d84c508e605bc02182e50f360044089403f8a6a09fc01f854f0072169c0d5403f837a02b4040827f000e1484892803e801b068445591c3001a456201fc4bd23a211ba003c03f1c86001a1c1c473085e48742744007870600fca7d9361000e00fc05681bd012a002425e846f0a9e10bc3dc8f8b060644a211cc23905690e0e01f8e43000e153c1c1803f02f202b40de80950012135c228808b0a6a540c30584bd08f611cc23784c7085e055c3dc88dd0ff90e0e2bd80ad037a00fc04a800908a214d4149c46f076206aa138c589007a0934a73413f881e3b3201fc0ad037a021c0038293007e03ac0de80ad0526001c2a78039027e0262003c0ad037a001c14b81bd015a001c72180ad037a001c04a8009008a1144045939525be15ec29a860b04e213f4295846f02ba069a138c1bd015a001c96f85350742))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c53d919900ee0a6c74c8245051a0b32059c1210aa62f3a055c00d0002006401c841f034a0c4c1fe4081812a02d203ec1dd0266069a03dc55f0aa61572002c071000a0062018cf852839001600380ad0ca6001488e807b00624ebc2e68f2e806306e413382890d42020416782d5006216e41e780d300f901ee00286530b9a0034000911d0bae3b32005c2890a690016002800d005211440d580f90c2213da002c00b0fee001429a400188a20002005c4f103ba003400285350052001c22880f9001615ec28286f900f601fe0a6846e80f714142af8289063a12cc21c826700f650a40c181390c6223ac56584790ae501ee25e811d08de065491385aa801706ac308802908a2002a002c00d08a206ac000c2a10b4e001400085568033003400c80ab00f601fc0068029000e11440568653018e059c2a980df0d4609d404281170212010494187a10f4e1eb43ea81cf07820b4c14d95d70b7202cc09a80532945042606394c5001a00a4305819e81bf003475382df1d99031e75180c728be3c82063c00d0082169c76440ab80f60e1403d80191d4e00a40638f2f2b963b340558f26818f003475380410b4e3b32043ce3123c23c2200cc01928be01ea03fc2e119b501ee006806987420b7c0d5403b874206ac8fe819508dd00662e3800d0052001c22886530032021c01d80690b760194888811700f63c8471982f30aa6065426383ca80f7182c33c819f1d4500ee29a867907410066056800d0b8e00a404a80070ca604ec01d808700d20194284906d00fe577c08485bf0afe0d0c09a86c10d5a1aec00c807b068e031c97b8a070cf21d147568ea30e4e178a03fc5c70ca6003401480ad007601a4836850900ca589c04a8007010a01fc12f8f71003215fc36086ad08fe031c06f81251be6013479041258cf219f41958ddc81bf281c33c85a71d29031e21990c108ba4ce451584ed143e1dfc4e2408799b619e467b4069a75e171c006840300d100ee25e853521720e82014c00d012a001c05680870052013c01d812f01be39cc13480c71cea0a2421a859722f6088c3048e5d03da46641509160818f001c006803b0072031a06fc40f0077001c669812f0076003404a80ad010e001c32985cd1ce502060278267010100a60068095015a021c00380df05521a840148e7304d2043636c95308053103c01440df801a001c01480391cea031e2d38e5c8053003404a80ad010e001c329803b025e334c0148e728077003404a80ad010e001c669911d2c690036228800d007604340908125051e06849b180c7250e037c0ee40c7824a00ec21e81a125264d8c1478091001a01c40568653018e13820dfc4730979031e134869f0b2e54c480d960921ba441406390152bb9068601d8125034206c635090d083430034086812108a2037c0d8410f8906345c19f80da821b001c006803b015a0024086812f0392135c23d807102660a3c6e7811f08e629ba01dc00d00e2001c09281a126c60724099803b0662043c26b81b7a7ce11ec4dc410f815a0714790403b800e0034038812503420724099936300aa00ec09081b709ae11ec4dc84731bba043c6f041b7801a04940d0936300aa02b40e28ea3021e3b2201dc007001a04940d080ad001206dc0df8e091836307c01d41bfa6c6395a0dbc1c9000e373a0d0c00d08a204bc09081a101bf154c06f846e8343068409281b1050e4a1c0ee41b1815a07140ee41a1801a04bc0908071000e04cc0d084d7034f11ec82f84bc83430034097812508a202b40ee843b038a4a4c0a484bd095e11ba097c0070551022e20283ea8077047c01d84730c16114404584c702ae10bc09787c1276a08ba092c0ad043a0034228810d0242154c06f8d22821b001c69840e1a3e240ba06fc1510a19020616a82cf075a575c15a831f024a1ba2018c3ad2bae037a014d11d04ce0124070400d8ca600340149363006217346594031801a00a49b18229196500a6018800d8052003404081c928be350469e8d5722861fa46ad884d2b19035e0a8819528a65382040c00d0052153c0038451011609fc15492df0aa614d4a81860b0af605a404085030a56069c2374081a5be14d4a81857b074213c42c4867d062211ba014c02901024d8c65980070ca60124133911d01ae03863518fa70a0e51ba06bd3630451020601480318a9e001c00e827e8053001c00684d7006200a4099847b19a632fc026c473264d00a600380ad0ca600a496f81f114060e1c0df83b52c62154c0268f0b00f23bb2026d3e90aa601e475f81f51de900a6a2f80ad010e345c26b84831aae00a46ad4031801a153c003845104fe12f415483a125be11cc0b185350c1611bc0ca84db22561ee2014c163247a20dc429958c801b001c056821d038a0774678865325be07c47828ec91d463c840fa85a91e3d001e0068653009a10d43508007037a02b4018809501020a249b6857d063a035c02782dd0052135c07083d9299e0bc40ba85fd2aa257cc1b1873f099e09641d98c891e8903860068029037a02b4018809501020134070936d0072001c3508289063a043432984350afa068404e87a10f4e0cd43f88ed30bba3afa0d0c4d702e21ae412e8efa82d746048ad410d9e4e0b1c79640e1801a06f40568031012a020414480070ca6043421a86a101c24db418e814f8afa33d467d825d19e5) (ReplayFast.packedGroup 6 0x6e4006869b28b21a6c00c8267223a021c16b8f04810f06540a6855305fa131c206823d0fa63bb40e5828526b900ce031818901a5006634d8195029a0254056802d027600cc04382fd062e37a40238018810f3a8c3ad8f04803306540a6855305fa131c00c8e9f1e1208f408b85891dda40b49738a0501860d52019c19500ca118c29c8033022e047404291111bda37741228df10b12082a019c195029a02ca016c06f04ea02140c4829d1389003600581b9000e00ec056869b001a10cca1a8fad1c6e10543448e30801b003488e8e29012a020401980630b85003634d94591c26010404a80811c5a154c016803300de003404340339c5a371c0c485d4805b4acc718800d8b1213bc71b400b800e00ec016814d0d360034005843301aa026c3d08875286a33ca005c02d032a053404a8097001600cc0578cf10aa6131c00c92e7022e031c81640338d3609a42d9915d20b2181401192bb20520e5a005c1950016037c65f400d8076001c34d802d001a10cc06a8cdb00824a648f087a919da214c0198cf50b96337c7d2868919f500360ca8097006602bc00680df862e33c204bc09719da0bf467840978072025c8f085531e0900360ca814d015e336c6788cf500824a642a984c7081a4d442e587a90f421f4c00640af812e154c1b640338d3606540a685b320b2014c04d87a10f5a21d4057829b20ee19dc06a803319e500b6663869b0072037c7098099081e10143d08e311c521eb413485b322ba4164016914d0c0a008c00b8e2f0b324aec8dc9435298e03dc00540df8072048402a8c11182a4a6420287a90f421e94714840f0f321eb43cf8e31005a01dc2d9915d1c5e091470c86010c0a122ca7886d506dd035684f8097829a048401c8fdb0b550036393872d0fbe003201dc007000238d40ca80d51bea00ec18b80971e55035600080d519f2037c79183850b760b5c78640df8002154c17e80191e1a045c032911081ab05340008121007202743d387d50b56157c79c40d384ce271414e8084818f030c2388396816b10cca204097a1823c8a005c055024200e400580b5012e1e943cf8077048a1e9c3ea87a910a61014207815f1e3e3c148a68ec91e4a1614307855f24c617bc31640b5807201546f6869b01321e84a1a87ad23c637ba005c1f900164a1420287a91bd2103c4298df11bc209a4307914d1bee1614393862c8167403404d40ab8506047466240638d36099c7c9946f1f5a018c030812d084656ca037c69b04ea5804106920280d34164029801722ba16cc090803900ee0914014c605257640a4523401599f21014786400b82ce154c08e809708e6096c3d387d50fe2073c0e38359247a13a41928255033640d2003c007097a047404b87a70faa11bc2d5855f0a09001e29a800b000e025400a8267035611bc0a6809b0f521e843cc8f8b0b5e15ec1a7828505e250a49c681dd0c8a07cc2a98fd50032045c1cb4019832a10343e985aa802b002c06783a109e2010494c85890f521e843d388530fbe1f54237814d032a08647c082030496091c28285430a96157c2de95ed038e072c317811905d20f0c7d1400d82ce3e2c0208195273608640e582110405002e003800109224acc29582d708dd001e00384e115be153c1348001007212442598f3d0d3202643d08aed0f5a16cc8ae94490c0a180429086d50816122c867400789c22b7c04a80010a6a1244259854f07421a6402a8121080a420429587a90f421e942d987990f5a1e7c0d594f128920814037829b0a42091410680f305a60d043024005940e117a000c00b0b8e00640148433000e0054002800d0ca6337c0008cf705121a8418e9435029d00ee0af8097033a1e5c3d34029800e00142a74019800a001c006802908a233c466f8611054213da005c005000e002c67a8005000e153c9b68cf68017003400280070002337a003c015001a00a4003865300aa00e4090803b2332169c3d787b10f661e8c3cf87d5081e4a1403b824500d2002c21980191e5e0a24350845b286a14e4799831d0afa3c9c3ae819d1dea07343a180d4803302543519435003202ac14494e281573ca4719814d23e9006609e8018801713c429a800b0b2e1a7ca6b955724f20b3ca6a95c280d307747908f1f0d46043201dc029001a00ec2078ecd03561a8c0d58121286a3b2c2a3839b1c3100ee20780290242003401c8055002a07e42288ec9187630fc0b38553250a02cc07087a10f4a066c0cc87ad0f3e29ec03b82a3047d006679480e923e9005600c8015027e14a415b4015805200640068451002a00ec3518069015602d42948c2d1d52384c146814d095e04e46ee40b59c323104767814d095e0a3409c8de081570034014803b003202ac29491991d362a743d740ab9d7e05948fa94351d9501a601d8039000202643d094350f5a51247654015801a00640148451015601a435180c7002a14a405a8ea2802b048401c80551d9e3b24146928501661e843d283c10f5a1e7c00a8a7a818f0034014801908a2031c3088529054213dc75140c79d923afc05983c71da502ae00680190052048401c8055012a1144311800101563a5461d8c3f1d92026429386a302ce02cc18987a505360a8c152919f07821e7c0cc8077048a092416683050532204c1e440b580520064090800d00720154228928501661e843d283c10f5a)) (q (ReplayFast.packedGroup 6 0x11c003869b27f6014c0198cf71e5e3c8479b911500ca446c9f586f908f64f9c09d8ba30bbe2e82029c055081e00e47938f1f063638c2019c69b000e4fec4ee80f900a633cc67a8cfb089e03dc03b813b0066336a03bc2dd01aa337c10a8ce680a7001c34d84630a724fec88a80650a12446c9f5847b090a04ec03b847301ae014c07040f999e23c7c88e8f2527d604ec43f86f91511011e34b804681ef4eec07b86f90d12103c23d8cf1197e1c9c2398ba528262e8a07bc40f19f503867938df10eea38c206bcf2d1bee1dd471b406f80de127c00580ab00de0bda067c0cf08e608ca06ac3d9050a048c06b406f800e002c9fd8d510d362fb405b963300de355a05bc69b031902d6855800681571a6c00e804788be108cac7400b801609fc29a800705ba00e403881ab0c1e02643d487a10f4e214c3cc87ad0fe21384576905922ba3e6c34c85b30a0a011c1d081ef29e24b0c14d9077209a187423783032646341429081dd0916167a023c0170d3209a402386050b0a46e4316821f0e520a142bd409182ea0af2023c60323724802005c27f0a9e001c0058535096604a402382dd0356024427883c504ea1a6429590b52206112c011910722a20b54055864f053102ae05b826b0af611bc1d881dc8123171c2c8400b801613c4024c0070d320b740c6400b800e14d425e800b074206ac29a860f0b8e14142de9260801712cc16e80490356183c89b8267055a440c366867b0a0a03fc2bd40078002001c0058e76805f3414704400b800e00bc0708007060e001c05a802f001658d421b8091015500be06a802f000e002c6988e5d19a6395c84081ef23360a6c2078e730b6241dca2040d58016517c0038e75005e001c06a800b146203dc03492b31cba395c6e78e6b026e382207bc02f000e0354005869b0276395c73980331cf1035600380b51cdd00be003800b005e035473a8617086a45ec0bd40d5805e002c05a80070002188c06a8e6f0b6209a40fc869b07da16cc82c860507e6008c00b8025257640a4ada91b90682087c07b828501e606441a8874b15662af45618ac115322b1c12a884b0b59035601780d480c31c9c3448626805f002c003802f28be39d2017c2670016012403881f9000e28c434d80b50c4639bc07c85c71f5a01a47d48fa728de56ac212847b01e6018408195b7005e57d419c819106a22af45598ac315322b14365878b066503e6003911d2c6d03ce2398dce81d31a6c87740e185521ad473940dfa68a06049a940b58002001c05a8e7681ab001c7398007060d02d605a800b8552001e06a800728be002a06bc2d105aa0ab4af140d5840e001a069c4731e45024621b8091218a41b4284845f0a3a199499c40c79f86511407b40c3886e594a00ec697003902be783840519e502ae2b7845c803b16cc22f915d003a118a04dc55f1e49025e2078efe80f310cc10d90390b8900b620284088033158c265849527b1001e00c802d000e43040054007800e00b400c8001015a01e400581c9026606cc2da8cf880f30b2496d8079070e07c4043cf0d00fb100c79840798b1a3cac1b083f70af6104c2294007805a001c01dc0011ab100be14283f0805b00640168fc9003200b421d802f00760b248ec92db029212f429a83a1035611bc18181ef032a03141ef403b805e153c25e846f032a052c25791e923f642ec818402fa0c200b600c8007016a09fa014c5892861007621195868033001c00c81dd000200ea00cc029000e000400c85351aae4d8c0e48a0327ce11ec77b85db1e6a281c7548df31d9e1ad4172811d1e5e0fa40178a8106722dc200cc0290372001c016807d0aa6006400e400d801a06aa00ec4bd08f6021c00e84f108e6154c1d0813b00f216242bd828b1669021e23980010922154c959852b0356112c30780d708dd01f60038029037209fc016c553000200b49b181c9140641847558df500f23be203bcddd1be200cc6fb402d8002356434d802d00d258cc037d11d00dd00b60008d59005a09d47d48d17023a120c19f8d5b0e4e48f441b883310a61ef408782e300ee01241128d410b0a54ba03bcd171a7a136c691406f9a7a04ec6aa80331ab501a6031806e805b120c23d869b005a35546ad830100a71a24573402d9aaa04ec5c78b9f0d12356a014c007000200a40168f630aca41846b8402d805214d4014802d039204cc18581b6805b00a40038d568053001c000802d005200ee79190611aa100a60168029039211ec8308133000237d4055905e80671a2428c4029805a001c0008bed1ab232cc0148d53193e10142428d4d22ba0bda014c0330002356434d8bef093e0bdc8ae90590b66123c01180172882108c80e8f6d005100ce6598121026611ec24189b8805b001c13f854f024201f40ee855303ba0066a8181ab0af6003610b846e8017000424840078016001c000800d0866510479a400d8016001c01d8019005a06e40068f2100d20bf4785402d80a6006601d8195029a002c0038095000202b400c81b91e6a00cc01640699e5e320434d911d0a12117c09d8463090a108c5d68f29091e148c33a93eb055a21ac97b405380164e8467b403b801638ca00cc00b001a0ae400386a3001616cc8ae90591e4233dc242802300a6154c942812100721e943cf881f00ee01a412293e7096a1812006c0011e69002e003803b0016) (q (ReplayFast.packedGroup 6 0x521429584b315be04e425e905300f60a24049843908f216948e4938105ea4ae48e34139878e04e20e2c0f10042521429584b315be071409480e127b6089c2df41c58042555c03d400180020d920e0c001065906fe0008b14837300046bc41b7800243a20d9c0011b71069e0008d90834b00045fc41a1800235fa0cfc0011b3906760008d82833700046cb41998002364a0cac0011a1906460008d7a831b00046c04185800206120c0c0011b3505ee0008dac82f300046d54173800232f20b8c0011b79053e0008da6827f00046df413d8996527209cc55f29bd04de0c9917108dd01ee000807a826b02e4078412f9a0e48e2021c553023a010c2398260825b1d4c226854d2949042600084d7021103c600084cc80af4a143d387d500ad008e011801701e104a6000802100f504962a78521097a1f1423741238002363208cc0011b4904560008d9e821f00046d4410d800233c405c8da2821720f442c851b21b202ba084c65300f5040e0008da281ab035421840ff8cfe46b207cc1bd001103de39481da81c31b0435685930d6d035612980d50a5d035e35e84d301aa095c29740d589a61c5421840d38d82188412740af8c1602ba065ce31080e38a205bc47d2bfd02d6262946a815f19fc88540ad84423bca043c585239502162a9821680630104018408182e213d2018c5890062027203dc4cd00070774001807d017202140de80810266126c23d81bf00f50206a81857b010a020405c8553001a4cea042c085055201ac04080b924ee11ec0df933b010e21a40d18adf215e01ac93b81490a260a2c2b583f506ee124c35e836a810f168c043857b02f241542b58abe810f0d7439884e7092206ac181846f1072182c3e74085aa0615ec955829b10d2064c04080b9010a05742374085a67606ac16c846e810302e45769237009606fc23d80b9010206f424d813300f5020691b80171baa21a4733843d051e02a456f80b90552074c0d182fb09c1000e001807da63e01f2001c27f000602e42a74003abd6000c154407d8172521467640578aa64322001c0030172153c29a849104fe11bc30580890072056c263809d0f422dfc295934d10d214840c980568007000c1468adf01721384576869f1161000e2bd80030172153c13f846f035600e41cf809c80f701ec2ba8a7c80df483c008952880c3012c13f4057889a44aa02ac2ed072901260248440803b007434b958f0ade108c85f403b804214d2019c1652449002e876841b00c1001e04a89d7010211aa002d5db07610006019945f000a001c000800b09223cd49eb8df50076015479180d309224f5c6fa8cf9023e4d8c0898eab1df21cc40b782e501b61ef441984e7098e38d202ac0050002002c00384911e6a00ec05681148077001400080070922429c022806f1e4627447868e351df2112c02b400b8066002c01d80550d460004002808680ab281c33d8005000e000405a8f2300aa445467c90810f52214c79c87271fca3b4202aca07000a0004791867b1bea034c2688f388017002c23180328017015400280070002002c248803b000e15a400280011e563c341d484fb000200140038f0d229601f201dc0050075015601980070ad20004002800b010a35647918f2b19f2015401c822a810b44546ac8df51e461954795403380020014248400b8ace1242002c2070066002c042843700090216019853480df01149a2917303be4312019c00b20c200ca02ed50d07a210c2024c04908890166239810b085d00ce042857b000e002c019805900ba01bc057817303ba1cc41d0846f02ba06ac181827109e21a641ab80d4815f2b7c28f4085801601bc0259395000d01be02e80590066002c003806f0af6021439883a1097a047c0b782e508e6036c3de846f10665782042c23b03b901be005800702f24b6c23d81dd097a11cc145808508dd017602c80330016001c54882dd00e24e3c02e847b050e45dc3aa842309c21a6479e826925fe0d5ca5e842905aa0b3c0f095a70e96143c06584b90cde1b1c2cc860080bb4f9411d4059800e002c019806f00b208ec2bd80af009605cc7e7842300ba1a641ab92ff016e1cc4237830302ba03563a58ab8816f0b7413183be80bb15ec0ee8731016e13c40d5830300ba43aa05bc591071102be02c857b047602bc0ee87310a2602dc25e852d08dd02de16e8389065e011413140af83ba15ec39883a1035612f4278805d0721016602c854e810b055c554406f800e0a5c2a740499c5a38c4233873104e100ce0058049010a1a64057857b006601ba057c00700aa02b414583d9271e0b4414d852103560e8423785a1089e183cac44033a5b63f242bd8521035611bc01984bc810b174c024407789e201762c483a080930174024854e80bb01742708007001601642bd806f83ba14840d5846f089e0ec202ec00b00ba001a032c16d08e62d02023c6af2af900ce1a684c9089e03140aa881526d21f3400986ec8017001c0058033007f159c34d84628067002c01f803300de001c9fd82dd016e02bc15c844f008e10146788cfb0e4e337c26283e1248e20bc368858680a7195465f404799da3c1402a8039063638a201fc03300de002c0038107007e4fec5c5869b2882108c97f82dd008e04a45db808507a610641dc826704ee0a62023c04708060f92023cf070caa37a2019c06f0016) (ReplayFast.packedGroup 6 0xe0466f40e1885644cc14d913119b501560b9803b035a089c66384c701262f5c5ea94f724fe1c3ca688cf708e6339c39084350b4a1a8465f828d1b820c8c1ad83d500a9036e66380dd1966334c06d8cf281bb331c66980dd021a00ec0e48043998e334c0a8803b197e04cc23d8473023a29b40c583790086336a06ec03b0ac63f246798cfb025a32fa06dc14d0a7211340cb840d0fa620f428b921922a605aa068c2bb03920a2ca1a818a80431d840d78020818346f428a40a7869a04e2050c00d250204a203bd2910ece00861dd80be801f00840078178804307ec00790d100420612007c1b10ca6003c03b407f801204240048077812a03e4006400983920644050807f00ee0022050d36303310266000814e80ff4d8c0cc812327ae0644004819d024601fc089818080ff055c299400982060254004926f01cd01de021819c80e705fc9a24061a88a504c246401d803a016e207814e807706f40064033812611e2007c4d700f50036019807b001e0e8400682c904fd0036154803b02be04d42a78039001a11c489087a50f7a511c237403b897a00ec2bd82a9012a00cc248800f07420034078809309662b7c068853500f611d423b80e1093100ee15481350a9e03c40b294850a5601ac0d5935b0f521e843cc8f8b00760a6c060819304de11ba01dd53f08dd00ce09a803b001e0e84006847101e2024c15484b315be153c0d5803300b64f9413f803901321ea43d287a70f321ef43ea806108de511c25e818308ea11dc02790b70242432c20285210a5611e403584f900e6038c4d74073aa6600d436381ed0bce12e2030d3e500fe09fa02dc0330042003c1d0800d08e20aa42598adf01e2016c1488a8b2a06029c05e8125079a196202dc1dd08de131c006847105521bc413f4033806603c456f800f074200f614393c307cd00ce01d857b0a9e0aa413f816526b61ea4405850506064892007c46f01e202e42a7803d001e003423882a9006612f408d814b23ca1ee43df8f8b0f4e016c890827e80b74b6c0988ae503b900ce07880b90a9e00f400781f9001a11c4154950304fe00cc37081dc806709fc07880b90a9e053489087a70faa1e943cf87a90fbe024c2598adf02421014865852b0a42132c019849101a214d43338439086100ce07880b90a9e00ec14a8076801f003423882a901e215ec05c854f001e07740b4803305ca046c06d87b91f1604dc0984033855215ec00781dd02d212f4019827f00c248dc0d581310a6a07bc0c9830325861fbc3e5913d08dd00ce154857b001e07740b480f10172153c9ad87a90f421e647c581ab006600ec002846e806701ec007c0f10172153c2bd82a9001e09fc9ad87a90f3206ac0f7830325864a9c019400f81e202e42a7857b001a11c415481ab1f9204c425e819302c20b9408d80db0f821ee43cc8f8b001e14d4acc846e801f03c47e484bd035602e42a7857b00421244288846e801b0aa4007827f0356016c2bd80a10a42003414782870a6a0e84209846e801b11bc154800f04fe04c40c981ab001a12f402d857b02c2028429081350a9e0d341a988011236062c03982c90741016e15481350a9e003425e80a10a42003c13f92db03ba11bc2a09239032e016a006c2a9001e0184050852104fe540c91b8fc90af614d40ee854100190286007827f01420374a81813106060d4c4fe40dd897a0aa409a854f0236028406e413181e221a403e40a1827a028425e800f04fe04d4078828b050e15ec0d683a1279204c4172830912020c0c50a413d81e20aa4007827f08de0a3c14582870a6a15ec1818fc903560e842c781dd02a607bc2638731001a201c96184bf0fde070c20840a1855204d42a784bd023603c4007827f01260a2c2bd8161135e028402e8303136d04e630786b1098e490a019c03b0921003e09a854f007204e4237800f055200cc29081ab029a1844037c09d00de1e82019c1390356184400782a908de053404a813901e2034429a94850a56194c09a854f007200cc14d809d11061ea43d087a703261e647c587d52bde0c0c09e80c5097a303403d413d81e2064c04a8139001e0aa4068853508de053409a92eb028607742618439027a1d0c0c184ff09364b8a008c011082e050a007c46f027203c400785350c16051c2bd815925fa1e840e2852129320a6ca9f81aa838b3e2c0789529226a0044295951f2419051e09c800f0a6a182c078846f0ca604d42a781c50a42132428285cf0ea610142a2833b0a55003e07881390ca604d42a78039001e071429081470355071626c807a828f04d42a780390272003c23786530a1607140ee846d028e1e820e2c3d9051a05f43a193ab2bb221f43b78504828f13242268611051a0224b26400f81e211bc2bd830302b206ac04e87a90f421e647c5938728f20a6c0079499028e13242904033826a153c01c8033232e0e8203bc3a109e201dc12694428273124409a8aed01e24f6c2d984e0806711bc09a854f027214d428281ab007202743d4880b038a0d3401941c5827214d409a854f0a0a00e404a809d01e2034424887a910a615ec0e581c50a55072e29a81ab0c1e03c415784b315be443c14a82b3065216f48699494838b04d43b641398a0a04d42a780f1038a15ec89087a70faa521429581390a42547c1614139826a153c07881c50af644843d387d50042)))) (q (q (ReplayFast.packedGroup 6 0x840128189008200c401d4041804202540c4802502ce175400090890326059c2a98dc7098e4d1c25b80b28063059c01080710629009604a80210eae06246f6811d000202e48f5401d80420032007c02708c5002e34d846080130a2c0c592e4800b024c000c0d3000a00040788385029d001600481028003171c004800501e2100c0008103022a10cca2085ba80130024000810f001606540788005001e4f5c0918181033a02140cd4009821e053c00580090329002e078801d00fe00ec01c800b021e06f426b800501ae131429d80810302030c0cc819b080a0454055814f004a09c200ec00b021e0074307819a803b06f406b8005222a045422383e10a761314044943f083a20bc41f837105960dcc0c0400b89ae03c4087800b003a03c488e8115034a0014201814f00c61732005c4d701e2048c005801d807601fc202801d0229002e0cc804102ce02743d48853034a025400280f1001601a40bc958d02f5002e0cc804102ce02743d488530f4e1fc40a781bf001605ea007c00500e603c2002c0050086040a002c00f007603c4002845f086a0134087400f801e016a002c0050062026434d80f0806301940fd803080cb281c026c19108e6037400780050a16035c0bd814f0aa6047491e86f91066100c40f811505ce1302012c025021d003e007804d01a60702007c17b019e064400781950ab21c9c03240cf819e0012007c00f0012043a026c005004204cc0c880050a16010c23d804d01ad0016021800502050376078814902da4d140ca4005832204640788655032a10dc002814902de02a41458180800b04640c880dd0caa06549688837105e1e647c580df01c20604002819c81c3044c07840df8322010c070812302c646144178f8b2472067206ec1190a7613140c8804301c2043c00792e90329034ea2f80f08087010c06e81228087034c0748191021e0464007804281a70644074811901a6053c004804380860652004c0f100121ad40bc40d381d6065400081bd01e2037c06940eb832203a408c804382be010c0ce40e9a18203c2073c589242600a2070c10308e6064206ed0ab01e1036e09d863109aa10c206bc1230042046204cc0f12182040c03fc17b02f2026433f87270c1600ec03f83a50329033e0108122818705d41ec82850525026604c810e8183101401d40998132135c9b6807a80ff05e4007807f021d02f635595fc816f0e341ad4019a86a158c34d801880b3578c16a4055816e12b201fc47b14d900c626b945f00f50096393817a8043008406180c128e600fc0188025021e159c9f584d7029e05ec20187270aa21be408a8bb5223a445459581bf019e064201fc0eb018100c601880c128e6159c0618021007e06549eb80e9033a135c02c800900aa04fc77b81a10e5602f202cc4d702e2067c0c681b70372016201fc0210072030c01881810cd6067406094730042043c04e87a11f161ea43cc80c3000b00140cd40318042030408981950186159c0ce815b28e6043ca19814f007e05e401881990042030408981950186159c0ce815b0072079c04e84a3032100fe01f80c080b3131c02c40d388060452061c0210206430406040198866132c06a80d701a60062060c02101e1006684b801906321d82010c0c1035a159c9a6925b0352049c210850f004214c2060d34d24b601ec060905724b606b4010d1470041030692d810500f502f62a88382811b183ca9b4055801e3bdc0d9816902de069c9eb81a080a7162479b402780d621a499a8dd50222009a021c197025d00ee01d80258182009496d854f018200940618053008633c2029c54f0182044c012c0c1011a0154679802519f2153c0b98bd717aa32cc06d8cd3255e4adc5d380bd19e2008c02940db998e32cc0a681bd19ee015467984c9018202340128cf902e6337c15793c3223e02fc676806708aa0f8422382d10b360a149d340c199ce0154679854f018210d42198cf719e2036c676844704f5036e0128cf9278605ca060c54f011a117a011c3d702ea3d1417681eb01ea008c7e28fc1165e5032046c02519f21a6c2a7405599f600ec67b8bd517ae05cc2a7802519f2015467390c119e206b405e87270d360abc92d80e319a60c8c66f83ab0c1e331c67a92690d12419202ac02519f2153c34d8cdf198e0d3401d8cf70a9e05cca1a8cf10e62054c0ae80a7100e20bc1ba86570f1e33ea01dc025040e33e2012c54f004a3ed467b8cfb198e117433f860b0a9e10dc2198cb3021a34143939064804b153c012856700750096012803b0a9e015422e40258a9e0094a2f8cf6804b01542a7802508b9020e2a2885a804b182c679844d0ca6153c0b980930a7215a47fc8cfb021a1d4c33f84c510b6005c012806b092e33b41f084891306030202accf3089a153c0b98437086a10cc6598cf7021a022430584c500aa33b4041810b19f501560b992ab10d20a6c0c98cdf198e1b44200403b8a72334c01d8173198e015408684330ac633cc67d844d0ea6542c420885f011a33b403592ab10d201b414d8cdf02220fec3088662811b100ca318cf480ab03746598cd301b600ec67d8cc7029a14e40b98055106e20bc3cc808d089233b4a158868811b05cc66384c7011a038467b860b16fe44aca8f8cec81c305cc07181ad044e1a8407040e3835e52ea070ccc717ae2f5419180e119ce) (ReplayFast.packedGroup 6 0x3c1ed830f061a4abc3118013004202e400d829900a20b541168337003f1d2ca0785d08037001400d80031202003c95782dd2bc6013c16a80fb08f6120c00f8ab3156e2af41af8d46806b000c00792af0c4652f414c804f01f6063c36b402d80020094001890101760c3c18684370846108400792af0c46004c16e8021044e02e401d802d03b207547fc874b0e3e00d4a5e8f6d0532019407d911900e20324aa240358002000c21b800f0026008405c9041093d00960008005001e0f6c187830d000610dc957862300260b740108227017244cc0118051004a00fc03b8047006a07dc356934f086e4abc31184830e8a012a023c001004a000c113830d2266003c311830f255e0b7401180b9086e014401f8013004201dc1ed80cd08d2120c023804b88b2356a01fc0050d7a1aec06680fc805b118c0014025800201ac00180b9086e127a009c00105ba1a6c95b85f727860084113845f084600fc01685c10d761d8a007c013004a003a01ec00117da089c5f78322805b00b400040278002009ca19400f8002000c05c800f093d00b61578674805302e424f40258002000c3518025002600b2012c001044e00940358869020200f2012c0032182004c6ad8001002600a400186a300964aac15f80530cf601640128d5480b3004c001869b1ab100960008013017200ec6988d231a8249a42ac80e7042e009441b8d3d1a8e50a4429808680a7000400186a3017206d2025c0010026000c024c6a3005b02e427940298002000c34d86a3002602e401d802d1aa60124203802880930004080822700d621a401ecdd50106524499a402d9ae634e46ba8d771a5a35bc26e860b089a065ca298ca0805334946998d5f1ac6065c0a8860b089a44ac4178ca11ac9004e00080050c46000c11380b9086e07249b1801321a21a8c34d804300d23a9c22e8027048200b401880090316036c0418017013e09e47e08dd515ee0b0405b8028805b0004351869b086e1174013824100d24d8c11380b90ac6020c09d827913822bda014c581204a0e52009c00300264342004c1c900123e0a009c001000a000c9b181c9086e089c05c803b0d4601a400980290062020c06d827900a63b32014c0010026010c0a4869b0d46072405c803b25b600a40168de31dd2397c0428ec0805b004c0e48de1000202e401d824d0b124b6c009867b005a398c07b8e5a805b00040e486a30d36004c96d80290c4602e401d802d1df63b0c0968ef3006704cc019402d849a162405287dd0c2500a67048dc31c42387c70e8e170b1203fa009c0010d4602e401d860f002600b401487d90fd2457c14d92ab019500b600986a31c61004e000801325b601a40c9804302921a6c351867b017200ec0e480e703de00f43e68df1018a00b40a0834d0e6900f60f7879925860d3477a402d818a48343e6879925860d349588f01025a39a2009c00100d2064c02181490d46072405c803b0062062c1458f83002e3f0414d94f10fda1fbc3ed87cb0fe200a471880131bfa3a0c91c8f5880273c9c8b88ca11c01000e006807f0a6a01fc001827f005a06ac00981dd08de0004009867b007a15ec9ca8017223e01ea01ec15d014d004e000802125b6004c842400384fe00041648adf017200f4001402d95be09fc006802d0966000411382871b82413c18683db00b100b6000807f04fe003456f80b9005a42149ca857b0a6a012c02485f70005012e000807f04fe00340169085272a15ec29a802115be02e401d81dd0a420e840d5873104e20ec4278844d0bee1242016c001001a008400b804b00264b6c1ec828b05a202ec0c98535035611bc14d83a129e21fbc0ee8a230979004e0008017223e012c05c803b0af6025c049802d0002005c88f8093101e15ec02580b90076022c3208521069a1324a84860f011e1f343e587992586004c20e40978b1a115c2b8856d0aee4e646f9409383560004955829b10d2064c2bd804b0c1e024c237860f069a132414087ef0f9605140aa84bc8127110c252815507b9021605282e50f82202cacb4083861a4842040c0010c1601ac3a9867f010501fe050827e80f3000405c80c080b300041438dc100b101d600080b90076101c7824037806e3c12039c0010172025c01d4071abc60bbc16d4069800202ec05f801705763e0a032c075138d018e00080b90076101c78740618a761314022405f880a3c3a02dc05b0d061a24748405b9d1e19fc746404580724d42019c4330ac650d40028001020201140d680e3044e008426580330032018483d80d5017a4aac19180790e9e0b0415f8187091a0e3c1a44045800a00040d680e3044e10dc9b1803100c2132c2b18033286a4b6c00c907b008a02f408092ab06460bfc160834880a709341b4404d9e6601340298ebc809b16247564043800210dc0214045800243bc15f82c5274a3f02021d2e50dd602a2020c28507aa0bac899949520120e7201fc001055e1a6c339403180020094018804500bd00c60008025004200c405d80bf002e4b940688f828063009421b845d00620004010803b0242047c01384051ba100c6010813308f600c44dc80210a4a04cc24e89ba80634314012c02103120cfc36b8001004a00847048031007642240c98e6f273a373a018c021004a0dfc01080251cde008401280f300421d5c04a818900e204cc01f4025812a)) (q (ReplayFast.packedGroup 6 0x2e401d803910d2064c0e881d9230e004447088ed0f7212c406c400b80020b7411380250042000c007904f067204ac1ed80b9007600e47958e2f1bde182c45380c5002e4aac4348ecb0536064c0e8802d10e25524752834b22ae3bca004c0010066000c0038013004202e401d8039001600247958e2f1bde005c95588691d960a6c0c99549054e3bcc78e856920e9005e30580211c5e3c1c1f08449002e42ac78e40178002000c04480b90076131c917842e80130004005800705ba089c0128003001e413c05c803b00121a8c13992af067a01e400b8e291e0a083c6f44017800202e401d802f00c9002600390ab0002002c00382dd044e0094007904f07b6005c0f48193000200cc0018007067a004c05c803b0012006400f8e37041e37da00fc001098a000c05c803b0a7e1c9c02240199e4a3c8c71684c9010100260008033000e004c05c803b001220bc00a860b006e113440d80b5225638da00ac00101720052004c033000e008400480751942018a00bc001002e00cc001800700160cf400980b9007600e400c937d03aa02fc14d809d000202e401d87a910be009a00cc001000e0084009800300160b741138025001e413c04a80b9007601040289041020d005e0008003000e002c19e82dd044e0094007904f012a02e401d818f00ca099409d89d3009a21fc55680608017000400382dd044e009401980210026000c007904f017200ec01c800b006a00c4011801f154a02743d380190fe2002400b80750bba018a00fc001000e1a8c957802505ba089c0018095061e007ca5e40358002002c003802505ba089c00180951cce42bc0188023006a0a6435194bc806b00040038021004a002c16e90af07b600cc00180951cce089c05c803b0072008c552874b0532240404e87a70fe227249be801716360a7c07781e2802f02b4039400b800200cc0038013004a0b74113804f002e10cc061800f209e0994177800b00020b7411380250042000c05c803b00722a9404e800f209e0f6c1a487a910be1a8c37e82d3099e0a6c0178019004f1014013402f80024df4a1940279e1e02bc7864019800202e401d800300723cac0dd8f1c802f001ca318016801f000405c800f0075005e00b82ef0015005e000802505ba089c05c803b209e003e20284808017013c1ed826501220d247de822d01ca031a003c001000600cc05c803b0016001c0078019002e017a00cc00101720ac200bc001000602e401d8039013a000405c803b0f4e1fc400b926913b1005e0178002801f0004001800b0066001c05c803b00724f0c43480270326003c7378e791cba016c046400f8002000c05c803b007202743d387d50242015c04d81c6801700040028433017200ec0058e371c1204848608e2f080a38a49e188691c6a084c903843e8017000400280330016064c43480bf055e00640078e71002e39da007c001000602e401d814d080a003a005c4330066002c8608001000602e401d80391e5a566c738400b802e00d429c8547001639da01ac001017200ec0018039080a00d40a68121201500d60008e6b278639da00bc001099202e401d860b080a005c73580811cf1005e00080b90076000c01c80168067000400180b9007600cc0358535223e21a40c98f35140e38cc01a8e75004e053402b8f2f1e4250d479b83271e5100d6000803505ba00cc857802110d2064c0358dd5223e089c7338003017200ec79a8e331e523c84767844d054e0e046f980231ded00d68558534806701e478540318ad205dc96640119f160044a56402d800202e401d80030072465a014c001017200ec0018039013a1ea43d087991f1648fa00dc003226a1e8481f4017829a01ba007c001000602e401d80391c523c1c786860b00dd00267938f2f1e66328478f40038052000c8308003005210dc22e80090052000c007804303aa01a2007c00321a200a2004c001001e000c014802d039202e4099800908f6005c05d806d010604442b790ef1382129a007c001000600a4016945f26c6072400780b900764b6c3848ef70662006c0188e531c063a440518f6a80630004007802900061c240e4936328be00b496d8ef7003602e4099803b066210dc0188e051caa3a4c75e85111dd500c6002800100ba3bdc109933d0ea62a3453b80551c222a4c1e3836714f229d41d78fba805b0004a2f81c90172008401885c9006500a60078d5728be000a00dc001017200ec6ff8ee71c9a3da475d85111d11003e001800f004a006c0148437008601a40ea845c8053356c007802d00521c9c3948d4702fa3542014c035001e00a4001801301620a6c012801b0cf600f2016c035001e00a4001801301620a6c012801b0cf600b401ec62b1ab2213440e80ae805b00040078025003600b443481a305ba42bc035802905760b0411387210e52351c00080b9299a0e6417582ed2816014401f4035801e00846a9402d8002000c00780250092006a014c00100063f0403380bf001e009400d8029086e0724089804303ae1172014c001255600a400040258556000200dc0030036117a00fc0230531006e0008003001e0b7411384370036413c190803c8037000405c8003086e006c035849e803700940018437005a000400189011f82003c1ed92af0c46004c010801b031e03b4027829905aa0d1400f401b8002000c48080351f82) (q (ReplayFast.packedGroup 3 0xe00180070012008429040078002001c001807c800f000400384c9000600cc9e1849101021412004c0030019001e23780038066001c00980090016000c00784c5215638b2007c0011c6a002c05c803b080a38a40408e368007000401980070026002400582dd044e0094007904f025602e401d84c9000637d42028de9010237da001c0010066001c00980090016132416e8227004a000c007904f068e229c00a92ab10d2004414d81931da2183c0144015800e004c00a80010066001c00482dd044e00940098003001e413c1a3800b0022182c45380b90076006c10790ab1e090046000844d0c16031400188a7022e) (ReplayFast.packedGroup 1 0x4a2f80028003007400180010d3e00ac28240018006081c03d84a908720004002933527b64aac43482090941)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33227 : (runProg 6 (evenMask 217) (s33227,get4 s33227 0) p33227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h72 h77 h85 h88 h98 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u22 22),(R (R (R Z4804 u8 8) u22 22) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u36 Z1825 36),Z6154,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2696 u100 100),(R Z7289 u128 128),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3888,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1066 u22 22),Z5025,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R Z2168 u98 98),(R (R Z6560 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2862,Z7474,Z2862,Z2862⟩⟩,⟨⟨(R u27 Z531 27),Z4278,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),Z5384,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2377,Z6858,Z2377,Z2377⟩,⟨(R Z3100 u128 128),Z7728,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z715,Z4644,Z715,Z715⟩,⟨Z1538,Z5734,Z1538,Z1538⟩,⟨(R u121 Z2529 121),Z7051,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3670,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,(R (R Z4836 u8 8) u72 72),Z931,Z931⟩,⟨(R u101 Z1891 101),(R (R Z6312 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2748 u85 85),(R (R (R Z7331 u77 77) u85 85) u128 128),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z293,(R (R Z4008 u8 8) u72 72),Z293,Z293⟩,⟨Z1164,(R Z5088 u22 22),Z1164,Z1164⟩,⟨(R u44 Z2227 44),Z6664,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u88 Z2901 88),(R (R Z7523 u34 34) u98 98),(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4344 u22 22),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1392 91),(R Z5445 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2412,(R Z6921 u77 77),Z2412,Z2412⟩,⟨Z3158,(R (R Z7756 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z739,Z4712,Z739,Z739⟩,⟨(R u27 Z1558 27),Z5804,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2590 u98 98),(R (R Z7129 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3755,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),(R (R Z4872 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1960 37),(R (R (R Z6412 u34 34) u85 85) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2796,(R Z7375 u77 77),Z2796,Z2796⟩⟩,⟨⟨(R Z352 u103 103),Z4096,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1236 88),Z5160,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u44 Z2246 44),Z6756,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2942 121),(R Z7584 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z639,Z4456,Z639,Z639⟩,⟨(R u91 Z1427 91),(R Z5488 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2439,(R (R (R Z6961 u34 34) u85 85) u98 98),Z2439,Z2439⟩,⟨Z3203,Z7784,Z3203,Z3203⟩⟩,⟨⟨Z783,(R (R Z4749 u8 8) u72 72),Z783,Z783⟩,⟨Z1606,Z5859,Z1606,Z1606⟩,⟨Z2644,(R Z7173 u77 77),Z2644,Z2644⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1022 88),(R (R Z4898 u8 8) u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z2061 u72 72) u103 103),(R (R Z6533 u34 34) u98 98),(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2831,(R Z7420 u85 85),Z2831,Z2831⟩⟩,⟨⟨Z488,Z4163,Z488,Z488⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5213 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2350 u38 38),(R Z6810 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7611 u85 85) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z683,Z4536,Z683,Z683⟩,⟨Z1503,Z5536,Z1503,Z1503⟩,⟨Z2455,Z7005,Z2455,Z2455⟩,⟨(R Z3259 u128 128),(R Z7839 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z819,(R (R Z4776 u8 8) u72 72),Z819,Z819⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6016,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2660,(R (R (R Z7217 u34 34) u85 85) u98 98),Z2660,Z2660⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,(R (R (R Z4809 u8 8) u22 22) u72 72),Z911,Z911⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z6194 u34 34) u98 98),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2700,(R (R (R Z7297 u34 34) u77 77) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z3978 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u88 Z1134 88),Z5033,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2175 44),(R (R (R Z6568 u34 34) u98 98) u128 128),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2870,Z7480,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z548 91),Z4288,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z5408,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,Z6875,Z2381,Z2381⟩,⟨(R u57 Z3112 57),(R (R Z7737 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z719 u77 77),Z4664,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1542,Z5747,Z1542,Z1542⟩,⟨Z2554,(R Z7064 u77 77),Z2554,Z2554⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R (R Z4845 u8 8) u72 72),Z935,Z935⟩,⟨(R u101 Z1899 101),(R (R Z6362 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7353 u34 34) u77 77) u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4023 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u88 Z1181 88),(R Z5093 u22 22),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6690,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2930 121),(R (R Z7528 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z602,(R Z4356 u22 22),Z602,Z602⟩,⟨(R u27 Z1397 27),(R Z5458 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2420,(R Z6926 u77 77),Z2420,Z2420⟩,⟨Z3173,(R (R Z7760 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z759,Z4724,Z759,Z759⟩,⟨(R u27 Z1571 27),Z5816,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,(R (R Z7134 u34 34) u98 98),Z2594,Z2594⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R (R Z4880 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u37 Z1970 37),(R Z6438 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2801,(R (R Z7387 u77 77) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z441 65),Z4120,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1245 88),Z5174,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u37 Z2291 37),(R Z6771 u77 77),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),(R (R (R Z7591 u34 34) u85 85) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4472,Z671,Z671⟩,⟨Z1446,(R Z5494 u22 22),Z1446,Z1446⟩,⟨Z2443,Z6986,Z2443,Z2443⟩,⟨(R Z3207 u128 128),Z7803,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z800,(R (R (R Z4753 u8 8) u22 22) u72 72),Z800,Z800⟩,⟨(R Z1628 u24 24),Z5870,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2648,(R Z7180 u77 77),Z2648,Z2648⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3841,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1028 88),(R (R Z4902 u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u121 Z2100 121),(R (R Z6537 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2839,Z7440,Z2839,Z2839⟩⟩,⟨⟨Z499,Z4176,Z499,Z499⟩,⟨Z1330,(R Z5218 u22 22),Z1330,Z1330⟩,⟨(R Z2355 u38 38),Z6830,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7629 u85 85) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z687,Z4552,Z687,Z687⟩,⟨Z1510,Z5576,Z1510,Z1510⟩,⟨Z2476,Z7011,Z2476,Z2476⟩,⟨Z3265,Z7846,Z3265,Z3265⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4781 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6052 u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2664 36),(R (R Z7248 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,(R (R Z4820 u8 8) u72 72),Z921,Z921⟩,⟨(R u37 Z1879 37),(R (R (R Z6254 u34 34) u77 77) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2716 37),(R Z7304 u77 77),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3988 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1138,Z5051,Z1138,Z1138⟩,⟨(R Z2217 u108 108),Z6586,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2886,Z7486,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z557 91),Z4302,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),(R Z5425 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,(R Z6901 u77 77),Z2392,Z2392⟩,⟨(R u121 Z3137 121),(R (R Z7742 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z723,Z4676,Z723,Z723⟩,⟨Z1546,Z5751,Z1546,Z1546⟩,⟨Z2571,Z7079,Z2571,Z2571⟩,Z3285⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),(R (R Z4853 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u101 Z1904 101) u103 103),Z6370,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2780,(R (R (R Z7358 u34 34) u77 77) u98 98),Z2780,Z2780⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4034 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1193,Z5106,Z1193,Z1193⟩,⟨(R u44 Z2235 44),Z6717,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2934 121),Z7541,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z612,Z4408,Z612,Z612⟩,⟨(R u27 Z1402 27),(R Z5473 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2430 u103 103),(R (R Z6936 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3178,(R (R Z7764 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨(R Z771 u77 77),(R (R Z4734 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u91 Z1586 91),Z5848,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2623,Z7146,Z2623,Z2623⟩,Z3385⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3814,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1012 u24 24),(R (R Z4886 u8 8) u72 72),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 Z1974 37),(R (R Z6495 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2805,(R (R Z7394 u77 77) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z472,(R Z4131 u22 22),Z472,Z472⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5178,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u101 Z2313 101),(R Z6780 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2955 57),(R (R (R Z7595 u34 34) u85 85) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z675,Z4504,Z675,Z675⟩,⟨Z1470,(R Z5503 u22 22),Z1470,Z1470⟩,⟨(R u44 Z2447 44),(R (R Z6995 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3211,Z7809,Z3211,Z3211⟩⟩,⟨⟨Z804,(R (R Z4761 u8 8) u72 72),Z804,Z804⟩,⟨Z1635,(R Z5978 u85 85),Z1635,Z1635⟩,⟨Z2652,Z7193,Z2652,Z2652⟩,Z3469⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u88 Z1032 88),(R Z4959 u22 22),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2117,(R (R Z6546 u34 34) u98 98),Z2117,Z2117⟩,⟨(R Z2853 u103 103),(R (R Z7448 u34 34) u98 98),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z506,Z4184,Z506,Z506⟩,⟨Z1350,Z5291,Z1350,Z1350⟩,⟨Z2367,(R (R Z6842 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7691 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z691,Z4607,Z691,Z691⟩,⟨Z1519,Z5621,Z1519,Z1519⟩,⟨(R Z2485 u128 128),Z7024,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3269⟩,⟨⟨(R u65 Z859 65),(R (R Z4793 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1791,Z6078,Z1791,Z1791⟩,⟨Z2675,(R (R Z7253 u34 34) u98 98),Z2675,Z2675⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z4831 u8 8) u72 72),Z926,Z926⟩,⟨(R u37 Z1883 37),(R Z6280 u77 77),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2732 101),(R (R (R (R Z7322 u34 34) u77 77) u85 85) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z3996 u8 8) u72 72),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1146 u85 85),Z5079,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2222,Z6618,Z2222,Z2222⟩,⟨(R u88 Z2892 88),(R Z7498 u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4320 u22 22),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1388 91),(R Z5440 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,Z6909,Z2406,Z2406⟩,⟨(R u121 Z3144 121),(R (R Z7746 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z729,Z4692,Z729,Z729⟩,⟨Z1550,Z5799,Z1550,Z1550⟩,⟨Z2582,(R Z7099 u85 85),Z2582,Z2582⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3749,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z973 91),(R (R Z4858 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1939 101),(R Z6406 u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2790,(R Z7366 u77 77),Z2790,Z2790⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4044 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u88 Z1229 88),Z5136,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u44 Z2239 44),Z6725,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2938 121),(R Z7556 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4428,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5479 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,Z6942,Z2435,Z2435⟩,⟨Z3193,(R (R (R Z7768 u34 34) u98 98) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z775,(R (R Z4742 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1596 91),Z5853,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,Z7160,Z2632,Z2632⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1016 88),(R (R Z4890 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2051,Z6512,Z2051,Z2051⟩,⟨Z2824,Z7403,Z2824,Z2824⟩⟩,⟨⟨Z481,Z4147,Z481,Z481⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5188,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,Z6795,Z2341,Z2341⟩,⟨(R u121 Z2976 121),(R Z7606 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z679,Z4524,Z679,Z679⟩,⟨(R (R Z1498 u77 77) u85 85),(R Z5507 u22 22),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2451,(R (R Z6999 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3251,Z7833,Z3251,Z3251⟩⟩,⟨⟨Z810,(R (R Z4766 u8 8) u72 72),Z810,Z810⟩,⟨(R u88 Z1646 88),Z5994,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2656,Z7200,Z2656,Z2656⟩,Z3488⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1039,Z5011,Z1039,Z1039⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6554 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2858 u103 103),(R (R (R Z7452 u34 34) u98 98) u128 128),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z510,Z4244,Z510,Z510⟩,⟨Z1355,(R Z5322 u22 22),Z1355,Z1355⟩,⟨Z2372,(R (R Z6846 u34 34) u98 98),Z2372,Z2372⟩,⟨(R u44 Z3069 44),(R (R Z7695 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z711,Z4620,Z711,Z711⟩,⟨Z1527,Z5704,Z1527,Z1527⟩,⟨(R u57 Z2497 57),(R Z7037 u77 77),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3273⟩,⟨⟨Z883,(R (R Z4797 u8 8) u72 72),Z883,Z883⟩,⟨(R Z1815 u100 100),(R (R Z6130 u34 34) u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,Z7257,Z2684,Z2684⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z908 u22 22),(R (R (R Z4806 u8 8) u22 22) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6158,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2697 u100 100),Z7290,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z191 u100 100),Z3890,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1067 u22 22),Z5026,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6562 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2864,Z7475,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z541 91),Z4280,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1364 27),Z5403,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2378,Z6859,Z2378,Z2378⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7733 u34 34) u98 98),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z716,Z4645,Z716,Z716⟩,⟨Z1539,Z5735,Z1539,Z1539⟩,⟨Z2537,(R (R (R Z7058 u34 34) u77 77) u98 98),Z2537,Z2537⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R (R Z4838 u8 8) u72 72),Z932,Z932⟩,⟨(R u101 Z1892 101),Z6314,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,(R (R (R Z7343 u34 34) u77 77) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4014 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1167,(R Z5089 u22 22),Z1167,Z1167⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6670 u128 128),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u88 Z2904 88),(R (R Z7525 u34 34) u98 98),(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z592,(R Z4348 u22 22),Z592,Z592⟩,⟨(R u91 Z1393 91),(R Z5447 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,(R (R (R Z6922 u34 34) u77 77) u98 98),Z2414,Z2414⟩,⟨Z3160,(R (R Z7757 u34 34) u98 98),Z3160,Z3160⟩⟩,⟨⟨Z755,Z4716,Z755,Z755⟩,⟨(R u27 Z1565 27),Z5811,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2591 u98 98),(R (R Z7131 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R (R Z4873 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 Z1961 37),(R Z6414 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2797,(R Z7383 u77 77),Z2797,Z2797⟩⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,⟨(R u88 Z1238 88),Z5161,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2276,Z6761,Z2276,Z2276⟩,⟨(R u121 Z2943 121),(R Z7586 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z640,Z4460,Z640,Z640⟩,⟨(R u91 Z1428 91),(R Z5490 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2440 44),(R Z6963 u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3204,(R Z7786 u128 128),Z3204,Z3204⟩⟩,⟨⟨Z787,(R (R Z4750 u8 8) u72 72),Z787,Z787⟩,⟨Z1616,Z5863,Z1616,Z1616⟩,⟨Z2645,(R (R Z7175 u77 77) u85 85),Z2645,Z2645⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R (R Z4899 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R Z6534 u34 34) u98 98),(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,⟨Z2832,(R (R Z7422 u85 85) u128 128),Z2832,Z2832⟩⟩,⟨⟨Z489,Z4164,Z489,Z489⟩,⟨Z1307,(R Z5214 u22 22),Z1307,Z1307⟩,⟨(R Z2351 u38 38),(R Z6814 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2981 121),(R Z7620 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z684,Z4540,Z684,Z684⟩,⟨Z1504,Z5537,Z1504,Z1504⟩,⟨Z2463,Z7007,Z2463,Z2463⟩,⟨(R Z3260 u128 128),Z7840,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z822,(R (R Z4777 u8 8) u72 72),Z822,Z822⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6018,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u36 Z2661 36),(R Z7223 u85 85),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,(R (R (R Z4810 u8 8) u22 22) u72 72),Z913,Z913⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z6196 u34 34) u98 98),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u37 Z2703 37),(R Z7299 u77 77),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z3980 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u88 Z1135 88),Z5039,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2207,Z6570,Z2207,Z2207⟩,⟨Z2871,(R Z7482 u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u91 Z550 91),Z4292,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),Z5409,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R Z6877 u128 128),Z2382,Z2382⟩,⟨(R u57 Z3118 57),(R (R Z7738 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z720 u77 77),Z4668,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1543,Z5748,Z1543,Z1543⟩,⟨Z2559,(R Z7066 u77 77),Z2559,Z2559⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R (R Z4846 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 Z1901 101),(R (R Z6363 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7354 u34 34) u77 77) u98 98),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z298,(R (R Z4024 u8 8) u72 72),Z298,Z298⟩,⟨(R u88 Z1182 88),(R Z5098 u22 22),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6698 u128 128),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2931 121),(R (R Z7529 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z603,(R Z4360 u22 22),Z603,Z603⟩,⟨(R u27 Z1398 27),(R Z5460 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,(R Z6927 u77 77),Z2421,Z2421⟩,⟨Z3174,(R (R Z7761 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z760,Z4728,Z760,Z760⟩,⟨(R u91 Z1580 91),Z5820,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,(R (R Z7135 u34 34) u98 98),Z2600,Z2600⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,(R (R Z4882 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u37 Z1971 37),(R (R Z6446 u85 85) u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2802,(R Z7388 u77 77),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z447 65),Z4126,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5175,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u101 Z2304 101),(R Z6774 u77 77),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2950 57),(R (R (R Z7592 u34 34) u85 85) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z672,Z4480,Z672,Z672⟩,⟨Z1447,(R Z5496 u22 22),Z1447,Z1447⟩,⟨Z2444,Z6988,Z2444,Z2444⟩,⟨(R Z3208 u128 128),Z7805,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4755 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1630 u24 24),Z5871,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2649,(R Z7182 u77 77),Z2649,Z2649⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,(R (R Z4903 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u121 Z2102 121),(R (R Z6538 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2841,(R (R Z7444 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z501,Z4178,Z501,Z501⟩,⟨Z1344,(R Z5219 u22 22),Z1344,Z1344⟩,⟨Z2358,Z6835,Z2358,Z2358⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7631 u85 85) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z688,Z4595,Z688,Z688⟩,⟨Z1512,Z5578,Z1512,Z1512⟩,⟨(R (R Z2482 u108 108) u128 128),Z7012,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3266,(R Z7852 u128 128),Z3266,Z3266⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4782 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6058,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2665,(R (R Z7249 u34 34) u98 98),Z2665,Z2665⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z922,(R (R Z4823 u8 8) u72 72),Z922,Z922⟩,⟨(R u37 Z1880 37),(R (R (R Z6255 u34 34) u77 77) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2719 37),(R (R (R Z7310 u34 34) u77 77) u98 98),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1139,Z5056,Z1139,Z1139⟩,⟨(R Z2219 u108 108),Z6590,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2888,(R Z7487 u128 128),Z2888,Z2888⟩⟩,⟨⟨(R u91 Z558 91),Z4304,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1384 91),(R Z5431 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z6902,Z2401,Z2401⟩,⟨(R u121 Z3138 121),(R (R Z7743 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z724,Z4680,Z724,Z724⟩,⟨Z1547,Z5789,Z1547,Z1547⟩,⟨Z2574,(R (R Z7085 u34 34) u98 98),Z2574,Z2574⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3745,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),(R (R Z4855 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1933 101),Z6372,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2781,(R (R (R Z7359 u34 34) u77 77) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4036 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1194,Z5118,Z1194,Z1194⟩,⟨(R u44 Z2236 44),(R (R Z6721 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2935 121),Z7543,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4412,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1403 27),(R Z5474 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2432 u103 103),Z6937,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3180,(R (R (R Z7765 u34 34) u98 98) u128 128),Z3180,Z3180⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z4735 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u91 Z1590 91),Z5849,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2626,Z7147,Z2626,Z2626⟩,Z3386⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨Z1013,(R (R Z4887 u8 8) u72 72),Z1013,Z1013⟩,⟨Z2011,(R (R Z6496 u34 34) u98 98),Z2011,Z2011⟩,⟨Z2806,(R Z7395 u77 77),Z2806,Z2806⟩⟩,⟨⟨Z475,(R Z4132 u22 22),Z475,Z475⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5180,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u101 Z2316 101),(R (R Z6783 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),(R (R (R (R Z7596 u34 34) u85 85) u98 98) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z676,Z4508,Z676,Z676⟩,⟨(R (R Z1494 u77 77) u85 85),(R Z5504 u22 22),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u44 Z2448 44),(R (R Z6996 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3219,Z7810,Z3219,Z3219⟩⟩,⟨⟨Z806,(R (R Z4762 u8 8) u72 72),Z806,Z806⟩,⟨(R u88 Z1640 88),Z5986,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u36 Z2653 36),Z7196,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3470⟩⟩,⟨⟨⟨Z149,Z3866,Z149,Z149⟩,⟨(R u88 Z1033 88),(R Z4963 u22 22),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u44 Z2130 44),(R (R Z6548 u34 34) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R Z2855 u103 103),(R (R Z7449 u34 34) u98 98),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z507,Z4204,Z507,Z507⟩,⟨Z1352,(R Z5318 u22 22),Z1352,Z1352⟩,⟨Z2368,(R (R Z6843 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7692 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z708,Z4608,Z708,Z708⟩,⟨(R Z1521 u22 22),Z5623,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2486 u108 108) u128 128),Z7027,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3270⟩,⟨⟨(R u65 Z866 65),(R (R Z4794 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6086,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2678,(R (R Z7254 u34 34) u98 98),Z2678,Z2678⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z4832 u8 8) u72 72),Z927,Z927⟩,⟨(R u37 Z1885 37),(R (R Z6309 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2734 101),(R (R Z7324 u77 77) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z4000 u8 8) u72 72),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1148,Z5082,Z1148,Z1148⟩,⟨(R u44 Z2224 44),Z6658,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u88 Z2895 88),(R (R Z7512 u34 34) u98 98),(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z576,(R Z4323 u22 22),Z576,Z576⟩,⟨(R u91 Z1389 91),(R Z5441 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2407,Z6911,Z2407,Z2407⟩,⟨(R u121 Z3149 121),(R (R (R Z7747 u34 34) u98 98) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z732,Z4696,Z732,Z732⟩,⟨Z1551,Z5800,Z1551,Z1551⟩,⟨Z2585,(R (R Z7118 u34 34) u98 98),Z2585,Z2585⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z977 91),(R (R Z4868 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1940 101),(R (R (R Z6409 u34 34) u85 85) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2791,(R Z7371 u77 77),Z2791,Z2791⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4048 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1231 88),Z5137,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6727,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2939 121),Z7558,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4440,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1424 91),(R Z5480 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2436 44),(R Z6945 u128 128),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3194,Z7771,Z3194,Z3194⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4743 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u91 Z1597 91),Z5854,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R Z7162 u128 128),Z2639,Z2639⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3822,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,(R (R Z4891 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R Z2058 u100 100) u103 103),Z6518,(R (R Z2058 u100 100) u103 103),(R (R Z2058 u100 100) u103 103)⟩,⟨Z2827,(R Z7412 u85 85),Z2827,Z2827⟩⟩,⟨⟨Z482,Z4148,Z482,Z482⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5189,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2342,(R (R Z6796 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 Z2977 121),(R Z7608 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z680,Z4527,Z680,Z680⟩,⟨(R (R Z1499 u77 77) u85 85),Z5515,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u44 Z2452 44),(R (R (R Z7000 u34 34) u98 98) u128 128),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3253,Z7834,Z3253,Z3253⟩⟩,⟨⟨Z813,(R (R (R Z4769 u8 8) u22 22) u72 72),Z813,Z813⟩,⟨(R u88 Z1649 88),Z5996,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u36 Z2657 36),(R Z7201 u128 128),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3491⟩⟩,⟨⟨⟨Z181,Z3881,Z181,Z181⟩,⟨Z1053,Z5021,Z1053,Z1053⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6556 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2859,Z7462,Z2859,Z2859⟩⟩,⟨⟨Z511,Z4252,Z511,Z511⟩,⟨Z1356,(R Z5324 u22 22),Z1356,Z1356⟩,⟨Z2374,(R (R (R Z6847 u34 34) u98 98) u128 128),Z2374,Z2374⟩,⟨Z3074,(R (R (R Z7696 u34 34) u98 98) u128 128),Z3074,Z3074⟩⟩,⟨⟨Z712,Z4624,Z712,Z712⟩,⟨Z1533,Z5721,Z1533,Z1533⟩,⟨(R u121 Z2516 121),(R (R Z7043 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3274⟩,⟨⟨Z898,(R (R (R Z4800 u8 8) u22 22) u72 72),Z898,Z898⟩,⟨(R Z1817 u103 103),(R (R Z6131 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2688,Z7267,Z2688,Z2688⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z909 u22 22),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6166 u128 128),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R Z2698 u100 100),(R Z7291 u128 128),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z3975 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u88 Z1132 88),Z5029,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2170,(R (R Z6564 u34 34) u98 98),Z2170,Z2170⟩,⟨Z2865,Z7476,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z544 91),Z4284,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),Z5404,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,Z6871,Z2379,Z2379⟩,⟨(R Z3102 u108 108),(R (R Z7735 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z717,Z4652,Z717,Z717⟩,⟨Z1540,Z5736,Z1540,Z1540⟩,⟨Z2541,(R Z7059 u77 77),Z2541,Z2541⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R (R Z4842 u8 8) u72 72),Z933,Z933⟩,⟨(R u101 Z1893 101),(R Z6350 u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2755,(R Z7347 u77 77),Z2755,Z2755⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4015 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1168,(R Z5090 u22 22),Z1168,Z1168⟩,⟨(R u44 Z2229 44),Z6674,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2906 u128 128),(R (R Z7526 u34 34) u98 98),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z593,(R Z4352 u22 22),Z593,Z593⟩,⟨(R u27 Z1395 27),(R Z5451 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,(R Z6923 u77 77),Z2415,Z2415⟩,⟨Z3166,(R (R (R Z7758 u34 34) u98 98) u128 128),Z3166,Z3166⟩⟩,⟨⟨Z757,Z4719,Z757,Z757⟩,⟨(R u27 Z1566 27),Z5812,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2592 u98 98),(R (R Z7132 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R Z4874 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1962 37),(R Z6418 u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2798,(R Z7384 u77 77),Z2798,Z2798⟩⟩,⟨⟨(R u1 Z411 1),Z4112,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 Z1240 88),Z5162,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u37 Z2278 37),Z6762,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2944 121),(R (R (R Z7588 u34 34) u85 85) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z642,Z4464,Z642,Z642⟩,⟨(R u91 Z1429 91),(R Z5491 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2441 44),(R Z6969 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3205 u128 128),Z7789,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4751 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1618,Z5865,Z1618,Z1618⟩,⟨Z2646,(R Z7177 u77 77),Z2646,Z2646⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1026 88),(R (R Z4900 u8 8) u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u57 Z2067 57),(R (R Z6535 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2833,(R (R Z7434 u34 34) u98 98),Z2833,Z2833⟩⟩,⟨⟨Z491,Z4168,Z491,Z491⟩,⟨Z1324,(R Z5215 u22 22),Z1324,Z1324⟩,⟨(R Z2353 u38 38),(R (R Z6817 u85 85) u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7622 u85 85) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z685,Z4544,Z685,Z685⟩,⟨Z1506,Z5572,Z1506,Z1506⟩,⟨Z2465,(R Z7008 u128 128),Z2465,Z2465⟩,⟨(R Z3262 u128 128),(R Z7841 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4778 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6030,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2662,(R (R Z7238 u34 34) u98 98),Z2662,Z2662⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3604,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z914,(R (R (R Z4811 u8 8) u22 22) u72 72),Z914,Z914⟩,⟨(R u36 Z1837 36),Z6210,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u37 Z2708 37),(R Z7301 u77 77),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z3983 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u88 Z1136 88),Z5041,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2209,Z6578,Z2209,Z2209⟩,⟨Z2873,Z7483,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z554 91),Z4296,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),Z5412,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,(R (R Z6891 u34 34) u98 98),Z2388,Z2388⟩,⟨(R u121 Z3132 121),(R (R Z7739 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z721 u77 77),Z4671,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1544,Z5749,Z1544,Z1544⟩,⟨(R Z2565 u34 34),(R (R Z7072 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z941 27),(R (R Z4847 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1902 101),(R (R Z6364 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7356 u34 34) u77 77) u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z300,(R (R Z4026 u8 8) u72 72),Z300,Z300⟩,⟨(R u88 Z1183 88),(R Z5099 u22 22),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2233 44),(R Z6700 u128 128),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2932 121),(R (R (R Z7530 u34 34) u98 98) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z605,(R Z4364 u22 22),Z605,Z605⟩,⟨(R u27 Z1399 27),(R Z5461 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,(R Z6928 u77 77),Z2427,Z2427⟩,⟨Z3175,(R (R (R Z7762 u34 34) u98 98) u128 128),Z3175,Z3175⟩⟩,⟨⟨Z768,Z4732,Z768,Z768⟩,⟨(R u91 Z1584 91),Z5832,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2619,(R (R (R Z7136 u34 34) u98 98) u128 128),Z2619,Z2619⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z4883 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u37 Z1972 37),(R (R Z6493 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2803,(R Z7389 u77 77),Z2803,Z2803⟩⟩,⟨⟨(R Z455 u77 77),Z4127,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u88 Z1249 88),Z5176,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u101 Z2307 101),(R Z6775 u77 77),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2951 57),(R (R (R Z7593 u34 34) u85 85) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z673,Z4488,Z673,Z673⟩,⟨Z1455,(R Z5498 u22 22),Z1455,Z1455⟩,⟨Z2445,(R (R Z6992 u34 34) u98 98),Z2445,Z2445⟩,⟨Z3209,(R Z7807 u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4756 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1632 u24 24),Z5872,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u36 Z2650 36),Z7191,(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1030,Z4912,Z1030,Z1030⟩,⟨(R u121 Z2106 121),(R (R Z6539 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2845,(R (R Z7445 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z502,Z4179,Z502,Z502⟩,⟨Z1345,(R Z5220 u22 22),Z1345,Z1345⟩,⟨Z2359,(R (R Z6839 u34 34) u98 98),Z2359,Z2359⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7688 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z689,Z4596,Z689,Z689⟩,⟨Z1513,Z5580,Z1513,Z1513⟩,⟨(R Z2483 u108 108),Z7022,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3267⟩,⟨⟨Z830,(R (R Z4783 u8 8) u72 72),Z830,Z830⟩,⟨Z1765,(R (R Z6062 u34 34) u98 98),Z1765,Z1765⟩,⟨(R u36 Z2666 36),(R (R Z7251 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R Z4826 u8 8) u72 72),Z924,Z924⟩,⟨(R u37 Z1881 37),(R (R (R Z6256 u34 34) u77 77) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2720 37),(R Z7312 u77 77),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z247,(R (R (R Z3991 u8 8) u22 22) u72 72),Z247,Z247⟩,⟨Z1140,(R Z5058 u22 22),Z1140,Z1140⟩,⟨(R Z2220 u108 108),(R Z6598 u128 128),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u88 Z2889 88),(R (R (R Z7491 u34 34) u85 85) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z560,Z4308,Z560,Z560⟩,⟨(R u91 Z1385 91),(R Z5432 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,Z6906,Z2403,Z2403⟩,⟨(R u121 Z3142 121),(R (R Z7744 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z726,Z4684,Z726,Z726⟩,⟨Z1548,Z5793,Z1548,Z1548⟩,⟨Z2578,Z7087,Z2578,Z2578⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z970 91),(R (R Z4856 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1934 101),Z6386,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2784,(R (R (R Z7360 u34 34) u77 77) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4039 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1200 u85 85),Z5126,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6722,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2936 121),Z7544,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4416,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1421 91),(R Z5475 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2433 u103 103),Z6938,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3181,(R (R Z7766 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R Z773 u77 77),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u91 Z1591 91),Z5850,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2627,Z7150,Z2627,Z2627⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u24 24),(R (R Z4888 u8 8) u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u36 Z2028 36),Z6498,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2808,(R (R Z7396 u77 77) u128 128),Z2808,Z2808⟩⟩,⟨⟨Z478,Z4140,Z478,Z478⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5184,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R Z2325 u77 77),Z6789,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2974 121),(R Z7597 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z677,Z4512,Z677,Z677⟩,⟨(R Z1495 u85 85),(R Z5505 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2449,(R (R Z6997 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3233,(R Z7811 u128 128),Z3233,Z3233⟩⟩,⟨⟨Z807,(R (R Z4764 u8 8) u72 72),Z807,Z807⟩,⟨(R u88 Z1643 88),(R (R Z5990 u34 34) u98 98),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2654,Z7198,Z2654,Z2654⟩,Z3472⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3868,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u88 Z1034 88),Z4990,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2150,(R (R Z6550 u34 34) u98 98),Z2150,Z2150⟩,⟨(R Z2856 u103 103),(R (R Z7450 u34 34) u98 98),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z508,Z4220,Z508,Z508⟩,⟨Z1353,(R Z5320 u22 22),Z1353,Z1353⟩,⟨Z2369,(R (R Z6844 u34 34) u98 98),Z2369,Z2369⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7693 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z709,Z4612,Z709,Z709⟩,⟨(R Z1524 u22 22),Z5637,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R Z2487 u108 108) u128 128),Z7032,(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,Z3271⟩,⟨⟨(R u65 Z872 65),(R (R Z4795 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6088,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2680,(R (R Z7255 u34 34) u98 98),Z2680,Z2680⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,(R (R Z4834 u8 8) u72 72),Z929,Z929⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6310 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7328 u77 77) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4004 u8 8) u72 72),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1160,Z5083,Z1160,Z1160⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6660,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2897,Z7513,Z2897,Z2897⟩⟩,⟨⟨(R u44 Z578 44),(R Z4324 u22 22),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1390 91),(R Z5442 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2409,Z6913,Z2409,Z2409⟩,⟨(R u121 Z3150 121),(R (R Z7754 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z733,Z4700,Z733,Z733⟩,⟨Z1552,Z5802,Z1552,Z1552⟩,⟨(R Z2588 u98 98),Z7126,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z979 91),(R (R Z4869 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1941 101),(R (R (R Z6410 u34 34) u85 85) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2792,(R Z7372 u77 77),Z2792,Z2792⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4052,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1232 88),Z5139,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u44 Z2242 44),(R (R Z6738 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2940 121),(R Z7565 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z621,Z4444,Z621,Z621⟩,⟨(R u91 Z1425 91),(R Z5481 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2437,(R (R Z6949 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3201,Z7774,Z3201,Z3201⟩⟩,⟨⟨Z777,(R (R Z4745 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1598 91),Z5857,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2641,Z7170,Z2641,Z2641⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,(R (R Z4892 u8 8) u72 72),Z1019,Z1019⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),Z6520,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨Z2829,(R (R (R Z7413 u34 34) u85 85) u98 98),Z2829,Z2829⟩⟩,⟨⟨Z484,Z4155,Z484,Z484⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5190,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2345,Z6798,Z2345,Z2345⟩,⟨(R u121 Z2978 121),(R Z7609 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z681,Z4528,Z681,Z681⟩,⟨Z1500,Z5521,Z1500,Z1500⟩,⟨(R u44 Z2453 44),Z7001,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3257,(R Z7836 u128 128),Z3257,Z3257⟩⟩,⟨⟨Z815,(R (R Z4771 u8 8) u72 72),Z815,Z815⟩,⟨(R Z1655 u128 128),Z5998,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2658,(R (R Z7205 u34 34) u98 98),Z2658,Z2658⟩,Z3493⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3882,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1063 u22 22),Z5022,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2166 u108 108),(R (R Z6557 u34 34) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2860,Z7463,Z2860,Z2860⟩⟩,⟨⟨(R u27 Z518 27),(R Z4256 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1357,(R Z5326 u22 22),Z1357,Z1357⟩,⟨Z2375,Z6848,Z2375,Z2375⟩,⟨Z3093,Z7701,Z3093,Z3093⟩⟩,⟨⟨Z713,Z4628,Z713,Z713⟩,⟨Z1535,Z5723,Z1535,Z1535⟩,⟨(R u121 Z2523 121),Z7047,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3275⟩,⟨⟨(R Z904 u22 22),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z6132 u34 34) u98 98),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2691,Z7279,Z2691,Z2691⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3598,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,(R (R (R Z4808 u8 8) u22 22) u72 72),Z910,Z910⟩,⟨(R u36 Z1828 36),(R Z6182 u85 85),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2699 u100 100),(R Z7296 u77 77),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z3976 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u88 Z1133 88),Z5032,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z2171 44),(R (R (R Z6566 u34 34) u98 98) u128 128),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2867,(R Z7478 u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z546 91),Z4286,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1378 91),Z5405,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,(R Z6873 u128 128),Z2380,Z2380⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7736 u34 34) u98 98),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z718 u77 77),Z4660,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1541,Z5737,Z1541,Z1541⟩,⟨Z2542,(R Z7062 u77 77),Z2542,Z2542⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R (R Z4843 u8 8) u72 72),Z934,Z934⟩,⟨(R u101 Z1898 101),Z6358,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2774 u38 38),(R Z7349 u77 77),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4022 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1180 88),(R Z5091 u22 22),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z2230 44),(R Z6688 u128 128),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2929 57),(R (R Z7527 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z596,(R Z4355 u22 22),Z596,Z596⟩,⟨(R u27 Z1396 27),(R Z5452 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,(R Z6924 u77 77),Z2418,Z2418⟩,⟨Z3172,(R (R Z7759 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z758,Z4720,Z758,Z758⟩,⟨(R u27 Z1570 27),Z5813,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2593 u98 98),(R (R Z7133 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R Z4876 u8 8) u72 72),Z993,Z993⟩,⟨(R u37 Z1969 37),(R Z6434 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2800,(R Z7385 u77 77),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1242 88),Z5163,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u37 Z2285 37),(R (R (R Z6769 u34 34) u77 77) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2945 121),(R (R (R Z7589 u34 34) u85 85) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z643,Z4468,Z643,Z643⟩,⟨(R u91 Z1430 91),(R Z5493 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2442 44),(R (R Z6982 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3206 u128 128),(R Z7795 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4752 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1622,Z5869,Z1622,Z1622⟩,⟨Z2647,(R (R (R Z7178 u34 34) u77 77) u98 98),Z2647,Z2647⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1027 88),(R (R Z4901 u8 8) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u121 Z2093 121),(R (R Z6536 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2837,Z7438,Z2837,Z2837⟩⟩,⟨⟨Z497,Z4172,Z497,Z497⟩,⟨Z1329,(R Z5216 u22 22),Z1329,Z1329⟩,⟨(R Z2354 u38 38),(R (R Z6829 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7624 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z686,Z4548,Z686,Z686⟩,⟨Z1507,Z5574,Z1507,Z1507⟩,⟨Z2470,Z7010,Z2470,Z2470⟩,⟨Z3263,(R Z7842 u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4780 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6050 u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u36 Z2663 36),Z7242,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z918,(R (R (R Z4812 u8 8) u22 22) u72 72),Z918,Z918⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6234 u77 77),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u37 Z2710 37),(R Z7303 u77 77),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z3984 u8 8) u72 72),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u88 Z1137 88),Z5043,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2214,Z6582,Z2214,Z2214⟩,⟨Z2876,Z7484,Z2876,Z2876⟩⟩,⟨⟨(R u91 Z555 91),Z4300,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1382 91),Z5414,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z6893,Z2389,Z2389⟩,⟨(R u121 Z3136 121),(R (R (R Z7740 u34 34) u98 98) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z722 u77 77),Z4672,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1545,Z5750,Z1545,Z1545⟩,⟨Z2568,Z7074,Z2568,Z2568⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),(R (R Z4852 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1903 101),Z6366,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7357 u34 34) u77 77) u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4032 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u88 Z1184 88),(R Z5100 u22 22),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6706 u128 128),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2933 121),Z7540,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z608,(R Z4368 u22 22),Z608,Z608⟩,⟨(R u27 Z1400 27),(R Z5462 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2429 u103 103),Z6935,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3177,(R (R Z7763 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨Z770,(R (R Z4733 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1585 91),Z5847,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2621,Z7140,Z2621,Z2621⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u24 24),(R (R Z4885 u8 8) u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1973 37),(R (R Z6494 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2804,(R Z7393 u77 77),Z2804,Z2804⟩⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5177,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u101 Z2310 101),Z6779,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),(R (R (R Z7594 u34 34) u85 85) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z674,Z4500,Z674,Z674⟩,⟨Z1469,(R Z5500 u22 22),Z1469,Z1469⟩,⟨(R u44 Z2446 44),(R (R Z6993 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3210 u128 128),Z7808,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4759 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u88 Z1634 88),Z5962,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2651,(R (R Z7192 u34 34) u98 98),Z2651,Z2651⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,(R Z4957 u22 22),Z1031,Z1031⟩,⟨Z2112,(R (R Z6540 u34 34) u98 98),Z2112,Z2112⟩,⟨Z2850,(R (R Z7447 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z504,Z4180,Z504,Z504⟩,⟨Z1347,(R Z5221 u22 22),Z1347,Z1347⟩,⟨Z2365,(R (R Z6840 u34 34) u98 98),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7689 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z690,Z4600,Z690,Z690⟩,⟨Z1516,Z5619,Z1516,Z1516⟩,⟨(R (R Z2484 u108 108) u128 128),Z7023,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3268⟩,⟨⟨(R u1 Z836 1),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u36 Z1773 36),(R (R Z6064 u34 34) u98 98),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2667 36),(R (R Z7252 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,(R (R Z4827 u8 8) u72 72),Z925,Z925⟩,⟨(R u37 Z1882 37),(R Z6276 u77 77),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2729 101),(R (R Z7321 u77 77) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1141,Z5061,Z1141,Z1141⟩,⟨(R Z2221 u108 108),Z6614,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2891,(R Z7493 u85 85),Z2891,Z2891⟩⟩,⟨⟨Z565,Z4312,Z565,Z565⟩,⟨(R u91 Z1387 91),(R Z5436 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,(R (R Z6907 u34 34) u98 98),Z2404,Z2404⟩,⟨(R u121 Z3143 121),(R (R Z7745 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z728,Z4688,Z728,Z728⟩,⟨Z1549,Z5796,Z1549,Z1549⟩,⟨Z2580,(R (R (R Z7097 u34 34) u85 85) u98 98),Z2580,Z2580⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3747,Z35,Z35⟩,⟨(R u91 Z971 91),(R (R Z4857 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1935 101),(R Z6398 u128 128),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2786,(R (R (R (R Z7361 u34 34) u77 77) u98 98) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z326,(R (R Z4040 u8 8) u72 72),Z326,Z326⟩,⟨(R u88 Z1228 88),Z5129,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6723,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2937 121),Z7554,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4424,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1422 91),(R Z5478 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2434 u103 103),Z6940,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3192,(R (R (R Z7767 u34 34) u98 98) u128 128),Z3192,Z3192⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z4739 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u91 Z1592 91),Z5851,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2630,(R Z7151 u128 128),Z2630,Z2630⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1015 u24 24),(R (R Z4889 u8 8) u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6510,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2813,(R (R Z7401 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z480,Z4144,Z480,Z480⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5187,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,Z6790,Z2329,Z2329⟩,⟨(R u121 Z2975 121),(R Z7601 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z678,Z4520,Z678,Z678⟩,⟨(R Z1496 u77 77),(R Z5506 u22 22),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2450,(R (R Z6998 u34 34) u98 98),Z2450,Z2450⟩,⟨Z3234,Z7815,Z3234,Z3234⟩⟩,⟨⟨Z809,(R (R Z4765 u8 8) u72 72),Z809,Z809⟩,⟨Z1644,(R (R Z5992 u34 34) u98 98),Z1644,Z1644⟩,⟨(R u36 Z2655 36),Z7199,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3475⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3873,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1035,Z5001,Z1035,Z1035⟩,⟨Z2162,(R (R Z6552 u34 34) u98 98),Z2162,Z2162⟩,⟨(R Z2857 u103 103),(R (R Z7451 u34 34) u98 98),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z509,Z4240,Z509,Z509⟩,⟨Z1354,(R Z5321 u22 22),Z1354,Z1354⟩,⟨Z2371,(R (R Z6845 u34 34) u98 98),Z2371,Z2371⟩,⟨Z3052,(R (R Z7694 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z710,Z4616,Z710,Z710⟩,⟨(R Z1526 u22 22),Z5649,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u57 Z2490 57),(R Z7033 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3272⟩,⟨⟨(R Z878 u85 85),(R (R Z4796 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6129 u34 34) u98 98),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2682,(R (R (R Z7256 u34 34) u98 98) u128 128),Z2682,Z2682⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,(R (R Z4835 u8 8) u72 72),Z930,Z930⟩,⟨(R u101 Z1890 101),(R (R Z6311 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2740 101),(R (R Z7330 u77 77) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z290,(R (R Z4007 u8 8) u72 72),Z290,Z290⟩,⟨Z1162,Z5085,Z1162,Z1162⟩,⟨(R u44 Z2226 44),Z6662,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u88 Z2898 88),(R (R Z7522 u34 34) u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4328 u22 22),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1391 91),(R Z5443 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2411,(R Z6917 u77 77),Z2411,Z2411⟩,⟨Z3155,(R (R Z7755 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z737,Z4704,Z737,Z737⟩,⟨(R u27 Z1554 27),Z5803,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2589,(R (R Z7128 u34 34) u98 98),Z2589,Z2589⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),(R (R Z4871 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),(R (R (R Z6411 u34 34) u85 85) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2794,(R Z7374 u77 77),Z2794,Z2794⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4080,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1234 88),Z5158,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6754 u34 34) u98 98),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2941 121),(R (R (R Z7578 u34 34) u85 85) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z628,Z4452,Z628,Z628⟩,⟨(R u91 Z1426 91),(R Z5487 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,Z6951,Z2438,Z2438⟩,⟨Z3202,Z7783,Z3202,Z3202⟩⟩,⟨⟨Z781,(R (R Z4747 u8 8) u72 72),Z781,Z781⟩,⟨Z1603,Z5858,Z1603,Z1603⟩,⟨Z2642,(R Z7171 u128 128),Z2642,Z2642⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1021 88),(R (R Z4894 u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R (R Z2060 u72 72) u100 100) u103 103),Z6526,(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R (R Z2060 u72 72) u100 100) u103 103)⟩,⟨Z2830,(R Z7419 u85 85),Z2830,Z2830⟩⟩,⟨⟨Z485,Z4156,Z485,Z485⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5192,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2348,(R (R (R Z6808 u34 34) u85 85) u98 98),Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R Z7610 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z682,Z4532,Z682,Z682⟩,⟨Z1501,Z5525,Z1501,Z1501⟩,⟨(R u44 Z2454 44),Z7003,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3258 u128 128),Z7837,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z816,(R (R Z4772 u8 8) u72 72),Z816,Z816⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u36 Z2659 36),Z7207,(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3883,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1065 u22 22),Z5023,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6558 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2861,(R Z7467 u128 128),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z524 27),Z4272,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1358,Z5334,Z1358,Z1358⟩,⟨Z2376,Z6857,Z2376,Z2376⟩,⟨(R (R Z3099 u108 108) u128 128),Z7719,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z714,Z4636,Z714,Z714⟩,⟨Z1537,Z5724,Z1537,Z1537⟩,⟨(R u121 Z2525 121),Z7050,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3276⟩,⟨⟨(R Z905 u22 22),(R (R (R Z4802 u8 8) u22 22) u72 72),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u36 Z1824 36),Z6146,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2695,Z7284,Z2695,Z2695⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33227 ok33227)
