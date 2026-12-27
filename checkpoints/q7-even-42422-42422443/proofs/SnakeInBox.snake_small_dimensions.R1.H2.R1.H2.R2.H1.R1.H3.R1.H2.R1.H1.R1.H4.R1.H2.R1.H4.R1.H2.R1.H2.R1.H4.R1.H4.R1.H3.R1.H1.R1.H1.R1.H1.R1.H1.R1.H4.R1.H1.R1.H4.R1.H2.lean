import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s34353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034785) (lf 1044942872669454404) (lf 57349)) (node (lf 35736342749209) (lf 1135014320964337722) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862567473) (lf 16577331248) (lf 70922862567473) (lf 70922862567473)) (node (lf 134706081079493) (lf 107761669537806) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 756688309476966532) (lf 3211569) (lf 130856648556636) (lf 756688309476966532)) (node (lf 10920940896786848227366) (lf 117658348077086) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7047094281) (lf 1071978769118249054) (lf 7047094281) (lf 7047094281)) (node (lf 1639378441399517284) (lf 1153002877057892372) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7822230220957885309060) (lf 3309935) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 7822203199355556839452) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653250196) (lf 140746616209416) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1859795) (lf 8560280126788628873242) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521685) (lf 711652313336627224) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124059) (lf 1112510063367127048) (lf 4094124059) (lf 4094124059)) (node (lf 105784551419033653416149022) (lf 107761535320076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 8560172052492199690288) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1138823) (lf 9482770506747171569856) (lf 8781713136357328388164) (lf 1138823)) (node (lf 106113677893785) (lf 1117009268907638868) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557105825) (lf 13154803780) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394278) (lf 1071934784022380558) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 3375425) (lf 8781713149551467921500) (lf 1171471)) (node (lf 15637749897) (lf 102266661453876) (lf 15637749897) (lf 15637749897)) (node (lf 1925259) (lf 666607517010395144) (lf 1925259) (lf 1925259)) (node (lf 131407411994799) (lf 7231844337501482516506) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619768329) (lf 3187075) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058197) (lf 8265096193911231774748) (lf 12685058197) (lf 12685058197)) (node (lf 6241869851) (lf 6493920523659648335884) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 7231970441589584003104) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506572230797) (lf 1008913529384468508) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 1112485874513608718) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 1062926485121794060) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 120958090969136) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630683653) (lf 3326221) (lf 8707854103567829532742) (lf 4630683653)) (node (lf 12148088995) (lf 1135043458626453624) (lf 12148088995) (lf 12148088995)) (node (lf 811075) (lf 1112519963132674118) (lf 811075) (lf 811075)) (node (lf 7047258153) (lf 693635711844433940) (lf 7047258153) (lf 7047258153))) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (node (lf 15906250893) (lf 138552693194836) (lf 15906250893) (lf 15906250893)) (node (lf 7449862223) (lf 8117360100739585015816) (lf 7449862223) (lf 7449862223)) (node (lf 8657952817) (lf 8707655920994969059354) (lf 8657952817) (lf 8657952817))) (node (node (lf 828750302635278472) (lf 10470121500) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466519) (lf 9372062967922403770396) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 8191048000041778364428) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023655) (lf 10738073632) (lf 2023655) (lf 2023655))) (node (node (lf 8117414157133615890572) (lf 1116979578335592478) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557138589) (lf 9933086740) (lf 106115557138589) (lf 106115557138589)) (node (lf 140752589668572) (lf 8781695091172493295628) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634616894) (lf 7305793462074738245692) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3244315) (lf 1044956066809086032) (lf 4764852231)) (node (lf 3154452519) (lf 95667980976156) (lf 3154452519) (lf 3154452519)) (node (lf 6912925767) (lf 14898937907) (lf 6912925767) (lf 6912925767)) (node (lf 136355080077480) (lf 8781442893991406600212) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403384938639) (lf 8412417942723020161048) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 108860778528776) (lf 64327135043605) (lf 64327135043605)) (node (lf 958547) (lf 108861986488346) (lf 958547) (lf 958547))) (node (node (lf 8043618172539944263818) (lf 14228676692) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 9298167925027583557696) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218701) (lf 7305703363693911605260) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523849851) (lf 8781641058972081029152) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365609119) (lf 1135014320159031342) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 990890334647713818) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418583777378) (lf 87970459942926) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023841401) (lf 140750105870396) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 155655) (lf 141304359002361) (lf 120959433146436) (lf 155655)) (node (lf 53330676293661) (lf 1008911878976176192) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268288241696) (lf 882808893070671932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9003074085041039229124) (lf 108861181181966) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 92369178402950) (lf 3473717) (lf 130856782774366) (lf 92369178402950)) (node (lf 10920940896786848227336) (lf 139648580960286) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 745539) (lf 1153057310265835630) (lf 745539) (lf 745539)) (node (lf 15906676941) (lf 129752305074196) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893331) (lf 3391859) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 7084360458003596869660) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 9445804897225986129928) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 8707908122574102265882) (lf 2007157) (lf 2007157))) (node (node (lf 33537050976269) (lf 1008913529116033048) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528610971) (lf 806229005090111500) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862871) (lf 891789697402585100) (lf 140202833862871) (lf 140202833862871)) (node (lf 68726792364093) (lf 108863462883376) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204363) (lf 3162371) (lf 999907975236288582) (lf 1204363)) (node (lf 864779649745649816) (lf 1144031966183538774) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 1044942877702815812) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 127552879132686) (lf 1908841) (lf 1908841))) (node (node (lf 1216014782356905990) (lf 3547567) (lf 8781713156148537688168) (lf 1216014782356905990)) (node (lf 128105521160329) (lf 105565599039546) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758931085) (lf 693629114774667272) (lf 13758931085) (lf 13758931085)) (node (lf 131407344877742) (lf 8117288053041151606810) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516153) (lf 9371900838335818137628) (lf 516153) (lf 516153)) (node (lf 8255135771) (lf 81373255860236) (lf 8255135771) (lf 8255135771)) (node (lf 16980549845) (lf 8560136014899087638560) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682645) (lf 1135014318951071772) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570810909) (lf 9529876494) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329633) (lf 122055186694156) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527069) (lf 130853695766576) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 8707908146763358076998) (lf 13221568645)) (node (lf 15369412771) (lf 1144052856904466556) (lf 15369412771) (lf 15369412771)) (node (lf 1859779) (lf 2023504) (lf 1859779) (lf 1859779)) (node (lf 991337) (lf 7231844334202947633172) (lf 991337) (lf 991337))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129754989985932) (lf 136354475212896) (lf 129754989985932) (lf 129754989985932)) (node (lf 794705) (lf 7305757404690416893960) (lf 794705) (lf 794705)) (node (lf 7315726385) (lf 8117414153830718210074) (lf 7315726385) (lf 7315726385))) (node (node (lf 50031738724379) (lf 13087522846) (lf 50031738724379) (lf 50031738724379)) (node (lf 1368215) (lf 7822257249148155150376) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 6493974566855176880140) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 13872528070710259515448) (lf 1062937480238071840) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52229017165839) (lf 1144021518340046878) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472861) (lf 882803943590625306) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589652128) (lf 81373390077966) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358887647) (lf 8781532987974186729532) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355786375) (lf 3178785) (lf 1044957166320730192) (lf 13355786375)) (node (lf 11745435815) (lf 116558702215196) (lf 11745435815) (lf 11745435815)) (node (lf 117661100425350) (lf 15839158380) (lf 117661100425350) (lf 117661100425350)) (node (lf 8255299691) (lf 8560136008302017871892) (lf 8255299691) (lf 8255299691))) (node (node (lf 117110136283283) (lf 3391845) (lf 117110136283283) (lf 117110136283283)) (node (lf 1071953480082833550) (lf 7895918118056491204636) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330785989) (lf 9127460872) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 990876586591518746) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236565) (lf 15033983072) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 9372081002112122585152) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344076) (lf 8191147079233580695564) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114833147) (lf 8781695102167609573408) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076303) (lf 954870335466537012) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 1071955127940530202) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132963) (lf 792711605111881742) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658083961) (lf 8781695117560772362300) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 548883) (lf 141304358969537) (lf 130855037943876) (lf 548883)) (node (lf 10625756967207516225564) (lf 1116998270033264704) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421873) (lf 12617932860) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 8707754993589701623822) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1269899) (lf 3424567) (lf 140753058660456) (lf 1269899)) (node (lf 97318121824393) (lf 123156577386536) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679555) (lf 76974940848136) (lf 1679555) (lf 1679555)) (node (lf 8523735147) (lf 8560280123490093989908) (lf 8523735147) (lf 8523735147))) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 8264979100320919928860) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 639588118269378572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 6936768493214165762080) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521223397525) (lf 878288799225069596) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126003273486450842) (lf 1112492471449255948) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579551) (lf 8560181039900245147660) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 8707755012281399296048) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1153030364848586822) (lf 1597587)) (node (lf 1008911880453079192) (lf 1144037463741677664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545776) (lf 108863664291910) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032807) (lf 8707854072781503954958) (lf 8121032807) (lf 8121032807))) (node (node (lf 95667109314694) (lf 3342661) (lf 95667109314694) (lf 95667109314694)) (node (lf 163834346455074) (lf 136351925076026) (lf 163834346455074) (lf 163834346455074)) (node (lf 1062970472097415308) (lf 7305631303900850290696) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449976937) (lf 8781370839695903424538) (lf 7449976937) (lf 7449976937))) (node (node (lf 88520954912905) (lf 3383707) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123072213014) (lf 9150593952646429409308) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 5903651734897633214476) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 107762877497376) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386137229) (lf 810734803673841694) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559227) (lf 1112510063769780238) (lf 12953559227) (lf 12953559227)) (node (lf 70925010214945) (lf 140746884644876) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513900345131228) (lf 8781641067768174051376) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1220741) (lf 3227925) (lf 9445804931310846591046) (lf 1220741)) (node (lf 12148088965) (lf 102264782405656) (lf 12148088965) (lf 12148088965)) (node (lf 125908377247941) (lf 127555362160720) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 8117288049742616723476) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801155093) (lf 3244381) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026184060943) (lf 136354743648356) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 882780299124572168) (lf 14295916691) (lf 14295916691)) (node (lf 8657903697) (lf 7305793443383040573466) (lf 8657903697) (lf 8657903697))) (node (node (lf 10404369013426501156891) (lf 13087653934) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515577) (lf 8265006135112823734324) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 87970325725196) (lf 123709890978005) (lf 123709890978005)) (node (lf 136905641238713) (lf 122056528871456) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521357615255) (lf 878307491728326696) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091037) (lf 891811142845382682) (lf 16980091037) (lf 16980091037)) (node (lf 15504007331) (lf 6493947546356924235790) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824383) (lf 8560181066288524214332) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 1071984262045827152) (lf 13355901063)) (node (lf 15503515811) (lf 126454307012636) (lf 15503515811) (lf 15503515811)) (node (lf 7047012421) (lf 16577839214) (lf 7047012421) (lf 7047012421)) (node (lf 16846266603) (lf 8707745989688981749780) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108257235077) (lf 3359079) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450033) (lf 9371657643955939688476) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1062924286098538504) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007251) (lf 1153006175592775706) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 16644137080) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 846775145363636232) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 7231970430594467725324) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816747) (lf 103365904662576) (lf 17114816747) (lf 17114816747))) (node (node (lf 7010483411371519295630) (lf 1144021519816441908) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 135800424103968) (lf 12819325087) (lf 12819325087)) (node (lf 15906676963) (lf 8560081961807954444302) (lf 15906676963) (lf 15906676963)) (node (lf 8658083905) (lf 8191246189211708604484) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 1138821) (lf 141304224555201) (lf 8781650085962545086532) (lf 1138821)) (node (lf 123705863954589) (lf 1144019867797536832) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744801) (lf 1112516663926652988) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608413863) (lf 990869989521752078) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 17985404941) (lf 3178813) (lf 8560289170271767347292) (lf 17985404941)) (node (lf 11879653513) (lf 102266258800686) (lf 11879653513) (lf 11879653513)) (node (lf 1794243) (lf 639585919246123016) (lf 1794243) (lf 1794243)) (node (lf 8523735119) (lf 8781650059574266019860) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429642887) (lf 3449251) (lf 14429642887) (lf 14429642887)) (node (lf 11363716797751741530132) (lf 9371783744745506291740) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1794139) (lf 8707502790911056789516) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 8117360113933724549152) (lf 7852564565) (lf 7852564565))) (node (node (lf 86322065875085) (lf 878307490923020316) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 12013633548) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144037465621446814) (lf 9395896332) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139105067180221) (lf 999895880608383024) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 129755660517446) (lf 1409359877)) (node (lf 811043) (lf 1144039662764933220) (lf 811043) (lf 811043)) (node (lf 9445602263833815416992) (lf 999907980940656710) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500754985) (lf 8781713106670514438158) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 1450125) (lf 136352327729216) (lf 1450125) (lf 1450125)) (node (lf 5436465167) (lf 8707583853505326350344) (lf 5436465167) (lf 5436465167)) (node (lf 8657952873) (lf 96767358402586) (lf 8657952873) (lf 8657952873))) (node (node (lf 6789122479188201341064) (lf 1138755) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515671) (lf 9298185919634883772444) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 7305604284502109274124) (lf 14698569883) (lf 14698569883)) (node (lf 974951) (lf 8707745996286051516448) (lf 974951) (lf 974951))) (node (node (lf 8117288054694580748428) (lf 954870333990141982) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021045) (lf 1112496870032703508) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490653) (lf 9445723834631716569100) (lf 141302345490653) (lf 141302345490653)) (node (lf 9335178535360133824700) (lf 8707908134668730171440) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 15838576720) (lf 1006706695)) (node (lf 1876149) (lf 126454038577176) (lf 1876149) (lf 1876149)) (node (lf 1026937276495052932) (lf 130853897093200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355080093924) (lf 792714903646765076) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 83418980840616371656237074) (lf 3162463) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221927) (lf 139654620758136) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 8707745983091911983112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380159482921549904) (lf 8560172040397571784730) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 120407194837147) (lf 13087752250) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 8486457139288823463994) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 8707583855704349605900) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315284664) (lf 140748226822176) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357582479) (lf 1135014319756378152) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592303) (lf 10335182874) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 8117261024846317568014) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099733975230) (lf 122058407919676) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2751668233) (lf 3260715) (lf 1153052355081388112) (lf 2751668233)) (node (lf 8486285992611741450374) (lf 92369580261406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047012361) (lf 1112516666074136668) (lf 7047012361) (lf 7047012361)) (node (lf 1941613) (lf 9932767252) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3244397) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362477609) (lf 8412471988117571960860) (lf 4362477609) (lf 4362477609)) (node (lf 990909030104334484) (lf 122054918258696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023603) (lf 129752707727386) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069837) (lf 17046790270) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 98415418146824) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 8560136003903971360780) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846119099) (lf 882802289357127728) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843072142) (lf 954870335869190202) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 1112492473865175088) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 8117414147233648443406) (lf 15906709733) (lf 15906709733)) (node (lf 70926889590849) (lf 9445624786226239815748) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 155653) (lf 8658034753) (lf 1062957271447371844) (lf 155653)) (node (lf 53328528793625) (lf 1144021520219095098) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862567457) (lf 1112510066051481648) (lf 70922862567457) (lf 70922862567457)) (node (lf 16443613413) (lf 8560172033800502018062) (lf 16443613413) (lf 16443613413))) (node (node (lf 83572078723204) (lf 3375413) (lf 140752253354076) (lf 83572078723204)) (node (lf 10920940892388331929608) (lf 123155906297886) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1477237857751449668) (lf 1112519964743286878) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 15906726117) (lf 120956211920916) (lf 15906726117) (lf 15906726117))) (node (node (lf 2080579607) (lf 3441009) (lf 2080579607) (lf 2080579607)) (node (lf 12953460905) (lf 8264925057125391384604) (lf 12953460905) (lf 12953460905)) (node (lf 1761367) (lf 8560280116893024223240) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8707854079378573721626) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477261) (lf 878294296514854936) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 1044933528968298504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 8117450174931155845132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 8707746005082144538672) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1204359) (lf 1157564759124213952) (lf 9445804930211334963268) (lf 1204359)) (node (lf 123705863938201) (lf 1135023667417153620) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197728433) (lf 16577495108) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076843046387410583718) (lf 1152999578523009038) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 25840603750407) (lf 3408193) (lf 8707908159957497610334) (lf 25840603750407)) (node (lf 101716705222793) (lf 105565196386356) (lf 101716705222793) (lf 101716705222793)) (node (lf 1053962173263921290) (lf 81372987424776) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 140203773485231) (lf 7305631313796454940698) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143619751945) (lf 3219847) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702859460757) (lf 8412670146501176623132) (lf 134702859460757) (lf 134702859460757)) (node (lf 8255168603) (lf 6936642381429482881036) (lf 8255168603) (lf 8255168603)) (node (lf 16712114389) (lf 103364830920736) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730843) (lf 1026927927893983260) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 891811142040076302) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051105) (lf 1071933684510752780) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 122057602613296) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9463472261) (lf 3162383) (lf 8781641079862801956934) (lf 9463472261)) (node (lf 15369314467) (lf 1144050654123114616) (lf 15369314467) (lf 15369314467)) (node (lf 1614019) (lf 655411) (lf 1614019) (lf 1614019)) (node (lf 8121032805) (lf 84672327663636) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (node (lf 1548429) (lf 123159664394326) (lf 1548429) (lf 1548429)) (node (lf 6375989263) (lf 8560081958509419560968) (lf 6375989263) (lf 6375989263)) (node (lf 7449747505) (lf 7231970438291049119770) (lf 7449747505) (lf 7449747505))) (node (node (lf 828750302635262088) (lf 10469531676) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564839) (lf 9372080982320913285148) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 8559982881516640485388) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023639) (lf 990879885126402080) (lf 2023639) (lf 2023639))) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 999897533499818004) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709958095008) (lf 5682263785514463297550) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711701987074490430) (lf 107764756545596) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 9597689991) (lf 3277083) (lf 1062970465587003472) (lf 9597689991)) (node (lf 6912548903) (lf 98966515908636) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768159698950) (lf 16577708126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 7231970434992514236436) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 3490145) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458745999) (lf 9371648634557661675544) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509879364) (lf 8117459179931387346952) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007715) (lf 8560181047596826542106) (lf 1007715) (lf 1007715))) (node (node (lf 8043618171440365453450) (lf 14362435670) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 9371954901322555981888) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 792710505600253964) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 9445723845626832846880) (lf 8389615675) (lf 8389615675))) (node (node (lf 87421577519247) (lf 1144021519413788718) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 1112510064575086618) (lf 4228243487) (lf 4228243487)) (node (lf 13134568226422340206660) (lf 6936768483318561112078) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 8658083965) (lf 8560280145480326545468) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 286727) (lf 141304359002337) (lf 122058944790596) (lf 286727)) (node (lf 53330676293657) (lf 1008913531800387648) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288176160) (lf 1112496872717058108) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 8117459183229922230286) (lf 1892455) (lf 1892455))) (node (node (lf 92369178402948) (lf 3522869) (lf 140752387571806) (lf 92369178402948)) (node (lf 11879653543) (lf 95668786282536) (lf 11879653543) (lf 11879653543)) (node (lf 876611) (lf 5903588682303826657288) (lf 876611) (lf 876611)) (node (lf 16980484301) (lf 130851816718356) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671562903) (lf 3424627) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 9150395794262824747036) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 5903597691702104670220) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 8781695098869074690074) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237020685) (lf 1116999920173121560) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295844221082) (lf 1112473779751305228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025162911) (lf 108861046964236) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658419804) (lf 8117459201921619902512) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335435) (lf 3252619) (lf 1044943972181082182) (lf 1335435)) (node (lf 1008894837821505688) (lf 1117015862219309152) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695649) (lf 1062957276212330564) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274597) (lf 129751902421006) (lf 7047274597) (lf 7047274597))) (node (node (lf 1216014783430647814) (lf 3195205) (lf 9445804950002544263272) (lf 1216014783430647814)) (node (lf 8560118009301034123400) (lf 116560715481146) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906611405) (lf 84671522357256) (lf 15906611405) (lf 15906611405)) (node (lf 139654017663150) (lf 8191075029336124031002) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 88520954929301) (lf 3441021) (lf 88520954929301) (lf 88520954929301)) (node (lf 466983) (lf 8265105201110486532124) (lf 466983) (lf 466983)) (node (lf 14967087323) (lf 8117234002149041668108) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 8707709967489032486944) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914654638221) (lf 1144021518205829148) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900736126696767516) (lf 12013649934) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010313297) (lf 127552744914956) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527037) (lf 140749300564016) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000375941) (lf 3326223) (lf 9445777909713082318918) (lf 10000375941)) (node (lf 1482921) (lf 85772107743256) (lf 1482921) (lf 1482921)) (node (lf 1613893) (lf 120958292295760) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 7305631310497920057364) (lf 8121032745) (lf 8121032745))) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 103363220307976) (lf 5839167571) (lf 5839167571)) (node (lf 8657936465) (lf 8560136011600552755226) (lf 8657936465) (lf 8657936465))) (node (node (lf 32437673615379) (lf 11275427880) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023591) (lf 9150611973642008690728) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 6936696424625011425292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 13872496543863466164280) (lf 1071944679627030560) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52228882915343) (lf 878297596123529256) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685058205) (lf 882790197346467866) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 8117234003248553295886) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 9445615774628938547260) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134610055) (lf 3211553) (lf 1071978764487606352) (lf 10134610055)) (node (lf 11342766215) (lf 117658213859356) (lf 11342766215) (lf 11342766215)) (node (lf 126457193447558) (lf 16577822828) (lf 126457193447558) (lf 126457193447558)) (node (lf 909419) (lf 882786896194338836) (lf 909419) (lf 909419))) (node (node (lf 99516339658901) (lf 3424613) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071961176731410574) (lf 8264852999531353325596) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785941) (lf 990866690986868744) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 999883785980477466) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236557) (lf 15301959780) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 9298276029010826690656) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 8560081960708442816524) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599019) (lf 9445777888822361391136) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592731) (lf 1008913530995081268) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575583) (lf 1112519960179884058) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425541) (lf 96766553096206) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808609) (lf 891820483728162884) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 548899) (lf 141304358772929) (lf 140750642741316) (lf 548899)) (node (lf 10625756967207516209176) (lf 1116999922857476160) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691421857) (lf 12617441340) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643271) (lf 8781541969884674048014) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 3359035) (lf 130857722298476) (lf 1155085)) (node (lf 128104984289447) (lf 136350717116456) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794253) (lf 5903597689503081414664) (lf 1794253) (lf 1794253)) (node (lf 7449960495) (lf 8707854076080038838292) (lf 7449960495) (lf 7449960495))) (node (node (lf 14429642899) (lf 3375481) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 8412553052910864777244) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 78074720927756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566565) (lf 7231916398394055458848) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521223397517) (lf 878294296783290396) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 1112496869495832588) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144037465621479638) (lf 8707754992490189996044) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768221) (lf 8781541988576371720240) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597603) (lf 3383707) (lf 120959567364166) (lf 1597603)) (node (lf 1008911880453062808) (lf 1035953271707844708) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595545760) (lf 135802974240838) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 860263) (lf 8781650056275731136526) (lf 860263) (lf 860263))) (node (node (lf 95668115988618) (lf 3162439) (lf 95668115988618) (lf 95668115988618)) (node (lf 163834346553390) (lf 138550948364346) (lf 163834346553390) (lf 163834346553390)) (node (lf 5436465223) (lf 720650712538939400) (lf 5436465223) (lf 5436465223)) (node (lf 8657952877) (lf 6936768489915630878746) (lf 8657952877) (lf 8657952877))) (node (node (lf 101715631349909) (lf 3408255) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515699) (lf 9298167905236374257692) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 6493947545257412608012) (lf 14967070931) (lf 14967070931)) (node (lf 9298276040562678857908) (lf 8117450185926272122912) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572181645) (lf 878300893987373086) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 1044933529370951694) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450695248) (lf 8191345237617185357836) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513900345131196) (lf 8560289146082511536176) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 14764703824) (lf 13221666949)) (node (lf 15369412777) (lf 116558433779736) (lf 15369412777) (lf 15369412777)) (node (lf 1026937276964839618) (lf 135805256138832) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608659625) (lf 8560009907512451268628) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 46732801187861) (lf 3277149) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154436111) (lf 138553766936676) (lf 3154436111) (lf 3154436111)) (node (lf 14698602707) (lf 107761266884616) (lf 14698602707) (lf 14698602707)) (node (lf 8657903665) (lf 882790194729222170) (lf 8657903665) (lf 8657903665))) (node (node (lf 10404369013426366930962) (lf 12080734260) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543157) (lf 9298167918430513791028) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 8117288045344570212364) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185273) (lf 127554087092256) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615247) (lf 954870334661230632) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697948) (lf 1112497969947000858) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772442787) (lf 7305604285601620901902) (lf 15772442787) (lf 15772442787)) (node (lf 140203773386943) (lf 8707755018878469062716) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 1153049056546455632) (lf 13356032135)) (node (lf 11745419399) (lf 136349911810076) (lf 11745419399) (lf 11745419399)) (node (lf 4765294601) (lf 17180917811) (lf 4765294601) (lf 4765294601)) (node (lf 16040943843) (lf 8781532965983954173972) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 6862945485923151052828) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 1071931485487497224) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007219) (lf 120956614574106) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025429) (lf 16644595832) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711688377) (lf 882803942382665736) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976408625308) (lf 7305757406889440149516) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816731) (lf 8117414165925346115632) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191075032088930599054) (lf 864793392365174842) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 10737836064) (lf 17114325179) (lf 17114325179)) (node (lf 15369789637) (lf 8707655914397899292686) (lf 15369789637) (lf 15369789637)) (node (lf 70927023611969) (lf 8560181070686570725444) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1204357) (lf 141303956119745) (lf 8707908145663846449220) (lf 1204357)) (node (lf 106113677910169) (lf 1144021520621748288) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171377) (lf 891820490371940420) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 999877188910710798) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 147336437276676) (lf 3195197) (lf 9445732885811436437596) (lf 147336437276676)) (node (lf 15637815465) (lf 105564793733166) (lf 15637815465) (lf 15637815465)) (node (lf 1925315) (lf 78074452492296) (lf 1925315) (lf 1925315)) (node (lf 8523735087) (lf 8707908119275567382548) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 8265006121918684200988) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376104027) (lf 8781289767206029213708) (lf 6376104027) (lf 6376104027)) (node (lf 7852564533) (lf 8191147090228696973344) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386186389) (lf 954870333855924252) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311931) (lf 9396215820) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144036915530088606) (lf 990868890010124300) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067049149) (lf 1044931877553176624) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 130855172161606) (lf 4630585349)) (node (lf 1368227) (lf 1117019164512288870) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1112516664597741638) (lf 565315) (lf 565315)) (node (lf 7047274537) (lf 6936669407425293664276) (lf 7047274537) (lf 7047274537))) (node (node (lf 1812127763) (lf 3195211) (lf 1812127763) (lf 1812127763)) (node (lf 1941681) (lf 138551351017536) (lf 1941681) (lf 1941681)) (node (lf 6375989319) (lf 8781370829800298774536) (lf 6375989319) (lf 6375989319)) (node (lf 7449944145) (lf 8117360110635189665818) (lf 7449944145) (lf 7449944145))) (node (node (lf 720660063086346376) (lf 85771235647516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2023609) (lf 9371972895929856196636) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 693631313797922828) (lf 16846119067) (lf 16846119067)) (node (lf 974935) (lf 8781532972581023940640) (lf 974935) (lf 974935))) (node (node (lf 8117414157133615939732) (lf 1008893187278503966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 891811142442729492) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212065) (lf 8560289126291302236172) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872510601273245884) (lf 8781695110963702595632) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764803079) (lf 3522841) (lf 15972810832) (lf 4764803079)) (node (lf 1876101) (lf 138548666662936) (lf 1876101) (lf 1876101)) (node (lf 8412670172895966150788) (lf 135805658841168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020816129425576) (lf 96766955749396) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980840616371454885892) (lf 3211615) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015240155279) (lf 139654889193596) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 8781532959386884407304) (lf 1744981) (lf 1744981)) (node (lf 13577380159482921549872) (lf 8781532969282489057306) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 120407060603027) (lf 12886040640) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362543145) (lf 9150539925943575281722) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928845) (lf 8781370831999322030092) (lf 123709890928845) (lf 123709890928845)) (node (lf 1121531563521933496) (lf 8191345248612301635616) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606352326807) (lf 1144021519011135528) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592287) (lf 12013748250) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971973) (lf 6493974567954688507918) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881518900173848766) (lf 127555966140476) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740061028098481635332) (lf 3309867) (lf 122060555403356) (lf 9740061028098481635332)) (node (lf 1384489) (lf 95668115193886) (lf 1384489) (lf 1384489)) (node (lf 7047094341) (lf 1112518865097424988) (lf 7047094341) (lf 7047094341)) (node (lf 8389501035) (lf 990873288056635412) (lf 8389501035) (lf 8389501035))) (node (node (lf 7822230220957885309074) (lf 3309933) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369129474381430824) (lf 8486258964412544385052) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098999269653364884) (lf 127552476479496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056419) (lf 130852219371546) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 17047249022) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 135798813491208) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 8781496932788888633356) (lf 69825498701855) (lf 69825498701855)) (node (lf 9372081034554964132026) (lf 107763951239216) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140077751713934) (lf 1116994971498381370) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588751483038) (lf 882803945067020336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134705812644037) (lf 8560136005003482988558) (lf 134705812644037) (lf 134705812644037)) (node (lf 8658067553) (lf 13153992772) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 286725) (lf 70926620958785) (lf 1071964470836330564) (lf 286725)) (node (lf 53330676293663) (lf 954870336271843392) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862469153) (lf 1112511165563125808) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906676933) (lf 8781532962685419290638) (lf 15906676933) (lf 15906676933))) (node (node (lf 92368171745412) (lf 3391797) (lf 127558247841886) (lf 92368171745412)) (node (lf 10920940896786378440712) (lf 136350046027806) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 745551) (lf 1112519965414375528) (lf 745551) (lf 745551)) (node (lf 16980484331) (lf 122055723565076) (lf 16980484331) (lf 16980484331))) (node (node (lf 5838675991) (lf 3457393) (lf 5838675991) (lf 5838675991)) (node (lf 105564995961000) (lf 9297942725255005323292) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104422856248672278) (lf 8560289124092278980616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1728691) (lf 8781641055673546145818) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521677) (lf 878300893584719896) (lf 51129505521677) (lf 51129505521677)) (node (lf 105016045559963) (lf 1112516660436992008) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 8560172032700990390284) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889361469) (lf 8781532981377116962864) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1335431) (lf 1157564758855778496) (lf 13288210502) (lf 1335431)) (node (lf 123708011454621) (lf 1144030866671910996) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728417) (lf 1112510067393658948) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870068535266164902) (lf 120955809267726) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863536647) (lf 3440961) (lf 8781695136252470034526) (lf 43433863536647)) (node (lf 128105521225897) (lf 123157382692916) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832738501) (lf 8559955857719852957704) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 720660608143589402) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31338296188949) (lf 3375485) (lf 31338296188949) (lf 31338296188949)) (node (lf 16443154581) (lf 9150539909450900865052) (lf 16443154581) (lf 16443154581)) (node (lf 6376087579) (lf 7231790286609372577804) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 8117414157129253093408) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521223348365) (lf 1116978478823964700) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 98415820800014) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 1152998479011381260) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653501) (lf 127555160834096) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3211535) (lf 8560289158177139441734) (lf 10000343173)) (node (lf 1482915) (lf 1144050657881211000) (lf 1482915) (lf 1482915)) (node (lf 1630403) (lf 1466448) (lf 1630403) (lf 1630403)) (node (lf 66527500738601) (lf 8117261028144852451348) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (node (lf 1941693) (lf 139652339056726) (lf 1941693) (lf 1941693)) (node (lf 7449731087) (lf 8781442887394336833544) (lf 7449731087) (lf 7449731087)) (node (lf 8657936489) (lf 7305757414586021543962) (lf 8657936489) (lf 8657936489))) (node (node (lf 1269787) (lf 13087506460) (lf 1269787) (lf 1269787)) (node (lf 1564823) (lf 7822176178857304195102) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 8707556834106585333772) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710259515496) (lf 999887084515360800) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18144022454287) (lf 1134993976845107230) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953559197) (lf 846775146571595802) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564941984) (lf 7231790287708884205582) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985967) (lf 8117450201319434911804) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10134560903) (lf 3293467) (lf 1071977664975962192) (lf 10134560903)) (node (lf 6912598055) (lf 102265050841116) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 15570722920) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 103364025614356) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (node (lf 855780697969049742) (lf 6862900449926877265948) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544308438262509879316) (lf 8191246156226359771144) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007699) (lf 8707755000186771390490) (lf 1007699) (lf 1007699))) (node (node (lf 8043618172539877081226) (lf 14362894422) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 9298276011418640646208) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 96766418878476) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833403) (lf 9445732852826087604256) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218076311) (lf 837768496066019380) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 1112516661644951578) (lf 8523341871) (lf 8523341871)) (node (lf 13134604255219359170628) (lf 7231916388498450808846) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70927023841377) (lf 8707854098070271393852) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548871) (lf 141304359002305) (lf 127556503011396) (lf 548871)) (node (lf 10625612834976808796184) (lf 1026927930309902400) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228421268019740704) (lf 891816092325429308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108203214782563847118798886) (lf 8191246159524894654478) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3359031) (lf 129757942218856) (lf 1155211)) (node (lf 11342766217) (lf 102265856147496) (lf 11342766217) (lf 11342766217)) (node (lf 876635) (lf 7305541231908302716936) (lf 876635) (lf 876635)) (node (lf 1135037413930598604) (lf 140747421515796) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893319) (lf 3506547) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 9297969746852769595420) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 6493893502061884063756) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 9445777885523826507802) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569877) (lf 1135014318682636312) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004373065261234) (lf 806241099718197260) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862815) (lf 8117459182130410602508) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419772) (lf 8191246178216592326704) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1062958370958999622) (lf 1597579)) (node (lf 8265006124671624773784) (lf 1117015865977405536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 1071964475467087940) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755045) (lf 130851414065166) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1216014783430770703) (lf 3227973) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3959808035) (lf 123157785346106) (lf 3959808035) (lf 3959808035)) (node (lf 14832738445) (lf 8559982879317617229832) (lf 14832738445) (lf 14832738445)) (node (lf 139654017630382) (lf 8560009910810986151962) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 84122774184073) (lf 3539325) (lf 84122774184073) (lf 84122774184073)) (node (lf 516135) (lf 9371909845535072895004) (lf 516135) (lf 516135)) (node (lf 14832853203) (lf 8559955859918876213260) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 8781496943784004911136) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682637) (lf 756691608145297438) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658900736126696718364) (lf 9530433550) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332555735073) (lf 129751768203276) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664395965) (lf 8191345257408394657840) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1155205) (lf 3178773) (lf 8781713137456840015942) (lf 1155205)) (node (lf 1384581) (lf 86871619387416) (lf 1384581) (lf 1384581)) (node (lf 6778691653) (lf 135804450734160) (lf 6778691653) (lf 6778691653)) (node (lf 860201) (lf 720657309608706068) (lf 860201) (lf 860201))) (node (node (lf 29139004497941) (lf 3424599) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719375) (lf 139653010145376) (lf 3288719375) (lf 3288719375)) (node (lf 14430150867) (lf 8560136001704948105224) (lf 14430150867) (lf 14430150867)) (node (lf 8657936433) (lf 8707709964190497603610) (lf 8657936433) (lf 8657936433))) (node (node (lf 10404224882845128286226) (lf 13087604776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023575) (lf 9150620980841263448104) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 7231844329804901122060) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 13872528070710259417144) (lf 1153009474127659040) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 52228882882575) (lf 878300894658461736) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091061) (lf 1112496870435356698) (lf 16980091061) (lf 16980091061)) (node (lf 15504023779) (lf 8559955861018387841038) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 108864268189756) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11208351879) (lf 3277089) (lf 1153043558988234832) (lf 11208351879)) (node (lf 15503532199) (lf 123155772080156) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 15972810803) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 3457381) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 8412426952121298173980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 117112149942421) (lf 999873890375827464) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056437) (lf 1062934181703188506) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477275) (lf 15302418532) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 9372063005305799114848) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 8707655913298387664908) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599003) (lf 8781713116566119088160) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218043535) (lf 1116999922052169780) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 1112485875721568288) (lf 17114341567) (lf 17114341567)) (node (lf 15638241507) (lf 8117360104038119899150) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808577) (lf 108864805060676) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224751841) (lf 8707854102468317904964) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 1135012668542779456) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691323553) (lf 16577429564) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 9445624756539425865742) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 147336437276676) (lf 3391803) (lf 140753327095916) (lf 147336437276676)) (node (lf 128104447402121) (lf 138549740404776) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925325) (lf 6493893499862860808200) (lf 1925325) (lf 1925325)) (node (lf 8523735143) (lf 8781641052375011262484) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671546503) (lf 3408249) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950966136882) (lf 9150422815860589019164) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553853078) (lf 8117206980551277395980) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566549) (lf 792721500716531744) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914654638235) (lf 878300893853155356) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548349) (lf 98415686582284) (lf 1548349) (lf 1548349)) (node (lf 1008928926708973726) (lf 8781541968785162420236) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224768189) (lf 11811815472) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 122059079008326) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1117018065000661092) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 13289021510) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274537) (lf 8707908115977032499214) (lf 7047274537) (lf 7047274537))) (node (node (lf 783713206178758790) (lf 3375433) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 163834346553378) (lf 139650460008506) (lf 163834346553378) (lf 163834346553378)) (node (lf 6376005711) (lf 87970057289736) (lf 6376005711) (lf 6376005711)) (node (lf 7449976913) (lf 7231916395095520575514) (lf 7449976913) (lf 7449976913))) (node (node (lf 101715094446217) (lf 3441023) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 9371954881531346681884) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 6936669403027247153164) (lf 16846151899) (lf 16846151899)) (node (lf 991351) (lf 8191237162221244547104) (lf 991351) (lf 991351))) (node (node (lf 121508719730837) (lf 837756401438113822) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 1071955127135223822) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450695200) (lf 8560280119092047478796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345000124) (lf 8707863098672456384560) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1613957) (lf 3375385) (lf 14898937936) (lf 1613957)) (node (lf 15369314437) (lf 123155503644696) (lf 15369314437) (lf 15369314437)) (node (lf 954875284410613892) (lf 129754385449040) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136904835915945) (lf 6936768486617095995412) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83417800140907063963435012) (lf 3293533) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468943) (lf 136354877866086) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 8191237149027105013768) (lf 14430134419) (lf 14430134419)) (node (lf 7047094321) (lf 107762474844186) (lf 7047094321) (lf 7047094321))) (node (node (lf 10404369013426501148690) (lf 13087703092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3825639465) (lf 8265006138411358617658) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766869) (lf 8191075021639542636556) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284712) (lf 129753110380576) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 105014166282395) (lf 1026927928699289640) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 98416626106394) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 693632413309550606) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099734106334) (lf 12617121852) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 1071986461069115472) (lf 7305658333200028598407)) (node (lf 15503581351) (lf 138548935098396) (lf 15503581351) (lf 15503581351)) (node (lf 7047094343) (lf 999920075568562268) (lf 7047094343) (lf 7047094343)) (node (lf 16846282987) (lf 891794095449096212) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719401) (lf 7822176177757792567324) (lf 3288719401) (lf 3288719401)) (node (lf 134704470204565) (lf 1152996279988125704) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056439) (lf 122056126218266) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069845) (lf 16912572540) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416524441) (lf 1112496869227397128) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 103363488743436) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 8191201142220318539824) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843104918) (lf 878307492936286266) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 12013797408) (lf 12819226783) (lf 12819226783)) (node (lf 134706081112293) (lf 7305757407988951777294) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658067577) (lf 8707755023276515573828) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335429) (lf 1157564759124410592) (lf 8781695121958818873412) (lf 1335429)) (node (lf 123705863954585) (lf 963886881576763476) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171361) (lf 1112497972765573188) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 1044913185855504398) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13758603405) (lf 3309885) (lf 8707908158857985982556) (lf 13758603405)) (node (lf 12416524425) (lf 123156980039726) (lf 12416524425) (lf 12416524425)) (node (lf 1925339) (lf 8559928836122088685576) (lf 1925339) (lf 1925339)) (node (lf 110621361574202983892762670) (lf 6493974574551758274586) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (node (lf 12416622741) (lf 9150449837458353291292) (lf 12416622741) (lf 12416622741)) (node (lf 6241869907) (lf 5682263784414951669772) (lf 6241869907) (lf 6241869907)) (node (lf 7852433461) (lf 8560081971703559094304) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230805) (lf 963877533110681628) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504349) (lf 1112510063635562508) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 999876089399083020) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 1062946276331094064) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 140750776959046) (lf 1409392645)) (node (lf 1859747) (lf 1135033563021803622) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 1062958375723958342) (lf 581699) (lf 581699)) (node (lf 8121032805) (lf 7231817312605183361044) (lf 8121032805) (lf 8121032805))) (node (node (lf 5570256915) (lf 3260747) (lf 5570256915) (lf 5570256915)) (node (lf 12685025421) (lf 139650862661696) (lf 12685025421) (lf 12685025421)) (node (lf 7449731143) (lf 7231916385199915925512) (lf 7449731143) (lf 7449731143)) (node (lf 7449944113) (lf 8191147086930162090010) (lf 7449944113) (lf 7449944113))) (node (node (lf 828750302635278484) (lf 10201686040) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564851) (lf 9150620974244193681436) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 84671790792716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2040055) (lf 891800692518862880) (lf 2040055) (lf 2040055))) (node (node (lf 8117414157133615939724) (lf 1008913529518686238) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 98416223453204) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345490593) (lf 8707863078881247084556) (lf 141302345490593) (lf 141302345490593)) (node (lf 2089087) (lf 9445777897618454413360) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3162395) (lf 17180917840) (lf 1543626759)) (node (lf 1026919682362589316) (lf 86871887822876) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1026937276964839556) (lf 140749501890640) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108541542568) (lf 8117360107336654782484) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980840616371656237060) (lf 3318163) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131404458762415) (lf 7822122132363240767512) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734814781461) (lf 9445615746041636225032) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380159482652917808) (lf 9445615755937240875034) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 6862900449933387776138) (lf 13087801408) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 9298167921729048674362) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 6936768482219049484300) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315186360) (lf 8560280130087163756576) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014166282383) (lf 878307492130979886) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 10335739930) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918533) (lf 6936696425724523053070) (lf 64328745918533) (lf 64328745918533)) (node (lf 9408965512754617893054) (lf 129754989428796) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92919001325703) (lf 3326251) (lf 127558113624156) (lf 92919001325703)) (node (lf 31339370061833) (lf 105563719991326) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436383241) (lf 1044957171353976926) (lf 5436383241) (lf 5436383241)) (node (lf 68726792478821) (lf 999880487445594132) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822230218758660702340) (lf 3342701) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702697) (lf 9150341751067296202780) (lf 11879702697) (lf 11879702697)) (node (lf 1098995421161226388) (lf 129751499767816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056403) (lf 140747824168986) (lf 2056403) (lf 2056403))) (node (node (lf 18143888187405) (lf 702645109250031640) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 12013600776) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 7305793435686459179020) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 8117450194722365145136) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1116999922454822970) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 1112496871911751728) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 7305793436785970806798) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 990899676335702084) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 548869) (lf 8657838145) (lf 1153029265336959044) (lf 548869)) (node (lf 35736342732825) (lf 963877535526600768) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268288241712) (lf 1112519961656279088) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 9445615749340171108366) (lf 16443547845) (lf 16443547845))) (node (node (lf 756688309476966532) (lf 3424565) (lf 129757271130206) (lf 756688309476966532)) (node (lf 89464347826477860678582280) (lf 138549069316126) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 876623) (lf 1153057309863182440) (lf 876623) (lf 876623)) (node (lf 16980484325) (lf 127553281785876) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838725143) (lf 3482023) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 6862999529118679597084) (lf 434227) (lf 434227)) (node (lf 12618104419007622332438) (lf 9445777875628221857800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056518695862450) (lf 8781650062872800903194) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384602653) (lf 954870333587488792) (lf 51131384602653) (lf 51131384602653)) (node (lf 138001394393243) (lf 1062947927477813256) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862875) (lf 9445615748240659480588) (lf 140202833862875) (lf 140202833862875)) (node (lf 68727329366109) (lf 891809488611885104) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597575) (lf 1157563659344150720) (lf 990900775847329862) (lf 1597575)) (node (lf 123708011454617) (lf 1135024766928781398) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 999906881429028932) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 122055320911886) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1215997190170861574) (lf 3522881) (lf 8781713150650979549278) (lf 1215997190170861574)) (node (lf 128104984289417) (lf 138550545711156) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906480325) (lf 7231817306008113594376) (lf 15906480325) (lf 15906480325)) (node (lf 139654017663206) (lf 87971265249306) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002857885867424759956) (lf 9298113862040845713436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586587) (lf 666609716033650700) (lf 6107586587) (lf 6107586587)) (node (lf 16980549861) (lf 8191201133424225517600) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638229) (lf 1116999920441557020) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 135799216144398) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332689952801) (lf 120955675049996) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224522429) (lf 129754184122416) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1122437) (lf 3260687) (lf 8707863110767084290118) (lf 1122437)) (node (lf 1876131) (lf 1144052853146370172) (lf 1876131) (lf 1876131)) (node (lf 1728707) (lf 974928) (lf 1728707) (lf 1728707)) (node (lf 7047258153) (lf 6936696429023057936404) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161240211) (lf 3490133) (lf 14161240211) (lf 14161240211)) (node (lf 1941645) (lf 125359358771296) (lf 1941645) (lf 1941645)) (node (lf 6510223439) (lf 7231970428395444469768) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 103364428267546) (lf 7315726417) (lf 7315726417))) (node (node (lf 32437673631771) (lf 10604339230) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023615) (lf 9150539910550412492830) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 8781343810401557757964) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943288) (lf 1044923081460154400) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52229017165851) (lf 1144001176099864606) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980123837) (lf 1112492472388780058) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668512) (lf 666610815545278478) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358985951) (lf 8560172059089269456956) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 11208302727) (lf 3326235) (lf 1153042459476590672) (lf 11208302727)) (node (lf 11342766243) (lf 105563585773596) (lf 11342766243) (lf 11342766243)) (node (lf 126458200121538) (lf 16577790056) (lf 126458200121538) (lf 126458200121538)) (node (lf 893035) (lf 8117414150532183326740) (lf 893035) (lf 893035))) (node (node (lf 117108525670547) (lf 3375461) (lf 117108525670547) (lf 117108525670547)) (node (lf 1071961176731410598) (lf 7822131141761518780444) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308434414017740820) (lf 9445624753240890982408) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 811091) (lf 10335420442) (lf 811091) (lf 811091))) (node (node (lf 1286173) (lf 15033524320) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 9372062987713613070400) (lf 12953526453) (lf 12953526453)) (node (lf 139103053652125) (lf 8117360102938608271372) (lf 139103053652125) (lf 139103053652125)) (node (lf 8255266875) (lf 8707908125872637149216) (lf 8255266875) (lf 8255266875))) (node (node (lf 105014032031887) (lf 878307492533633076) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 1062947928685772826) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418583777348) (lf 7305703364793423233038) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023841345) (lf 8781641074365243818044) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 286739) (lf 141304358969569) (lf 129755526299716) (lf 286739)) (node (lf 10625756950164884652056) (lf 1035935129564659776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228420168508112928) (lf 12616958003) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 108203214782563847118569510) (lf 8560181040999756775438) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1171595) (lf 3408183) (lf 130857453863016) (lf 1171595)) (node (lf 15637749927) (lf 105564391079976) (lf 15637749927) (lf 15637749927)) (node (lf 1486246157188972610) (lf 630578719991365640) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1957999) (lf 8191345242015231868948) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 3539315) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 7084387479601361141788) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 7305550241306580729868) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131093) (lf 8781713113267584204826) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569869) (lf 1144021517937393688) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 1112485874379390988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099679) (lf 8191246158425383026700) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658288700) (lf 8560181059691454447664) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1071965570347958342) (lf 1335443)) (node (lf 1008911880453079196) (lf 1135030264486920288) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7121298999747529801888) (lf 1153057307447263300) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273498665) (lf 140747018862606) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 86871016292486) (lf 3260741) (lf 86871016292486) (lf 86871016292486)) (node (lf 163831125229602) (lf 126456320278586) (lf 163831125229602) (lf 163831125229602)) (node (lf 15906480269) (lf 7231844327605877866504) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712696983726) (lf 8707583863400931000346) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88520954929289) (lf 3359103) (lf 88520954929289) (lf 88520954929289)) (node (lf 319511) (lf 8412724189696705167388) (lf 319511) (lf 319511)) (node (lf 16846135515) (lf 9445399575458545303564) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 882793493264105504) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719763613) (lf 783713205909569566) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187765) (lf 16577052686) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313249) (lf 130851279847436) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104127525053) (lf 8560280138883256778800) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 9445795924111591833670) (lf 13221601413)) (node (lf 1876137) (lf 98966247473176) (lf 1876137) (lf 1876137)) (node (lf 11953940565910645915652) (lf 122057803939920) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032745) (lf 87970862596116) (lf 8121032745) (lf 8121032745))) (node (node (lf 46731190542357) (lf 3195229) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 7305793433487435923464) (lf 14698586323) (lf 14698586323)) (node (lf 7315529777) (lf 8781496940485470027802) (lf 7315529777) (lf 7315529777))) (node (node (lf 10404368998033204142098) (lf 11678081070) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9076653869361316282518) (lf 8264979113515059462196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 720652911562194956) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303956283625) (lf 120957017227296) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52231030431759) (lf 878304193193394216) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905971869) (lf 891797393312735258) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 5903651735997144842254) (lf 15772475619) (lf 15772475619)) (node (lf 140204578824415) (lf 8117459208518689669180) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13355835527) (lf 3375401) (lf 1062977062656868432) (lf 13355835527)) (node (lf 11745419427) (lf 125354795368476) (lf 11745419427) (lf 11745419427)) (node (lf 5436399685) (lf 15973376110) (lf 5436399685) (lf 5436399685)) (node (lf 15906726115) (lf 8117450179329202356244) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516071190661) (lf 3539301) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071961176664227982) (lf 9297870667660967264284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 1044909887320621064) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007267) (lf 1071941381092147226) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521691) (lf 15436636262) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 806229004821676040) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811278492) (lf 8781442889593360089100) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980598971) (lf 7231970450385677025328) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592719) (lf 1135014320561684532) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 98417028759584) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681093) (lf 8191147080333092323342) (lf 130307497681093) (lf 130307497681093)) (node (lf 8658083937) (lf 8117459212916736180292) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1106053) (lf 141304224751809) (lf 8560289157077627813956) (lf 1106053)) (node (lf 106113677910173) (lf 1135014321366990912) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 1112510066856788028) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 9530114062) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 17985282052) (lf 3522875) (lf 140753461313646) (lf 17985282052)) (node (lf 12416589993) (lf 139649252048936) (lf 12416589993) (lf 12416589993)) (node (lf 1679499) (lf 7231763262812585050120) (lf 1679499) (lf 1679499)) (node (lf 7449927727) (lf 9445723839029763080212) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429708439) (lf 3424633) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337364) (lf 9297996768450533867548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 8559928838321111941132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 96767761055776) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506840682651) (lf 878304192388087836) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026805) (lf 9395658764) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621479582) (lf 9445624755439914237964) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139105067180253) (lf 990888681219424304) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 872488965) (lf 3178765) (lf 127556637229126) (lf 872488965)) (node (lf 319523) (lf 1135032463510175844) (lf 319523) (lf 319523)) (node (lf 9445602264933327044768) (lf 16577511494) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032807) (lf 8781695092272004923406) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 3424585) (lf 1204243) (lf 1204243)) (node (lf 1548465) (lf 123158187999296) (lf 1548465) (lf 1548465)) (node (lf 7449747535) (lf 8560009900915381501960) (lf 7449747535) (lf 7449747535)) (node (lf 7449976881) (lf 792718202181648410) (lf 7449976881) (lf 7449976881))) (node (node (lf 101715631349897) (lf 3539327) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515687) (lf 9150611967044938924060) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 7231817308207136849932) (lf 14967070875) (lf 14967070875)) (node (lf 1040503) (lf 8560172043696106668064) (lf 1040503) (lf 1040503))) (node (node (lf 6936696433977169445004) (lf 864777999202385950) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107381) (lf 882803943187972116) (lf 12685107381) (lf 12685107381)) (node (lf 12987084341976316379168) (lf 8707854071681992327180) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9445872513899808129212) (lf 8781650074967428808752) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3424537) (lf 15570108496) (lf 1105927)) (node (lf 1482885) (lf 125354526933016) (lf 1482885) (lf 1482885)) (node (lf 1026932878448541828) (lf 135805524607056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835899561) (lf 7231916391796985692180) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980732527781374738436) (lf 3342685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 138555109113976) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 8560172030501967134728) (lf 14698569875) (lf 14698569875)) (node (lf 8657707057) (lf 8117450182627737239578) (lf 8657707057) (lf 8657707057))) (node (node (lf 102815008792731) (lf 12483387450) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 8412670162993851039802) (lf 3825639449) (lf 3825639449)) (node (lf 121510733455517) (lf 8560009903114404757516) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445854497302812360888) (lf 130852622024736) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326811) (lf 1116999921246863400) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 135800021450778) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 84671925010446) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106302) (lf 120958896275516) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122313) (lf 3195179) (lf 1153051255569743952) (lf 1122313)) (node (lf 15503515783) (lf 139648446742556) (lf 15503515783) (lf 15503515783)) (node (lf 5436399625) (lf 1112511168515915868) (lf 5436399625) (lf 5436399625)) (node (lf 1126030764565946594) (lf 108861583835156) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362477615) (lf 8264898035527627112476) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364932) (lf 120955406614536) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023635) (lf 127553684439066) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025421) (lf 16913031292) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 891811141637423112) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 8117414146134136815628) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846250171) (lf 7305793455477668479024) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627843104910) (lf 954865384912748602) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 16577200160) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132933) (lf 103363622961166) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590881) (lf 8781541999571487998020) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1597573) (lf 1157564759124410560) (lf 9445777908613570691140) (lf 1597573)) (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197728441) (lf 107764152664132) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870068535266394310) (lf 1062927584633421838) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918820095354028164) (lf 3350935) (lf 8781695135152958406748) (lf 918820095354028164)) (node (lf 15637881001) (lf 138550143057966) (lf 15637881001) (lf 15637881001)) (node (lf 1794187) (lf 7231790284410349322248) (lf 1794187) (lf 1794187)) (node (lf 140203773485287) (lf 6936696432321592819738) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143619768341) (lf 3539321) (lf 18143619768341) (lf 18143619768341)) (node (lf 16443187381) (lf 9298023790048298139676) (lf 16443187381) (lf 16443187381)) (node (lf 8255152219) (lf 5903624713299868942348) (lf 8255152219) (lf 8255152219)) (node (lf 16980582645) (lf 8707655924293503942688) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914386186381) (lf 1008892084880957468) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 1112511163147206668) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 1044912086343876620) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719069) (lf 1071953475720052784) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 8560280150977884684358) (lf 4630618117)) (node (lf 1384611) (lf 1135043454868357240) (lf 1384611) (lf 1384611)) (node (lf 680003) (lf 1112518863621029958) (lf 680003) (lf 680003)) (node (lf 860261) (lf 7305604288900155785236) (lf 860261) (lf 860261))) (node (node (lf 10134659219) (lf 3293515) (lf 10134659219) (lf 10134659219)) (node (lf 15906349233) (lf 123159530176596) (lf 15906349233) (lf 15906349233)) (node (lf 5302181903) (lf 96766150443016) (lf 5302181903) (lf 5302181903)) (node (lf 8657952849) (lf 8560081968405024210970) (lf 8657952849) (lf 8657952849))) (node (node (lf 828746454143238280) (lf 13087473688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466535) (lf 9298275991627431346204) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 8117261023746805940236) (lf 1810525) (lf 1810525)) (node (lf 2089207) (lf 108862389141536) (lf 2089207) (lf 2089207))) (node (node (lf 8117414155484147122316) (lf 1026907585788018718) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 9932529684) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474209) (lf 9445732841830971326476) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747966) (lf 8781713125362212110384) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617368583) (lf 3195163) (lf 999920069864292432) (lf 2617368583)) (node (lf 1368103) (lf 92369446043676) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 140754065293392) (lf 1630279) (lf 1630279)) (node (lf 136355080093864) (lf 8560081965106489327636) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 86321931657363) (lf 3342687) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221903) (lf 8264843990133075312664) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995510293) (lf 891787498379329544) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 891797393983979546) (lf 958563) (lf 958563))) (node (node (lf 8043492070650799079562) (lf 14228217940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 9150593972437638709312) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 7231916387398939181068) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056315) (lf 8707854082677108604960) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326799) (lf 1116999921649516590) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 16577151002) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280644) (lf 720654011073822734) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 2105473) (lf 130854501072956) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001325701) (lf 3178801) (lf 129757136912476) (lf 92919001325701)) (node (lf 57727649128457) (lf 116558836432926) (lf 57727649128457) (lf 57727649128457)) (node (lf 7046995977) (lf 1062971569863491678) (lf 7046995977) (lf 7046995977)) (node (lf 8389501029) (lf 1062930883168305172) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 9297915703657241051164) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 130851011411976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056371) (lf 8191345245313766752282) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477269) (lf 878287699444989976) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228358203) (lf 16577003528) (lf 4228358203) (lf 4228358203)) (node (lf 105785658228184424664186958) (lf 882782498147827724) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68727732019293) (lf 8191237171017337569328) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 35736342749213) (lf 1135009370007896122) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221944865) (lf 12013928496) (lf 35738221944865) (lf 35738221944865)) (node (lf 15638241477) (lf 882783597659455502) (lf 15638241477) (lf 15638241477)) (node (lf 70926889394241) (lf 999906875724660804) (lf 70926889394241) (lf 70926889394241)))))))
set_option maxRecDepth 524288 in
private def p34353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4726016802b003200840879118a37b1c744b3877d093e125c2b4895f0a823e82102c71d03fa259c4ad87ff235608141058209136a24f44a0810b237a04f238ec71d238f02440478deb038a3ae2521c7e314851c7638e8946a377024404691c71a66061475d43838612051c1c149bf86120e0a38ec71d03fa1284048808f22fa25e44ad83eb03e20d24172894f0d561a6c7d449b58122023c4d6c339066a07c2499c091011e46ea38ec1fd12663eac3f3871d22fa25e238ec71d128d245e8e187df1116203c4da89c107361cd41af870b080e229448c89170e8e192c31e89ad049e26fa8e1c3d707ba26d444589c692671f7c38e91c303fa0244046808f128e45f40f9857512f21cdc3b0893307ba1f0449e892f040e0d744988941114206f41ca8406926725e43b08737012207f404781f30aea023408581f1066a0f541f8813d12ae46f43e08309073625044998929112a0e0c8e3c16b02de359a8dec091011e042c0f883d503e615d44bc91bd0e6e1d843e088a1238b24c4497471da3860ff40fe8091011a070c1ed91c50fbe46a46aa81bd03720e5406580eb01da254c4af83530e3a0c5c8ae8406a38b470c0fe85c8a387470c2dc87fd1f55470e8e18def928e3746048808f1ba23af40e28dee9ba3024404781c7039237428e1c1fd0122023c8be81f30b723eac3f38978a38314940e5814ea37f02e40a751bd8122023c08580eb03e2254c1f883eb12ae42c44ad48ab924622aa8ddc3eb086e0ce40f851b9829e46de86a8836a36b045c8d9c4cd0a2546c6420889f116146be00c802904660f0c07b51ad87ea0b941a481f0914f229c454892ca35707f4048802d00560064010808f040a07cc2c883f903e244644b3820b127908164a3820512cd46a64a382011279221e48c8886912724c444951a787ea0b928c3c5631aab25048c389469a170244047808d1aaa34c40e58d0aa34b05e471e51a381220ee48a151a192b625c43f68978a33f09b4311519987d246628cec5e90e0d466e08384cb0a0d456639e837722b14666134830105c9465e39e86570ead465636b86cd0d8241d28c9c73d22b1464637e87b494230fdc3544a099422200c4008a08a31f03cc2b5518d8e6a1c3c866874b1193460c464518b831e39a28bdc18d1a7d222e1f9917a906320c44454317860e0c5a8c4c73f0ed21f528c3c1ff12b5231649488c4878302440468225078206da4d8c0cd1361461618583c306ce1cac19351839262244a8c0c9750ff2256a439c90710e545fe19b82e4a2fb0244047858d03e545ee0489179861a1dd41c95177914a45d648c8916905f20bc48e516581220c348b2517386160d9c19341f7910a24520f9c1f3068a07da8b8c20f107245be491886a9c7738ec0bc8e669d570e04755516d8e561ed28b5c831114d45a67808db502d63d728b3c5cd0c11215e48c8856a2cb0f9c1c551638e7a1c941b68756a2c3453c42a515f8b9a188a8aec8a3110b24a4442488d8eea1f62419c833111a0cc28adc8a510e3246443848f1926223c28acc71f0ead241648389048dff1bfc1a751578ed21c1a515c2d9069d28465088807145520be4178858a2ab0c3439f87750e0d454e03c893ca2a33e0c3c08f7c947f28fc52187e71421453e49888c885d71da43eb42e985d20d0c175514d835208ca8a5c109027d4526087813ea28f08ec13c485391fe214a8a2c4cd09f91eee298815e8f6f1eec37687b6a2870c343b78390a2831d0c08784cd0a2144fe39e8721223544f6186838aa2731cf489c513b8e521ee2874c3d9081a0cc487488a0a22b1cf488a44398e8209c42e8862082871bb437e84fa8277050c19c813a886b10e419a8434a2730ddc391875aa26f06a4278856aa26b204c1f687d8a2670dd41555131834a44be046804b013d44b60a081e1069d10a62148417069d22b648888aca2570dbc1559129868610c2893c4ad009606cc04f512586e61d72861c04f218511ae222846aa2471cf41bb875c8a030dbc1ba823089f313e43788500a2431bb437e84f6a23f043c0a0511d86ea0c4408490c8a2370ddc3ad5119821604242ca849f0069445e1bc875ca22b0de43ad5113811e02c2888c2750b9a1882887c7210ea9443608b859107f2144437e87d8a217023c05780b1010a020c08b83f506ea4322884c92110e9441e0c787890132152c882c83d220723fc4695101838a43fe03084bf015120b6416887aa1fb19b4251482b905622b287dc5330e0d43e686882b090ef248c43b50f785a202aa868d0d110ed43d629b84a2a1e719ac16782b0a1e31c7c3ac50ef804a0074876c2a7010920ae415883b012d22ce49088b2a1d7009400e808491070cc444190e992622232873c4732079439614c8084a1c7048c10750e190ea248441b50df80c202aa86ec2a10109436e01f8096a1970fe43b490caa1b320dc421c9211085435e097834ea1ab248442e50d390be43464918844a19f0b5415848e391ca238a866c4cb0a09432e39f858d10161f62864c74104da0d3a863c3f30eea0e3a12ac24304aa00d2862c73b09961c6422685070bce232449888e6a18712a422b50c186e2088409e50bf87b6081420650bd8e7e1a9485dc2750c4d42e61368620a16f18ac2e585e0a16b043c28850b3854a0a4c1a750b186a60e5c20350af8b961832856c23f049a00d23a2c7350e89) (ReplayFast.packedGroup 6 0xc741a75223835215aa910c031094537b62de8deca43f1f4c2cb521d808e04dc14e808a8df71bbc37d87b8a4371f2435552199046165c412876d242f1c7c3dc5137894a44da90ac76f0719484e2248706a423010c04f52098326482404f489b9246226a907c371085d21d61c091e9075621d44908898a41b16842a551e9890e47a2905c135069d4826249815ea37f12148df52078262020a902c0632225480e79e816d1dbd48061be82b2a3ff227c42051f98f9214ac25681b30b7215ac8fc8592a3fb1f14355486d91fe21b28fdc923119d47e62758512a3ef165c8fac59923e714cc8f8c7430a2547be1c08ab2a3db023c8e68017015d47ae24382cb23d30e0415951e78a56165a8f1c52b0f92478a8f2c52b23c716e42cb51e18e521eca8ebc08d23ad477e0c3854aa3bb110c254804f0bfe115a8edc09101821eea8ecc08f23af018c05751d5830602628e9c0c10a6e057a8e8c56315754736256808f035a027a8e5c037012d471e3a1873f0b35470e24991bd8e861cfc2c951bb867e1c0c31051ad8c2a1aa28c3c29d010d1d463a88706a3070c4c12e518182d6271405c91b89eeb23fc4314def8b5a42026f6c7c90b2d378e02480868f2b1e543d087069bb701a42354d21892a18543534d0d91f623525fcc41908560d3a5f6c311061e00d25c7d07b0b5a3d425c6c1370105291e30a846a947f11bc81e4a198552285609a8086938f014c25284f108a9271601e817d01292706042808306ea04f24ddc1d903ba0d3a47dc8dd11f526c602a8458926712742ca493182261442446c73f07e622323ecc73f0fb124be1dd876f0f650e2e18683b7064e0e2c0288245018200d248bc377055521663b087370fc61a6c3df4759861603ac1b5832687270244191c30d126508161c98205093e125c04680190052059c42c8b8d13620c8c18d83d301ee222c099837917da26d43ac856f1f5627044a3432390b20e541c98205011e2e3c19187df142a26dc4e291c308162284498892f1376245c4e387370ec21efc347869b1bdd26ee5c78a15138a059c24f84970ade2fe44dd4a1586462e3c5c681670726081424f8497011a27042b7822f17d92706102808d011e27046ed8bed039616e478d49c1811e16f42df89c102f237b40e58fac938302340478d0d039635a2191cb8f171a0e4c7d583231382051c3ac888b13e627fc3fc89fa8eb328fc5238a150fc22862191c9b110b2059c00c80290e7a1d64191872301fd291e3f687f9148d0b4e16990e8971f2e345c7808d1f4205e46b24bf98a8a3e825f6cd4902f23c625c7c9b102ce0e4c102849f092e15bc2b884f3171e16ec2dc858d17da2fe47d54b8f892e127c0b38571136213cc2b783930122023c0f985bf1f562e3c0fd834707f22fe25c7cfab07260d343ac8e5493632e340b38393040a127c24b808d011e378c6a48b8f1a1a34840ba8d670ade15c42dd85bf1ad23eac0e589b11ca93dce048808f1e230ce419a81fa9363024404787230eb20ce419a836d03f60de44d84e55a30225c24e0c9b7138a1fe44e04de3971a05c472d4d5d8b7615ba5fcc75923412306460848e971b024475c485981223ae4102808d10b235240bb8f1090b3125c24f8167011a21642b8856f23060e4c00c8029011e16ec2df8fab171a378c5fc8f751caa072c2799181128e25c410e875906da03da5c6c393012202340478177171a34346b48381039635741d389c5126627fa6aec091136e27cc499c3f10715216642c817b02f2357242ccd6702ee3dca20ec3ed08610f2639e875887270f2404888591f5625d48c38225043e24cc4a08947083a104c8d68957061a222c1c989790dea1bb43f0875912e146b604881471d71461e4ba88591f561fec4b3518382e205cc6ae49b19362260241ac91110693ace0e589469bdf0ba44d7475d8e7a1d7242cc3c9084a45942508497011a25d44ab89331bde085c42c839f12a60b2412c868c90b3251c2128933093e02440478eb31bc621640e589711eea20442cb4def92ce25d424f84970ade25042a283a11ee521663858735084a45944ab87630fbe0814048808d028e2504110893d02060d943a48915123a24a4472892710b2049c06581bf0a7e0e043c74933a2ca255c0488225043e25044a383a1028e3aca38ec2e504ea1a9a1e4cf17040b08144ba89330e3a07f41e48def086924ce8e3871d03fa461c4998defa3061c740fe880d22ba37ba8c3d1bb230708144ba91c70e3a07f440c89339266251a8aec49f0b2e46f42c94dd1a30624ba6aac92311ed1c766aa81fd1ba21c7425086ab2396253a878c73d21e13746048808f2359355638e8d5512b63eac102849f22ba37442cd89790fda1d0c8d48971239e25d28aec9c7138a1fb44e0873d239e46a26aac71d093e47344ad91a90fbe08140fe8091011a37bc4a38d5512ea16e41ed81b9037a0ef440a80cb01da03ac1ca895712e2257c4a9835f0e1e42c48ae83168e3b08140fe871d22fa25d440581fd230e17228e7c37921e1472e04791caa39b165c6f751cb9bd60b547d451bd8122023c1f591ab822e07c238ed1ab12b5081638e8967040a472c8de91cf127946f66f791cb040a1c740fe91cd237937be0fe8091011e07cc6f751cf83fa080c4a389b507d60f1421751cd86e24724076813ca3971c743be91bb893e125c4a0856f2375)) (q (ReplayFast.packedGroup 6 0x471c94087cd097a33cc62c90751b4600dc1a78bf90d92025c280823120e221041bc922b113e1df494644c788ba12cc934928088bb023c22e904f09664a242638167030605b40bf81871dfe3684720912724a9131e22e904f09664a241ff82f1086a144c26386a325120bc421a885d1dfe0684164485d87fe14ac53391d10b2e070c93744c7896612f48ca928907fe0bc421a84c70d471edc55d44c7a5120ffc26381c303d249ba289c45d209e12cc25e919525120bc421a808f253a495429586a310ba07a405980af0b36471c171806b0a261bf4920485d896612f48ca929d24aa14ac1ff808f05e225745338abd0592027425187e30cea317492c839115511a8e259929d24aa14ac25e919525120bc426381c303d21634164877d0966218c43c8eec898f14ac04782f1016602bc3518027094612b4164445d88ba131c42e81671dfe4a5a42ec4c708ba121446781c303d23a942ce8bf107fe21748b7887a90bb0ffc2428ee50702054442e892110d20842772cee90f123bb25f8d29917e13a962639283119e070c0f482f1249a1df45f883ff1d49343668686809d4b496c773487b9dd2495c43d4bf1890a47ac75282f72459233e94392830f92131c22e82f11dca16748eb8bf107fe409494d88ce97e3475c79e929917e13b9604780af002e008c05982e30f9249342cb84930a6e14d404f9217227606ec217837106ce03f247bc2a9069d131e259929088bb023c178852b0b72131c90187c923c649342c981e90f3e1e4c22e816723f221d4256809f003e128a43ac875030647a243acd4f02ee3a9222ec4c72406478c0e182f10b7249343be81e90f923b940f792871e9647ac256808f224e14ac2c9874303da013404f856508ba018c90282cb05c221d41a7829d01020dc41bc882488bb121c9428eed19523904091820d10d6248c47b86810bae11cc22e8ed29e97121c17b83ff236a3d2c159928f905a2192943c2f10591480e77284c7251d3b9626385b905e24a048f1924d038607a43be9203250d131e2dc84b30d9e131c94091e303de07a489e8ee507022ab290bc823242e209294ec7850f1241da92ad0630d9a419a8b7c21122de152a8f5d25b1d492fc694e84b3119e2fc242fc92310bd233e259808f090a49542a588d5119e2374491889d10d60eac109837d19d2048c73c83811dce14dc0cc816097e3023c2428bf11e86152c46a88dd113a0eac1be83811d4a14dc0b291eb0b354a7625983ff1e814a6e25992550f12416294ccf490f123d0a94bd29702f6061c75252979e8605b4774529586de10ba8b7d16f119d4a4e330865f0b9a189a946c48711fa4a32948c6cf20714a3e25e905aa51b1a042eb8660a5171d3c413526fa5161b34937528b9de2496443d5195a32a41e26d0cda10d9a3692944cf490d9a3d32937d25b1dd947e63a1849502ce15ac266926f246a47e45f752879e7a3b7c942c3ff24b5413e942902d0dae413a942c6cd0d9e40c2941d281097a12cc82d5281a50240b425b904ca5031adc367902e9dff023c29b81e91dfd494e9298d4b1a6a05bc6bb5253a4a605ac0c28ec8a4a73c940bc8e9e9073248c41c51d3888e128a863c44300aa115a7e5c4051fc137667e287811f95370e6ec817b031a370a6eccdcb02e6376247fc09123a5234e18690c6915f234c47f88ae9dff494c0af4d419dfe36cc0bd8d409dff05dc0c78efe8ee71dcc3ec527f80c649f60228080a4f71f2c17186aaa4e30fac93881f8a4f30dc4754d24902710e3e18683f1071d34c6698818302da061c69f4d319d52063c0bd8d309d53354c0bb8ea8a2ff0fa48bf842ea4ef1e1483f52758b5e152a939c30d071d49c619c842ea3570fd48d5526f899a13cc289834124db1c1c91a8449094549a60ef91f490eb21d45ea5267a4d2418c3c29266a4d70e0477652698f061e2483391f5811e02bc03585bd0f9247d49195267811e02bc0358c5720ee16f43e492330b3214cc28948f5923223d2932c22f04560dc4218526382a6003c15a5261899a1c1a50ac29d1429497e3a9834ea4bb1d4c40f490992121ba292dc38110f7121443d525987023bc292bc3811dd149562599052a4a7008c05751eb818e031428951b58a5602341be83811d4a07a48da51e982da34ea8dac1a102c121ee1d5815121aa226243cc16d096612f483a8c5718aa12b4046856f236a06cc8018e7f237e219423988dd19e221ec8f5920490c712b404684bd09661df43c1856f18be41e462e8167036606848da8e811de2401c2398cf523ae48140e182cb237e218c8f488ff10f147e60b6817f1c813d2e25e84b317e23d2c8f181c303d207b475291f91c9a05cc8df525189764152926c7c92499493e08589c0a49b208c40e8373085e07bc1718597093a1aaa925c4a52369213e491884ea4930d1421751b5888646d42b4524789de13a491a5245907a21b410951b589de13a491b48e1a3c61f242c98743236922de4708919116d2446411881d06e610ba428c91110a1490e8ba88e0919b24644665241804605941c6c30d071948fe09191bf041a48f642e892110d148ee1bc834ea39b01348e64d5d8a56357291cc043010948de91a84a2a3671d0c8d952358cea19cc383523383be37b2918c08f016548be1ff8210a45b47a41c088791eea0542915cbf9069e1d4c413522987360aca913c25d244b) (q (ReplayFast.packedGroup 6 0x4c4e2df856ea623211441c8096a61f19c43378706a61b02e40b891c0a61719ac8e591ff11814c2622e87070ce2128a97fc08f0cda17e497f53078886129c2514101894e0402982c66d23594c0e11e86130ba94c061b683c88203181486340fb8202006c07d52ffa3a24be297ec5390e0d4bee8e682df016207740ec89bb2166109c18245e191e623642f052f989561a348e9c7a90f2e11748e98706a5ef0fbc45452f5906e210c96b52f389be035a942c1c325094af602492bca5e30a4404052ef8f3a1c1a976c4ab25d71e8c3464a19907e20dc416884314314ba62538605232d4b9e96b92e5908a20e404c52e38efa1a32970c83701354b7e02a860508b54b7641388250ed21f7296dc3f30eea1f728cec5f523394b662e68620a5af0b3486f52d590121ed2969c4c505aa46ea968d0e105614b3e057806b069d4b362668510a5973dd424752c98a36152286bc13721ad4b1e286811a916322c4962d1ff01294b0e051814ca5831ca43da4d218f92348295fc2a101014af60348082a53337b43e492988b271f242c952bb817205d40a752b98222045401a52b7908602a295acf75108e02a2959c77d0d0119f633e854ca563008c04152af8c2a119a956c06900694aae24e8deca553450423452a7859a4a9442280aaa54b21dc33382cd1172004c15852a384624a8608e80d6a53b4a74158529f90f6020294ec87d11814a6e254804f013d4a6624e86a6a3a308f48e8529183224842451c2a706092256204889511454a3641b8098a5131abc2cc860b250f140c18a5285859602d2941c23b00694a062768706a4fb10b4182526f831600f404d526b80a6116a934c31d10f5499e246854aa35f06448d7525b8be6181c38352578a6e37b292ac4df089d49463e48822a49b04bc1484fd380a23f4a920c049247f01a40425219a1aa148490c814ea45b146c447522ba1aa14840a992198022223a90ac04705320202908c0c102bd2fc620a8bf0a41300dc04a5203826249f28fec4a500a613c422d51f985be444a8fad0b3060947b6292890ca3d7016405451e9825604cc1a751d18bda473e30885d4a39b0b7c91851bb80b202aa8dcc06f016946be06080f884f3185c13c519b812e0004055512d8cce446616682b2a2171dd41f9838ca19b072c8e090b1801202a2857c5bb23cd411e0378a4685230a44151834e948701bc0574a198156002c1584929894a465a493c10b2259248e031910a9243043488c491982d248fa487c1a7235d243601e9046921719d48fe4909808a2862483c7f5148523ae39d919a8e731ce4857460f8e72183a306c7390c19113e21d844e8a0b1cec28247c38e7643323a4c7350e911d3639a874c8e8f1cd43a3474b8e6a1d2a283c73b0a0d1f0639b87c08f7f1cdc3e144638e6e1efa18ac43d08c50c1e183831486330c1c18c48e587ae42c2454c30d2429225e454889690b722a442d48bb923222ea198c9190661227e48c88ea90fb227c43e4867913e219a425c89f109522e649188b8918f239446348ed920e23b2474c92912112376494892691b324a447448959252225244ec8dd1139223e490888e802b248400a48bf92422362374c90f0dd122f648686e89177242c374448f917a123a45cc8bb091d224645f848e911f22e4247433191220cc2414c88f066100564148014a36b024404781f2a33f064c04f849302bd437e25f90dea32f012422b51958e7a473a42cc3e510b145be3a0919e9263135449842eb8e7e0baa8afc377232d26c622189b0a27f1d048af51358e7e44d23ddc0910f75443639f910ca22f1cf488b510f8e7a443a892c73d2249446e39e911aa2231d048884161812205820aec09102b9058e048816282cb02440b24467888a119a05ac08f01691f5639f87d487230c341c847dd8e7e1f723ebc73f0fad057e048815e89b3111c26c475b8e7a1d6a3abc73d0ead1d5639e875488ab110c22a47db8e7e1f6a064c31101910c9e18583268c471d0431150bb8e8242ea313c7410c4d187e3a0861ea1731d0485c46218e821882312c7410c4911b6222846c88d3111423445d588921752229c44308a5116e221845a88b3110c22c40af811e02ba04fc08d013d42d63a190b48a1f1d0c28745178e86145a288c7430a2114563a185149e97110c7a546f98df246ea4e3c443138d449e32b913ea1870234893504f8886430a823c171017246e404d4fd3869e04cc18e80f69e97015425284ef0c0e116a22ec52f08b93b9616b91469d4b0b5c1a7490191ba24026d0c5eb0bf61c1a62ec4a508af110c22b4c5985be1aa243cc13110f12fc6213887b80ca21ea467c41505ba0c1243dc067069d21e607c80230101218e04684ad035a4842045c2a70113022400b808a90bb1c9c3d948418f12152a059c0b31faa12cc3678fd28d470a7c1a740b1811e01b417080b08a271c9c3dc44c783c60d3a22ec52d0e0d02ce059845d24a202cc812845d896612d43679046816711740ef84c7209e12cc25e91950a261edc933808f01660b8c057801700460bc41649209227a2acc92c86cd24d5144e22e82f1239a0b22263c08f08ba077c057806b00da02cc263851323ea16f494084bd18b241d462d8bf90d9241c490c85bd17f208c43e687c7069e48ac28083790f721bbc39390bb0cb5144e2de808f03be02bc035806d23b214ac8f191ed23ca) (ReplayFast.packedGroup 6 0x52c6a58900ea96f111425154b582d64ddaa59c06f08d152c623e8cfca95f0dc421954ad821e47c2a55c345066a0502910d22102c54d4600b9350a953129422d54a780a203f4a52c02f04b9528e9a88080a943292c53180d114d1527e0e591eaa93b1294229549b94d211345375499957e11345635497836a03eaa4ac70f0e91524e2c683f90fb503c607880e30069524692d8452a91f185435482e500de5236288846ca8f70c34185947aa91740e4807846f20b14a2e3cf928aa913521c812847d1fd9521e23984771ff552162bc9356a907042c0fd5481821a042401a547f835213c402980fea8df12e4055546da8da51bc668547d835e1e9c2b6547b835e10943d383d2a19b435442184c3219951e62f4845ca8ef044c01a54758c3611b2a39c79f0e5a15b2179c059014d0a1e1ec82f304c20a1a874c2f304c243a2a38c4b9015951be23f84791fd551b623d84750902333aa35c49d28d3124c34653898e224e22a33c831125951968ba8902a8c7224c4924b4d8c6619243268b4ca8c330d423a8c44a8bf1274a2ec7410e7e1a9aa2dc47508e23feaa2cc07108d5515e02880f6a8ab05cc7ea545388ee33eaa28d45128a611e46745453a04a514623a848119c1470698e90d323814e9e02880fb01f20c2c9d3544f88f611d47f64b4b8c92193431f8b4aa89b19ec44752b780b24adc41b544b943202628ecc1e923b151260218082a88f062c9379445a20a1522a21c06908d115ce28d84b5117115b62b684930ae551061fa82e6a87f1674107543d807e4f8aa1dc1970f7550e629b81d70b2950de0248922a577148495d48af915e1532a1ac1d3015d50ce0e991d8a86312bc897542f826a50b618d80f6a857199c15a542982f24dde01f80948cfb10ec01f84df0316025441b883b107a223c45691030cfa113a426c12302d202e406b884d108643549bb428786b60a1aa13c70d0e895096237847319d1508e13a8620a26b1da42c49134a2b714dc0b0426f806a2fb4137834e850f0a1c8ad840ca8431dac3b684a2a83f0de40a0541d87ca118aa0dc2e303ba48c2a0cc2cf0565505e0348a46a82b110c25284a2a82712b40d6856aa823449c89c8458a81f2094411871f223550363b4880b0f61502e388874aa81301bc88954078e1e049c4178748a80b1f9c1ee8408879f0f3c3ac54038e561d62a00c7f906be1d248bb8408a7ff1da43ec520d8a3648329d5c1cb0a4a4eac05453fd8a56128a9e4c05527914fee0008094a7f31f2435647dd87f21f729c3d0d9270d4fde4398888a7034e04908532fa65e057a9fac19727e714c42b553f18596437a9f7c49d0ad54fb60358428a7d71d1c8bb84068b2716e42c9528189ea4a029f4c53727cf066490853e5806e4f8e0c28094a7c314c40b1539590ee20e433388b9012e1464002939502c5052643b88390cce22e404c80970292001415a53df8322075c90853dd8e7a196a9edc1df015d4f663d185bf0ade127434653d78e0219da9eac0550bfe116a9e9c6710cde13bc9e8c4e90e0d4f3e86c92d2a79b071405453cb8f9216629e4c60518b94f1e29088b8a78b077c8e653c3807a025a43fc84310fd4f062e6846aa77f16e42b753bd888a48da9ddc619069d4ee61b5813ca76f210c87f53b58a6e07e29d9c5d723054ec612c80faa75f0164424d12d059a20b442480a6a75b19b435553ab9096230247fc1e911fd4ea614e828d215a4e9e05f834ea74b0e343bb84a2a4e71dbc93953a3823a03f29d0c1ed015d4e3e42f8877271e053a9cfc5350a664dea9cec667111d475e8eb83f524094e6e2c0850308d14e6616693978cce0ac29cac37d05694e4e0b1932d02bd4e46150825c924701a4235892308d14e3e00782b0a1ef131487b538d895a068404f538b8f0216bc2a7538986b21d1a9c3c2d521bd4e161a482e6a70715bc2b587290ed61c1a3ebc0b911790fce3ba83f30fad4e061f88162a6ff07a48eb537d899a13ea9bdc5ef0c021c1a9bcd2c92672212c46b537780b24cf2927d24f01054dd62ff825ca6e70d3c09a927e91ef0a5447b53718a4a4dbe260888ea6db0d3c0f382db01693a960578ea522254dae1b58326a6d30b84171834ea6cf13ac987536583da07bc1a74ea587ea3a929b1c04700c643929b0c4d523e14b262d192c8a6bf06749aec0c102c54d6e25181630eee0e32998c0c3118f142426c46e9912e1ba245ec1c70a4a053a294c06b00da0d3a263c1e7098d149e060933124211396293852909ca231c45e5359a61e128a998c16303ce4cc29abc4cb0a0a139446288caa6ab442c2cd52b58a42071495a814ea6a704d443d5351804a09729a7d23521e9438633382b521c202629a6c59b0b2a4d2e3e485c8a693111487e5347838602a2423c86d108d4d160238082a68704b41a7534180e60d3a99cc4c326714cfe09d8a4aa67b07148dfd1bf01514cee05c80d6a6730724054533780c212fc0e2816b266b02a486c8094a66712ac3d484f30ae143d604890f4a66322a42b8532f8ae2058c996c3f111514cae0918a4aa65318148fe532786d60502992c043013d46c68d89254a6470254429c853107921864288860a6031c949805321894e17dc8cb531fa622437a95fc047257d4c7626181cb01594c6e04880c101ee090401a531981ee1cc407c438f8ede0e3a98bc1df23b14c5605889bb23b1)))) (q (q (ReplayFast.packedGroup 6 0x64010824b04b2020422d8cab1daa11f4773431b89ca024400c802902ce3a148cd8dc91de6062c0c78e431d8e4c6418d893d079a0efc1db89752802256c4ab83c906ba0f5c3b187df112a26fa6e4ce8502f237240bb8e82a33705ac0c28ef29d0b0244742943f077e024474294032336139449e895b040e4722a1fd4031d8e05ac791540382ee060c7534e859d0a466c278873102ce1394048808f287e08cc114855d0b7616fca018f11079205dca97540192b625d44b8870b076e50041eb8956aa5f39541908fe0a87f3a148cd8167287e243e2728367093e125c2b7890f04560fac398808d2a5e10c4a98c7a3059154be250802b00320084014842d05760bfc1e487b30ed225e435589712a4e253c34d87eb212d50fea968e85233613c410f943f280554b61d79164a8071394048801900423b9c76a847d010632aa8cdce850e6213948cd83bf22e5466e0488eb302ce023c11982290aba16ec2df8f110792466c0b88e551df9466e72a8e8c9d0b059c272849f092e024400c802901f215c439591851d0a3ace759816b02e2393a759ce4302fa3a9a742c167092e127c2b8856b0052006407c8091011e08a42dd85bf21963c441e48e8502e2468477e4e85a3423a32272ceb31d0a02340488d3d09ca03ac079849f092e466c6ba838102f6255c6d391a30ae13ace27280eb1d66500c4a054e390e20a02759ceb309ca03cc24b809100323b9c7538131195611f422a8ed4a80705e40bb8eb309ca03ac079849f092e500c2b5857123460c84791821d287f255c0a38946a807414c7a7813119ee125c00c847d08aa4022759ce8509ca02440468eb3280634f2759c4e51d0a02440b581831d65500e0b69323864235d28e4c3211e45466e19084e49d670c847634e8589ca03ac4a04e8386423f5a6e4c17102f23a0a490c091011a06dc1119403037d13961b58091011a139469e8921064e35d437683810722255a490c921011a02442728d3d1a520c4c08e8dc9093e125c49d816702ea369c7428d5d0ade36a410e8eb29d0b02342728d29012234f449d81751b4e36643d787a71b5a1b2c6d8493b87962502490c08d0122139469e8313023a37241b5813d1aa2042c0e2894689cb0c4c08e8dc906d6127c04884e51c863b9c01e84b91242025441b883b107a210c428886d01aa037400494ed015202ac75c81c305aa3bec49d813d1d4e043c99c8ef52392166c2ce87c904263bf42018bc18d963b1c15f8ef89277136c0488bdf1c860dac185849f092e0adc19386f10dda1caca488ed509be3bcc2b882230ad12486048816702fa062c0c48ea71de63b1c49082270b7e256c77e83cd0ffa25d2490c49f092e3a12272c313023a372424f8497264639e425c84e502ce05ac0bb81791c9e39947418921107e20dc41688431276396c2108bc1128e0874742c3cd0add2f060e181cb1d0a16ec117493b859a53b4056800b028e0aba490c1771cca12e415b8e5b059a025c8cd8007108a05241628e8889cb0264189811d1b924c8c73c84b906d620dc42189211276396c272800f001202a40a590e1177f0aec744493b86d60c4c08e8dc92646248441b90cd1d0a210c41f882d1cf212e424f92d7059a53b473b80ad2376002c0e18ca321e63a2ca0b8ded1d0e1b4c7464921906e4334742883d10da0474016802b003204f4727810f12420714a1f44e5862604746e49323106e433474291ff1cf212e41b5849705763a2433384e5079a0f2c49d8d5d1182148474144e5a1aa2f045df8091064e399438486ed0e620e04a71839113ee43840a9823909c93726048808d011e37246898dd7264700f405c817126460352a95d1770e91500e075849f092e0dac0d7832728061cc42b45529888a111ca56552792d2259c01a5525901243c220ec37310221072754c37104423aa28cfc1d3233e548e01180aeaa431c8c88a551f8f9a07842cb551d868a1442a7ed4fd0b01212e42588deaa3714841c094f9251e5062a8cc375069d545e1e28434aa2b061404c5513831e02623d6c7ad0e0d54460378034aa1f0664897550d82e607141ff81232a19527e261949eaa1b2464106884723d5438e0c090e28917100424554198cd65062a85c047142948ae1c0866b2455542624d8034aa0f3fd4810950585be5022a81c0c1252214e43dd9501a63213dc07c54ff804a10e423554fd91be212c054448b8f0a0eaa244c4890022122ca7c838110ca53ee41682b4a9f30e040bd8152a9ef12b40d0932490d70714108886b10d2217c42180ad014e1214004814ea9eb03140e8815ea9e7061c91748ff833623faa78c0bf025a03f2a77c179029d53b616680aaa9d7180c2f88706a9d3086452154e780921162910c3c70f6d2246048853b070e4882247c6670702123c4488f75105a054c007942aa9cb14840b7814ea9c705ec3338381245521060c385a30a362102a70c18301354e6e28d88bf1086168c99c81c900ae4e6aa6fc1170a212706234810f138153760c294db8a964b1696288d6a9b3031c26c54d78e5213eaa6ac1df1485534e8db8094a9a30614a22d44501311f0e08387c2a99f0d643a4534180e24d02a66c4a908a94fce0d093f2a9970dd409c54c9a19a20daa63c1e902c9531690f8626a98705dc86654c1809e116aa5fc3811df152f6017801d01f94fde9fb8318a9770e340b154b9a0b2) (ReplayFast.packedGroup 6 0x19c03290d705220222991c1d70a6e06540af52f18a36511a903c045240d48560989214a1cb011c87252df8c164a1c2ca52c38c4e197295bc379079143b602490eca51b011443c5283859646ea929c0e10069154e2a984a2a44b34a4912524f80b24ce291bc51b0a95484e2239212a393070c05747d782d21f5a8dbc169267546a63918754a347110c2748551246d466e21e851b0976223a8bec05308ad457629b93dea1d3129c96f4f2780921152755c4ad27e53a7e0e484c30b46146ca7e4e8582c2059406081c09d07130c0544e438a364dba6e7c06323f137261dd92f683ef24e40fb93889a7b03040ae4d29888a01cc9414d13821e04f2639c0911d5531be74f81cb1e4d1e3e3b1878e98db1c4c3b1867f0f193186048808d182734c49294c0f8e6203cc9b5492181d6248239cc2650d2e1ce25eec49f22ba086c2cb4b9b8e1a19145cbc3630e8d1d361b1864b0e991cde1f087368e3b1284047871d05d127fe08b81fa93f7041409349f3925645d43a449e585f226de4018faa935f0d6c325871110064faa4c0c3ef05c9253e38b831688130d7c385839b0ec61024453878c92731c44183490f902e0dcc878488b81d604f2435c0eb036d1396048808f1bba0e046e743cb835e2f621e0c711299d0ab63b189be82970fbc35540a580560064980912304b900560468daf01223bec00a816b1eae05c4745802902ce006402e80f7026233fc0bc908128fe404423e905a802b024477d808f1c5a02346d780150002002404d883721aa029443582bf1fbe0e049618152814b02346d7909301223bec00a8001013620dc333808f1c5a20fc416800b272e028c052921921020f042728cff003200844a08947035e06d49274015811a36bc00a8005251a023c716910910d60adc15d83c0802b139467f83cb0b3a024477d8c71011e38b40468daf18de026c41b8843219a4224435894f002a3d5c0e2890f0151005600c8021128200544a3821503b6078497840159272127c0e185971116255c0a582ad0029253e0478e2d0156243e25c905a90d7023c7168fa905d20b344a744e5892e006482d847d0902404484785ff08ad0f2e0488efb011e38b42728f57038a02346d789671282251c8da917d12f202641e5883d210221b42b185b9042225d43f3909690af12e495b9208879702346d780911df614842728f572a2a511441e84db10da0f2a272c4e512ce250410c894689cb00ac00c80210052549c0478e2d01223bec0e59089011a36bc02e8019005216ec840852112a62504111893d288a136c06880fd1d150f2e0488efb011e38b40468daf00ba006401481c52302083c9d18e8a876f4714231439382de21aa169c2d313e50c6e0e589ae85a727941d289fe82a7442486a82b3055e1234007815280bb01741ca808d01220c6c69e808f05a6344a02ec05d011a0c6c1e58d7480bb25040468091063634f42728019005201741c983b7078646146ba80f902da05ec6a8890f1b4d0ede1c9805d011a024418d8d3d09ca215c0b682331aa10e4e02e831b011a0edc02e808d01220c6c69e84e5003200a40b9817b1a520e4c6d34857811a0c6c1dbc3cd1ae90176607808d01220c6c69e84e513f636c46098d7518c226042df8da702ea24f4046831b012234f44fd8db10b7a36a42df8da70a4207f44ad808d011e0c6c68980911a7a072c6ba8db1172e2e6c1ae84c30b3a25d4a0083b7101e255c4bc83d7280a229442b805d024e0414a7e4981811a024418d8d3d011e344c2728d5102de07146d38bdd236a26dc103898098c3023418d80911a7a36c460983bf1ae9304e0b6817b1aa216fc6d349fb811a024418d8d3d0fbe4c0472a952d077e35d41c089fb0fea27fa607c08d01220c6c69e849f092e15bc6d3817502f64c8c6944bf38a4253bc8db809897bb127c24b87a7277d2f663d3856e975b1d943e04ba9aa561032483cf7b08f63e9239bc7650af61f02198c7250e6d017e483814e80bb017402f833092c70fac21943c18122258c1e0939705aa3f7c1c08efa92c750ac15a866b212524ee1b683268e6f0db43ad43c1812252fc7ee43938aba03e218dc3c109ca023c39b8ba9175a0c6c6fb838112ae092c1c9894a86370c6c49d4907890a02a239bc31b12820f04272801900420f2c125808112960b4c6078c13199600dc02c809b106e210c1c98957120e210c49c82ad002a052c39b80a8920f46ec39bc4b91fa90e4e49e83610122222c8b291a3072644f41f7897912b625d48d48947129e1f9c08190e885a7139424f80910702255c445916523460e4c89e83ef12f2256c4ba91a9128e253c39b82d30fce072c16a8c6d17e631cc6f68c60912b0b2c18243c181222f745ec808f1bae0c6c272802b00320084014893d12820f2c76388950a7e0f044ad82d312ea1cac2b1952704163a9c0d48231064e3dcc1b4836d04b215d44a5897112d6191440085b52486509a169c93d06ba02441cd895711160e4c89e83ef12f246a44a3894f0fce040c16682d287832254048831b12820f2c763831307fa241c4af8099107e20f444e886d07820eb2483c73101ea45ca1e0c77d06ce0ff429f894109ca24f404780911bae127c24b84db0e2a15a42ce83c1044a032c75382110206072477a93570b72258c77e8589120e1c941e4489581220c6c4a083cb011a06fc07a84e5092e)) (q (ReplayFast.packedGroup 6 0x54e1c0817702a64b82b0dc27b112949d63c09274aaef0c84abb5579833a55e2a9ed53d1f2a11f423d8cbf2c2e3e92b0cd4172b9d55ce0b8937125c107760318b8d008e4c5c2228f2515a20772a9ed53d2c32337cab9954cac33018ca9e90590d92437482b52378b4648daa9ec44b0d9e54f2b0bc06321b954f6a4594b918d254f2b0ac38102a5584e0318b8d262958463679590ac1f05dc0b58f2aaaeb065caba560d87ce0ed61da88a8ac1706a42b65609889a035ab01c1970a623c12abec5d7089a55f412e54d382d6534cb015607889208f401a4669836e15b2291c6690a46223ab02c53102c9580e0b588bca89b51342a556019ba2118aaffc367069d50d6037846b281209d4a20519fa86a467aafec00b272d57ee06184f6abf316ec295921eabef1c1c2fe8750abeb0e04a0c55f38d4a196aa03c103280d57c628181c3297d50d600b94348a93148426f81750a9157be18e80faabdb47c42cd55eb8e861cfc2cc55e9849603ea47bc8f721ae0222af3d18504b91d461a786a30ea2196aaf2c78902f6152aaf1c80d05d557860e9943a9377303c193872b0ad9077604784452812290c0ee89bb04de09d4aefc93108d92e360238b8cabbb0fa42185183846a460aae2c4011e99561e26690b501ed48f60b695c5247a561aaedc17f01ad576635b905aabaf048c73c55d583d21652ae9c02f28ad57461f687daa44b014491255cf8d6a3ea2ae6c6672335572e3bb8390ab93187423655c782da57161c09546a23f24c407f80f906d6447aae1c23d0ba957063e5925eab7f1f3c3bd55bd895a06cc2b8535d83324d722f0c5cb0bc21832addc7532b5d56e63dc881eab6f505cadac6c920ad567609a959cab6708ec12e55b18d9e3c5a9c2c345270956be3e485b9104956b643b9396818b031401a55ab86160c3c12e55a98b5a3eb2ad3c045025a02fc07c55a5853a0a341a755a39b5a56863678d64ab2713cc3834a158336058a0f6c1ed142a564aacfc10b069d567618e9456ab0f071cac3559b82fe48baaccc4c723b5123e290817b091d565e36386b51f753ef636386cb1f7956563638fa4a1531b0c36a90a8ab27547c0fa55918daa4232ac7c5a7171d4eee48493bb08d556361f782e6ab1308d412e41ed808e018c0f69588942b011c0318a15098d562e3618daea92f0c84a4b5589942a0d3aac3c16d245d561617191b8a44b023c0ce91db018203fc0f181e72449337e2258cdea5e705bc01d812301724bcaa91c1e92a460592ac1c9310069560623e8cfa99bf5224a128cdeaaff0b8c0f780b4aafb0c4c06e46a3851e1a8aabdc0c502c955e62988570a28f185c8a34581838e14942c052c983024b22abbc0c10336515a964c4df259155d62988160aa7314dca9c557380de11ac30c9047288155c69c184a2a883290ca209408aadf11ecab6c46f206d40ae815847108fe337a815d02b08e633baab5d54d08fa55a623d8cfaa6bf14c49af55678b5e100c1085565830606247264ad1811e018c0238bec959f2b3c3188ad0aac7060c0c78f42aac30704a9c81bcaabf00fc0bc92c52abd4e8603593a0aabf14840bc854aaabb02d401181649d4b01bc52181d91d493c963a0874300de11b2782c1d302c139467288177031e3c12728cecf02f23f9a723ce51031e062c7234e519e4a06247284f619e5a063c7b0555b899a13daa7dc03f02ee0e04a7d809aaab30b6c0ee80b485470a8c0445557a8120b6c16b94d500de0a8c235846901121d0485a870521ad49fe098927e9ecb167c2d58f649ca73d740c58e528df31d0423642a3a8120b6c5218dcf00c60a9c151846b08d21be408b90c892471114031808f17da248a984c4ab261155560c292c8aaa719b490d5551896a553e292888eaa9b415c23f8ce8aa9733b4679936f8a3619ac9b75549896e12cc8214eeb8a42146c77555478a4a071c0a85545889a153aaa1c311061a058a088c1110216515a84dc5a70b62426aaa0c0af03c63a92a9fc1e9015d54f60238922aa7703040cd8051064203fa97ec53b25f954e60608164a59f26ec96755378e86045c1a753dd8e824f72a9ac4ab0f5e06bc6ae551f825a49faa81c5c1045d53e6085813ca80b044ca0253ab8322540a915c17b24554cf626193aa82d305a499e52b582de4ad298dc051263526be17c89ae97e705e45f944098ff210229ecc4ab27b1501e1b2940683ef0d640fb54f18a4253e2052d10f014953862de951e8913004c2445453806e5382a17c47528a5213601c884ca58f0114a17407180e24b1a92ac04124a9174e2e9947e8e7318ac39c4bad808a53c249cc35912710f861f08baca8fb16fca3e540b86b2502aa0fc10f283d495e0eb9256aa6707bc1fb80b4aa5f20548ca54cd809e5332a60c4a929810f3e39583cea3a319cc8e849318e8624c28afc72122bd54b656c8abd0ff22b6a86ec04721b953ee41f866b29f554ae08581f8aa0304749a254fd8a62065c2b742ed87d20bb2a77c6f10791533e1508088a97f146c2c0547f8eee19daa1fc69b0b054f7e02893dea80b043c2859500a80701140415401808a04c48d74a1194221a9a9f9c5cd0ca642e29f5c5bb0ad546c601f91b124dd4f7e1908d2923d2515a9dfc5ff13614e8e2d68548a3b706748ed485390a603529abc531034615c299dc195070a07540ae524da676020c9268084a677) (q (ReplayFast.packedGroup 6 0x583e53387f114ed488e2559222891b05340a8800f091a0ad2766d60f1d9a060c75743ab88060eaaa72d3b502c542c619b813e9fcb0a5c145834e870b07541c295748c5f297c3178a709ebf071485894e49e573cac0c1818f1ebd3cae79581851fc959ae1d981649bf706246fd5669818e13f2242c3810909599e2d8903caccb1c7c3da4487818206440b14485890a121c93153eb808a569c07f8311069d4b1629581a927d5483601f818f258a1e149065663838e3752b30c49d0ae138ce25b8e32ab8319acae04879808a21e2b2fc0c1032203dab2ec3b901fd596e0988088acb31bdc27b5657839243fab23c8432c8d562618e9588a6a7011404293530111595635a8fdeaca74c041e4872104b959461f686aaac9f1e4c411564daaca3f52b22c2d92c89592e0cd9210ac931d0439e865eab8300fcae05647a3b6070c87f564585ba0d3a772c06b07d63b92b21c1c516e159060b1963f818e1c1a772d3dd1dc957fe87883c90e4615c2913c0512b5600940359226aaf3106c182532da3b64d7c99695789dcb0974414c30b2bfd0dfe037828b0c3a3b92092c5b924a1047e08f812506fe20a2b18c097106e435441f882d16e23b9aab6c75326c9451e0369146a52705dc5b84c53a11207a477d4b71870250ac007814c96df1e0c20183ac85df042c09c42a385de4d8c17782a3281243ba151c2ef26c60a8a16bc47f19e90a8e16b82ef0546553216bc2ef26c60bbc16d82df05ae19e401f809308960a6c629842d056e4a4c5b78fd521de0b2c7928a431d4a074c5b84b6f807e11f487782cb1e4a290c75281d316dd4a4e047833906761d4c94994d5148601bc0e9956c98a70bbc16f82cb18a600fc15b8fe12c7e33d4b18847303a6290c818563f88fa1ad4684563b885a228aadcc6eb0dea1cfcadc556d888a1d4c96e85bf043a12c41bd824504ae096418e80350cb6032430986fd09ae19dc2515557831e05dc7744dcf8d62415a5b8c15317a92dbe5b7815316e1314e3658dcf05de555c16f80b128361b146298c51259e109c14b8304aaaf1b2c6e786b30d8a41c20eeca4303b20772151c47b08fa55b46338c6519f60a8c09b8ea49b9f1acc177955721de373cb1d5557aaae411c9e7563ba0b658be237903aac4741542379034a79f416c23e8cfea1df509422590e7a912338266fd05508fa33e264cd0e71a012fae5f58c9908e2338264cccfb17d711fc239903697d3185495794590d4e284428886fd0fb128ae5f48beb069d23e6261888e85df0bbcb11905d2c46326417793cf11f2439490e90ef00ca28aa47cc29b007e337c30a8a470cce197432f8023002e175c98082b71faa1e0c34088f911fa22b48ff844f0136136c0b3818901fe39e2b11cc9905de11ec237847d0d9655f68488d01282e40f2515c2a7119e3124622834f10f628ac13c4c99aafa326482d53cfac5e553264cd57d279e199401f95c12c4632629e7d57d279e385aabec47b08de11f4abe8cff207658fc847557d88fa00fcabe963aa5971494965930cac7f0a6cb1ec047247d58eeb118c9a87f707541fd4b85804611a25c1cb8517060d3ab1cd3410a1a11b2b1bc1891fc5462e8c58e90ac6b1cfc356563380d2020200ec02f003a03fa74bc189031e3a5ab18c1531de121e60d48878ac5b3f4c0ea91da99e7062404d42ef99e60bbcb16847b2c5f58acb12562daada58ae03490e4aadb55b4b1256298d6a423ab12d05708e24092b11c0470532021403492a2ac3f1cf439f8824a79f4f3c8e54cf399e60bbcaa65581ab0208ca90cd219106d28ae4678a2aab03042c1174cf385de33caabec2d52c5533ce3639580974f11ec7144b7fa0a6137c73c4b7b8c2a588ca2c962121650bbe216803f05360bbc2df928b16f6011c4518085243a43bc8a6923f05960adc0118327254658bc7ea825d0bda2dfc1a3833d07de0fd4abe4b7f9892311443d4b7bac3e326c5bf8b7b16f22e9c6798665007e33ccae0c4c519d70b5450cca19012d2e9e14d962319bd2dfe01f846f16fe00fcb1582d519fd2dfe14d8ce116fa2dfcb158615148e0b2ca2c865f0d5a01ccae042ef853610b401f8ceb008e228c044808521de48fc16582b70262008c0338ba705de0d1c19e83ef07ea4a4c3a7936b04ba17b4951962f1faa55f6aa581531dcd552e97e8164a5474a8c70b4ba78126112c33c8ceb0962011c14d808500ce0224098812f023a10b415b88a3059648fc877921d007e0b745d3962f1faa58943c4818f013620fc41d88fb10a2552c3338680aa97175cabe93dd177a0d3a5d3d2a3174a2e9c92652a388de3822675d61f2c5a58a414d842d060a0adc16596310cce00fc21d8ceb1faa054c3c4818f1952026c41f8837107623ec416954b10a21a049cb85bd22ba075c226800f25463282b18c42d05360c14165962f807e58aab16d61f2c5210b414d830505960adc01f843b0cce58ac6758fd5031e054c04d8ca9106e495c676922d898648b2b15c4b92bfb025c41f8837105a210cafe5629ac3e326aafed5fd0155589e35a8cfeac4b011c6258c4d21ae020494f8021004e1d4c1bd831f04b257cc40f94210f714536098914cac3f589423e844b2c3d589623e8e16ac3f587c14d948918923114b11c615148e197ca2c80730ea60d3cb10c2dd0f961ab2b0fc03f012e20dc23e884325a6416ab0ec6b51c59) (ReplayFast.packedGroup 6 0xfce86a848524550e1e06083871429066e0cd8d9885b7061cb42419b87e6066c16d88b51b9d22de9b280ae916b271c03794b3117a00dc45a9677012a20fc47d8053056e199435988b6917b162c05748b7a0ba01bc235861929661434222808f17da3c9433c842912021df434085d708b2115c89d84930f8e4bcc2cb48b580de54fa16dcdcf07e600dc0cd89c70fae170c16d9677056e22d216dc2b71faa060c04a82b71faa1a3c41e91030d660b6c45b48b58b8606f453642db888a01bc029808f08d618645f68f2526d9066e1f986650cf21a3c9b188bd0962066c7fd806f1e4a19e45709053188a52cc23593e5030a143430c8613107e20f447d9103116a3b9c290927520ba10a44be89010b1616248dc881f05b6497a4bec77d0a9a113434048b5888a023c29b81e92a7251fc251419b8cca170c3eb897d1ffe3ff49f28185106e20f445a8e432206267c420819b1fa925f6332843b19be414c9f28e43106d22f645e92289203209c41187530f9a0d3a45ec8bd00de3c94a59846b0a1a142430c86130d66311482e84290b724a2c38387c72c9d22f601b936312023b9c0b58095106e19944be8fff117a3b4a4bec66519be22f47734901a3b6078c9af830d1e4a52cc28884eb244922d686a88b5117a390c77448bda1aa22d49b848b7a0ce210483648b58876004445e8ed290c3505428886fd27ad0fce35a83f28faf58c482a476ba59a15c234ec5cf0c410fce1f98dce8d33015401a44838a22045c52143f3a6c633a473c8d9900b64094430812302fa271441e886d0906130434786b30d3245149b1813b00de11ac309861929663c944e2883d10da20ec428883502fa048c33c90550a120fcc521859103d206e457143f38b3a023c29594150d3a00e409180dd01ae0c4c05b8009017201ec1f9827b116e165c3e386768d3b167426d84a5293a50542b485fb0ed6311438345b3a0ce168c836448380de2184235860b02fa271441e886d107e20b448091ff0246112c332805b0d661f5c2d9820f038602d4165869d0aea18a424188b5238a0f8415945b38246016c2d993630276414ca9f8ee7037214844be88c08b6715d4314853f0b6522de0e181e903de08345ea953707fa1d4c1bd43f39de207a40b283f30b2d16ce24188b70b651f5e3eb9054abb717fc62e47d7938a20f4436883721aa05f43eb95daac63168c82955db8d1e576c8a2d145041d576e037846b0c323c942ce8c4520ba3b9c9b6d36d2a830ce4aa0536d80de3c94214936d0ea64b7441282db07f246e2ab9c6c719f555b6240900caacb1b1c6d548618d6a2182a29c1811b054bceab6882490c32184914cffb15c34d8caa648adabb6035422683a50d01218615b936319d2522491488ad1faa2b848a294531a4e35fc6cd8d3b2576218497954539faa00dcb1851458386290a456d363115a33a2570d56502fe349a456cfd5245206dc43a9489115a35fc769803728a6054c41f8837059620b486a91b915bb070c5b848ada6c60a6ca4494b310ea00ec6cc9453107e20ec47d88ad0d664174ab98661283e1d3caeb914515c2113456e5573887619942eb8681089e1df426d856d1cf23b9c2dc957320a948a614d948900de3c94521940903860b2c7ea86651b325934a29883f107a23ec416886d0d665a642eb86812452575c10656998cc241743a98c452a8133c635d8f6680b74d8c02d8cb508ee3d0402dc05b19e24d8cb4c9691285e4d8c35a969b0bee33f2b4dc05308ae129c67e569980b65a6c9b1846f0d6a5a6466c54798bea51e2b53c46f19a55a6e02d936319a257569b1942480b70ae423b805aaac703040de54878d6a403a02dc2bb00b50c56253917c80b70adc7ea847300b633c4a438d992ac6514c23c883f106e20f447d910320b212f421e866b111e1464459905326de48ac3c486810bae415c028829b0cba182c18a85031ff6116426d854f1dce41542ce95d4a90f271c7fd52c388de11dc669502b89b65332678c2b919e126ee1b589ba99e35a6c6cc969b08be4d8c961948719e240ac6684cf1a6c633bc08086b119e15a960f480b4a90f4b0cb4d847920ad4b0eb4d96912d364b0c73c4c5d80aa3172961d6a502fa048c4e2883b10a24b0c2ff9486a58700dc22f948705361a3c02a845909b60374189825d047a08ec96156a5ad363d02b51c5372ba95a8635d8ca4ad3f1aec67d569b88de5a6ab4ec47719215a6e23b93632d321ad467e5699a6c6040466956978d6a36b2870c37d21c15a562fb8452ad27071c8f65691a6c633a2b47c53703d2057ab46c1e92a715a2e3c48fe087571e0c1d55689860a01b4214568786c60a02b42c7890a9d3da63638f68ad071b1c84756818d7640dab01c37d2c05237e46f87d6acff110c0248becac4b14940e3816b0982534c04a8011106e22fcaa886910b054a3e0b88ee691bf160443388de9717043c28a414da51e05325c4cb8b17120d3aab7d56f2c4959f66bc816d1aad59ee0b88ec8acf31afc84a51918de24642a8fc42d0b7e08ca71dce3b02ee063c7225373aa3e4dcab3bc16b030a3ba284dc159036d417e0b2815f032a0e323d6c58b0a211e6e3cd87ac9c9716b484d45af8b5e417a71fce4b02fa05ac71f4ea3830a39ea725cea302e2392a37fc6f50dfd59d68d88bbcace70dc409e567188de30d2b37c165037d59b627580c301f1))))) (q (q (q (ReplayFast.packedGroup 6 0x4acc036958d24614dc609d8a4ca5e707a42cb4821a22a2082928c5bd24a1491e9238c7e8ba309c42e88622a4cf026441f883d11f6440c9338680a5e306d4060965d26bd21e62788878a517011492652758e464df2931c3730e42206c1e4522589f20304ace809123d62f1c890804710f64894079812d069e569411d825d006a1cb4909522589f2030489093192aee13dc26794baa3d71bacb2c4bc78e0a1bcc27b4b6d82f22f1a5b3d1eb16ce2d7c3f88b6c96cf1fbc4038b66a3d7200c40087e916c50436085810d015d34d66bb8d2302ea34d2858d0b12106167c82e50b18b421694829507ba11641542d5907aa13719bc2ea4e91869242c2741d5ad1089394e3658fe099031b5c7f048e18a56238263fc443094a4ff263ed11307ea02ba634cc691ca6355a634cc691b6a05f47484c69830206146964c3d808e528a61cc5870945135626a8113019130d602c8e8298531c8c1e4487d951e0bdc545486790ce21f49314c1b8146307a606c49509262e0e1f683e70ef52df65be80a30b020a8c6104b7d981a2e0c2408b7c970730343b3833f067a0ccc1a08c35170530363b3962b28c231923b3c05505361d9a003c8390972025c04c800702ce4e520a4c839012e001c0a44bf580de11aa0a7c85f029d2f9e02590c3034a2f6a5b9c4a9226116065b9858118412f6e379870506160c4427b80fe97a300148794bc985962ed625c91ba915b14dc1868311115916065da8580978b0f2432d430f861e0c2c028825c9787023c1878311088a54425dac04717692eee33684ab27f92ed66348bb308f631925d9c30f061617e49c84baba6c654f2552caad154a0e7c5654ba389522e1e0c9932496e704046344aa992ae254c1cb895a85f70e5c17d4aa3867e0ccc55182bb055522e625388b895470c3c185860504b922e62fb8456915b075c0b2487f8b3e4bc205ec08f2515028e05188ad058a02f233ec4a70bee1a32304c87f05f502f605182f1067a0ccc2178bf511720cfc60883ff12b62e1c05e867d05ca182454d86850d860bd4547824d255a0aac8d682cd176919f6222833d066610bc4ad833f061a0c2c0378bed00a218245518aa92882290c345839d2692426c91240bd81462fd41ff867d16e602f233ec2f1067e0cf4172867d17452e1e0518bf518220ffc178833d066610bc19f830f06162e1c0238b7305ca182454d868704ba0a8436a82cd17652e1e22f80bd820202f25b9c0a317ea0ffc4ae8ad094570164a7648b9858e028c456c6cf18d11c0e1ff895c8d330bdc4a8467d859a2a6a304c30d061608365518aa9073e2aea051cbff0d322fd49ba80a2828b023445c40a397564ed4051816b0132083425c81c5106e210c0548057067a0d040a281f1008e25244a38bec841b028c0e293b502d6215c5be40a3814601849da84b9041a20dc42180a9276a028c030843d038607243048bdb09720c34188937102ce026441b883d1086440c054933903861c0c0b28b8716e5028e5ed80a3276a4dc40b3867d106e210c4568a2b16f92e1e28c85ad289928ae25c830d0622016442b91bb2672070c165848102ca127429b8c3918fa1ad48d68c80915b2e1c02c88572672070c30440a3a76a028c41b820d841a4dc433ec1670131083615b91d51789028e051820d0cfa2f6c381c30d0622581233ec33d068207c40488702841b028c42193b509720c341888bd101224dc49af853102ce068c5dd8165007a27140e1883f107620f405488fb10a221b402b80092cfe306c6068c3d0cce5404456820c8147210c25c830d0622028c0549339038647ac0e1860916e64ed425c8bdb00d2070c186831101220594b3f92f30a3214dc5e4867d17851826186831117ce49d463f40a3a76e31a402b800b22120cf41a086092cfe02440f893970146251a304d3b50c121b1c35a8c29282e30b2304c30f06161824381801905320972381c0472559182638186f3067e0cf419983410c12011ca0b92ad0122570451553b780ae2f44048967f18e94ed615c8b98a3d72f4493a8c389173010c9564011897207148f5884523f601642d6816f0a424ad42a580110cf622e29bac2bb17fd4dc619e8341061a0c440ae93b52a854db616a866b143131d6b388c20984f4edc41b4be1838654e25e4c30d0622070c0e281c9179249d46134b73861a0c445f0927518e91d9e187830b26e91a665ff87670886023c187831116e601bc34c4c35890231925bbc4a72d292dce9b6847718691d9e3b38bfe919b12ac9a4476798424d8c2c0c47d16f902f605e8b7708de2dca05ec47d08ee306a05dc525038e169c25a80372c4a534c0b58011017a02ec9048837107a435445f954f10da551c2c085830ece08441eb87f108c611dc49a88cd0a0d4db69b18b7ca55b0c3c188844525594bce222830f0622011495652b38a6e548a945c0632cfd49d629b8164a4bf2c7c1cf8b0ea0db068c8365229955a2a941cb8ab6a44b0c3418591ff94ca298c1cb8a66a28b050407b506d8a62550a721c03f013653ec41b800f21aa53c26e7c0f906d603fa2fac5f52611337e2408daa95c711f4ab64ae1890241f250ad56919a5267e0378445011e52cca7f958283371ad40cd497d8852209245ec5d7256615a20cdc19b00b640920cdc19b2d2122de41b943c851701bc792828b052e22da434c869041d22d62eb84db08b1) (ReplayFast.packedGroup 6 0x3b2c1138131082a03840778993181e582c4e387b30dfe34a4b4c4afd86d62bf40a04ecb85365bda561cacd158615f45414afd86d60c9c57e89c70dea4d7c07087591326303c9b182b903e23b2c756825915f7526c76c8fc71e6e380cb548afa9d970dac14c9649061609649a98661082e0f22756cead2cfa350a756cf291d96060c7564f2982ee05ac7944d859db23f1c0bb8d84adcb1cf439f881c95fb0dac19380ef181e5bbcb7d82bb15f952be2fc866095fb1bd43ac94af06d60c9c15c8afd26025b941f689932de65bd4b7c56fb84b21162b7cd01f2def096433056f58f6e1724b7856f38dea1d64a57836b064e0ae457e8c0f04b2526a80ad0151bb23f7280ac7850f064052b78cf5d0ff61f8c59a4f5d967e20045994acf959e3ca4765816f1fc52b3e5678ead02f63d72b77c36b2dde0a640a056ef93265bbcb248c66addf0dac1858417064e4d4c9934afb838a2b92567c18702da3c024c9c62906622b3a319c64d0c66264c84f8afa8c77187433694e50d5518de31b863a83e30fac0f856ed8b322ba47ec56eb8e8657acb74cae918c518de31b864f15f55b9e26c877b0e0d539639f83ed10512cf61f4874104ea20a256ac63515a907c6a7281f095fb0fac20a8d3d182518ee57e863b16792b3e567825916952b3e14c932704a618fc1b5830b082a432456756e585324c9ab6cc5d70c7a5b628bdc0eb218135166a2816d1ab13476b72917b1a3a05ec695517b82e645eab72c1891c755b8e19386f101915b866308940adbf1f847f056dd8c7e2b3a588cb11162a1fac58c54e5a9ca057284fc271213d5b6e2229450adb3275c3208a34adaf0dac18584452682494ab68c5470a8a287a84fc27724a52cb62a38545157d2cae35a909e8deb0f9c1c68b2b0dda1bd41b5832706162cb29adc36307c92cb62178fe526a60502595c21b04425b441f38b2b242244f2595c49926b52bc6929849924223bca575c3e707192ba65748aeb165615f459a4aeb8af615e45964ae995d62ba42bb8af0adab03840778c0f24a6549c4b089452da7150c7eb56d186d60f9c19386ed07195b3eb668a6d0a8229a2b66ca751582150c56556cbad963e1435a8f78ad971b3c35b9004ad93244c48e914f11c61f0c5418a5d0a8616d2b63c36323192c9e3c4818d09be2c9a929c0ef24a55ad613596b4ad8b146c2cf96b0ad871a143db55bd8cea128aa1fd0dd0bfe0a844d88025181e097246dc1c90a3612e42d6884511b650fc05654618cf648da42ec52b088612b404681b323fa13c4a30856b2b7a16e4a10885ca6b7124c9ad539b89864e6ab60d0d926715afe01f931126715af63aa910f0e3e1a32b5dd3e5030a4912a8cc0630162020c0428c7d021a5462b5cc0490bfe1162b5bc6cf1ee15ace53996b30f7e29bab5ac26700695ace53996b30e9a297ab59ca7304a60f0453147bf8e1a18f43a343e58d361fa41f287471ba21efa3b8c7710fa94dbe21d936ead63137ca2350fd811e43f2b57c7cd07ea165a9f7c49527dd5ab61b995fead573f1cb54c3811db12d4e5a9839716c13abe7ee83811d5d1bbe38086ef09ed3776a07830498df31bc6ee569b8caa45ba85dc68f21755a665f5900cad2b24c401a8465023214529cfcfe107023c329add13d071a030429d935aa6b3110c9cf9358a7cf219c46b53a58a6e4f9c9ae81eb05864e92b48c1db03c25692b42c4a71e4d4dee029937b08ad52d602988b8a2e3071c0b59171296959fe1f58430a1a74c34869949eacef1edc5654c7fa46a31fab38c2e3016931b626884cf02c5229e3fe839b080e229c6365463a8c626fa207c63d284d102e2078329081549de93b8fdd0f023f5a93bc78324ed597619b83490281596636782c71fb9593e2549324a6fb12949be55f9809258ca989c18502fa399a571c4ab26252a8e02a8aa2942b2b8c50a5147851e451a854c6cf2151565e36795969f7b1b3c7de558f83fa563a7b2c5ad1ec93a967928ea488130f5c20454138b76504a84dc5f121354e0606093809767011c5d953318a664cc2a1bc0bd286d54b60f095f8a6c31c8caad51a3822e54b2089c11326c12fbe0518bee98ab160462a455b8ab6468a9efc1a727bd4d6e048935aa70712749c153fb8ee2128a8e0c0b902ea47029cdd39b1d3e20dc9fd51af83a6290a89bc53100a613c48ed9137043a46baa09c52b282558c62bc8fd8a563130c421888f001a4ce2044c0892562092c07b56258162506c96753bb80d24eeab02c1c30396165c7ec52a980d20a842ff8de32552539aafec06921b917d63e588228bd317a42fa509b847a186c84d53eda3f202c49f655ad948e005c45c558389b62ddaab4ca1105c9551e38086ef09f55166a2c92ccaa5b162c96655238f025a2a958c01b2561544690e82a121d6594c33055019d6a3dfc0e58de4a9f7006c0118084a3d70fd4a414bc7a3d62f1cad254d38bb646c2a5dc3e907ea08c25b2d52d0fd21fc43f18b64a9473dec7d084df1cb51c161a087050a2122c601f88b1089d527678885008c130b3430494ec8d431a8413a869c870f14ec1c3535782fa45c44e252f1a5e24d5a989c7a3262551fe2eb94c0a8c353043438570a89b0b7c93e544180d24f029ebc2cd2bf94edeab0915aa76b14dc04894b6a72b4f4ca0a539180d211ac9f98084a6fb13c496241b1836244ba9bad53f03d2)) (q (ReplayFast.packedGroup 6 0x1cac1e782c70f6e1ee43ef8819102e1d7c1258ae5081e1d345738b0116522c9457a873704c20d8c17a864b29c624d2572cb3516062c845988af70e1e1a6cb00864b172d1d3656782c70f6e205c40c8b6d00ea0fac17394e515f1103e5728b19162a15ec3e0893522ea103c3a68b1304a62bca57cc3cf04b2092c539870f14c229dc6058a5f14de18f49ad4acf80ea539409c8acf086a08846078a69086a08841138a75260229b42a090830fcb1fdc3f28b40959f01d4445830b16da0d1c5fc8acf1a6650c46078cb104b2526c53a9009201e1e247e14aef96662bbc2bd8b428c9f193457c464794be193c3238b369a670dac1858b6d068e2fe409e4acf81d606ea445cb6d07d61bd41b58acf093a222a567cb6d07d61bd41b58acf0926222e4458160959f0dac567888b8442222a63dc5a30b3e3c52605ca6d14ba15ec53b4afb8e8a37441f04acf8dea2db41f5815d06d634f4193872f0036461409c868d013e0b2203acb6d07d61bd41b5816700ea089c5678d3d027912be257868c959f303c09c94e505ce01d4113843510322bec5b68c0b04b204e403a8227086a206c5674c0b82ce12b499294aa95f7059c6098afb0d5634cc12c92ec80eb059c5b683eb05ce539409c86f5181e01d421a8c7b1a7a302c609856d27de1e8c3558d339a6a35ec6a48d470d6e34cc0c18e9c9a8f351c0c18eb09a9305b40bb8d490d6e356a6bdcf710d6e3b3c796816b1af5361624b849f0ad534d669a8fdc981731ec03a808d181611149938069048a494a6a0d58f1e9d32c612c94c09817059c6078cb10ada1bd45b683eb18f634f409c807529ca09646c294c1181635026c2c1672861302e0b38c0f0ada34f412c912f29322a245c58c0b0af22e3c94b4d67864a0384077830b24a6581c24c849b2a525b9a6a0cd671a823ccc0b68ed69acf3f14761816f1e4132c663d90c302ce04e403a8435102e1bd45b683eb18f634f46584d41830e05ec7504cb184b22b3e1258b4b0cc22b3a63dc07527713096005929c98173dc47ee8a838d9e3f5203ac16716da0fac17394e502721bd4607836b083201d4193918513761bc45968a8302ba05848ad801b0926027c85a85791fb236cc0c48e8e9507059c4dd8cb11d5a3474163804d013e12441229231006a015c5414b2d82ce2cb4b664a839512302c6128c7b1506370c6fc4c7ba8aa3ba2541ca8318ef1b3c7814a839512124c0b98fe11fb258142d28a82984b391473d8e8f1b963a4c29284b9254d302e7b88e5d02e63aea601cfd5031a05ec7204adb9b9606246fc4ac39ee239740c48d66950305dc6b34a7f9ee2063c0bd8d3280eb1bd409c94e505ce2db41a383eb083201d498081671a7a303c5408bdd0b3254a45448ac314fe2b6c5d8942122d92ec60b38ab32d9a051c7794adb8a8a2b6c1d08ab10fee420a56dc5451fc23b243fb814715612b0e9808aad15922b342cb853522da2b2c1d096de9513124c2cb4a8182ce34f45408fd9173e50c43db8e67155a0e845654a818af242d437886fd0f6a2a045568abf15062b2c0a3854707423b22540ca7f0af62ad456d814707423b1a53fca7f150a2a242a187eb210515e65618579151215dc5404b9f9a823f6203ac24500e92b167f08fd90b4a3f5203ac167181e48c486181311a7a01d491182c88bab36a40bb8ef48af315e42bd8ac480eb0dac0b38c0f0ada1cac6a293ef21864c04185849f09261db4296845d24a652443d994eb0baa01d430982ab16962e060f88d8496db0dac09c842f10521bac19381310dea086c1108d3d044e10c4a728c0f2dd63054375832717be57ac0bb817b173e30945b68c0b18062e04a188bb1070231ec0e593ae984b430ca98856c973f2e7c8618c7685cf539409c86f5181e0dac1f48b3d085e20a4113821b04421d0c37595eb064e34f417282e71db25ba4605cb6d16e650c4a9e8c0b184a05ec5e64ed9a7de1a9a766c0af05c93b2e1f4827310513ab61b580e12dc5399e858907a9c771f8459a4d4380e6572260bc7f51eb92f8e02e8034973b350c6bc817b1b692e260b389bb1a392db65c48b9d16da305a5cec18f02ee2f8a5c8cc0b031e30925c4c34b068e2e745c4817b1721351624884990ad534d67668d449a3b347469a8e3b031659ea69acd1d1a6932c6048808d1a3a399c76481711aed04e602e813898f3016c6584c6982ee063c7804c19898a19946754be59cd235e40c58fe295fb062c7314afb892a59824c9c8751fa91f0e2be87c28f7728540f89000882b42cc33041f1942a553209ccafd0e5e1c944c986f5181e0dac19289b10f763b2c86082b903e2089c09c41f195fa1bac392872f064a0c2c1b586f51d961eec607899303e210547f28afb29f604fa57dc36b181e1bd44c98afd0dd61c9439783250f763b2c0f8841510522bec87282571e512bee1b586f515fa1bac39783250e4a430460789930f763b2c0f8821b02ba1054414842d002e019c15d8be483e3430415c89b1027304e46349363053253ec0f8815d15f51eee60789b113261bd41b58ecb218226ec15c822702724d8c14c94fb03e21eec7568afa95fb0aec76c8afd085a0dac19393011d961bd43ac821b1a7a089c098841501c203bc4c98c0f17cb2f9479494e497cb1edc7658f291052321c63c8be5183205ecb784f299a525becb4c4ed986d62bf4193842d2602) (q (ReplayFast.packedGroup 6 0x8161478330839b01d403e826704d60dac09c8343085e088410d822708620d2c37a8c0f230a203440b828d051e094407081cd00ba5b5cb5a8ae72db60b9a0e6c343085e086c1108d3d044e090403fc44508865b6cb4c407d86d604e403a8343085e088410d822708621bd4607830b00fa01fc8c2880d047603bc0708d3d039a3dc410282730af209bca948073048109ce75e817b02ee3eb48618d68840b3dc469e8a89225e4b1453f8a810a8907361a1842f0436088469e823b0862205c40687df044e07f41a581cd040a09049a082770d5a09bc8fb8d3d04e650c432f8b4d215241a2139c5d51fb109be2ba8b8b0af10906a938035011a2f744bc8d85128e15ec5cf420592a20bd44a641cd86860d2c139871d04de54a44b08973129a25942bc96c90e6d01fe03e836b027201d41a1842f0442086c11386f5181e15b403f8725083a0c9c69e81cd040a0ca45968240865308ec1a1834b04e61c746b3424184820e84764814714f60bd453c4241951a0bd454c420586d604e403a8343085e08ec1108227181e15b41a586f51ee208141d08d671d9609dc3568b2d156a2a6434d8fb0839b0dac09c8075068610bc37a821b0442089c607856d00fa2acc0e696cd048107361b5807500fe1c94193823b039a2a52120c545028e2a1a0e6c0e101de01d41a5897712ea00d417a8ecb153d01fe1b5813900ea0d0c2178221044e303c2b686f500fe073455986f5156201f437a8a8d06d604e403a8343085e089c37a8aad02720dac03a8343086210bc0fe85470e2a1f7c39b8913122a247447888dd11c616dc7d0836b027201d41a184310fbe097c37a864b0d9e0bd4361878b15321b8c59e860d155d073603f836b027201d41a1842f00fa10c43ef821b039a151c38a83a10ec60904495892522ea224c1c1832902720dac03a8343085e086c542438387be0e0a194c737292a0ca44df814714f107361b5813900ea0d0c217822715960dac09c8075068610bc10d8a8700fa01fc18483df028e2a5437a813906d601d41a1842f043608841138c0f0ada073469e8bb0839b1bd409c836b00ea0d0c217821b0442089c607856d0a8615140fe843104be0c9c384872f039a2e241638c771dd107362a187df02ba058400d8023092602bc04f8ad315ae19145cd87350b6a0d8c4898833039a2b6c68a45459d7634f40ae81611586006c249809e80ff303c560836b027201d41a1842f0442089c607856d157e01f41b5813900ea0d0c21887df085e088410d86f5181e151403f8b4716b60f7c0a383a10ec626fc76488971a7a24b41938709048101fe03e854506d604e403a834308621f7c217821b0dea303c385807f06c6188432286390c6627cc1204633981e0dac4fc89f716ae2d64397909f064d18863ef85450e162e5c48a88dd155609061d0878e80ff2d145a483df028e0e843b194630f1d01f61b5813900ea0d0c2178221181e29a41b5813900ea0d0c2178221044e303c120877d0ada01fc03e84310fbe07f437a89bb14da29cc2a08745122a247446e88e30b6e29943b1878b0b9b1b3c7d045b58e8a103e92185b4848301fc03e813900ea1bd412042e7932e266c4d589a1134e1c3c572424186d60d0c217821b086208841138c0f14ea20345368aef15f101fe1b5813900ea0d0c218842f04421bd46078725083a205c193833100fe096432e407f84760d2c13b89411acd01f6314833100fa0dac09c8075068610bc110864680fb0dac09c8075068610bc110872f064e017431940758e0218a4198807511163ab4207874d0e0204e41738629226601fc03e82530482173432189a7134a00d22e6c9a312d600d2173c7011116103c3a6807505ce303c1b586210e5e1734193462196961c022e6c0ef0c5253941298637227e1734310863b22ce1aac24a84548e030dac380872b15da1f94445840f0e9a01d46078aef94d21c3c5394aed902e0f22435c5f90cb5214e34d941c8fcb04e438088530fca222c207874d00ea2db41f594e50dea29b46058af314c9214e113881908691f9603a888b081e1d345394701981e1bd4a728b6d07d601d4445840f0e9a096443587010fca2c4c5768b3b16462cdc597857b13762b923f2c70110d6222c207874d00ea2db41f594e50dea303c57d885316222bbc3f28e3b16612bee386871916492be65328c0b14e62bce5728a7690a71c04a72886b02722be4579885295df2bbc5a148539116103c3a68c0f10d615b403a8b6d06d60474189813d0832214a577caef16662b9459f48539dfa36c47469083017200f4429926e95f3222c207874d181e15b403a8b6d06d6050420c96cf21052bce098881d08692b9e2ba8b8b15d11c06435836b04b2222c207874d00ea2db41f5834729ca303c185872504ae092c1e48bf90662050491f870117162ba4573470187d61664a56870109a6531432e4ae79362588c805486b9116103c3a6807516da0b9ca7281390dea089c21a87df1036298460783d504b22b9c5798b3b16462cdc42c89bb10d52bce1ea825915ce29dc42c893522ea509c5394ae7962e2d0c5828b39167e1d9434d8463126a45d4a134ae58fd62bea567ca7514ee1f8453949bb8e1e1c5459f486b9ba21d123a6c22110d5103e8bd840f0e9a089c86189ba8e9b103c86193b88e6f0d8ca4a440f80ea2db41f583d505ce539437a8c0f159e) (ReplayFast.packedGroup 6 0x4161b287eb020a27ec42a885b229e247c28286e10e912cd69a0846c96671c8c47b4b2f8052006407b4b2d9c8a17ec69f45298a5202d24a7c357129d2ca62a38e449643034c067898496334a8c700482f9d663602093d40b105e049a58ac367077e10c2095c12b00e92c4e3a08275069d2c1635382750d5506060c081871a45212e253937a8d2317443118449006915ce28d84b90b5a236c2b986930d2202b442585828dbf19b435344f389d613cc93645e7895206c2158c2cd27ae199c002800105624344a7645e38bc61b7c2f34b018cda12aca2e921308ba43f22f4c5e921f92b6e0c189f68bf72b6c0b885fb19552be62df8bd890432c0457145fba51e2be40be81711d4e06245828ed5031227dc0b88bdf15f205c417886e710420624561816716262c542fd817116323be22fdc049094a17ec2ae845496331b2c3638f0c962b1e9c4fb482182ce06240b8817d1d4e2b0c57c8b0516322c5441082b71d8520862df822f0ada547c9b184a509de35748f594832c760fe44104b1582e22c5477e4b19884227da58ac18902e22f0457c4b05960a2c4e15f8ec6960b0a8c77c4afb8daa3c2257ccaf915f605c45824b11894a3c9c27484ef232e01a4024849f0a5e2bc495693c10e0d2c163678ef89607443c8d494a88bf71294024919708aa17ac2fd84e908ba1e6c2b74b01a8f24f6257dc17103120b147634af982e23ae23b3c4db0ecd2b6e56d928e95e713a422e957095e31d0c3a0846695df130c0554adb95862b6c0b884812bb63bda576c4a50a5a14bc6d0845309de2bb256dc17115b52bb624e930308b92b6e23e8ed495a71174274923528292b0e0b8818b1de52b0619c833503f10c5e0698316957f014c25284f125e117a6296849f0bd12ad61b3836f04b92ace165890a955f4e4c8a14aab8e5213da3d5c7910f3a484a3ccc7990f56484a553c72b064d2a66a1091e0952f0d0c19a82aa8b1f163ca6f46e584c20bd4b434507a38a453c23186e50a0d0f2e29583ca951714dc0af4665854e233c14a45e58cca12e416a8a19000a00042f29396950b04c495f49f793ee3f545428fda93ef3f544fc8ccb13ee57f47e649f793f227dc6654a8594f62a1423a8fcc950f11ec7e140078182001a542c9f92c56332a53fc049272127e64fc8d7514fe59647b84a7f93f20ae46ba49f993f212047ed49f993f211f4aed8fc293f311f47e18c15182211dc2408fcd1fb6472c41b884313f23f7453f8df70972016405582cb0d6a3f7c540c5b5235927e654089f91cca11f47e18fd708ee3f342408fdb239620dc4218b772b5a136c7ef887f25a63f64a6a8df695033f5c4fc8e650316024c03b8f23038204ec99549f988fa3f0c23b8fcd09023f6c4fc8c15182252d47ee86b51fbe2dec7294a7fa08e59524fcc4771f9a11f47e189f91ee129ee36a8f7093f31b3c36186d51fba3f7cad68fda93ef11bc7e184751fb601244fb943f011527de2378fc308ea3f6c99096b71fb927ce1e28432829f527c0e585250172053c42249bf8daa3d9a4ddc1a327c106d606181b49357142423641b580a206d419084eb01fd269613f8a8a934712749999366932f31f40fa446b80e6187423549798e52133c27d493ba90204f2496c55f0aae1594925455b89de156a2bccbd1012d01f6253805300fa4cc42bc492b8f12536a492d14108d9247616f9147053647e49188305002e0094772456194be0be453345538ac2154a464c80927fd1f0e38787c311921d2247bc3730ead238e1b9881b185123761f68772918b10cc4b183e702c123061fa959e912f1c5c1d2830691271c8c95b43c3901a0f0c218488b8e4a24ea426c1570645046608c947690670f0c40b8430899723b44444129820a132c068850722c204a2142c71b27ee0a12415c3bd24e51f96002809a8f1f136ca3f4295852a019c03288f6852b020c042829521ad1e2e21692508ecf175c22747358aba13da31cc6390e6d12f633584bd118118e662287350c711d3602c933c8c7318e45ff473585722ffa373c7350dcd1cde2c08c448e6b2ffc15d82b918aa1cd45be8b988e6b1c545ff8c1f05462e52397cb95028a30c238acbff0d371a6c3b38c648e130c341888537298d1c0628d859f29b51bde86c8c348deb1f2490b469b8d363112373c0a318891a6e36385808cbf40ac42646438b0230c231dc5bb03be479a31cc0a305462e6231bc3d1046518ce02395aa8c431e248f745e5a1a251ba05ecbab017a307a0d5c1ab253517565538397156516de1668ba48b6b291c00b92af092a19d422a8457099a36821f1c3e3020620ca2bcc60126b1151678d8c7b1e31113e01f882b089d138e2238443092215bc27f43a18742305c59843a190021fec59f43838ef6484a1a5c7e1152d0ca61f687d885cf0fb4408843684cf099c6a694531a4909ce69b8d8302ea3492137c6f709f509aeb4c8beb28d9099e1338e6f02fa3cca133c18503163922128c91b122a23b446285e50dce138a120c4a12a110816298852d019101d61df8074839b130c96541399d463932077d1691dee05bc0bc8d5680fb129c22d407582720dac03a8343085e089c10d822100fa0734077828d027d03be607856d04ce09ac06580ef01c208141208b2d17c61244897802d1b4e2bc40bb96d484830174b5a9529133626444d489a1133a26ec2a081072909)))) (q (q (ReplayFast.packedGroup 6 0x126c4c1c3e92ca120be6058d2b105e1e641758c0b08860dcc473849b13e60bfcb2848e791ce1b2c359900491cf400c35f9020905f20bc4738d32905f302c4c1801f006220bc07f88931a5520be3f08c0b093212442218d33105e224c4d485710ff617244d049838fc20bac60584990922110c00f803101ee34cc473882f135226544bf87fb1342238c2b8899b01a239bc3c08e7091cf0dcc24c803102c60ec446247e18922007c04f479998161264221801f006210d4a8b83bf07620f1c0b18799086e0dcc1b889a701ee305441747998936110c01383e907da0fac35580b51736278c3f189e08e97163444646d185d6302c22186d10d8a1b2c80046d1a0361b4480145dfadb22752139cac304e50d4607b84fc85d70bac6d9432f84420202175c49b09220bac2fc868c85d7177c48782bb0bbe0f1c6d482eb04f61a1c9ee8b990cf2302c24d8491089200b4222865b065e189c9d683e92bba2c54199835106e2474c3f0874b14721fa451a474b8886111c38d85e311de236441889150632032c3a587990fcf1ca427f47e193da1fa44f8479994421fa4512474b81a21d2c4c5432f85d609ec2ef82bb07da2c5419747359faa0e0476945df8bbe2572144c1471d850a0e144832b0505177e22182bb1ef60be4175432f8066007c2fc825c85d7272c197871f0e7a0bac24d84910892110c00f8447005a00c48789301232a0ccc1bb89830f32474c4e687e709ee273c4e980fd072e0344731432f8fc236cc2248445065e177c85e86588bbf302c6fb8d488b97227c2f1432f9bee302c6a489cb1b6619e422184470e7e1da460f919c85d737dc4e889cb18160bac71d8d4885d737dc4e589d10496279c3438a0d0e361f845cc86791816112422290bd07ee283c17593ff0b961a3c2ef88e711e21834195832f0e6a38ec50947358aea110c223880114161624503918d140a1ca439a49cb9bee36cc60589cb1ca634d24e5cdf71816275c4e847e19bee302c3f089d11396275e3fe89d89397302c15d8df70fc227444eb873d1396110c38f87f105ee276c5fd8d7693af274440189d68fcf1cf424d8491089200b43b791d32cc91f866fb8db31816372c3f089dd0fce394c59f47e798161fc44f1873f09361e6419e82eb0d52200c32a89de8fc3372c6fb82bb1816126c22187e10fce352439e87990d562fec1678c2c8fcf19e4221873f183e1e623f0cdf71b660aec6058443004e38147298b9b016a1f843f38a41100a1fb4517949314911f9e6058dc30ff21f9ca498a448fc3302c50b8a130fc21fdc50d94931415394e24d84910cae1a325cdcb9b05aa0b3c6f24e3b86ee43c26e5cdb31c7617e424d84910d1a442c1868c0b11521dbc1a392130e3e372a71dcdf70576092c71d4e479c8a3dbc2028f209c8b10042018f129c77110c4ae895112b2255417b83971edd37de6d982bb093612642488447129a0dbc6fb82c508620d1c19e83ed07ce1dec8ce868c9c0b126c24886a90ca61a326fbc94d06de0aec6fb8df9878e10c26fbc3ed121e37466058dcb92e61fa44bd4c1f8b02307a6e1c7f90ffe28b26d9cb99088640326d4c337225136162248445141e45bc4e84a3b8b12143a519ca3b0c7a28ca5cccc0b0576110c5cc4d839006302a6bdc73f1aef1da4909489786a6225a6b3c7e112e52cfe59f89dc9ab70ccc37987569707126c24c8373170610ca6a9cd53145a1fd451749a793521fd44d34d538ff620045204d4d87023b526a4cd490fe2200c5224d4b8fe21ff45244d4994361fa45094d478fe225ea69fc079131934d669a8a170fea284a69ac8030ffa2902699cc0b1a5725cc3fa89769a47072499a4d1f8cf6466a68ac4bf056132c642f887716e131ee1c0848c98ef15248db820325752abe97a90da8c6b18c431a89d6933309b4313469592de1a544bd43a9893200c44cc83a9155e285a632c55f01da13e24eac9d50c9628d260bc3971fc13056248801f078a027a608c955072e2562437c6cf21290f8e13083e310de0a02605d05d0886111451f901297d71b0c8554be38066007c01380312a4d017e007800b21aa210c02f4bdf811e14d4ade4245848a095c01a47d7ab1e1f5a0bacd3b1a4e05d46cd4b17a4be0e5c1d28b1697bb024429888cc97b306545e8c1d722b5211e25d8061039202a4423922e978303ecafd80f6976317e46d5405f838a017a0e8c1d12af52d0e36a86d11f552b0e56191a51cdd06065a181810306061c0bf8d2a915f22bc92a48f7902e23da5bfcb7f1ff507c650a81f11ff52e6e7c282cd1c092e663698f7a972f15847b84b8b8b02307c628847f16f1189621c92d904b9173e31186250b9e2e263e986aa96db18fc4b54b5b85ba486a5acc4c30a364a9a5abd6c11389258e4d68962969b1da438f88090f652d262b292c0968f03444a7432d85f20a04196840c968b0ff417c887c9687391c0c08d1f031a354a5a0c76f0f712cfe4f087f913bd060659f9313030235da59fce471a950316048806501892cf629b92f296773e94714936319f52ce67d38e2b26c633f259bc37107d223041a7810f0b3527ee1f583e92461216e387874a8e931c2c3fb874889970c1c26590b68f5b045c3d645138d0e144a415c15707e220aa044c045011121561b7830308611efe1b78303085d1b8632581f68a0b0d9c1df842e86cb0d7c20691770f7d) (ReplayFast.packedGroup 6 0x40541e991550e4628142a3829284a309cc068816705d61264248871f0ed235ec3d883332bfd081e13980d102ce0bac24c84910886007c0188289040e224c2b880ff04ce03440b3801f051200c41398207112603fc24884990ae2110c4f78a2301a639bc2a18a2f04a21b42103c20701a2059c1398289003e00c407b831705d6110c133c267201d0c5e24c84910886111c2b8872309f9099e605878101a20e9c17584431bb21e641338f33057a10148a8420781a2059c144801f006203dc0938491088626344f78207019a0e8c7318e4907a622349918d5d0da10a26980827392e6360c0938c0b1a6a049c509828904e60bac60588e31af61c9c3958a0d062e19143168d848513302c0938d4884e7302c0b881271a69094624c803102c61d2c0af41718c5203440b382eb18161264221803107760c5c185872b0772058c6bd828904a21fb41f183cd04e605c42ae898f144a033c73643cd82ce1f82128c30b0e5635ec09382eb1816286c3f58a0b04960f344e887b706c614fc2ae8259140a283442d870f04a10a2617583b901a2049c6058289079a1eda144c95d06161cac6bd803102ce12640b18443003e1fb41f18a030aba0e6407c83cd1d860a2426589c8862f03440b381271816007c018831701fe1ca4388855d1006110c50587eb1842308c6bb8a1a8e2303440b3801f006203fc230c7290753110c22384f6862f034409382eb0886111c6c189e706b21c441d487b7072a502c48a8885062e1f9c50243a998160bac09380d111c6059c22187f314361fac505855d140a034c2308e63073a0ea44fa48e3888630ac36686e68fe71da439f8167093212442248443088e00c43cd92130e5228142b580d32196398c0af839d11a627d23ccc0d102ce126401886d102c64c8c44646d18886059c248801f077d0a261cc828888c3112422184471772274a1ddc0d102ce049c60584490886007c2238031142611841dd855d14421b444f680ff0746034c5dc8bb70f311b4660580d1024e284c230855d1442059c17584990892110c223803106160ee40b189fd07321b440b8898b019e2ee43ccc79b1cc505c6395830b0892110c223936b0f360b0c5e68bb902e22e4a368c167003e00c436880f887731cac3b783b90f651b4623081670932110c018816313fa0e641e68ec3028e270c265c21d1c8e3c8415c816b1ae10eee221844715560bac3db8c0b01a2049c50984611a92503439583bb02ce007c01880ff0886059c24c8491003e00c40b183bf813e09ca149c0d31cdd03461d88c0b100603441d88293128a302c1df856308c3201c51643bf81a2049c69a8c0a81a30efc1d88293128a0bac60580d10ac62d3440387f1146103461d8894501a2302a1dfc3b1181625141df80d18ffa03421f1c3e314621fb451643e3900a1fcc52243bf8e7a0a4c22484470f360ccc878429385260ec6093895c8527302c3fe829286c3111c2228a3a852725144bb82eb07a21eda13cc72309ed034660584490886007c223802701a209648af872113de27646a5915505f228041cb92b71a7e021c66382b7197903462218033003e00c451b930113de09741bb8279145e30a45118293131a03f406842938e360d4c6058443088e1114111911705361954a568e45147a289c26584610d9a3dda13cc807181503460688e6c824f302c24c84910f32049c112827907da0a4c1b085bb2d5a4ffc4d3436185261e64093822507620bac60584430f6e40544d4429387621e64093821f044a00c424c815f04f20fb4248801f013e089c1758c0b08860a4c218836701ee275c13985bb27fd0a4e3cc8127044a00c424c821f02be0ec413c88d3044e1b44314844305e20bfc4ac8951129224fc1818309028e25345e5836107c509e63cc8127044a12441d882eb093209e43db96ad1ba109e63cc8127044a00c424c821f02be124400f809f044e0ec41758c0b088609e480a89a9149234743f480f911c6290213cc225092212644ed4127824e0efc1758c0b08860a4c47341278f3209e41108217076207f4368862905d6302c6a987b7035215948c289d5145a27ac4c489bd024e287a4eac80112e5049e081835901a2049a1dfc3b105d62d341b98491181612642218c290ad240544bb42798f320bac605849b0886007c018827911ce51744ea830b06ce04ac07c931924260efc3b48c291aa50efe60582eb0886239c4ea8367077d275660582eb0886239c13c87990762007c01880f701fe273c1b887290f661da41dfc3b113960efc218427987620bac24c84910886111c13c87b70ad61ca427e43bf89360bfc35542938762126c35589cb06e60bfc218427987621e6436882eb1816126424884430066007c0138d530e7a0dcc04f89d511ce550ca7a89cb069e10c414982d904f10ec63cc82eb181612640188421077e0f141d883c702c6273c60a89d689c7126439184e293af126424889d5044e275c4edc57111c634aa4ebc9d5088609cc4d489a7132a25fc8a888e30d9a266c0688e7093ab126424884430ade09cc4d487fb1341274e5db879a939f302c00f803101ee03fc11388931aa520be019801f06e6594a3ccc82f05d6302c22188e713961e641b983c708651e6641783c718160bac22188e71396126ca2e8c1b105e1e64368843306720bfc3558769139b1ecc3938414905f20bc9808d329397)) (q (ReplayFast.packedGroup 6 0xed2093c6951905040e209832a81a7136c041894d01a60d5c0ff897b0206020c0198031003e009c40c952706ae1a54264905a8207020c60580d10fd225cc8ac86570205034e4a684db0106126c2218033003e009c01880d305da1a9c0938653020605c440c952709923fea069c9cb01a60dbc041849b0892009c222880d27fe034421b93db23321aa48b786530205034e041849b0892111418086ab0d5220348b7865301a5138e19e842e882715d42bb84e312c90cae2bd894885db126c00f802d004e00c42228b050d221a9a066c94d05f22572041c41312ee020c12785408107093c4bb80cd0106112422282ed0656049c85e881e897b1cf439f881e865725744b6896f0e2642dc4778831112e092c4aa42ed89361244346808304d212f4221832b05da54f47c190210d86400a195c08312ee09a4224844512da0cac2a1862286571c4c34780cd093600cc00f802700621a9c4b78811102618ac85b89732a4e178446c832b122a1d222a1c2a107e5150633f896c886728cc31586311469101e3b282f7ac024e22136c57d173d020e24d80830d5607fc4bb897b12a225bc42c893511ea0bda041c977019a020c409881104d90f6616782d51bd109b60138033003e00c44a8952712e60f6438580cd0fbe126c22484450d1e1aa413686230c52194c3a2896d1236132433f89050db10f6638580cd0fbe07fc4b786310e8a244c47882f78e72093c4b641ff889211144cc408392ee033425e849b0066007c013803112ba254417b8543010607fc093880f0d5225bca9386971f3e169c7db41ff92a20bdc1ec80cd0fbe126c224844512e61c2c1af81ff0d5209b431186290ca61d1ca32843283ff0d7c38580cd0fbe4b6c4ac839b114e101c4b688a527e645d44b786310e8d020e25e844312ba0bdc1a880cd0e7e112400f8447004e15d43e487c70e0e1504407858d0b1225cc4a4896507e60d7c0ff8107010625146328649231a25822a1c4bd088625444ae82f706a225dc066873f0892111c2a187c90f8e1c1c2a085bd1e2d15064ae82f7019a12f424c84910066007c0138031104e549c093872312de15a44b086970a823ec22a1c95112ba0bdc1ec80cd004e12f424d8499092200cc00f80310a86151c4139527024e1aa44b792db0d2e25647cf8fb70736167c7b883d31f61151e06687df101e25cc385835f1751150e25e8f1683770b0c0dd452386720d24155450f8932111c222850f23e2045c2cb44e3888e111408b851689970fbc766420b8066007c013803112ba549c105893e897b104c03fc07f054e0fca219c629019a1f7c224844512da196433f86270d1e1b6a03fc07f0532104e20983f388861114a4483f28827007c0138084880b1d3c38343f3a1de334a1f1d10b103d0c0e0bd830285cf0d04173405f82d6017a1e9c1af15f10f3632586e487870fb41e143cb86da20ca1e4c5b907950f1621e84bc877f17b498143bb8bfe431a1dcc37922910ec60848eac875f2dcc5f343a785c2451a1c1c71f11ed0d86269858e86af0fb4af143518c722fea066c77d019907b693f81ec8613587c4804303a2120fca175c06d244d0b9e19c9638852712549c142798b722382139c1771c85066e0fe819a84a31cf4adc42078982148a0a3c1872acd049e22484452d35033660580cd1a55034e08180d0819b034c103812706e61cf4066827301a2051c5c18433067a0fb4909872104a1051e0698207024e09cc068814724c609420a3c0cd024e0dcc15b82e6820725b4226896081a7302c019801f004e00c41a840cf83963a9a066c12705d61264248837301a6081c112857104f2033c18180cc819f09cc4bd40cd88260e541128031040e089c24c821f02be0dcc39e802706c2046c1a7825f22f225649808031003e03e424c815f019a26cc4c2899513d2051c0678b28819b0c24018801f01f2124404f849902be0e0c06683a70a8e261c4dc8a1d06ae040c4a783df05250e9e596814712910e0e184899b132225fc4ce83df06ae040c5a382938e76220a13cc2250062007c11380f90922027c24c821f02be167468e829281a70bac1398499088e11140698345067a0fb41f583e704f2104c5188a031392165c392851713e228a41cf963086071bcc1e440d386060bac1b984311816126424883c5162a15bc4e784e30ff6268406996d11cf61b5c72e43518ff6549a181c2eb060620ba18bc47d19c5049e093895c85d725cc3fa8c0a84cb09944a8429397c608944a2428987ce0d9c1d7843084e709cc4bb8d67181509e624d8499068e0f9c1c1427381a2302c1398279040e0a241499263089a28da149c7e318150a263f18a2284f31f8c3f78a2e84e7049c60587e3142d049e0938976840f110c00f84470062224c3918c29040e0db41a842519472113451242078886111c2af8278824f1ff460540d393d6034c50f40cd964227a4066898681a3302c09380d11a960ec2068c25104e61c7c103873d01a2059c24c84910892110c00f8447006257fc04f833324261e6c3b7816304cf099c2fd8d7102e634da133ce631c7a05dc692425184e61c7c10380d102ce0bac24d84910886007c3db87b111220efa103c28904e603440b3801f0062081a093c28904e603440b3801f0062049c103c0ff112603da093c12704a2081c4f38a1704e603440b382eb181611242218447062e) (q (ReplayFast.packedGroup 6 0xca066c01f0106202c4bd807f004e182c0ba801f0106202c3ef83dd019a0d743b289550d2a18c417b40cd80fe009c3ef80cd12aa034c49a91750c624e22069c17507ba01fc013860b003e020c40587df0d2a2564318846327121b8c48988f10c1a372413240cd82ea01fc3ef8955072e23944528887127101fe00f8083102a25ca013c01f01062054013897280631cac3834027804e25bc018807f02ea007c041880b0fbe25ec4aa894d07ba4e244d7891b182221cc6e483cd12a101fe018807f0e82007c041880b0936112422381ff0d561b9c3ca81750106372417e8c111ee101fe0ba801f0106202c3ef802d019a07fc1ae897b12aa1a3c1eb84068067092c0664031803e020c40581750e821cac224844706161c1c3b7838f0ebe1f7c2228031122647144bd885308c642ec4a8403181061d043958449088e0c2c383879302ea0d7c3ef84430e8e1c3c8908960804f007c041880b0c5205c44b7401f805a257403f80830066007c01380312a4e049c60587a300fe020c104856512c211242238c0b0f3e1e4c081895506a6034c1cb8959061a20ac8aa8707129225ec3a1873d12ca1f0c4b940d3810601fc3c9879f0f4e110c069420980fe020c24c8491088625142b587290656302c3d387930f46040c4aa83a301a7034c6048fdd150618e2081c08300fe1e4c3cf87a7005a1124223830b0e0e0cec5538103041608242b2823317ed08266a281a917ed040e24c8491079e463a068c7690e3e4b5203fc07f01a200cc018801f004e549c016895d0922027c04188071816587c0818955079e092c1b14103805a25744038c0b0106007c248809f07a20bb4104871f02050bb6041801f0922027c1e8835d072e0c02081c02d12ba020c2248443088e0d447b88707072e1dbc4ac40d1857201fe01680830892111c06882f112ba0bb439e871f0656302c404897b0dce0f7438387ab0f2a1d7c3b78959065a255403f8103050309644b64103888e020c176871f0656302c39e844905e21b9c3ca87ab101225ec016895d0e0e1d7c1ee876f12b20cb44aa836d006600c400f80272a4e040c3e0893722d624d4438894d060a0d6c32090bf081a0a044a4820b04be2302176c0330062007c0139527005a2574178808312e62014605820912aa0c2c39582ec841300b44ae897306be201404183c1123e45ac85f88e512922564415894504120e8c205432d872e23947ea8fdd11421ad41db426d83ae3472068c02d12ba00b41958c0b2c3e034404183d104da3dc4180cfd50d9e3f742c087aa84db020c068802d0656302cb0f830103fa09b419687ab06ba020c1e889590ede20ac5a0851312921c7c4b683db06ca25ca1aec08312b2372434c432d861a2562136c02d0656302cb0f8083072e09b419687ab06162552196c08301a20f443dc87690656020c0688397060207f4019801f004e00c4a93897b020625541f083cf0496096449a8937127e25344b6887122d60d74320832c871f0f741eb8a0286c702041f9430186020cae09389688603034404183d1060200b4221835101462fbc3818fd4860300b4605961f01061eac16442ed9af62092136c0830e5625520bac02d12b90416386862d0e8d034606880830932110c019801f004e00c44a29527024e302c3d2810506a2550c62a8bdb0d9e05d42fd8bbc820b00cc018801f004e549c08281271816020c24c8449088e1e546bd91bd12f6040c6314127805a201c4ae4105805a257404187a10e3e302c402897281a3020c24c803127260342069c0330062007c01395270106126422484471af61c1c4bd91bd02063f62068c0d1005a020c019801f004e00c4117838f12b225744a2952707321184b69896081a3304c4a2402d81a2034c0418033003e009c0188961024e07f4180802d181e46141b383c3127e032c4bd826d079610c44b988192a4e040c082850f12c909b60688083005a0d9c1e1897b230a0c040698961181e049c19589450922007c04f8499088e11141a283eb270257b411589490a2e15741368964805b0c0404180d312c21ca419580d10922007c04f849b089200cc016802700620ea42ae952705da0d8c1a3833d23a60b22176c0330062007c013808301a62584394812707521574a93853f12aa07f43ef880d12f6040c20782ec86c70c0404180d312c21ca40688c0b08620ccc1b98d7b12e61fac4bd4301878e020a093c08301a62584394832b128a0344248801f013e0f1c2248447086a0c0409387070666138a093c33b068e10ba068c491003e0cac04f80d30106126c24c84490066111c013803105e203444068819085a108c37389612a4e25ec4a2872902060c04383874128ba46f40934301893200c43b7879302c6304a068c2f10106034431c83630e5235ec180436381a625821abc47319d90cae04180d30886111c4b087290aca13da176c08318160f0440b897282e3112422282ed0c3d034e04184490066007c2238027006205c4605832b0e7e1da41f680d32a4e0d5c40087070e3e25ca069c0830656432c4a4913512ca041c1f6817127fe15d43b4873f01a609ec224844706ae1c1c393871f0bbe5b1c4b9435781a2020c199863905e237e2195c1710603302c041897b0fd2243c4b9417181a6020c019801f004e00c44068819102e25eca9389730c960d8c387810307ca2b944a8895907d2) (ReplayFast.packedGroup 6 0x58a23afc2f10e9701dc59c47498d964242332c2f10dce0a9c02496490cc91d1e16f83a925f51d160448dac83b70e648f181a92cda076c8f8473988ee32fa393c791103d15e641c88770af11c9639884fa87b70f6c6d64721811236ba013c0272109084e3fe82128e2f02246d5471386fa50aa305c60b250e166a388c59f0a3600f40c5926f29b6347c41b470ba556486a381d4d91b410e3e0308843116602ac1c790fe85ef175c17b4635892614cc6d091968bd30224648424589660ac2044c2b908de02247bd808908ea47747d240898d9e17a404482c723ba42a2044c2c7011218d423a870308be218c00380a3048a1b3ca4542458586218c04694cd23ba319c7438fdb248e09140bf90851c52009c423470388ee1c0cb5343d18b720f4231ac63508de11d480491dd20f918d615c870b08be18d4163948a8c6b18d4385c70b0e2115ae23a856a8e234774163870f88ea4232386c0c702c91c2e049845f0e061c2c363856a8e174774259843d03562e8c23a8fdb091e3bda381d1dd285d1bd666a925719b91bbe29591bd248d1b9636a909c8dc7187c37a46d98d8e3e9a0ddc1bb2c9d1b4636386bb1f7d1a662d680068113430c04444f38b7613ca34bc7a32dca2082044c09308be022423784750ad62dcc8064695826257a4946466fabde4e9a318c6792a7a1b3c6f540898126117c314856b034a18c4098808885534c54154927e8c6318c496146598a6a10da1dbc17b076d18c6049845f0c522dcc2b5460d8d8635922b5c56b0c6218340798daa8caf4c8416446538e7e0304aa5910b22aa54ec267964a8c930f1458d46318ad65a72313c29b0bfe1972306c56b0b9b11bc6c0456b8572173400386270c621b3c30682c30ad63dc231ac6cf0c5918c636791dd0c5b11bc7bd45cd8b9a189a315c46f2011173615c85cc8c4f189c3158101211918ae31382c708de406a313d1dd0bd1187e29a8675086d18362378f808bdb04046d645e9858e177e237900e8b271ad4840458f8d6a36ba2c6c6c3197d0f6e1ed8c90891b217c43b848c89e714ac8de84ad011a112433a81b309e64fba2bec66d25d515ee2d39088878b0f147d584031ee115de256808d089115ce062834e8ad716b43338789009e12a4a66845709b6175c68682da8abf067c94d455b85be0ea22a9c78923bd152e0f48cd48847136c16d440da8be46f2203c46106c50f6e6c093211b550f5e804932120f90f161ff8fca86c7517487d8436848b010ca8c40079e7e001c1228f5305761b1c7aa4007848a0d8c1ed83c5054e59249909363080e17fcaed919729ce198424a84db0e463d540038de109663d3c727887f007a199c7a886cb14320b2c1eb4007a3a2028c27687071bc212cc00388450d96437c5598f5887af486c7ac438b854e01242ff94e704ba0adc607436387b60f5c122838b06c6101c2118de10bca3d5a1ebc24507160d8c1eb8c8b192632ec20685e51971103615d8244871f070c1659288848b3c5c20683c507b64c841c7401f803e0912062c01f0189151e00f8bde8a87007c54c4541803e154a29dc01f2571046600f81188a2f007c9d2450f803e494a271c01f21f9128e00f96948937007c61c4499803e2eea248c01f15a1122600f930881e3007c0784463803e2fb2230c01f2841112600f93fc888f007c9a74445803e43d2221c01f2635095600f8254886f007c2514433803e42b201ac01f0069108e9908f5481e7007c02485ff05424374a6794e721d600849a880f306d624ea0a4c7c90b85001e0a480071d4d104e29b966b1515103e7b28f62881b1b547a9440b8596054a203c3d71aa10fce165921a87c30b340aa43d7857256c416383e11e3e47741eb43e5895a0684063932e87a309e42b54155870214940e5931d108a217c43b83d102a90f8679f83db88de3cc21ebc6cf137d0f4600782ae879f007c03193a926e50f363bc83908797146c2cf854a878f122424743c5871632d21e0c01f1e961294047845708aa17cc496855b15e50ede33585210702219c1e243b58f264e4c274802f246a1c1c6d091ce87531d04b1a414f82e6053a1d1d34b0b350e762ff891c873314ac2c9438f8d9e3d521c5c4771e7d0db600f866d011e12ac2f492f886cb1e449774363a6c631e465d435f825a01d21aed3631c010d6e0e584c302f24cd21abc9f919950d4633793070ddd0cb6048853b27790cae3969260860314848c042fd8366023429880dc85ef136ca73411582da590a06ec01f0182012c9ae815f270207e4560810b022a4c641c580f681b33b9c73c8e1720aa4c346cc400381ba000c06c42ed80c212fc95a8003266d0a0669e92910a762baa13bc39f073a29d2138c01f04e209dc01a4265803e1dcc9fd87d8841705ac104d2e5220107fe2fd8e6082eb10944134171830a348a093c1c90ae504161ad88a6820709a435440d386724922066c33b068e10c2041c08308de11f4672408386ae40a203fc717112e519c3c64033a52e3f52016c46f1f11009e7a985a720ad007e00f8c0b005a020c4ae8027100625cc38f8d7b06665492013c01f181600b46a3895c803f007c041849b0892111c3ef8815101605d4013860b0d4e01fc1af80cd06161cac01980d312f61a541ee81030e0e1d7c231893522ea04141404103980e321414d82590cb5034e305863504a610ca019c0cd005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2240c489f68113022c387803d0006177c22f8089000e1ba42378095106e210c86f82cb2c76404c365836c81131ba4030808b06da11bc259870f007a05f45ab933503861b2c044900b2026478c2f29010811312cc045870f0dd205f4030803d266a070c99b8b5703fa1d7c237808908be07048058ed50a6e2a2c8ad811326a91c3e2378e6c8dd3177c001802506b918c604584b31432437c00290f886bb000c237835c8bbf000c14c808b08be1c3c2ef86310ebe204c374800710f23f6c0c7907c8dd306140c189c71fc518c62ef808b08be1d7c31888130fce001c374883127851f9e0be81831cd118c63af85df00064d8c04588131bf637322efc0030532117c2ef87e70e1e18c43af881301160db404c8837107a210c88190ff2cae070c35a86cb0fe6423c842909123c641f217bd1d5107a440c2d682f68bbf18c440985df01160264418c8371086437c165800305320db493e87488bbf117c00386310ebe204c0458099107a440c045836d0e1e1fcc743803d0e1e000c17886e706da19e403b85df01151fce2d682f71fb51d7e15b80028e1f0db4237862d8d8e4032001c0030c5a1d7c04487f28c5b1c3c31647f38cae17fc15087f29043170c53646318e1e0db403b863090271b1c1b64765831e3f0a122c321034e515a001c08b048a000c38788132bb61d940c58fa090271c3c001824506da022c22f8765031617ec0c4817d1ee2001c40984a50a620f4c7de48138d8e3eba374c36d0d8e3a1a156c6e90559000e122875f0bfe539c26d82a1011602643b290dd299e20ec9a8811d10a20c4c00147658e1e396a3afc70f2b2a0db2318c6c716750e3e24e838e8bbf1d9483e424588de3dec2ef836d048a022a2efc63106da022c22f85df0e1e2ffc72b8de517fa05f400396132d951c3e367836c8c6311bc7bd808b25ce0db43678f7b0bbf18c41b6c08b08be1c3c41582990ebe177c1b6882110250db641582f10e1e0db403b808b16724e1c04c475f8bbe20c441595db0e1e0db4045875f20fe3a249c3926e90631c3c1b6882f8d7642322efc70f0bbd20ae387836d102f1b0c7d3470f8576205c237870f1ef5205e990836d100b1aec3618fa48e1f1b0c1b6c08b08be0db415d846f0e1e201440b900f10430a6443c8007056e060c7ee48178532117c409c7e703fa0adc795480581160db415d870f100a062415b8fdc900b2efc1b6470f86da0aec849881306da0aec40295db0e1d204e2c0836d0576117c4098817000e31ac14c88cf2515205e409880506da160415d829905e201dc045870f0bfe47448cb93dd29ce125459c907f09b64a0403093790132421c41b87cf10864fc43554813900a0db415d845f1026001c332870e902720141b682bb05320bc403b808b096607f440985ff232e1984a73849324ea136c59c8e8920fe01849bc803d210e4cd40e1934c90270db415d870e900b0db415d85de8fcf596c00346e5830a05f474a436d86da04047d388050fce0db4080808b08be1b94aed8813102e3f740bb8183000e44dc77c481789e2576c045845f157e525c098800702d62bea409c061011612cc36a88211d351b96402836d0202011c045881710560c8440986e490573f740c7907e8dcb1b94045845f030a05e400381312aee2bea40bc8050fce01841b68101011612cc40b8e93104300f498894ec902f022c0c58e88900b0db408088051f4d204e2ff82a110134d44042480581164b9c3f3c36d02023e9c3f3836d0fd7040484947e786da04043f587e68fe70c843f6d35121b91fae2ff82a127ba160402395191c551f9e1b681012b211f868c5818b2c6d1f0e0c281831fcd0f6e36a908e87af19b4346436d88de403c23783d707b616047bd836d00c2028404584b30f822e6c97394ed108a20e443b80972786001473982af058a0df47e4935f02ee3b6a3e0c5f909560a84336857d0d1a52bc980919518790db61b68f8517fa4bfc6f2436da0220a842fc91d10afa4f741b686d71c0d076e09881da8e431b5c84b43d788be522c2378f7b07b611bc3e08629058a0f5c04587211f851f0622f961716311c860c792e68b9b062c973456ba8ba584a1edc3db08de40321edc46f0daa3dea045c08b0d6a0f6a045c7210ad6022404585cd2bb636aa2e6c0890b9906d60da953b070e564a3a2c0550781022e363808b0e8911d629583990b721e9c3a1924a811715ac29f808b03fa0224255866d08ea2ec415d857d058a0f1421a895b09321a343e085a7156e11bc2ae8d6521d21b5c6c347c19ad21b5c3e04717812214c421b456b8116117c0fe856a8bd34a0422a408b88ee1c5c045845f000e02242378d810f8619942f443db88de022423b847507b515f6255857c8f373d2c02a94a92b864f423ccd46b0f3a101a38bc0890b9a11dc0448d650d9e1c5c314844b0f311c5e0448d650daa1c5a306c5212bc9022e3068720804b43b4012838b01151836306879a8f8711d46d5460d8e420aec306469180365292306c0890c191966338865884e309c434847c19b7e12646dc47b199fe4d8c71647ab8d763ea23d2c1c30a4224323cdc0892d2d0ed62df84a5032e14c49fa856f07a60ed23ccc08907b51e360c28837107a466c881946085ef06143c482db05ee499a3c0d2df0d511d962529337012e20dc8468c6719f63bdc42180490122595c22a9085248e) (ReplayFast.packedGroup 6 0x14412e802f04760144480959d142906260c48d9b031a349a0c4c18f031239ea49bc331123f2d2c3dd4147aaae051c6cd491da5fa057a48dd36108d1244e23591e892231f242de882491cb1ca4aad48e191c22392482c0511a5224061a79341280a11a247bce971a5e06346dc48f5890211ec66e48f19a0e11f480f48efa97a2eb490548e5998e11ec66648e3aa6e4d04234440f9c96103a470c47d09023f1a0b9ce5902e63ada46ed56b200d1de63bc838c872732746568cb7059a16b41ff839291b3327468283e119592306885814b071922be336927b1221229e0f087d30b311ffe3ff839b1fc122966f88ebf1f5e397c8e08fb291472a3423e84812d5522865c7859f1a810d261e783490a22350a44cc3f927fd225e97e934883db129c0f6868c91231c1c2848468910f2decabe48838fea2b2243cc837108628aa0b8c05902e121c67bb93211f1d21ae4cb80ae90b7011427b48598a6e2a2488593b68c9310d42e386489067513cab78ff2906337f44188f7689173f546ff87351ef2401c7fe8ed3059a122a418cfc11da20f847f848139f563e5c9068f9890134184839920d20d11fde26f88ae8fe735347e147e79d7e3ecc0bc94c928511ec63c287008f1b0ce42884767837e34744a04741896a12e47064739ac2a3ba220bc2dd0f96105c6ee42758b7a19b490d87c90dbe09d4a5d82e4891705ec24596151131032637e80c88e2300fc0a9470f8fce1ce21e5d10507951b46345846122d919be162860b8956065c298860b0d1907560238131280206449d581d5244918c6010802b257e4dac12e462b9cfa571c720414f9d4e32cc7a2814f1c99022615d8088855f14dc9d6910b1d0902261638088828f05ec69d4089828e0222154c8011639055616681551dcd033e0e480ce828f000c15781470da20aa470b862b000618c2315c00326520b147ea87111cf1182e3d487972c7e4e4a2f8c5fb02ee39022e6caaf0da1155e01e8cf28aab2374355436d89561a343b3856885530aa415780030922182a154c2af028e1b44154855500060db43c69329058a5934973455585521b4415781470956024c001866d011e138c22485310a5e011c24885cd058a3f544c9839105d610d42f8932121d22c0c2e385550aae2c6c58f8b0f163a1fdc92c45f19e5e3ffc76990070b5248f2154c2a908be55ba154c03f0da20abc0a3800317660aa497f85f9054215f416282eb086a2a3c17a931f1c2d173625584e30a5e15f42f8860316010abe00182af19d10c5629194ca855f11cc157870f27921e32157c53f0b9a509431585f9062a1e320f6c7b124d5051e0018f950e1e051c0f642a98e821cf4150886a83db000c1b692e7031e0b147ea41478c564c840018ffb0c5619bc3878045011e018c231866d28ba0aa4001803f21b620fc41e882d10da440c7a085f905420e9c1628fd503da4eb405a81c329e6051c3eb87c920b907b61628fd5030a0114047806308c619b4a2e82cb05c6054c0f68ee7018200d411a82af06fa5a340b2905509264b8c91b47e7894e19f487487b188c24a02388c18925cd137626e84e111d119be00190530b9b000c7ca866f0e2218ac3d885cd00063964735932119424bd48e547b180063e543888aaf0cdf000c3378e170c56000c047866d0e723fea3c6c0031ff519bea12862b00064c847fd87110cde18ac8d885d70542011c16294af0ecb222c404475f8c3e0d8a39cd3070cfa25e4874471180060b1c6cc470f8006414a374d10b27591b460018f948cdf000c73c4631955e3fea315c1010006516c82b460b9892584a2efc2c5258243a22c6c76910161ed217cc94b05f2256a287c1bd09ef024406080348967202c9ff44778382297c1258a62879f55a4354436d8006385a1aec08f240a475c17083ce85db192c56a42eb9faa0f14ae28f14848b08f4028808f05d6581c12e850f01ca03a4337420980a203f4ab1866e8117135c064408980063662033c6c7165501963688fb8800711dc00140258b8208b2001c02500060d7467b80650006019a032c065011609145be8209004a000c04482ed0bfe474414d89b127ba4a04333863105961b2c4858d0081130194104802500aa000c04582ed0bfe115c24a86cb19463404388866719f20fcc3184067ac4e0822032c08900ca019c104408980ca02221aed5db285d0bb6001942e80cb000c122802500ca0e74a1742458412000c367873884130094080800319f90226001858d000633fa033c6b50f6101960018c9a804b4b0c001c5df00ca009400140658112000c17886e7011611bc22f8209000e4854011806700ca0d740b3824505da05dc611962d1da90916045800308de117c1048007011248540988023048a0d743b2804702ce4c6414c928d00ca019c17886e717220bb427b8fd302ee133c9c08ed686bb0d742ef80890006117c1048007242a0bc4373808b06da11bc04c88370d96210c86f82cb2c76228c6178bf085db022422f8209000e04c40019215004609144fb4209811611bc3af820903063f0a104c75f0112022c23782ed06ba27dc8ea8209106e591c76a42ed81160db423784b306ba0184374862b05da026441b878d0d6a210c45990df21fe0b2c0e190132016404476a853727f21f2430546e98ebe07f41b6846f0cf21f7c2d890150b9259da044c5df000600943af808b0e1e)) (q (ReplayFast.packedGroup 6 0x9722c2c231227a0d3c5fc85010b0a3f545a582088b0b23845a5820111b2228c03c847d2d522942232c523123d110e11284b302820e4e4708fd4850b014400e80e1032244f415d81110cda5174489820d213603f4a5380230052030c081836f066e140476693ad050a1a2c24d84b2850b1ccc0a087071faa3dc43e28c80841b0aec088801d0cda5174106831d26820a140de831908d254dc4ff859116090c6605892ce850b0444336945d063a039402880911a52238a106c2bb022219b4a2e80e112260832088c33f0221083615d825f041a0a149b08d43020d0a1610680e1003a085c0c8913d057619b414281df04ea0c641afcb0505ca1aaa18cc7cf16920c3e0a082af92763f52142c01d041a039c15d80e1042e064433682850a46040c0fd8f7300de10ca142c0510cda517412e837b0476238a141c93f1fa9083615d801d01c20644028866d01fa529c01180bf0186040c19b820d05ca07ec9d6859108d10836a6a8511296508266cf88092001050610685d507360e94550410b904e1f1497740e180a2007415d909b037a02440608d290222038452182e502164eb415780fd0ca644cc3789351216a11a2085c1bd018201440488d2921360b949d6910b0ca65584394946a81c30aec00e81bd018201440488d290cda056498380e12266042c0a08379123d0386336801d037a02440ac9307057603040288d2902225174104810701c1044619982ab061d041e48b93511235038600e81bd02ae0aec0608051012234a407082e5275a19b4a2e820902b24c1c088852305560dbc0fc87cf0f922d2450a810682230aec172866d28ba0444a8b955324e104461bd88e2820f3f54175820c81c319b4a2e801d037a030402880911a5208240ab806f2566078c4a6401d803a041c08880e1023701a49a24111803a0c2c336945d020e01a408883f5064a014415d909b123a092c08d8131010d08067d78d6b1f021f9c6f8411b98260cc403480810c8e0d7c2b08fa4820f044433683f5003a0c74192830b28ba0aec84d81070506046c06180e10e0e08a41008c0d0d190a0e33684a721d21a3460782008237426c00e830b0cda517408883f5064a247415d8107152e046c142828304510a161a2866d28ba3b2c18c411b8236007c4b5894b0c822e02141d115123d0806115822910321634142411b9282007a083c2bb02222a5c33683f514220074192830b28ba426c04481070182030c0708c130e0e292c5378a5f14ba1f4432086ab07d2299c2b082011e39041e521830b0cf22474609894114de297c52e8641003e11945358107218a29a46078a4b00f233bc6618ccd0726340a088c01d061619b4a2e831d0576097c088824b02364d049014277973a31a47ed4261828e3f5208dc01d05760c2c08d825f8cda517484d84a721d207b434684ed12721c743554111803a0c74185866d28ba044405f846b069d044615d801d06160c7412f866d28ba244c081934100a203e448d8111006a25ac4b8894b0c7a28548a98cee82230c2c18e866d28ba044212fc66d05760074185831d0206517484d89010235040e29181030555046e00e831d061619b4a2e86790d1e046c05f80c101d20d3c6098a6904be18745378a710e3218bc2f0411b863a0c2c9a0805101f60446015890481f713dc01a8c131281007633682bb02220cf419a83f5129200742c281110cda0aec08d833d129200740348fd504c203ec23482770182038c43a8a6914de113431f900084ef014407f88e50d1a125c21940fb9faa014433680fb08862f0489088750e522304531827714c900760288a9700390446336945d057604441418aa312910a0e15d866d28ba044414187630a4607f408d8fd500a2426c33c8bdb1226597c597945701f6051c01180c3123644f44a289150d161ca423087068ec719b4a2e80512b56097448995d282234ba438d828d053a4fac5e3806900a2044238dc0512b560974017823b01ee56749a1428380a20aec38d95ab12920a0a38dc2bb252a23b2141c051003b4d4412e801d1236247a08dc66d057619e42c0894902360cd41fa8283142a1616098822906ab1064aee831987da4eb2142d5dd0d550a0e15d86790b02252408d834506860cd44a780690cda0984028823f10b6304c234828512620a0c3e9912322361aac3ef871f07d20fbc03fca6314ca29d45338b170ec601fa142c94100690a0e336802912621f4c35583e907de0a0ca07960f23fe3f82141c5c90b0a207c345934884c319b41fa807700a2032c12e8081003a548489088c11a7a304c3238a5f14c629bc1aa871b06320a14444826110e6298414183e90ac10fd61fc83f50d55253e02882ab04ba00bc8a249498cda5174028909b094e43a48cb81ed0d1a13b40158b2f1272097458291328237046c33c85810cda5174028891328ae03ec011802f017e09744a28949045125369668468929308cc8d18468928b517442a842b17f2040e8648102927f209c49dcc811ee124e63949156922b2c5c5858b09161a1024583411b8cf21604336945d2136046c480d6e103d9046e33c85810cda517402889010f7e23b403495a5022302fca02812d0222046a476c05101960aec33c83531826318406080f71a5244ca1a9ca6314de299c38d83530632222444288ed122a42dc538861d122e29cc40196b2920319e42c0866d28ba) (q (ReplayFast.packedGroup 6 0x3dc206fc1810382037c2b080d32ce5037e27c808ba94629a203fc031057619b403f913306ea2a5c19f810280ff1a3c33c82bb003a1f7c018807f0cda517406f821b083210ac52189152682022c406835e81171a3c33c87df00fe106410d8ea90cda51ac045825f021201d2045c66d0d1a129c48a88d90115037e3478679057600743ef803100fe19b4a2e909b01be06fc11182150122245408d879d25fa0c4208dd46b104e208c44587cb0f8a1a4482f40df8d1e19e415d801d0fbe00c403f909b0cda037c3ce879126d61a4434588c1023608bc1fa8159122a2384a4187670ebd0566336879100620074460868b0d1e19e415d87df00fe426ca6a84e3120214f42678d1d21d20f8a08dc21d101616f440a8a4302ba1aac68e82cb1696158445240df8d1e19e415d801d0fbe00c403f866d28ba51ac3469251094e2e2c08d80df004624c4234411b904e560449b83b91a85037e10e815f011734741f1407f830207045379279062a297c2b0864119863e6c36d847d0b96240a018c11b00fe19b400e82bb01be00c41a9808b037e02440ac8a970cda202ca74835e86a720342158b050555022e01880df00fe19b4119822910162c1404586aa83ef52841a9408b85760aac1998523003a426c47091a700de022a018c0df00fe007415d866d006206fc0fb84cb042e4614406841926a2110a265c01d037e0244336815984620564188c68b296d0936445891e83ef02443ce866d28ba426c40a891516964bf498387ba8063037c03f82bb0cda07dc119822b0706203458280310d5507de06f807f0cda202c40c8815160a1aac0fb822884772d2c3f041f7857600c601891a681bf01fc3c887df003a0aec3368181038224545378a4b01be2a5c081837706d20dbc5398a6314ce18f40fb83971182299206fca6f12821e7484d866d14be190406f856105ea461440680d314c24d4458283e90d160b94470875f10d5037e6618f1d0246397a03fc11b0cda1a34253946b28ba007415d807f0996037c125824d0a462a5c2c681bf06220cfc11d4311922e0c422c6c66d0cf208cc5c5894481bf00742c681bf09960aec03f946b0cda5174235831111164d4406f8217083220441e140df803a19b4a2e946b057601fc26581bf08d60c444458231109a037a188c827103a085c88581652af60c445fc458d89960aec00e807f0cda1a34253945d0cf208cc115841908562e2c23588e289970aec23584cb047e092c12682ab122e2ad440f910b01bf163406f44cb8cda1a3425382bb003a01fc235946b0c9e0864112871d123e222c40793510282132c355464fa8ba0f8c68e87e12a8653d45a58bf9101e08a435583f503a60b921f1c7bb0c7e193a03fc66d0d1a129c33c8181038229bc48a807f1276297a03fc7df0496093454b87bf047601fc48b83e2927719043dd493988c2177a3f0c7e117c924de41188270f9648ea0adc0910cda1a2c0ad84329237024436889150cda5174048909b0d221a2caa584610e3e177c48f470da13619b431992fd0e0e230438649158cf22a8c5c549139efa063c6af47e18fc234b40c68db4804b0aec54b88a922563c140e985370049204e4098d62920b024495688e08117023c345808b0865240647081d306220572470c66d28ba1e743c892fd11825902018c66d003a426ca2e88e1115200c468e864702021eea018c1d31e0a057429c876d062200c4348415b82b652da47ac4d50069191627c94a31f4a2c8c592864515e923b62d585a516864262472cd290dd3059488588c10d560e2417240eb80d21784023866d29ea1ba434895a507ea03ac0b046e982be058c69491a70dd123861fa958491b353d40af89450d211c7638e8fd48297442c0a5913c8117022c271488991122dac4018b6091473f8447b8647203e341c23e90729027204c7bc48898ffa1fec3fa8b5e90eb201c3f78b6885af21cc80382d7041121ce47a88f090b33f5436b8f7090131a440b247e7962e2c1c586839b16111f465588ad707362ae23b1c94712e2257c49e91a1280d1d6e115967f04650d2e54a834b15251c765438fda8e33399c10646f98dfa1442329c5352b7d18be0a0861d86ae3f522fac1e72ce117863a186f88bab2164222458d8282038206fc1411fb501c639392ef103d007600e807100d201449039403010a06f406f8091086516166408fd488cb01a490342859786584a106c20d16a62d72106c20d074a0e7c5aa420d969e0e6c5a840e194f63f52038c01d057601c454b80e101ea43a449b41ed95721fa455e410787ea5174aa580eb87122302070c2bb00e219b454b83350686044400e945d00a2426c12e802f005607b40708355123e041c07e82230eb61d7438f85f481c3014415d8071152e09740178111003a426c07094ab01f903860de866d07ea517407086ab07de552cab0872928d1038633687cb22161f44ab08b4928d101c615d8111003a19b4a2e820d00e20c9418e80e501d64d0407081bd04be0a14221cb0507873b34355428587861634118425f8d1a125c00f40e18122007a038c2bb0222097c336945d00a20384489823b00e2245c08394a680e319b415d8051022208ec00e80e1032244f412f945d1226083414280e714860b949d6844300e209d43e7834f16921194280891e88cb08941874443948644f422184650b0908ee19b823b0206) (ReplayFast.packedGroup 6 0x2e540888d5b05561a347ea8c510be20a242ac8646825f040c00e8bdd0cda0b1412184ab057615f40fe909b050a092c29191230512127c296845d0ee6474c2888733025e1544a59949c85132f7489e8679119a25c44ab895b12a610241cb89751fc24ffc0ae42858206007412182bb0afa0a0e1368f4b03e109b600e909b08ba1d544668971129627944ad426986aa10c2124c14b08ba233406f82f91ee1090e336945c8477092411d82430b5e3d12067c0cf2cc6377a12bc1e908250076162801c84a70fd43e9859a849b09343fe880315ad093655c87f51575092620785b31e99090e2d485a11e8508ee2d88f650b4a3d6a111c223100e0aa2111cb3110062c6a10ec87311b9086e281939a825f2a5c29182ab219209a43574119823216842d58f98825329d43fa8a7282333eb42d28f96821315142d395a8804b031401240fb956e1fc456640c590021fbc56c408b9592192c548402591062b2a00ec2c7003a180c084804702b203ec03485e10c0a175c15d80890cda00944c1815b011604bcb1e821b2b49022e03480470bc2180c8b986050bae022404082430436569406281bf1a3a1d9c27c80770232298c5398a4b14d229ac1ac8128804b007408480fb057600940454159a22a01a48938080804b011c301909b02b206fc344802482b3093c3018069171a0c9c0238603213619b43448687004a0562045c0fb003a181415d81810382093c27c85610115086e33c85810e5e307cb3a8c4a83ef01a42f08047010e11a412181192b4903ee08480fb057601a4336898308ca056e023842f241e461a07dc10900d2011c00e860302b6094c12484f70102480c3ac83b101f5056e084806902b60074023824f048e480c28741ed8e320a0a0b0c3811a75056e00e8605021201a4023860305762f04098866d049e091c34384f7029600c20a4c8270292207a012c0690bc20244956802482af442c1af4109803a040e30281f081bf255c4a9839f12e900e654b836f020500c66098108804b024444b401d804a01a402392e90062007415d866d0072222c0758aa7064e1bb412580df118202045a581c1044608848488889055e20043e840eb808e0a741b5808081bf222c0348047049602045a5936b0fc24244395864501be0e8411385608073009402380690062007415d866d00720a7411f815701d606fc0ad80c5055e085c0a04157886a0d5442a40eb8cda055c68e814b14ce03ac40187fd2c1e29cc0688a7482af08fc14e827b008e01a42f0866d0122031495695a5042e0fd48ad80eb2a06060423b8a6714ca0e5c42c40eb9fc223dc8ff4039ac7a009601c866d0576007448a8a9702060cdc0758031004a07040df824d1486055c280415d83da200c3f88ad882af0b949d684b30ed2161c2c48b8520bd009601c82bb152e03ac454802480ff06247ea4025807219b415d801d122a2a5c08183690062448c89580251a3a299c5398a6314ca200c60b402581d61a2c01c866d0576007448a8a9702060da41ba833701d600c4895807f0cf2118422292c104ca07dc3558181004a0b92075c66d0d1a129c01c82bb003a245454b810306d20dd41bb8337006244ac33c82af0282442c1c686ab16ca1bf437682e511ee13fc03780af0646055c0fb407f81221d9a01cc031003a0aec03f80eb00723aa410d822706e20d54932403985760074018866d28ba245484d816102ce06fc048815d0d1611149a4846125fa177c38f8b4b023600e413686d71fa9057607582bb003a00c403f8161042a290c0df80910cda1a34249815d06d6095c8a588e4842f23043ba8389160a1bfa0b0c0eb05760074018911716961f842b08a67136e29ca075c2bb003a00c403f80eb02c206fc10b821d2c1a246a10ecda90cda1a34249821d162a0d9c1aa421d8d224d440b288c10eea0f9c1e1416181d60aec00e8031224a05843458b4b0fc20f8c4a0893882c319b43468493094e08741f18d1d02be05841448690843b01fc1fa821f08620dcc451823b074103ae15d801d006201fc33680eb037e087412682310d1611142e0426d8dae0822126c66d07ea075c0e993ff160a469c355421d803a03ac0df82bb006201fc336868d0926129c126815d88d619b4348935108d2057452186e882bb074c8d3910d2759046e16b8fe080733dc47d58cc31f5e3e6c6b58e5f1f6600e43d840eb85760074018807f0cda08cc11480eb21962c1435585c129aa469a075c2bb003a00c403f8229046619b434684a70b8209b41f1407f886a06040e0856114be29bc5338641078a3c72018c01d0cda5174018807f008e01a40758375051a376c234810f1a26046c110821b08322fe488e830d255a05743b3411b80fe00c400e80eb06ea01a42348d13021e376c336811b0f3a1e4488a8911118224c4288870509a643241fa966f0cda1e4402388c125d213e484d89051a3a29bc5348a65089a1fca08dc66d0d1a494424b8931086503ae03f804725d200c4336945d003a0aec31980df025e03ac5fc80752b6503ae15d801d006201fc97480df0cda517407581bf0446085408d879d0f221c32075c07f0576007401892e901be18cc84d80eb0f3a238488a8d1d0ac2191c7d240eb80d218cc336945d28d64944075888b04be207c49887cb1a86435a075c66d0d1a125c023945d050a18cc07581599a3a052c084c5610fce)))) (q (q (ReplayFast.packedGroup 6 0x34c40de91fe821334c40de856114da04247c34285a45243bc2648fea84ff170407d427585ea2a6a041c25f010648346c4421991161a4410b816302ca0864914826d900e1fbc55e42179a3a06fcb07415782ae052c1a2821684d340c47fc847d19cd08a6114952f045d097e0418c9908fa32349068cc884a7409c18b8fee8493210ca3796151ba5037e08080de848700ac12e4215a7fe0fe41fb92308397011c8b1919326a20de404041b7a6a22e320b0c69101d21c920adc0071e7905660239518825f260ca2e842b0631043603180af18fa023c0238339069a043429d823f253d04468b19123222e30f2085c3e11a710386336856a814b00a4052810b01c204bc20081590f0a2aec5658435044a087c53a8111031e05ec1408d3882b31b54813412f9f0e11ec7bb41259afa063c7f741118daa01fa085c8ed158a36248148feb241a409a06fc01d011220ccab78fea814b364481f90451fe648347e8403981c23f42014d03120961b547d5401d8cf2007401487370c2a1b7c3b4866d142251742fc909b00720b9c3e486a30cb64c0438f935113561c1a01cc66d0c2a284436f945d0bf24c1484d93ff0966232440695f302160a7c351850b166900a633c8737003a19b42fc868d0956124c24b86150dbe0b1488582bb14225174163909b00520b9c3e487cf0d46196c980841d0d224d442368509221a1d440b28d2900a2050468e81bf172d00a600e866d0bf21a3424b86150dbe0b1488582bb14225174a0b909b00521f1401c83cf051e01cc6a1865b1262107412f862e8073185403783a708da24c4219865b0ea61d3c1a7850b0e0d00a630a8a110fb21bf437683490c2a284403783a708da523c498833908662f1200ec0890cf200745ee803925d2044424c808f01be1ebc01485810dce1cbc60f8bd50b6e1c447ea4029803a044424c803901be1e8c05287af17ba450c3cb87a90052023c29580690bc2426c3838509118e15742758595024a26b44b18158824b19b4088803900d2178400e80df0f2e1ea484d87070a1214ac24c8029118e157412985951a86011c86b96910101037e00e81110932023c5ee80df024a478c1cc91ab2aa5049600e811109320aec06f8975036e02944ad89710ff20b1417583c516863daa06fc01d09560aec0888499011e00e40348bdd1aba2e3406f8275042a478a06fd52d2a6a0aec21880de822300e4023801d17ba19e415d811106820cf419f85810dce12449568c4f17aa2e942db81fb05ca0c6a088c111057600e4034866d024a260c162815a824b044401c80690bc2011c00e909b024a15f4301824f08ba0cbc5714125807201a408882bb058a2e341344111857600745ee82c5024a023c09787a3228605848da811082c300e4034801d025e0b140928bdd22861e8c5c680a50d0e05842b1855d0d2a2a9c5b68aa91fb505868a6815994122a9c5548fe0825f04941628039008e00745ee866d025e15f40a58603049e09640b091b5128e05644ad814112e2252c4a9895707be26ba0b0c01d007204bc2be82590bae19b41628bdd024a052c24f808d05764ba425585bf15c615a40b384db03960b4c121824911622ec436a816084935aa436a8734848702347bd88b11ac9072e7ea8f711aea0db436a8fc6825f0074255866d025e1a320e3c95b12ea0e944a9412f8c06049416282bb003a2f74336875504b2052c72a8fab1fc20b4c9cf86d524b1049601c80690bc20074255909b0cda474ca5b81038a5e14b4a75868c819738bc77e83e1211500e600e86790072126404782bb01960ccc19e833f0b021b9c5bc85b705560b944d28c508197040c00e803909320aec01085e10056006484d866d01960b148b286531122180c2be8ab5086a54b421841038576007401c84990206032c09282c5003a2f7401c84990576040c06580df12b60bac0978f4b142904be15d82c5003a00e424c8103019600842f08bdd213619b44488653227a2a5c09740df893254d42dd952d12ce44f406f895682070ccc19f86e705560be206fc95b12ea49443ff40cb803a00e424c80210bc2426c3d48797112100e608180cb057600e4199833d058a10ba01cc01d0206032c15d8bdd213619b40e387df0afa1e8ca2e898300720b14301825908ba44f421788cd06e625c44a580df0dc2254a0e3c10301960aec0dbc2c50869032e081801d17ba19e415d80cb06820ccc19e833f0b021b9c5bc8c4f17aa2fbc0fa82ab18a209fc0e38a7881970aec00e8bdd213619b4065857d0f4612f430182c5049e096412440cb8576040c00e8bdd0956426c33682c50486032c8e9808f236a450c088c94712b6255c1e284e51d4e31bc0e58c72819700745ee82c504860aec081909b0cda044425780cb08ba0f347a585c70726050419287310cd1032e5ee84ab119a138c8da897512b6251c1e28ea71a1631bc0bb83a5073625044a98957036e458c49080f511a6032c3b1411197ba090c255909b0c06117446684e3236a251c4ba895b078a31bc1d2825912a5040e00e8103058a15f415d811104da0ccc19e843084db0444081801d0cda090c25582bb0afa426c136879723a60ca4047828393060d7a088c103003a090c15d857d02220cf454b828284db007408184ab07ad04be121826c8223040c163801d09560aec2be866d058a07f45ee8679025e0c2c199833f0b02) (ReplayFast.packedGroup 6 0xc489282bb225603840458b4a81c3574407080c5004a2b3c10f827703221f82045c2bb00620b148958da9003a4494ae8860504b2096c96c821d018a0d2c0128acf044e0bb43f0965f04ed00c600e80310e7a1cfc5b28c5f190e1aec6444031858a007415d803100d2011c044808b047e092c14e828d0b8207b407a83f1045e08c409881bf1bb611a404884a281170074044807705760ba40fe8e670b82222454e8ab71522022c14340f58ae644f2075c779227a024421b4089a21e448c8b1804700d2097421c87550eba11b4378878c80630aec162803104962a5c89182af049a071c0a08779071a1ddc983811a80630aec00e8031011209345a580e19f562fac8394089803a170406f80890fb61f5419a86ed0ead0226044821c81bf46a4874408985ae03ea018c6050062093410e4025844a0092018c6030ea9007633c866d003a037c04491d10c8603d40478083006203843ce868b080d0386044801d01be17e48e886790c8603d4041803101c20aec16287c90cda0344a2e88af01d6206c3df94ae81d71f241d3925d27420d3a070c7c9011e19b42de81df24662a243cc40318106037c07a801d0cf20224321866d28ba4bfc15d808f23a20b1c16280e102b610d41e285c90062041c0de8c1301d62c6cb339030820f07a42ea40eb8cda06f460982230d161c7c3af4031858a037c00e86790112190c07a82bb01c210d4336808301a24744047945d25fe1c3c1d382c727420d3c35190e700c64764075913d037a00c2070c0f501064c5c07040d185c62e22041c0df01ea007433c80890c8619b4a2e92ff05764744163808313060344162810d101a1e743c888190e0e041c069868b09c614e426981bd182607d45749034821b037c00e86790112190c07a82bb0bf20344162866d0106260ca2e92ff020e10bc3df850506e64d442e18149115d041e33680d1003a19e4044864301ea04bc04140d181be19b4041898305760b14218836f06e652ba041c0f5003a19e404486430cda51740ac801d0cf202243218083020e1e7406f866d01ea51748e887910e0e0b1493d92ff021a034434584e309ae04920a4d5f322250436083801d0cf2022432180830f3a037c33680f528ba47443c88707058a230493d808f25fe1c3c36f93ad0d16138c26b810d024b52bc04786a300d610ca086c08f0ea6205430e8b1300d6007c14241078106037c07a801d0cf20224321866d28ba4bfc15d83a7011e0b1c2fc8125008e0a84147823b02b608549d682e3058a1a2c368846104ba4b0447781c103021922070c10701bd020e06f80f50cda007433c80890c86517497f83a7010649ec09280e102921d4c086834e824b037c07a81078cda474400e86790112190c047945d25fe1c3c873408381ea037c1628125221619b400e86790112190ca2e92ff0106038411d85c5207a2224980820d1f99020e07a80df058a19b48e8801d0cf20224321808f28ba4bfc38782c704d2094c083808304be3f52092c0f501be19b416291d1003a19e40448643011e517497f870f0576439c070903d1cce17040ad83c516c21f8c5b141079f821e1409240f5820203d2062c0c5159a1fa456440f581be19b408380f513060aec14187c9058a1074218836f295d041e15d80f5020e19b4186880d05050c3608380f5057619b414183ed27fd052eae5814a80cb565c032430b893a155217cc5350c6906d683681b485eb477432b42818a5a0f920c8c19105010b963e18f6085af1fec43a42d38aea1f5a155c74306550a3e2489612849319d4329422d808231da0abc08f1259042e1a185ce8213024428b4107857603d406f85f90cda0b14141841d020e0a84330410781ea19b415d80df0bf21a341418089003a19e432182c50926260ca2e910b020e1efc35181d121de20c2083c0df057617e407a82c50cda0a0c20e866081eb040407a4105913e24d207ac0df051e1f0406f85f9051e0a849ee91d1058e19e4044801d0c8619b415d82d3058a03d43e49553160a0d7c8d38981020a244440f872700e21e7429981072ac2304c345894106c504161ea955301be17e416293dd23a219e4044801d0c8619b43a781090ca604140838706821320543c890fb2d5d041606f85f9058a0b1c9288c13037a297c5378a6714ca15840828a7481eb037c14785f90542198416980df0e9e1d4c2fc828f05420b149ee91d10cf2022400e864305ae0d143e5851502ae1e44383810925fa031c17284d9272603b407a8c3c8213022400e82c705760b140858089003a037c163828f05420aec2fc82d3058a19e432193dd0ea60b5c3e583450a2a055c40a81090efa0494023866d07ea4eb4165822d026206fc68e8ae7206908b686d8837010e08b402b8167055609248124109982604240de81f32dd90b9644584f90d221362092cfeb1fde35f47e08ff1024a0f2c04c42d790f643720abc66d01be0aec2fc82d3058a0a3c3a9815728d61d3c044801d058e0a849ee804723a219e432193ad06be208c3bd82cb0b861c1c083883105ca0b5c085c10b1ae50b9602381310ec90b5e86d88371086021c02b92a315de588a083c0c7020d0b4e06f85f9051e0a8433080df0bf20a3c15093010fd90aae6b98df51f9e3f64762803f06b5042e6c78d0f02163582154d0311b2e38547fc8ce71f561d0443c90da851f022400e90e68513)) (q (ReplayFast.packedGroup 6 0xaec00e8fa881030074716407588fa324201cc6f7239500c600e905a8053046c09280391f3500961638025057600740188101008e022c0528003054248fc07a40258062011c15d801d004a462403a8029026202043cb87af0f5206a4b3680850e0e53ac11e86950aba453455a875a810b03340ae4029804a00c403a8047003a462404087af0f52021401482a127ba1a14044854125f22d9c11e95e681130a84023863080530094040803100ea0aec00e9189003a03142ae90e90051021615d801d0bf218140144081804a00c403a801d010901d63438075054243c498081b680eb45640e54029823600a409290711c3a57046cf40398d8241c2018c2bb004a007403a87af00724ca40188fab1fc2022c00182a90d0a1a1c05283bf01124d7c065403180ea00e49948051004a1ea43d7879705760074174918901be0204018812b019a4c3c38383bf01c100c6018815c81034ca402887a90f5e1e5c04083830256033489594eb123d037e03a80392652014401287a90f5e1e5c15d801d01f6037c09580cd261e1c1c1df810481bf009415d8075007203ec99480de81f71ebc02887a90f2e00748c48081070604ac066912b29d62d2c7d240818eaa057201cc1010576007401c808081131ebc8a188a9068e182a01cc02500ea1ebc15d801d231200e4b06890f018a158c10f80892aea03ec30e86d70d8217c46d140fb9ee205cc35f81ff1add00e601c802505760074174918902ba037c018c031053e43c206fc01d004a462415d815d0e7a1a142fc8075020a0efc337826d01f6158c8788f11045100e601280750f5e1e5c15d801d05d2462401c80550c0a43a406f85650aba03147d58685020e46146d480cd225618943cd4107806208cc74891328073009403a82bb003a1a1434380390f5e00748c48107070644ac48f41078956051a03ac2bb004a0b14345810d00ea43a42e092c11cce259c2304075803a020400e9189020e00743be871f0f6a1dbc3b6848700ea243c0884075891604a41ec8da320ca01d4aaf8eee822300748c486d7023209fa086c025058a464408885f90576007409b8081231204bc062815d044a022403f86d71ee20434489412f85d2462438f87b50ede1db4487873d042e07441fd86a3006204ba088c2bb003a00948c48111058a5b0c3458687029243a406f85c125820314733876f0eda2b1c5648aad090e18f49cf4149803a462401c81470706583489580c51696089410f8d3d0402161408d8208828f5af40ae41118576007401282c50d0e46440888137a9ae43a2088c2e9231200e4088815d0e3e45643da80310ede1db4097c2191ee100e67d5803911b904ae0d4966d018613ac09580fe82533f540a381291afe368c69d8d9d1a22323c335843b0e9904a60948095106e210c39c8eeb29b6168403a8ced25a6386a094c037007e3342088c5c107060312044ca730fd229da042d189020d01d683285a120d500a680086b92009009601285f905760b1404284ab0d1a19c401490e923fa3d2c9e9833b068e0334193838d061d00a616382bb003a04447d58089004a0aec0888fab003a0b1c01480748223007401282bb058e044401480e1020b04a4001810482533ddc6b08de72b823e4a088c1110dae1b049e790048223040c082cf791ac63e7cae08de882071afc7d44085804a007415d82e90bf218a433c8085089619f42e08e670ee22a745658ac7159a1d842f187e3020a214a042c025003a0aec16382c5010a007415d82c7058a00a404081030dae1b047ea8da320ca4014906906a82073dc44098103021b1afc6b78fb1241a3eda081c2e917363df43c28a9e810b02147d58089811203d66cb8e1520a257047fc4085810a038636b86c1205e044480240859ee2204c0018f8b1eee35849068f8c81033eac03ac08b00731b0c811847d1a1100c643e8b4504e900a60349443008e0a8404394af026e53bc85a4025858e00c425582c5003a009430290e901be13a47a5868d261e0aec3b880cd16ca3eac62f86c31911009601884ab058a007401c95d1057601d401480cd0102038459980f5010a1a343388aeb243a10c41f59575004a04a44d1956f04cd0216023824f0d0602140108436810312ac24e810280eb0b1401c82bb003a5744018912500ea03d405240759b5212ac0348047171a10c41a2810d0102088411380750ada1894492410d849e08fc34682410d3a577a07ad12b069619343dd40e18ad208942b8402980523eaa01cc03905760074052c08b16864242014c0290113000c6d28e23155e401a01cc24d0072443c0864039803a0aec01882c50112458c255910f0d1a19c41c98141071a0fc4ae58a970d2250ea018c2c702020b1401880f5057600e4052801d2ba2000c09780e1043904be7ea80c5004a2b3c10f82610322062201cc01d01be00e405241119b462abc71040398072000c40982090d7a1b4c83c41078b82031207ac2c700620b1408381010576029412680f5000633d423c9072820f041c08841258d721b4c7cf411b8dae2d0c35f8fba8223037c086c11104d5041e8b182bb0d121a0c3018757066a03ac0a080399faa000c01c40f5849a038600e8679005220ac045d0791c463694ae0900680630b1c1628031011601a415d8b8d1cce170421882af068a0f9c070824b15490386023808100ea2a92045c01d058a) (q (ReplayFast.packedGroup 6 0x3ae2012c17301c2020c045814f035e0384041819501c219e42c08083004a10ec25586790b0216fc3d186972dca53f40b381a926ee20dc86a81f90316375caa8866325da51e41b641f99d1638b49868efa829f05cc070808b0106053c0d7ce01031640420a7c14f035d07ce25c8e32835f11ec842414f81c207cc0b381af032e4ddc41b86d5029e38a20f9c6790b02009433c85810b7e1e8c57193d928e65b9422e94412add022e0b9808b03e63e8c7bd8fa10a36167c11496b11cb60114098821483e7022c0b980e1010607563d58fa481170384041808b032b389c0c59088811705cc0708083011606263619010811705cc07080830116062409880450006085470495c12075022e0b980e10106022c0c4c6c31d165b14840408b83aa0b14361808a82e73e540c481731ffe57f4b114173831205cc03194331dce065473c91c923d906560318a84831303840c486bd20ad05ce0b980e083170b44262866b0af2286442282188313020c82d41739c2e020c82d95c11ff505560c78afc811700fc7288095106e022c36a90a481171b54045413f984e026208dc19d03f1038607080391f4d038601c80e11f2a04fc08d8155299a0464ae74155ab2a3e5209fc039048208747ca411b84523e52016c02d1ef503ee31f868081c300e46b280e101f6055401c82410452087478b811b0d6a1b1c7d290471f51046e08d8cbf138e37ac02c8b571cb5046e25a86b50d8e046c7d081711bd5046e6608c95198633140c2821b255d038601c8d650496090410f80390dce3eac0c5813f2a7a3dec3d384250b7e12f408d80e0827f05cca3e87230f4e10942df8823097a06bc0f98189027e08bcac08385070e4d7c3a984eb0fba4b349a0947522a9062e125824102aa03ec10f8039043a3e840c581072b29062e373824d197e00dc28d8deb1cb6434c0c5926f1d721c0441b81950cf6250c47c424d997e00dc6f58c0100b20d6c75c809101824cec9ef421d843a3dea125c155007208a2120c155007208220fdc6c703f508fe7d294171f5108965f980b727bd087e01c80fb043e089211ecf17197e048c72d4225844a3e547bd95db2b2908a60018f88844f16fc89b819703a65784115822f0856452a112cd651f2a3dc406c8fa08447000cafe8f88843f00e40aa8209043b11f465f42098d8e000c7c481fbac323e920aac0391f29036628d859f220d00e606c803902aa403a0fac1231cd907ce0d785bf0f4e1094117958110460fe40fd41b79e4a30720aac6cf02a906d606096070369055606c8ffb007303640aa94b9036e0a8401c8155008e000c91f9038836f00e40aa959082bb04a4a0b909282ab1b3c01c414f9dee530c7ed403980724162067d3b301b500e610481552a7a05740fa80fb00720b0c861804d1faa4e340f980cf029e087c112924f149a2114091885f0c5500e607d815502ba54f401c80cf098606dc111403981f607d40aa815d2a7a0874298822715820b240d1822905de072401c8159149605f46cc4229a70254acabb4227843a07248ed815926e108967ea927907fe29f201ccca10072349a111cd3b007232a210ec4c30562353a0aec0fb03ea0554104953d02ba53dc06784c31dce06de29281b6842b0a84b1941f9a4224e04ad381f882ab4174a9e8e1703ea036407d821505863f5410e8154843f0f84654421d835a12b42df85311d5653f43cf9393018259a210ac15d01f507d60fa80d9042a52e210cc00121ed085610a81f5042f04a436a95fd211908560fa9058841b3b6c3068fc883eb1b3c06c8ffb03ea414a104d53d1c2d07d6a9e8e1701f610ec261851b0cce0b3494e800b16b106de95282cd108a02b206cc1f5036e0364094c0032071039e03480e701da04a2100d3b1298107fe846848119f903d630a80f482e300dc0b841f583ea03640db86c300aa17fc22c8119212507d606c81b72b2107b6375826e83b310f424741d18006362a0e5c5b517d1071ea5995f1237106de36780d883231334a2141898b7e06bc212817328fa548411940d9a0b20364ada40ff9262561c07f4175a0a60f1c77341738b7e1e9c0ba415d825e36620adc15d1b35051e2549197049e490209bd45120ad044628d81850b46511206cd1dd1b32036407d81370d6e04440a34137a08e576206ccd99026e056c6748173239620dc86a86b7188a31247a585ff23fa416c3a280d882e704dc67491cb106e40940b980fa827f16fc0d784250f4e5604119882706f204fa0b9d5cd20a505761588e1882b704dc07d8f410bfe056c4e385c305a62b1c33f90530a363664674803729b9056e09d95db0b860b4c52a8159abae33a209bd1dd026d052656094f8828f04bc710413781f63664b0b813681b3417462480d9076a416a09bce17025f130c158412b80d2450426a812984aa57e2092c04900d24af44e389c082371294a3d83d3084a587c57641198c2a516495741118c2a4abc2358af10e0a04362da83ce820f411ca598f250e0a17fc4d884cd0a220ce41a281d9270a14a2082c043124503ee7d190870d9e415207ac46b079d03863d38f4b00aa129421283d328fa16fc297852d08ba209c92d823d066244e412e40df8f7244ec303845a819b2bb49ca8b768197129c53f9196818b4dbc45b40a59e4a3102045ce37219a3c2a042c0850d82022415d8f9481131afc042c0310dae) (ReplayFast.packedGroup 6 0x7ce14d853f1d4a46bc52194d5084e04cc18e832306f61d4c2e08e670d7e48a47f041e1836e0aec35d8208836f000c0db803703ba007416f81e125f6001c7908f3900de46e430a80d908da1ab42c88f3483c30074a8295070d8e3fca0eecff71e763f2403791af2226102c76d41559b02000c15b86e703c2055466781dd19b61ad415d8cd883bb2dd400e8cd90d961b1c66e8b7b19ad05560ee81fd0a7e07040aa81fd03ea4cfa0eec1dd057607ca104c6b5203507760ee8caf198e336c64b801d097233641e386cb01b21bd465341dd800607747e080071fee37f400e84b91fea0f1c36580d91da23fe492b8ff083bb055410481dd02aa482441b8843202218547008bb505963f0c807821d8d96404c9fc80d9201508269048837108600dc240901d1c063cdc7e3801d097201645da901b266a0b2c36580d9038623c4385901683c30adc0f082090576085e0cd94b88413000c7f681550a7e3cc403791af2ab206fc89e87f314c9078600181e10b5a082464f8cc7199e336c937806f003a0b7c41e80b519b2440c0e188410a96085a104c1e102aa000c9f2883d10da404416f8fed0b5a46e40e181f5041d078600181e104125414667420985be05540019209106e22fc10484b50b3e071ca444209aa0a001c9e28ff083c3000c7398f3b03c2082210cc5ad02465aec1fe926f107620d441b8843007a01645da961b00f5085e937883d10da0c048718ca68413000c7fb8edb0f4a290a0f9c1f3041239c42f28dc4841349bc41b884325a638020f9cc970bca33620f0d1af03a647347fb41dd803a40420d2c7df01c1051e29b93b6827f12941e44103a73a4b82018c0031b1900b625a81f2804b04fc016802500620074081413f9f2a00c601286d7004a1b04018802c82630a842ff93bf0cc24c044498c3c805b04c47d3802d0d960092098c02d0dae0092016cf9520b21b34012c1a5027e00b40988025262e051c0ca41db878e3ae20d2c131027e00b40a382c7000612e45d188632066000c0d58ee11f9a0f1c81c402d826204fc0168fab058e21ba016c13f058e00b20cac0031c1100b601285bd027e010c016814500d217840ed8195005a04c4032868f0db208fa0cad611026100b6098813f004a16f402181a5005a31d400181dd0d8606520eec40d052a0d140f0921f23e6229a0d2c1dd000606920eec0031f221b1c7c741a58daa1b3c824413f804a04fc0d28db1003a4c5c7178fab0316425a0d2c1a5026204fc33c8581003a009411481dd03a90696012813f026219e42c081a503ba00740ec41dd80d217842de81dc83f3404423d908e83b31b0c1ed41a5826204fc00e86c301150656b178ff6831b17947d4417b8d1e05ea09fc13f1f4e04fc104813082f71b1c11f417589724cd209fc131042e1b3c098cf95027e0b1c098415b88d253fc47a4131827e218c0129317026241dc711906702b62e8c0a381ab1de240c40ec8fd482b70b0c803815b1d02218c833907700863f543db9523031a05d477885210fee175c2ed951120e505d6740886320ce401c0c984f9164d056e431906720ee45740d28ef105863f543db952302f629d2098c13f10c60094098905303563f542548b73174616f4431808d262e056c70f8eed1cfe02e41c0951b29e241d443287c90dc620b414186632231056e0d58fd5028e2e8c4319317204a385c25f8174826304fc1618025027e218c8298131262e056c03481f90329076e91f82951bb61f3420c86551049065660181db1faa08648018dff1da61e24290854d11aa20b40ca42199cf2010482c87891dce148405c854d11a2512442892a083f316f40c98b8703ae456c8858a8882b704c443184f91faa16f498b815b03f208648018dff1da63fac0ecc4bf03b108662de815b18063f5402182190efa08746188c331dbe39d429087f70bae0a5419a82a121ba2a9c9a8421d8b7a056c21d931725463b9c25f848f20b108667ea8e79299e416435b8b2720b6088492841f9aade07e20adc1930a6e075c0ad8a8a826316f40219131026206941d78493238608cc11594e108565a4494f41f9a0061b24800413f827e3e520eed44303ba376a09fc13f1b3105ce3098404827f009409f931702e6385a0eec50d0a12184c0ee4173803a05ca0eec61917f20d9418441db9cf2137c7fd413f827e3e520d7c4a5117a52a209fc13f1b3106a60249391125104fe82e8025262e385c09f81738316416a0adc1130b2904fe82c8173004a56dc98b813f084a49443d3815a827f495c98b8fd5035e04fc70c8dd523c6070c0d48dc70aae20fc41b882d21aa2dc209fcfd5027e02620d7cfd524ae17c413081a9808a076a09fc83721aa20fc4169257027e409c76f8add23c505ce82c80252b6e05ca0cac735225905ce92b931702e6387c8168eed02f24b9a0b9c1731a2a40920b9d3171c2d04fe3e485bd097e04fc04c81c3106e0e3c6f6415ba0c63e5c8138e19097e056a012c0e1058e00920a7c0032065022e001903a804b038497480248107129c79391970c02064427d4025804a359401280e10116020cac5408b9b3200960129617004a05cc070808303aa077400186d5206d0096070867902e6160404584ab004a3eac2df87a329fa241c34b81a9029e3dfca808eb523da395a0a7c6790b0216fc34b81671f4616fc25587a329fa4ddc41b8deb219a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ed433184b7194600f46758c9a81d7129c35d80eb07763412075c4a701d60eec65240eb90fe560c67d406d8d6a01b467e40c98d2651c2036d4b52d3d00be15c815500da087410886e7056e1ad4064853f005e03ac52181c3030203dc6d68f551d120c0477c40f7a966045c5fa86191e4a2ddc07b84cd054a4d9428841818d763a1c6d58f530b5a048e091935681ef2ddc2fb92750cc103ae064853f0302070452181e904a501f61c6877701d500be064806f1e4a023c29f8053049e06f4609807d11722fd4a59861904aa14342848a43064607bc1b0858b0b224d94859802f006a03dc2ff816081ef115422c84950ca236843bd897d0f6d00be2868053005e17fc18e80f7283e105212ad4b31142170c88f829b22822bdc03c8ade80fb14fc064824f182606f4347825514860c8c12d81ff011e01bc02980350a7e3c9403e80e906ae502417f828884b70c8c0378f25011e14fc21c846d06c2162c12d8a6d14ca16b475740f981f2373cb2e892684b7129c32c807d06a24a0212ac53f182606f4129c8a11041093e0378f25028252cc9df84ed2a7e55042884141857607fa064d1af00de556489e8ea5084e023c29f81411a3a06fc1ab8a6714ca0ce41cb839b14c629d418f801f057603243dc41418d1e3a9429f89f9026646bc0379559227a109c19c940929aa0a5c18e837b0576050438f87b70df61ee43a994230dfa523210ec2b90439093628685092166368432e83050c3210a210ec6b5043909062769330843b17b410e81011c55087601b84b726d9084635a82bb025105ce2f28e0882e3000cb40406d82aa05c4036821104820874363908f02e608747ab93e5107a440c2d682b7277e108c1ab421d843a424c1608dae843b0874117c481211d087610e853f0dce52cc0378f25212642245bb94b50bee143493a8c7d082908762ba9093090208ba108c08b00db05c4a82806d02430ae40e8406d82aa05c40b9800700061a6412682df0dce4f9441e86cb22061b1c03681211dc20adc306835682430b7c81a903d206e07a429b921b0f9217fc05a859b092a01ac8d9845280db4f9401b8185107a21b48818837117e1b2c00184b50a3602ecaaa870109b61e1c3bf867b0752223c220843f0242070c05a8023002e01b422a84590926125435586a90f7a44fc2bf85030e7623ac10888cb179e23a2108c1650eea1c0a090c51b096a000c871820f042208742c184e702420f7428388c2849b5414112c003044105ce3738173044a090615c8dae844b023c01b8003014a0904045806f29aa502452191af2ab20b2c0e1824d1e0e14840a9890d1fb2089474c424d806e12d42cf851b049a1b1c7858667012e05e490c424d8a7e4efc15b84db1ca25112120c037048250248d782cb05763c3c15b81531fb9090600181012099087625a859f297d05ce3738172841b0f1c7e841738e8e47e4035941b2a0a0b7c0b9820d289a0ea47f2420d8d8e000c365904a82e7000ca82801d187e4bec240904882e3055415c8171041a08746d787eb2d061b9c2ff829b01164f7415b86cb048209340eb8173212d093625c8fdf078e3bea120d08901b23f7a0b9c5bd0a6e50e4a7085970a1a142485987c71b4219840b9865c845f42248478b77296a136c43f8e8a811302247f041cb845e072a10ec01d00060874240908d048240e210ec171043a00dc02c86c7049e0904129824d00060adc81a80d906ad094e00186cb2079093e01b80590e920934842859f0a36441c15b8fda849b12e43338097143220dc1658843268e1c2a10ec2b9043a08fa0e5caf103950876363821c845f4abc30a8af10a1a14242da86a714221f3c8598da10cb908760018dab0482362a106c22f041908667148e09175e072e5bd81ca82e30ae43738171041a08741268daf043212048498e8b296a423a126c4b90006007411f93e5106e07fc81c8c6b10864a0c540423f803a36b20b8c2b9045e09347ab80110b5a016425c8daf006e08640b893e5030a20f499a910303863bec745908900a614dcb258fdf0f1208fa126c22f09720ae400186e7049a093c00381d102e24f9424088370d96210c8dd82cb075239dc81b9035207a014c9fc921b1216184424a85e8849f1b9c15c822f049e094c36382411ea5094e01b8059097205c400893e5030a120441b93350d96210c8dd82cb15e22a040e1805515e242148488ef70a6e1f2490d859b092a19d4284925b08ad093e373824b8d8e092a126c003049a001c10c8d8a849b12e4126926f04321b2c41b884323761b1c1658f5307522dec7ac424d8902092e57886cb1b562dec6d842418c2a189a117c6e7045d07860f08552845f08bc716423f85b622d4933422f832a08ae5d786c70d9638a45bd8e2e8443007481c421f9c260074708421d9eae00747aa420d9c5a082600e8e2a83eb413c2f594cd0952023495781190c3e0aaa0f9c51b2561006e0c981d70a6e2a2c8ad82bd0036442c04f859b092a1a9c30a811283c30e049f34155857205520dbc3c713ed055615b86e702aa360466981b72ada078435a82bb201d078615d800320223fb430a8fc3201e472c41b88431c022f2410e41b7836e07840cd82bb296107860db8051142a0aec9f2883d220614fc25894890b5a411c0378fc920422104106901909ee5a342e993b4836f000c0db81e11e620aec0f986b51fe9) (ReplayFast.packedGroup 6 0x576c018803d01421aec33581168063576cb50402d9d0602aa013c16d038a4f34658884480330ae401380031fda0064a82802c804f006401680310006007400886e70152009c81c80890176001c16f8003029e021405a81c3206a03d473b40b58a62129400180b50046005c0af8c3702ae115205dc007000640d405d8ee08113000c06181e9011240ca061c14f011e129430f800700061b1c04481c301d2059c0b58e3f1dc62f4c02984f123fa03e40618da081d3000c904883f106e3b8441690d518f61b2c7e684752079022629591c70e89009e00c802d004e007482381fe804f006401686e7002200c4054808901d20b7c8dc81c3208e041c04286c71ea6009c0918e86820f411c3638f531dee02ec84240e9a08e2b82044c0890d8e023c16f91b903d2070c8238037012e20fc41b882d21aa1b2c77b9091252611d44fb4089a08e0222054c003003a54148fc80170152410461f83c0815347e400b80b10e8e5414001814f094a115422b84ef09d244fc62c92350d8e30ea016c02d00063fb40168e01003200c4016801d0dce403c31691cb106e210c5da82cb07521b2c5bd9012805b004400c8031005a02a4001801d2072000c066c6c7206d02a600c8011006200b4aed814e805b0074373802d045638aa016c6e7039600b4054801d03fe1b9c0e586c700b2271c7a98e8716ae05f4842885703861b2c8f19090805b1b9c016801d039607fa016c6e7039602a401686c70dce072c00182191e96015425286e7138e2bc462e8455210a3a1c2f990d315a6024477b402d8d8e072c01687488153007483f80898d8e41f2018c0310031021627884a50a62067455f852680630744373824b047d00b67a580550a5616ec8de81cb0f1610b41cc87c90f2656bc284940f24b60cc41218c7e803300443738019005a285480882bb1b024024018900f03363cc2018c003006e07f404281dd1fee0afc01888e72045021600180850d6a0aec7fa4085806e46bca0482cb0062521c15f80850112054c76e40318b7e10b403794d51d4a55643a992dc805b006480882bb1c0236042f2900e8033004400c814f000640ecaed81708033006400886e7005a02a40a08f25011e2bb40668bf52966505430980e9006103de7aa93571d1103a60478f2515da50545fa86130c3252cc06684a50a1a19dc23080e90b7210a418440a9805a1b9caed80a900aa267a07ac5a7024502a6792806f011e015435a8a4303d2056c295824109e202a42dc86cb212d02be02a8f2500de023c75295592812290c19c8337052e02bc23684390d42508c8888035282a091410240af86c22182054c4a5292211842b440318cee1bf4241402f97ea184c0478f2515da5054a5994d51d4a0ce437c8676805b1b9c2c98ae120fe01bca5a80f7015d00660088019005a0654083800302de000c35a8d94805b00c4aa480370006410c9b68e0a803300b400886e7015200bc71280f50a562bc400c8e2a805f004401680a90dce00bc295818d212643a400a8c7127290636aed8101105d00be0549081097200bc35d907c82eb1aec84e402f80aa22e401740a98152587207ac4811c5102a60ba86e701ea1794117852b094a016425c8af1239620dc4218bb501520b2c0e186cb002a425c21b85b923ca1f1c3e6824d126503d607a81748033129445c8b7700324f4c21b41759b4e576c66f416f8bca40ea083d3c9025100b6008802d2c3a163c08385e50d8e576c84741079b4e389407ac5e5210103a6b3c9092805b00b425282bb0776423435d909281cb38e435d8e3480e7345c35d8d1a805b00b401784a707762b82017d0a11b6e38c401b936c802300bc0088cbe80db46cca484011805e0044114404f82de14840f04011802200bc7bd4011805e00440279047003a1b647d2401f803e03941d880e90401013e0ea804f02ea03d4a5994b516ee04ec11e84cd14861eb452a404f83aa01bc9ed8106802300bc0398deb00da1b9c0c6804f03ea007412786c71e3a004475f404f831a01b4373855f03ea3dc4254804f013e066400e808d0a7e093c3c482110c3e037c09d823d14b50636036818d097208740d581db1ee1087600e8fa6831b01b437381f5003a3e9c0c692571f79063600e82111f4d05d62d68f1680e700bc07a82c700db1b9c036818d003a35940398df317421b2c7d586c71be2043630a85b50d4e1f24070407380b212e43738f1727ca120441b8af1108602ac1658a811f4901b6039806d003a04346b28deb006e007402c821d1f4e1b1c7d286151d7205e40ba86cb03864a647d5421d803a08447da410d8aea095408680370aea01641ad82111d8104362ba821c80db01b407ad5cf1f4d01ce373818d003a01cc1298c05021a16d407a4253803a495c7d586cb1f4d04367da86c71f6501ce00e86e704a6291c30a807315e2043212ac2111be5094e2ba8211049f12047dc421d9ada084636580e0831b01b46b28deb031a3e9a036c4a707760752017c02f00da0552064c843019105560018ce080db0554017806d2a0a00bc67f86b5057633f20f7c19b196906060c081bd803a33f20c0c6c7039633ea075d46103e501b6373806d01d633fc0e5957319f903ae00e8cfe80db0ae403640c9839203240f9406d856e01b40758c91096e328c9378837195648ac665411799d63272075c06d19221ad467e84a701d6)) (q (ReplayFast.packedGroup 6 0xd749bf81ba817700c40088021004a028c006801d0116033405d907e819b00c400f801100420094006801d024a38c2045c03101150266018801f0022008401280a3001a00743478d190192087a033c0492822019a018c011013250dc01840bb80d2178402483c080631b3c0088099001a0084a0b801f006102d60f483a32d45007e006801d0022007c05a94172b2202ea065c18507fe4914a8940c99bb6186c0348469011a12a482794cd0556064430f91412a3a07da05dc00d0042007c10e40b58116007e367801f002200840bd800c803f007c00184b9004202d2036ca8900d902d61588f88803f007c161800d00420074ad1401f801a02640088ddb0c3601a42f08469004200940518049016a0234254904f299a181c0c882ab0c3e0cb4095801f01ce03fa05ac0212b41026601080030d9e3e22010c0112c560082045c22500190086001800d00420882039c4210f16244403987a12229008615b80112c560082032c06908d2043c6ed861b0bc212944e38b1112523d2c793813d05562b4c8a08335136a19d43e7807d0b2e15743bd402180ca00449b1800d0116000c36380211bea383c33282f7000d00863638003002200340108fd10cca03ca010c01100ca12e43638003011614fc00682f701b2001c36586650041022e0a780032bb60332039c4210f1616f431b406786f257e2032c0112c560482027c2990cca495c21685bd24fa103420b82d92516435c0df8232802b16fc039400d801a022c001844b009e005403380648107169c81a40678576013e033800d009d01ce25281970a6253f49fa951f27261e4c2748c0f24b61a42033c00d2072003415c8d8b00224d8c0b9400d802206a4001800d00cd013e2258064801b000c006804f0022112c9b180658d861ad40328f90809f0034027814e80cf003481d406580221b0c35d8870809f0404006808b001a04a4006804f000e004401282b9000600347048003001a17946c5404f809e003400180651f261b3c82640658006003435a9038809f013c006808a809f0ae435a84b7001a000c6c98e110cd60b54a8a80bb14310036032804f002a424c032804f001a205c00ac0cb0021003600892e9001a0054032804f214201cc0ba400d802a0044032804f001a019c04192e91ed9020e008936325d206140348e39214e086c234406780224ba4033801500ca013c6788073a5520042033c01125d200340089363002a0194027806701ca06142d6801100d24d1408e86bb214603240e4886880cf004400a92a8801b004405a8daf002202d4032804f001a356499086bb1aad003600a8011016a01949b1804f001a4c840398011094e465c2f7968509b64c8405180690bc2020c94086bb1b76146c46d91fb2746061c07783871af1003600893631b7a3464093800d1d3e140ca21401580ca019c008806908d2142405185e10132129c041884b002a196204cc065009e424c033c067013212dc008936300ca013c9748e31056e19ac16a8f2b289502ee00292d08133004405a8da680cf0044032804f25d23d54032801126c6013c05a80bb056e4ba47958099107a21b441b90d5108620fc4168069268a047425b85ad041e1aec0e180dd01ca019c33582d52402051a06ed2e926c60e2c71582350cd6433a05dc01125d236b2033c0e51ebe3c22032c01100d21784024802521da1a6c926920724820d0c6ed92d92172551ca73404f80ca004402792a900cd013e00880bb00ca1ad49548f690022013c95480dc809f004495480b5009d03760c29515106e20f43639103214a03ac71b40b594fe413a032c6b52102004403486cf0cf202d486e8064816b1ad47ab80b50d6a0adc1728099107a440c00886c701ba0bdc7f440dd8b5a4efc26d82db018502d600880b50b1d030e15b89f6817750dc00840b580d211a42848ddb011a413ca66872d27e613ec6f1824701e101b62cb85990a6614d40364021a096411492b903f041a3b8a008c02100221b3c05a80bb025102d605d8cfd016a030c25480bb004200441dd9590818702ec0618021002238ac25c8a2b108a20e48e58dac818702ec03780c3148e07fa061c02100220bc4a1a40bb816a129c00e802100220eec0ec40b58042403c00e802103120042010c0b50d9e008205ac0b508fa06f201cc2f10dae00e205ac47d19fe1b0c01040af803a4202054c01d1ead022600e903a80eb411cab5402181120ae400890ef00ea022401080110dce02ba03ac0110042022403a8cb5057602a49e7844b042d00261c081c5091a21149e6800b0012053415a40af837a000c225847b15e21b2c4438a1481571e24aa29266815302a4648407580ea0ae4044407580220224055844b29720a8c03a40ab85760222054ccff2b82326a044c021197d021604681992a1e124c06e4019895a06b46ae94130b7614ac04691bd0a86006413c404f8d8e3702017c667009d008623e8010803312b404684490ce606b4a0985bb1aba0a4c2a185090731004600c8f7b00320044010802e80631b1c6f84021803a3e9c11486e72b2a129452392af002e00843a18455248e0462017c0190022576c0ea4011803200447d04019805e0064669402f8032055415c80190dce06043738011003233dc01882bb19fa00bc64d81ef19fd00be0178c9b29aa02ba017c02f193500c600c801119ee33fc25c8c91138e) (q (ReplayFast.packedGroup 6 0x12a4046861f0326075c456853717a2471c545910b071a031c2cd925b2922044c0ab81f5152d065e1618018832b1b3407040eb8f061e24075417b8cca00920bac667059a05d2039c7c902f64a62027c2f10dce01cc027413f827e478c4fb81c30289064621682f10dce0a6415b88cf04a24a2a0c6c4a501224fd438b867302b5062e0d3942c83130a6c32e85d70d021e0c061416d8f1203ea033c2990f92019c0b6418790a246da0c0c49b0b121a7c233417ba34e1ab2056c2cd0392130c28d80ad254a21120bac4c30a4a309499e41738a560f420b8c5b904f23aaa018c1a100623aac394892f18da13f20b7c4ad0a6210dc339815b050248d200fc0c1033a0114963887b003d037e23080de82db1a9c2e8827124d209720b0c4950cea19cc940845a826b01a4234850d1bb6486c5ad8b13052204d4afc4131853201249df82f90bfe04c48cb86610f92125493a875316b6166ca7c929e80cb0a64afc82b700c900b61f985c8800b04ec0a38a528003131416a8c19000a0004016413982fa04e20afd3c7108a4f3206fc05501bd05160bb8c7a8193051406441558de605520aec34505cd056e2778ad282b3137c116415789a205820aac6eb0de21bb427a9490829f4e3c422414d85720082004c16d0011000e0018b7e826f000c09b41478006056203fc00300fd050600182ea8067000c0194139800604e205ec003017904ae00195d68253000c5eb41278006315a092c0031899048e0018ee68243000c62241198006316a08bc0031891043e00186dc8217000c8374107800641da082c0031e9103fe0018f9c81f3000c82c40f780063e5a07ac00320c503c60018c4a81df000c83040eb8006419a074c00320a9039e0018ffa81cb000c73d40dd800639e206cc00320b503360018f148197000c82e40bb8006310a057c003188d02ae0018eec8153000c5ea40a580063e6a051c00320ad022e0018f468113000c8124083800630ca040c00319d101c60018e1680af0a64b2d40398006414a010c0031f2900460018f40801b000c6cc4007800636644318f40800700440409363004a033404180af0152001c00e80390112000c052800d007e028c02b8bf52966186428180bb01160614a1e8837117e01c42e19089096a146c38081c70dae15fc3be90970f7a2074411865507d20082038c0cd001a00e404580a9002202040318057017624245fa86190c2652cc05180af000e007400180a50106022433c85810a1a14249b293bb237254cc1f783e90dae5a3484b8efb00e202acaaf40bb8152015c008808117ea1864066800d0072020c057808926c600940318093000e00743729377107a440c0458e8b259215248448efb18a602ecb52408b810602bc04540ab8e9e1df4383930f0195020e00680af000e00740668003010202940088063007202a433c858100ae2fd430c80ab0106036402289092b32085408e908922e23bea06cc0810152015ca5980ab126200e405780830a062fd430c80cd001a00fc05182f1000e12ac00e8e8b2112025c25a883d11be21b477d86d70a62425c3d180d90386078cacd876b03463f7a055c007003a02bc02b80ab0e42028a055c0070cf2160404080af003a000c05280a917ea184c04794b30a1202ac244400d801a001c00e80af202103668dc958d02c900e6051801105e200940578038819b02bc0408007003a004402b81051b5d015e0578056810302bc04040a3800e02bc00e80a31f5102be36180ae819714d43bd40bbab1a0b140a340ab802202a415080070e9e52ba054c0ab017502060548081000d02a600380110196000c054801d2bfa40ea065c0a90177001c00e800d03f102a6054818b015f004405580a3044502a636180a9058e001a055c0a3100902a66b280a38576001a045c0af000d0226003801d1bdd020e003801d0af5015e0018089000d00e605480068043004403480070cf216040228909268658ca003c03900421b0c003815d002100e600395910043001c7d38011000e01dc59c8021002200e423d8007001a522c84694172b82424a01cc021000e0034008847b291642346d68069054e48e2010c007001a403a003c08b00222eac00380212bfa4a8a010c08b00222eac0038ba6803f02440da4007807212e41588011000e07ec003962b0021001e1148039003e008400182a3000e436c008883d10da588c04181c92d7e015c9a282b7023a27dc0c1820e803f00e405180210006436c151800709721b2c41e9103007e1b9c61b8a3f2b82199c50c962f05964fe415b861713ee060c0048ee10176007c34c80aa8177478c1cc81eb03ca54dc21495ba814755bc0104031895a14c401840398d9e00e405182292c320042051c0390d9e565201cc2b90071026615e89f68117004404595fd0041022e006862c80cf0b7408596208073559400881d1282e163a018c1a10add0086001800d1fd9007e2379032801b003400e801f0072036200fc0310022008401280a3001a007405d8099011601a4a0b846b08d217846ed850d0c3603342d680d9003e55fc1a795a500ce542cafc811d01963f7407b81c323721b5c35280dd2129007e0068031003e082206ec5090f2a107c40f40d980220034018801f003a1d2a066c00d003a00440108031004a3d5204cc0bb0a7e00c40088021004a028c006801d00060264a1b8d93187e) (ReplayFast.packedGroup 6 0x20dc0f980e9107e23ec0c282990242045c0498679000a04c405186c50196009c15b921b13ee070425084950f12037c340864115fd009e00880392a2a20dc42182cb21be58ac044401f8022048408b800500aa1294032808900c2082c0918091003e491c22a401f8a62004400280a101d22d5c06e84f10235002600f80090a7e19e4002800d011a12a415c81ab004200944fb808100b22d6407481930c3e037c09183910c41007e004800d000a12a404680110a7e19e405082b900420b3416189f701be1e241ff8a9f22fe2aea004c0090cf2048400680390572065c0174009803e001408b81210022003401c8667011a0b0c7a589f710ba05bc06e81230cbe002404084bf0192022200fc6790279006e33380fa800b039c002800b803a03e2002c01f004e00141518021004a020423f80a30c2a00fc04b883710860b3401882f303864a6400d4005804e00fc00280110076008404b883f106e20b442182b1059a44b49cc84c306fa002c02f80e9014e2f84091403b803e009c01d81f100d2028c2ed846b0022048408b803f000a025c333883f106e113c47d882d21aa136c34086c501964d14a85812d2c8a0d3c15b87cb13ee1aac3c48115092a00e499681228077009c0908117007e007c30a8b7b0196025c333883f11f60622013c01f019e009c1788025010211fc0518005001a00c436680cb1a4244c2018c2f10cf20652013c0cf000a00340088031010211fc02180a3000a430c01c804b003e199c16686cd01963484a87809f0246059c0134031803e505c0b8401f803a039c07c801f00620034151802521dd00c6002801f00624574091808900c212fc00e80f9024213cc01c852100764a9c010403b803a03e415e81b68063007c00e80f901ce00c400682a3005d00c600e80f9057200be0ca8020803f039c044802f009a00342e6801101ce003401f801d01f24cdc091853700c212fc0908117017602bc002868f05e211c4a12801f007206149f19335107e20f40e188fb113a440ca9c964b06fa27dc018803a803f00149af91db07e2070c99a801f15b5013601780110112018425f801d01f2039c21d800505720084039812300f6013401c407b803a03e40d984ad02e6006a039c021000a018400e80f927d214dc0e1935d06fa2122026c66702bd00be008808900c2039c074802f2d7e0032017c01d01f2039c0028043005e0082021c01101d2010c0568038808703a421d80a105fa05d4091402f8022007407c80050142430c15e808500721f5c4fb802f024500ee3c486670d02043c2ec85dd089a240c2a6851d0a3e22ea018c1830755009e29081c5029e0bca00cc1410085001e24283c6800b007407380f901ba0014003807703e10016002812f0142006415180211a2a022430a80268033001c00280930c5204bc01d805900ee1a3c08b8121002204ec095847302fa271452590e7107e20dc41d883d255e185447d884321aa20d4436850914b205a403d82630c1e048c13d88f3110a0064010827d0cba17f42eb8259088e113c52784b11a421384183856701961e0c52d40198c2a048408b8b7b0cba032c2eb817d0cce1a043fd8212800b00640978007000a11cc044861500420284013c46b00e6006e36680ca800b01dc00680210022006c00184f90009006e161804d13ee4e34a868122803300641788639025e001c013800d0036045c0918473011214fc5bd82bd13ee1edc0a58620804f137c29f8077002213e409d812b14a5006601c82f10c7204bc01380190019009e1788639025e001c02c8077001a02342bb84ad0ce6045c008847321ce2dec06582bd13ee100c0a68031004e048a0a6d2af0a12185408b815d08d6187c178863903021ab416e95f6804f071448c8026825f0374003813d029a04bc074414d829a0a8c010414d80b200445ab80e8827b033c075c2f10329033e0a6800c800f001c0404019857a0062003c0e701ba001c09e80cf01d603e4151801105460bc43738093138a05f441b883b107a210c86a88512206045c01c8003011255bc8d88159271643fc15385d70246032c0e1866123a20adc3a7888b03821a4448e40cf800e04f406780eb80422abc04440cf800e00fc09e80f9011255bc15184bf00c20a9c0088b57138a05f499b80e9107e4cd4091852b11f622740e191e301960a8c008817d0cce0adc4fb8b6f0f060eac189868106fa175c404404180c212fc42188b321fe437c0e182cb0f01001e09e8199001a001c07c80dd027a0102021c9f70f6e10d40758aba808301040128010808302240218021058627dc0bf83ff0082018425f86c90cce4b5c30480ef108a09ec3c48d5510ee226c3409399075a175c8c1404180420b0c4fb817f00860a8402082cd25ae2114427887711564e5c00782350072137c0679254800f03e400380dc82e31b240514007801a0b0c4fb8007004202240bf84bf033a15dc331800902461b340b880ca833b008407481a5108e16a4065413d827a0204a0b80f9014605263648020827b066409e8081282e03e405180dd29a6039a09ec1990102505c034814901f2028c0738039054611a49a2850d2ce604f436283792b5e032a0a4c0690bc20bc437380a101f2037407380e90cce10ec15181cd0022048c6ed8469268a05f45ab861b126242d40a4800b0de24384aa54199857200320c9c2b90356)))) (q (q (ReplayFast.packedGroup 6 0x133415582cb09f61cc401740318052136c08b804100720374091926f0a420c0401e80308083006c00e8bab01ce02f40478029248e03740749693024500fe0ad84a50ce61c5a013c02713ee0b0c006402f8cce0acc9cb837d046a55ecad2825c8007020400d802713ee000c000801d1756039c2f3800c8007020400d9363000600fc2ce8081003600a426d9363004e27dc2788001007200843eb800b030a545436688ff107e20f40658123105a440c3e485210a9a1df400d88ff0246018c01484f1000255fc08b800b007213d4276808f008a118c01780b701c602fc5f995a5038657e4036403f8002020400d8063011e0114231802909b64d8c01389f7003a2eac07384f109da13d401f957f11fe010491a8321008603dc07a804b086e0be4023404b805213c400d8063008a1144025808701da1c6a025c01b26c603dc15080478d9203ba021c029003600745d580e709ea018c047804508c613b426d84f1008248d4abf81852a2a534441f883d0a3214844169103086e02ac2a784510efa00bc05f95a502ad010609281290a42534201fc0810052136c00d801d1756039c2788039022203a2013c027010100b67928082804f00b400d839526c60bd4002802702e203e2016c02d003500ee04d9515007a0392001c0e717560074001403580ea43ba018d4471076080c0c3402fac0e00d438382350e260922014c01b005200b6000801d1756039a015c153250a0512014c0292d72028a014d0e901f2006c9b1814880131b2407c400180020022013c01b26c60082012d3a10035007e014801d003e1b4c36280fe803f042c36680a480370004038401590ca3dd4416883d0fca50aa002c001003a0022000c00500020032002c2b9058e008400a86b701f1000600080e7000a570406c4001820203e4002800101b1005600280d8801f063c495400980e20364004800f002a03e400f801b0021007e061936301020ae400680370546039c00f80890d66032c216822708f2048c05181530536225200fd363010200dc8d7802d2811003e00480d9001e004400a80f900370ae40cd400f8012036400d800d058e003c07c401b801200e406c801501f2030c9b18081006e19ac358818f0146026c359829b107e20dc065882d060610b40918305235e0b2c04482b323360df495980e8802b0aec004400f807202648cf8123078e0edc260808929aa03a2004c00301f2008435b80d88007000c163800c8007008406c86b701f2040407c800301b20084073803f012e20fc416941906fa4acc09195f50029000e01080030022039c07c80d901d2002400f80630036011c260803f087602ec05785f9054219ac04b883f106e20ec41682072a9e2144a0c90f30246003c11a8239046e216c12e80dd06260b140be80db01aa27dc26e811e803f008407380d90102007c0518479286a022200fc0810982004401f843b0bf2025c985883f10761494416885102465064879837d001e4d7c06e813b028e05f4b048a56801303a407380c50071000e07380f9004203640128081000603a400484c1007e10ec04b930b107e149441681232c065062004c0e70876036407c800301d2130401280810072146c985400381ce00fc01080d903be000c31d953513ee442c16781530011000e06c8021004a000c040401b8d7a028a001c0e7007e024c2bc82cf012e220441f883b105a2144a0c90f306fa003c00d812322ba2f6400180dd13ee01fc06b80db00f20bea00dc0e7007209cc00ac2c513ed0016002800a802719e493b968b21050026aba8122800b00240098679000a045c09080268027199c004802b002a007c0408039239620fc41b88fb002603a401780a300361b143be878b019500be4218039000a0bc438a80550bfe0a6c0e58089087a12fc87f888f0386146429093bf08ae048c0ab82b7092a45740b281431181004e8e5883f105a23ec41b80bb015e199c00282f10e2a466c04481cb0146006c0b6877f0f0e004a015c015000a0bc438a801f00aa002408b80810cce016401b91cb107e20dc41d88fb105a210c86a8851005e03a42dd937d2a5a14ac0c681af01ba048c2fd84db09d21bbc09f91bf0172035c015805d0386047485787cf24b6097415b8855046100be4218081022e00147a584a5186a527c0e18123012214c4a1d80c7277a576c09b4015803e0024049800502f658ac0518089002a00bc074804f0d8a032a017c0050072199c0bd80a30cf2466c3628837019649bc0c880dc802b05ec051811705320bc438a82b700ae27dc06e86c5007a032c00a927d005b102c0914013908600dc02c922d06b630d40098441087e073c15682b4803f002433c8005022e048400f80278042345404486cd019604340b8401f801200440028055003e020402c91cb106e210c99c80e9004e00e401780a30bfe00b422b402fa39620fc47d866702da030a016c4950926210c09080050396022486f802d0081009e004800500aa271c25280110242045c06e813b028e05f4525893d125a115200fc667001200440908117000a015400f8039030a545441f883711f620b486a81f301d2009c079802f056e27dc3c480070d02048c2eb8161088900be0519515106e435441f882d11f606143338121022e015424b8495056e27dc3c480070d8a1a0409180cb0bae030409a8066804f004433380392a2a) (q (ReplayFast.packedGroup 5 0x1a043c7854c80631d1400d400f803600bc0079363026d00be00d95050001003e00d800f05e21b9c3a38000801f000400d82f10dce0b7c1d48045005e0074298800f008600d401f86ad0d56185c33a8047009a00c40f384c70096106c4e6404d8036011c16f800f005e14c40218035007e5834025c5c716ce032a023c01b05be003c0178531008600d401f86ab0cea0ea400e82f10dce1c7c91a87b3018e24bc4dd403f911a2264018403580360b7c0078043005e0ea42e380410a620bc4373924b006900c6aae801a805f010c000801b005e00c4007823b0b8a0bc4373801d05be0ea4022830b007e1ab43558617092a011c19a841b06ce1edc4fb807d1549011e00d800f05e21b9c263834f08220f9cab088c4807f010400e800f07da0994258839d003500be00d80410062003c17886e7000a000416f83a923f202c402289fb0616008c00b82bd244220a44fb802f111a099404e8162805f08ec2e286ab092a027c0178aa48063006c01882f10dce000416f8045239a079c8fa400f803600fc0268001003a012c0219363010203e4074800d002200e4169851b006e003c061403f80360bc4373804d00020b7c1d48045003a012c02185c323f254148e680b127da011c0f3803f057a42cca0783770f8a209c28986fb0146188cb6e404d8002006c01a82f10dce0b7c1d48744806b006c07393630069012e00d81d3239a0002024d5d50035011eb44801a808b006c19c834503c614a201fc01b098e14a2018c01b005a016c2ad81188017002c0004029807a06e4021800926ea006a004c01b003a010ca9e80e7001212949598eff034600fa004c01b007a010c00e953d01ce14dc0f480b5005212a4004904702265a3c0b2819f00fa0d148d994cc8013028c021801d00120082014c00d003600f400e804303d2024c0148031148604da018c0770006041404586c9019900a600d804303d248c429b91c70e1200a4018801b0ea64e849b44029803600f402181e9246214dc05a801d2a7a039c82381132d1e059402382e105c6471c3848045167a172440f8b37082610bc1b38029038246cc02980fc808f0ef497b404580861f240184043803600040f491cc8083023c00d403f80fa079c1f79230807b006c00093c500624f6c035806f03be37b48f985bd279500ee006803902f2048a018c0cb00161b34010402f87ce0ecc03e402984ae034a013c0770275000e040801b011e00a40018027000200745d580bd01ce00c40178117007d00be01c801d03fa04e401d883d220620fc41680290062136c07c9555005207b40a195470036018c2fa801d1756039c02480bd01d214dc0f480b52d4a) (ReplayFast.packedGroup 4 0x47444fb803909da0ffc009803f0b8608ec00a800f16c1004e22f8041001a0b1c25481b1004227dc0aa8025008a0424017803300361c1c0938125002604a200dc0f101520f1c62a400d80360032012c9c70081006e0008017008a00440018037012e20fc416801d0046039c23c801d00a2002c090811701461b342ff80cb02c200fc012921b00360b2c01586a32b124e5a022c03d008700040058017003a03aa020c001003a006601180e6800f001c00c403f800e069201cc04101bd00d600380e0803f001c00f401b81a2006a017c547003500b6823801a80574da400d40238036001ca9e40218166006a00bc0070041005600384348027148401a400f802649dc84a4007802a001c01e80e8800f0044000801b03324d8c0408037007e05ac04a883721aa20fc4168007005a005417886e705be0224074806f237200ac4fb837f051655e49b24007801e048c00d800b0332012407382f10dce4d8c04080370002004408b816b012a20fc41b882d21aa1d1401c80070185005600d819900164d8c0408037007e149400a8017087a12ec008816b0205005e0178088802b000400d803f0a4a0bc43738199001647e48e68023002e070c00a91ed13ee045c06e96250266062a01fc00f024500560bb8381002a054201ac7890cce0e0443388fd11ae))) (q (ReplayFast.packedGroup 2 0x3e005800f0d92005a007c0a300464774073400d8256001e0038089001a00b4000400d802e028c364800a800f005c00a800f002600341638025008a001c00f8106802700043ef8041001a12a4029845509da45f416385f3002600d200ac0410bce0032007c0250082003400084a9058e011400881b127aa) (q (ReplayFast.packedGroup 1 0x3c009800b0006001c0fe8001001a009c0218029001200ec525400b80160044000803d003a00d2005c00b0d9a005a009c0050032000409081170061) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34353 : (runProg 6 (evenMask 217) (s34353,get4 s34353 0) p34353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h82 h85 h86 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3281 56),(R Z7744 u104 104),(R u1 Z3 1)⟩,⟨Z783,Z4508,Z783,Z783⟩,⟨Z1621,(R (R Z6468 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2584,(R (R Z7130 u44 44) u108 108),Z2584,Z2584⟩⟩,⟨⟨(R Z188 u72 72),Z3546,(R (R Z7821 u44 44) u108 108),(R Z188 u72 72)⟩,⟨(R Z1011 u18 18),(R (R Z4776 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u36 Z1837 36),Z6682,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7271 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z511,Z3824,Z511,Z511⟩,⟨Z1232,Z5106,Z1232,Z1232⟩,⟨(R Z2169 u108 108),(R (R Z6868 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2942 121),Z7384,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z684,Z4054,Z684,Z684⟩,⟨(R u21 Z1455 21),Z6008,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2404,(R (R Z6994 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3172,Z7648,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3313,Z7766,(R u65 Z24 65)⟩,⟨Z815,Z4612,Z815,Z815⟩,⟨Z1646,(R (R Z6542 u44 44) u108 108),Z1646,Z1646⟩,⟨Z2642,(R Z7150 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z300,Z3614,Z7840,Z300⟩,⟨(R u82 Z1031 82),(R (R Z4826 u8 8) u72 72),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1903 101),(R Z6756 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2845,Z7297,Z2845,Z2845⟩⟩,⟨⟨Z570,Z3866,Z570,Z570⟩,⟨(R u82 Z1350 82),Z5158,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u37 Z2285 37),Z6905,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),Z7434,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z706,Z4164,Z706,Z706⟩,⟨Z1510,Z6124,Z1510,Z1510⟩,⟨Z2438,(R Z7013 u104 104),Z2438,Z2438⟩,⟨Z3197,(R (R Z7667 u44 44) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3380,Z7784,(R u1 Z44 1)⟩,⟨(R u82 Z911 82),Z4724,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6596,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u56 Z2660 56),(R Z7180 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3670,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1137 86),(R (R Z4874 u8 8) u72 72),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1972 37),Z6823,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2868 56),Z7340,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3978 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1385 91),Z5191,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,Z6927,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z723,Z4242,Z723,Z723⟩,⟨Z1538,(R (R Z6207 u44 44) u108 108),Z1538,Z1538⟩,⟨(R (R Z2482 u104 104) u108 108),Z7032,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3234,Z7688,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3445,(R Z7804 u104 104),(R u1 Z101 1)⟩,⟨(R u27 Z941 27),(R (R Z4754 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1773 36),(R (R Z6633 u44 44) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2699 u100 100) u120 120),Z7236,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z488,Z3760,Z488,Z488⟩,⟨Z1193,Z4915,Z1193,Z1193⟩,⟨Z2137,(R (R Z6849 u44 44) u108 108),Z2137,Z2137⟩,⟨(R u57 Z2917 57),(R (R Z7363 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z668,(R (R Z4016 u8 8) u72 72),Z668,Z668⟩,⟨(R u27 Z1402 27),Z5736,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2369,Z6973,Z2369,Z2369⟩,⟨(R u57 Z3106 57),Z7477,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z760,Z4416,Z760,Z760⟩,⟨(R u27 Z1566 27),Z6270,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2563 u18 18),(R (R Z7075 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3265,(R (R Z7717 u44 44) u108 108),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3291,(R (R Z7748 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z793,Z4526,Z793,Z793⟩,⟨Z1629,Z6494,Z1629,Z1629⟩,⟨Z2588,(R (R Z7138 u44 44) u108 108),Z2588,Z2588⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3568,(R (R Z7825 u44 44) u108 108),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1015 u18 18),(R (R Z4783 u8 8) u72 72),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u37 Z1882 37),Z6712,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u86 Z2798 86),(R (R Z7275 u44 44) u108 108),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u91 Z541 91),Z3835,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5116,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,Z6883,Z2207,Z2207⟩,⟨Z2946,Z7392,Z2946,Z2946⟩⟩,⟨⟨Z688,Z4096,Z688,Z688⟩,⟨Z1489,Z6038,Z1489,Z1489⟩,⟨Z2414,(R Z7001 u104 104),Z2414,Z2414⟩,⟨Z3178,(R (R Z7653 u44 44) u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,(R Z7771 u104 104),(R u65 Z28 65)⟩,⟨(R Z824 u72 72),Z4648,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1650,Z6554,Z1650,Z1650⟩,⟨Z2647,(R (R Z7154 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3620,Z7849,(R (R Z322 u5 5) u8 8)⟩,⟨Z1035,(R (R Z4838 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1938 101),(R Z6771 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7301,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z589 u44 44),Z3875,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1363 27),Z5164,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2296 37),(R (R Z6910 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2978 121),Z7440,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z710,Z4184,Z710,Z710⟩,⟨Z1519,(R (R Z6141 u44 44) u108 108),Z1519,Z1519⟩,⟨Z2445,(R (R Z7017 u44 44) u108 108),Z2445,Z2445⟩,⟨Z3201,(R (R Z7671 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,Z7791,(R u65 Z65 65)⟩,⟨(R u82 Z918 82),Z4732,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u36 Z2664 36) 56),Z7192,(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩⟩,⟨⟨Z455,Z3716,Z455,Z455⟩,⟨(R u86 (R Z1145 u85 85) 86),(R (R Z4886 u8 8) u72 72),(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u56 (R u36 Z2028 36) 56),Z6830,(R u56 (R u36 Z2028 36) 56),(R u56 (R u36 Z2028 36) 56)⟩,⟨(R u56 Z2872 56),Z7347,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z628,(R (R Z3984 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1390 91),Z5354,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),Z6934,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3075 u44 44),(R Z7465 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z733,Z4252,Z733,Z733⟩,⟨Z1542,Z6254,Z1542,Z1542⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7046 u44 44) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3245,Z7695,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3469,(R Z7808 u104 104),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),(R (R Z4759 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6642 u44 44) u108 108),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u37 Z2714 37),Z7244,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z495,Z3776,Z495,Z495⟩,⟨(R Z1197 u85 85),Z5065,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2148,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2148,Z2148⟩,⟨(R u57 Z2929 57),(R Z7371 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z672,(R (R Z4024 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1422 91),Z5752,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2376,Z6977,Z2376,Z2376⟩,⟨(R u121 Z3132 121),Z7484,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z765,Z4436,Z765,Z765⟩,⟨(R u91 Z1584 91),Z6286,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2568,(R Z7110 u104 104),Z2568,Z2568⟩,⟨(R u56 Z3269 56),Z7728,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3297,(R (R Z7752 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R Z801 u8 8),Z4542,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1634,(R (R Z6506 u44 44) u108 108),Z1634,Z1634⟩,⟨Z2621,Z7142,Z2621,Z2621⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3575,(R (R Z7829 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1021,(R (R Z4792 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1890 101),(R (R Z6724 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2808 56),Z7279,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3854,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5131,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2219 u108 108),(R Z6893 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),Z7423,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z698,Z4124,Z698,Z698⟩,⟨(R Z1498 u85 85),Z6060,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2427,Z7005,Z2427,Z2427⟩,⟨Z3186,Z7657,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,(R Z7775 u104 104),(R u65 Z32 65)⟩,⟨(R Z828 u72 72),Z4672,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1654,(R Z6570 u104 104),Z1654,Z1654⟩,⟨(R u56 Z2652 56),Z7160,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3641,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z4846 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R Z1957 u104 104),Z6784,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2860 56),Z7305,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z602,Z3881,Z602,Z602⟩,⟨(R u27 Z1377 27),Z5175,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),Z6917,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),(R (R Z7446 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z714,Z4202,Z714,Z714⟩,⟨(R u86 Z1528 86),Z6148,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2455,(R (R Z7021 u44 44) u108 108),Z2455,Z2455⟩,⟨Z3205,Z7676,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3415,Z7796,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z923 82),(R (R Z4739 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1755,(R Z6614 u104 104),Z1755,Z1755⟩,⟨Z2675,Z7196,Z2675,Z2675⟩⟩,⟨⟨Z475,Z3745,Z475,Z475⟩,⟨Z1158,(R (R Z4891 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u121 Z2100 121),(R Z6840 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2876 56),Z7353,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3996 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨Z2356,(R (R Z6939 u44 44) u108 108),Z2356,Z2356⟩,⟨Z3093,(R (R Z7469 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z751,Z4272,Z751,Z751⟩,⟨(R u86 Z1546 86),Z6258,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u121 Z2529 121),Z7056,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3252,Z7701,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,(R Z7813 u104 104),(R u65 Z129 65)⟩,⟨(R u91 Z977 91),(R (R Z4763 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1821 36),(R (R Z6648 u44 44) u108 108),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u101 Z2734 101),Z7254,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z500,Z3784,Z500,Z500⟩,⟨Z1201,Z5072,Z1201,Z1201⟩,⟨Z2161,(R Z6860 u104 104),Z2161,Z2161⟩,⟨(R u121 Z2933 121),(R Z7376 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z676,(R (R Z4038 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1426 91),Z5986,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,Z6982,Z2380,Z2380⟩,⟨(R u121 Z3142 121),(R (R Z7636 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z771,Z4468,Z771,Z771⟩,⟨(R u91 Z1591 91),(R Z6320 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2574 82),Z7114,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨(R u56 Z3273 56),Z7736,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3306,Z7761,(R u65 Z20 65)⟩,⟨Z807,Z4550,Z807,Z807⟩,⟨Z1642,Z6520,Z1642,Z1642⟩,⟨Z2630,(R Z7146 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3598,Z7833,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z1027 82),(R (R Z4814 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1898 101),(R Z6740 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2814 56),Z7285,(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3861,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1331 u18 18),Z5137,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2276,Z6898,Z2276,Z2276⟩,⟨(R u57 Z2954 57),Z7428,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z702,Z4148,Z702,Z702⟩,⟨Z1503,(R (R Z6074 u44 44) u108 108),Z1503,Z1503⟩,⟨(R Z2433 u103 103),(R (R (R Z7009 u44 44) u104 104) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3193,(R Z7662 u104 104),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,(R (R Z7779 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4692,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1658,Z6582,Z1658,Z1658⟩,⟨Z2656,Z7170,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z411 1),Z3661,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 (R u82 Z1133 82) 86),(R (R Z4856 u8 8) u72 72),(R u86 (R u82 Z1133 82) 86),(R u86 (R u82 Z1133 82) 86)⟩,⟨(R u37 Z1962 37),Z6790,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2864 56),(R (R Z7336 u44 44) u108 108),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z612,(R (R Z3895 u8 8) u72 72),Z612,Z612⟩,⟨(R u91 Z1381 91),Z5181,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6923,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7450,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z719,Z4220,Z719,Z719⟩,⟨Z1533,Z6196,Z1533,Z1533⟩,⟨Z2464,Z7026,Z2464,Z2464⟩,⟨Z3209,Z7682,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u1 Z89 1)⟩,⟨(R u86 (R u82 Z927 82) 86),(R (R Z4746 u8 8) u72 72),(R u86 (R u82 Z927 82) 86),(R u86 (R u82 Z927 82) 86)⟩,⟨(R Z1762 u100 100),(R Z6622 u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7230 u104 104),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z482,Z3750,Z482,Z482⟩,⟨Z1181,(R (R Z4902 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2112,Z6845,Z2112,Z2112⟩,⟨(R u56 Z2880 56),Z7358,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z648,(R (R Z4004 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1398 27),Z5675,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2365,Z6943,Z2365,Z2365⟩,⟨(R Z3101 u108 108),(R (R Z7473 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z755,Z4308,Z755,Z755⟩,⟨(R u27 Z1558 27),(R (R Z6265 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,Z7062,Z2547,Z2547⟩,⟨Z3260,(R (R Z7713 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3522,(R Z7817 u104 104),(R u36 Z161 36)⟩,⟨Z985,(R (R Z4768 u8 8) u72 72),Z985,Z985⟩,⟨(R u36 Z1828 36),Z6660,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2753,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z507,Z3813,Z507,Z507⟩,⟨(R u56 Z1219 56),Z5082,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2165 u108 108),(R (R Z6864 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z680,(R (R Z4046 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1430 91),(R Z5998 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z6988,Z2389,Z2389⟩,⟨(R u121 Z3150 121),(R Z7644 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z775,Z4480,Z775,Z775⟩,⟨(R u91 Z1598 91),Z6452,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2580 82),Z7122,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3277,Z7740,Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z3282 56),(R Z7745 u104 104),(R u1 Z5 1)⟩,⟨Z784,Z4512,Z784,Z784⟩,⟨Z1622,Z6472,Z1622,Z1622⟩,⟨(R u82 Z2585 82),Z7133,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3563,(R (R Z7822 u44 44) u108 108),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1012 u18 18),(R (R Z4777 u8 8) u72 72),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R (R u36 Z1839 36) u44 44),Z6684,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u86 Z2786 86),(R (R Z7272 u44 44) u108 108),(R u86 Z2786 86),(R u86 Z2786 86)⟩⟩,⟨⟨(R u27 Z518 27),Z3828,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u86 Z1238 86),Z5108,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2170,Z6870,Z2170,Z2170⟩,⟨(R u121 Z2943 121),Z7385,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z685,Z4060,Z685,Z685⟩,⟨Z1470,Z6014,Z1470,Z1470⟩,⟨Z2406,Z6995,Z2406,Z2406⟩,⟨Z3173,Z7649,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3314 u120 120),Z7768,(R u65 Z25 65)⟩,⟨Z816,Z4616,Z816,Z816⟩,⟨Z1647,(R (R Z6544 u44 44) u108 108),Z1647,Z1647⟩,⟨Z2644,(R Z7151 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z317,Z3615,Z7843,Z317⟩,⟨Z1032,(R (R Z4827 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z6757 u44 44) u108 108),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2847,Z7298,Z2847,Z2847⟩⟩,⟨⟨Z576,Z3868,Z576,Z576⟩,⟨Z1352,Z5159,Z1352,Z1352⟩,⟨(R u37 Z2290 37),Z6906,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2975 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z707,Z4168,Z707,Z707⟩,⟨Z1512,Z6134,Z1512,Z1512⟩,⟨Z2439,(R Z7014 u104 104),Z2439,Z2439⟩,⟨Z3198,(R (R Z7668 u44 44) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3382,Z7785,(R u65 Z62 65)⟩,⟨(R u82 Z913 82),Z4726,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u36 Z2661 36),(R (R Z7181 u44 44) u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3707,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 (R u82 Z1138 82) 86),(R (R Z4876 u8 8) u72 72),(R u86 (R u82 Z1138 82) 86),(R u86 (R u82 Z1138 82) 86)⟩,⟨(R u37 Z1973 37),Z6825,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2869 56),Z7343,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z3979 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1387 91),Z5192,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,Z6928,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7462 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨Z1539,Z6214,Z1539,Z1539⟩,⟨(R (R Z2483 u104 104) u108 108),Z7037,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3236,(R (R Z7690 u44 44) u108 108),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3446,(R Z7805 u104 104),(R u65 Z115 65)⟩,⟨(R u27 Z945 27),(R (R Z4755 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1791,(R (R Z6636 u44 44) u108 108),Z1791,Z1791⟩,⟨Z2700,Z7238,Z2700,Z2700⟩⟩,⟨⟨Z489,Z3762,Z489,Z489⟩,⟨Z1194,Z4920,Z1194,Z1194⟩,⟨(R Z2138 u44 44),Z6850,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2923 57),Z7366,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z669,(R (R Z4018 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1403 27),Z5737,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,(R Z6974 u104 104),Z2371,Z2371⟩,⟨(R u57 Z3112 57),Z7478,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z761,Z4420,Z761,Z761⟩,⟨(R u27 Z1570 27),Z6272,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2564 u18 18),Z7107,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨(R u56 Z3266 56),Z7719,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3293,(R (R Z7749 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z796,Z4528,Z796,Z796⟩,⟨Z1630,Z6496,Z1630,Z1630⟩,⟨Z2594,Z7139,Z2594,Z2594⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3570,(R (R Z7826 u44 44) u108 108),(R (R Z193 u72 72) u100 100)⟩,⟨(R u82 Z1016 82),(R (R Z4785 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1883 37),Z6716,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u86 Z2799 86),(R (R Z7276 u44 44) u108 108),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u91 Z544 91),Z3837,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5124,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2211,Z6886,Z2211,Z2211⟩,⟨(R u57 Z2947 57),Z7393,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,Z4112,Z689,Z689⟩,⟨(R Z1494 u85 85),Z6040,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2415,(R (R Z7002 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3179,Z7654,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3322,(R Z7772 u104 104),(R u65 Z29 65)⟩,⟨(R Z825 u72 72),Z4662,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1651,Z6558,Z1651,Z1651⟩,⟨(R u56 Z2648 56),(R (R Z7155 u44 44) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3633,Z7851,(R (R Z323 u5 5) u8 8)⟩,⟨Z1040,(R (R Z4840 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1939 101),(R (R Z6772 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7302,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z592,Z3876,Z592,Z592⟩,⟨(R u27 Z1364 27),Z5165,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2304 101),Z6911,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),Z7441,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z711,Z4188,Z711,Z711⟩,⟨(R Z1524 u22 22),(R (R Z6142 u44 44) u108 108),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2449,(R (R Z7018 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3202,(R (R Z7672 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3390,Z7793,(R u65 Z66 65)⟩,⟨(R u86 (R u82 Z920 82) 86),(R (R Z4733 u8 8) u72 72),(R u86 (R u82 Z920 82) 86),(R u86 (R u82 Z920 82) 86)⟩,⟨Z1712,(R Z6606 u104 104),Z1712,Z1712⟩,⟨(R u56 Z2665 56),Z7193,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z459,Z3718,Z459,Z459⟩,⟨Z1148,(R (R Z4887 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R (R Z6832 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2873 56),Z7349,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z630,(R (R Z3986 u8 8) u72 72),Z630,Z630⟩,⟨(R u91 Z1391 91),Z5405,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),Z6935,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3076 u44 44),(R Z7466 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z739,Z4260,Z739,Z739⟩,⟨(R u86 Z1543 86),Z6255,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u57 Z2490 57),Z7047,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,Z7696,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,(R Z7810 u104 104),(R u65 Z125 65)⟩,⟨(R u91 Z970 91),(R (R Z4760 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6644 u44 44) u108 108),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7249 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z497,Z3778,Z497,Z497⟩,⟨(R Z1198 u85 85),Z5066,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2150,(R Z6857 u104 104),Z2150,Z2150⟩,⟨(R u121 Z2930 121),(R Z7372 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z673,(R (R Z4026 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1423 91),Z5850,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z6978,Z2377,Z2377⟩,⟨(R u121 Z3136 121),Z7485,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z766,Z4444,Z766,Z766⟩,⟨(R u91 Z1585 91),Z6288,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2570,(R (R Z7111 u44 44) u108 108),Z2570,Z2570⟩,⟨Z3270,(R Z7733 u104 104),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3300,(R (R Z7753 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R Z803 u8 8),Z4544,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1635,(R (R Z6507 u44 44) u108 108),Z1635,Z1635⟩,⟨Z2623,Z7143,Z2623,Z2623⟩⟩,⟨⟨Z247,Z3589,(R (R Z7830 u44 44) u108 108),Z247⟩,⟨Z1022,(R (R Z4796 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1891 101),Z6733,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2810 56),Z7280,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3858,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨(R Z2220 u108 108),(R (R Z6894 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2951 57),Z7424,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z699,Z4128,Z699,Z699⟩,⟨(R Z1499 u85 85),Z6064,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2429 u103 103),Z7006,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3187,Z7658,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,(R (R Z7776 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R Z829 u72 72),Z4676,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1655,(R Z6572 u104 104),Z1655,Z1655⟩,⟨(R u56 (R u36 Z2653 36) 56),Z7165,(R u56 (R u36 Z2653 36) 56),(R u56 (R u36 Z2653 36) 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3642,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4847 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1959 37),(R Z6785 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2861 56),Z7332,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z603,Z3882,Z603,Z603⟩,⟨(R u91 Z1378 91),Z5176,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),Z6920,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2998,Z7447,Z2998,Z2998⟩⟩,⟨⟨Z715,Z4204,Z715,Z715⟩,⟨Z1529,Z6154,Z1529,Z1529⟩,⟨(R Z2456 u44 44),Z7022,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3206,Z7678,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u65 Z70 65)⟩,⟨(R u82 Z924 82),(R (R Z4742 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1759 u100 100),(R Z6616 u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2677,Z7198,Z2677,Z2677⟩⟩,⟨⟨Z478,Z3746,Z478,Z478⟩,⟨(R u21 Z1160 21),(R (R Z4892 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2102 121),(R (R Z6841 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2877 56),(R Z7354 u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3998 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1395 27),Z5636,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2358,Z6940,Z2358,Z2358⟩,⟨Z3096,(R (R Z7470 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z752,Z4280,Z752,Z752⟩,⟨Z1549,Z6260,Z1549,Z1549⟩,⟨(R u121 Z2532 121),Z7059,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3257,Z7702,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R Z7814 u104 104),(R u65 Z130 65)⟩,⟨(R u91 Z979 91),(R (R Z4765 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1822 36),(R (R Z6649 u44 44) u108 108),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u101 Z2738 101),Z7255,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z3786,Z501,Z501⟩,⟨Z1206,Z5076,Z1206,Z1206⟩,⟨Z2162,(R Z6861 u104 104),Z2162,Z2162⟩,⟨(R u121 Z2934 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z677,(R (R Z4040 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1427 91),Z5990,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2381,Z6983,Z2381,Z2381⟩,⟨(R u121 Z3143 121),Z7637,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z772,Z4470,Z772,Z772⟩,⟨(R u91 Z1592 91),(R (R Z6321 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2577 82),Z7115,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3274,Z7737,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3309,Z7763,(R u65 Z21 65)⟩,⟨Z809,Z4552,Z809,Z809⟩,⟨Z1643,Z6534,Z1643,Z1643⟩,⟨Z2632,(R Z7147 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3599,Z7836,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u82 Z1028 82),(R (R Z4815 u8 8) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1899 101),(R (R Z6741 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2815 56),Z7287,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z560,Z3862,Z560,Z560⟩,⟨Z1345,Z5141,Z1345,Z1345⟩,⟨(R u37 Z2278 37),Z6899,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2955 57),Z7429,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z703,Z4156,Z703,Z703⟩,⟨Z1504,(R (R Z6075 u44 44) u108 108),Z1504,Z1504⟩,⟨(R Z2434 u103 103),(R Z7010 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3194,(R Z7663 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R (R Z7780 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z4700,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6588,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u36 Z2657 36),Z7177,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u1 Z417 1),Z3663,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u86 (R u82 Z1134 82) 86),(R (R Z4857 u8 8) u72 72),(R u86 (R u82 Z1134 82) 86),(R u86 (R u82 Z1134 82) 86)⟩,⟨(R u37 Z1969 37),Z6791,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2865 56),Z7337,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z613 u108 108),Z3903,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1382 91),Z5182,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R Z6924 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7451,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z720,Z4226,Z720,Z720⟩,⟨(R u86 Z1535 86),Z6198,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2465,Z7027,Z2465,Z2465⟩,⟨Z3210,Z7683,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3439,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z928 82) 86),(R (R Z4749 u8 8) u72 72),(R u86 (R u82 Z928 82) 86),(R u86 (R u82 Z928 82) 86)⟩,⟨Z1763,(R Z6624 u104 104),Z1763,Z1763⟩,⟨(R Z2695 u120 120),(R (R Z7231 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z484,Z3752,Z484,Z484⟩,⟨Z1182,(R (R Z4903 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2117,Z6846,Z2117,Z2117⟩,⟨(R u56 Z2881 56),Z7360,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z651,(R (R Z4006 u8 8) u72 72),Z651,Z651⟩,⟨(R u27 Z1399 27),Z5677,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2366,Z6944,Z2366,Z2366⟩,⟨(R Z3102 u108 108),Z7474,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z757,Z4312,Z757,Z757⟩,⟨(R u27 Z1559 27),(R (R Z6266 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2553,Z7070,Z2553,Z2553⟩,⟨Z3262,(R (R Z7714 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3524,(R (R Z7818 u44 44) u108 108),(R Z162 u8 8)⟩,⟨Z989,(R (R Z4770 u8 8) u72 72),Z989,Z989⟩,⟨(R u36 Z1830 36),Z6664,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u56 Z2755 56),(R Z7266 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z508,Z3816,Z508,Z508⟩,⟨(R (R Z1222 u8 8) u22 22),Z5083,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2166 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z681,(R (R Z4048 u8 8) u72 72),Z681,Z681⟩,⟨Z1446,(R Z6000 u104 104),Z1446,Z1446⟩,⟨Z2392,Z6990,Z2392,Z2392⟩,⟨Z3155,(R (R Z7645 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z776,Z4502,Z776,Z776⟩,⟨Z1603,Z6454,Z1603,Z1603⟩,⟨Z2581,Z7124,Z2581,Z2581⟩,⟨(R u56 Z3278 56),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3283,(R Z7746 u104 104),(R u1 Z6 1)⟩,⟨Z787,Z4520,Z787,Z787⟩,⟨Z1626,Z6476,Z1626,Z1626⟩,⟨(R u82 Z2586 82),Z7135,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3564,(R (R Z7823 u44 44) u108 108),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1013 u18 18),(R (R Z4781 u8 8) u72 72),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 Z1879 37),Z6696,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u86 Z2788 86),(R (R Z7273 u44 44) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u27 Z522 27),Z3829,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5113,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2193 u44 44),Z6874,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2944 121),Z7386,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z686,Z4072,Z686,Z686⟩,⟨Z1476,Z6016,Z1476,Z1476⟩,⟨Z2409,Z6997,Z2409,Z2409⟩,⟨Z3174,Z7650,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3315 u120 120),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z819,Z4620,Z819,Z819⟩,⟨Z1648,Z6548,Z1648,Z1648⟩,⟨Z2645,(R (R Z7152 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨Z319,Z3616,Z7844,Z319⟩,⟨Z1033,(R (R Z4831 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1936 101),Z6760,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2850,(R Z7299 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z577,Z3873,Z577,Z577⟩,⟨(R u82 Z1353 82),Z5162,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u37 Z2291 37),Z6907,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),Z7438,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z708,Z4178,Z708,Z708⟩,⟨Z1513,(R Z6138 u104 104),Z1513,Z1513⟩,⟨Z2443,(R Z7015 u104 104),Z2443,Z2443⟩,⟨Z3199,(R (R Z7669 u44 44) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3384,Z7787,(R u65 Z63 65)⟩,⟨(R u86 (R u82 Z914 82) 86),Z4728,(R u86 (R u82 Z914 82) 86),(R u86 (R u82 Z914 82) 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2662,Z7182,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z443 65),Z3708,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u86 (R u82 Z1139 82) 86),(R (R Z4882 u8 8) u72 72),(R u86 (R u82 Z1139 82) 86),(R u86 (R u82 Z1139 82) 86)⟩,⟨(R u37 Z1974 37),Z6827,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2870 56),Z7344,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z618,(R (R Z3980 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1388 91),Z5199,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z6929,Z2345,Z2345⟩,⟨(R Z3073 u44 44),(R Z7463 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z726,Z4246,Z726,Z726⟩,⟨(R u86 Z1540 86),Z6250,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2485 u104 104),Z7043,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3239,Z7691,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3447,(R Z7806 u104 104),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),(R (R Z4756 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,(R (R Z6638 u44 44) u108 108),Z1811,Z1811⟩,⟨(R u37 Z2703 37),(R (R Z7241 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z491,Z3763,Z491,Z491⟩,⟨(R Z1195 u85 85),Z5061,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2140 u44 44),Z6851,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2924 57),Z7367,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z670,(R (R Z4020 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1404 27),Z5750,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,(R (R Z6975 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u57 Z3118 57),Z7482,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z763,Z4422,Z763,Z763⟩,⟨(R u27 Z1571 27),Z6280,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2565 u18 18),Z7108,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3267,Z7720,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3294,(R (R Z7750 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R Z798 u8 8),Z4532,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1631,Z6498,Z1631,Z1631⟩,⟨Z2616,Z7140,Z2616,Z2616⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3572,(R (R Z7827 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 Z1018 82),(R (R Z4787 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1885 37),Z6722,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2800 u120 120),(R (R Z7277 u44 44) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3840,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5125,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2214,Z6889,Z2214,Z2214⟩,⟨(R u57 Z2948 57),Z7394,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z690,Z4116,Z690,Z690⟩,⟨(R Z1495 u85 85),Z6054,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2418,Z7003,Z2418,Z2418⟩,⟨Z3180,Z7655,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,(R Z7773 u104 104),(R u65 Z30 65)⟩,⟨Z826,Z4664,Z826,Z826⟩,⟨Z1652,Z6562,Z1652,Z1652⟩,⟨Z2649,(R (R Z7156 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3635,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1053 21),(R (R Z4842 u8 8) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1940 101),Z6775,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7303,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z593,Z3879,Z593,Z593⟩,⟨(R u27 Z1371 27),Z5171,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2307 101),Z6913,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),Z7442,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z712,Z4190,Z712,Z712⟩,⟨(R Z1526 u22 22),(R (R Z6143 u44 44) u108 108),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2450,(R (R Z7019 u44 44) u108 108),Z2450,Z2450⟩,⟨Z3203,Z7673,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3412,Z7794,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 (R u82 Z921 82) 86),(R (R Z4734 u8 8) u72 72),(R u86 (R u82 Z921 82) 86),(R u86 (R u82 Z921 82) 86)⟩,⟨(R u36 Z1726 36),(R Z6608 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u56 (R u36 Z2666 36) 56),(R Z7194 u104 104),(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩⟩,⟨⟨Z471,Z3719,Z471,Z471⟩,⟨(R u21 Z1151 21),(R (R Z4888 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2093 121),Z6835,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2874 56),Z7350,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3988 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1392 91),Z5409,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),Z6936,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3077 u44 44),(R Z7467 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z742,Z4264,Z742,Z742⟩,⟨(R u86 Z1544 86),Z6256,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 Z2516 121),Z7049,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,(R (R Z7698 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3472,(R Z7811 u104 104),(R u65 Z126 65)⟩,⟨(R u91 Z971 91),(R (R Z4761 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1815 u100 100),(R (R Z6645 u44 44) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u101 Z2729 101),(R (R Z7250 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z498,Z3780,Z498,Z498⟩,⟨Z1199,Z5067,Z1199,Z1199⟩,⟨Z2152,(R Z6858 u104 104),Z2152,Z2152⟩,⟨(R u121 Z2931 121),(R Z7374 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z674,(R (R Z4028 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1424 91),Z5851,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,Z6979,Z2378,Z2378⟩,⟨(R u121 Z3137 121),Z7486,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z768,Z4460,Z768,Z768⟩,⟨(R u91 Z1586 91),Z6304,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2571 82),Z7112,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3271,(R (R Z7734 u44 44) u108 108),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3302,Z7756,(R (R u1 Z18 1) u5 5)⟩,⟨Z804,Z4546,Z804,Z804⟩,⟨Z1640,(R (R Z6508 u44 44) u108 108),Z1640,Z1640⟩,⟨Z2626,Z7144,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3591,(R (R Z7831 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1025,(R (R Z4797 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1892 101),Z6736,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2811 56),Z7281,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3859,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1329 u18 18),Z5135,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2221 u108 108),Z6895,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2952 57),(R Z7426 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z700,Z4140,Z700,Z700⟩,⟨Z1500,(R Z6070 u104 104),Z1500,Z1500⟩,⟨(R Z2430 u103 103),Z7007,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3188,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R (R Z7777 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z830,Z4684,Z830,Z830⟩,⟨Z1656,(R (R Z6574 u44 44) u108 108),Z1656,Z1656⟩,⟨(R u56 Z2654 56),Z7167,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3652,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z4848 u8 8) u72 72),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1960 37),(R (R Z6786 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2862 56),Z7333,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z605,Z3883,Z605,Z605⟩,⟨(R u91 Z1379 91),Z5177,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),Z6921,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7448,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z716,Z4206,Z716,Z716⟩,⟨Z1530,Z6162,Z1530,Z1530⟩,⟨(R Z2458 u44 44),Z7023,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3207,Z7679,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3432,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z925 82),(R (R Z4744 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R Z1760 u100 100),(R Z6618 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2682,Z7227,Z2682,Z2682⟩⟩,⟨⟨Z480,Z3747,Z480,Z480⟩,⟨(R u21 Z1164 21),(R (R Z4895 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2106 121),Z6843,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2878 56),(R (R Z7355 u44 44) u108 108),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4000 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1396 27),Z5656,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2361,Z6941,Z2361,Z2361⟩,⟨(R Z3099 u108 108),(R (R Z7471 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z753,Z4292,Z753,Z753⟩,⟨Z1553,(R Z6262 u104 104),Z1553,Z1553⟩,⟨Z2537,(R Z7060 u104 104),Z2537,Z2537⟩,⟨Z3258,(R (R (R Z7705 u44 44) u104 104) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z139,Z3517,(R Z7815 u104 104),Z139⟩,⟨(R u91 Z980 91),(R (R Z4766 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1824 36),Z6654,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u101 Z2740 101),(R Z7257 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z504,Z3787,Z504,Z504⟩,⟨(R u56 Z1208 56),Z5079,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2163,(R Z6862 u104 104),Z2163,Z2163⟩,⟨(R u121 Z2935 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z678,(R (R Z4042 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1428 91),Z5992,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R (R Z6985 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u121 Z3144 121),Z7638,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z773,Z4472,Z773,Z773⟩,⟨(R u91 Z1596 91),(R (R Z6322 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2578,Z7119,Z2578,Z2578⟩,⟨(R u56 Z3275 56),Z7738,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3311 u120 120),Z7764,(R u65 Z22 65)⟩,⟨Z810,Z4592,Z810,Z810⟩,⟨Z1644,Z6536,Z1644,Z1644⟩,⟨Z2639,(R Z7148 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u86 Z293 86),Z3603,Z7837,(R u86 Z293 86)⟩,⟨(R u82 Z1029 82),(R (R Z4819 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1901 101),Z6744,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2832,Z7295,Z2832,Z2832⟩⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,⟨(R u82 Z1347 82),Z5145,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u37 Z2281 37),Z6901,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2956 57),Z7430,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z704,Z4160,Z704,Z704⟩,⟨Z1506,Z6080,Z1506,Z1506⟩,⟨Z2435,(R Z7011 u104 104),Z2435,Z2435⟩,⟨Z3195,(R Z7664 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,(R (R Z7781 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4704,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6590,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2658 56),Z7178,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3666,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1135 86),(R (R Z4858 u8 8) u72 72),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 Z1970 37),Z6819,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2866 56),Z7338,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z3974 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1383 91),Z5184,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,(R (R Z6925 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7453 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z721,Z4228,Z721,Z721⟩,⟨Z1536,(R Z6202 u104 104),Z1536,Z1536⟩,⟨Z2471,Z7028,Z2471,Z2471⟩,⟨Z3211,Z7684,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3441,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u1 Z99 1)⟩,⟨(R u82 Z933 82),(R (R Z4751 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R Z1764 u100 100),(R Z6626 u104 104),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2696 u100 100) u120 120),Z7232,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z485,Z3756,Z485,Z485⟩,⟨Z1183,Z4912,Z1183,Z1183⟩,⟨Z2126,Z6847,Z2126,Z2126⟩,⟨(R u56 Z2884 56),Z7361,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z665,(R (R Z4008 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1400 27),Z5691,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,Z6971,Z2367,Z2367⟩,⟨(R Z3103 u108 108),Z7475,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z758,Z4380,Z758,Z758⟩,⟨(R u27 Z1560 27),(R (R Z6267 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2558,Z7071,Z2558,Z2558⟩,⟨Z3263,(R (R Z7715 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z175,Z3525,(R (R Z7819 u44 44) u108 108),Z175⟩,⟨Z1006,(R (R Z4773 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u36 Z1831 36),Z6674,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2758,(R Z7267 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z509,Z3817,Z509,Z509⟩,⟨(R u86 Z1228 86),Z5085,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R Z2167 u108 108),(R (R Z6866 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z682,Z4051,Z682,Z682⟩,⟨Z1447,(R (R Z6002 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2401,Z6992,Z2401,Z2401⟩,⟨Z3158,Z7646,Z3158,Z3158⟩⟩,⟨⟨Z777,Z4504,Z777,Z777⟩,⟨Z1606,Z6456,Z1606,Z1606⟩,⟨(R u82 Z2582 82),Z7128,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R u56 Z3279 56),(R Z7742 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z3284 56),(R Z7747 u104 104),(R u1 Z7 1)⟩,⟨Z789,Z4524,Z789,Z789⟩,⟨Z1628,Z6488,Z1628,Z1628⟩,⟨(R u82 Z2587 82),Z7136,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R Z191 u100 100),Z3566,(R (R Z7824 u44 44) u108 108),(R Z191 u100 100)⟩,⟨Z1014,(R (R Z4782 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u37 Z1880 37),Z6700,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u86 Z2797 86),(R (R Z7274 u44 44) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u27 Z531 27),Z3830,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5115,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2194 u44 44),Z6880,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2945 121),Z7390,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z687,Z4088,Z687,Z687⟩,⟨Z1483,Z6018,Z1483,Z1483⟩,⟨Z2411,Z7000,Z2411,Z2411⟩,⟨Z3175,(R Z7652 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3316 u120 120),(R Z7770 u104 104),(R u65 Z27 65)⟩,⟨Z822,Z4644,Z822,Z822⟩,⟨Z1649,Z6550,Z1649,Z1649⟩,⟨Z2646,(R (R Z7153 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3619,Z7846,(R (R Z321 u5 5) u8 8)⟩,⟨Z1034,(R (R Z4836 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1937 101),Z6769,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7300 u44 44) u108 108),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3874,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1356,Z5163,Z1356,Z1356⟩,⟨(R u37 Z2294 37),(R Z6909 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2977 121),Z7439,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z709,Z4180,Z709,Z709⟩,⟨Z1516,(R Z6140 u104 104),Z1516,Z1516⟩,⟨Z2444,(R (R Z7016 u44 44) u108 108),Z2444,Z2444⟩,⟨Z3200,(R (R Z7670 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3386,Z7788,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u86 (R u82 Z916 82) 86),Z4730,(R u86 (R u82 Z916 82) 86),(R u86 (R u82 Z916 82) 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2663 36),Z7191,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u65 Z450 65),Z3713,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 (R u82 Z1140 82) 86),(R (R Z4883 u8 8) u72 72),(R u86 (R u82 Z1140 82) 86),(R u86 (R u82 Z1140 82) 86)⟩,⟨(R u56 Z2019 56),Z6829,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2871 56),(R (R Z7346 u44 44) u108 108),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z621,(R (R Z3982 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1389 91),Z5282,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z6930,Z2348,Z2348⟩,⟨Z3074,(R Z7464 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z728,Z4250,Z728,Z728⟩,⟨(R u86 Z1541 86),Z6252,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7045 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3240,Z7693,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,(R Z7807 u104 104),(R u65 Z117 65)⟩,⟨(R u91 Z964 91),(R (R Z4757 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6640 u44 44) u108 108),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7242,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z492,Z3775,Z492,Z492⟩,⟨(R Z1196 u85 85),Z5064,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2141 u44 44),Z6855,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2926 57),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z671,(R (R Z4022 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1421 91),Z5751,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2375,Z6976,Z2375,Z2375⟩,⟨(R u57 Z3123 57),Z7483,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z764,Z4428,Z764,Z764⟩,⟨(R u91 Z1580 91),Z6282,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2567 u18 18),Z7109,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3268,Z7721,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3296,(R (R Z7751 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R Z799 u8 8),Z4536,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1632,(R (R Z6505 u44 44) u108 108),Z1632,Z1632⟩,⟨Z2619,Z7141,Z2619,Z2619⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3574,(R (R Z7828 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1019 82),(R (R Z4788 u8 8) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6723 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2806,Z7278,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),Z3841,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5127,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2217 u108 108),Z6892,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2949 57),Z7395,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z691,Z4120,Z691,Z691⟩,⟨Z1496,Z6056,Z1496,Z1496⟩,⟨Z2421,Z7004,Z2421,Z2421⟩,⟨Z3181,Z7656,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R Z7774 u104 104),(R u65 Z31 65)⟩,⟨(R Z827 u72 72),Z4668,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1653,Z6568,Z1653,Z1653⟩,⟨Z2651,(R (R Z7157 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3637,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4844 u8 8) u72 72),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1941 101),Z6783,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2858 u103 103),Z7304,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z596,Z3880,Z596,Z596⟩,⟨(R u27 Z1374 27),Z5172,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2310 101),Z6916,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),(R Z7445 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z713,Z4198,Z713,Z713⟩,⟨Z1527,(R (R Z6144 u44 44) u108 108),Z1527,Z1527⟩,⟨Z2451,(R (R Z7020 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3204,Z7674,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,Z7795,(R u65 Z68 65)⟩,⟨(R u86 (R u82 Z922 82) 86),(R (R Z4738 u8 8) u72 72),(R u86 (R u82 Z922 82) 86),(R u86 (R u82 Z922 82) 86)⟩,⟨(R Z1737 u38 38),(R Z6610 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2667 36),(R (R Z7195 u44 44) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z472,Z3743,Z472,Z472⟩,⟨(R u21 Z1152 21),(R (R Z4889 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2096 121),Z6839,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2875 56),Z7351,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3994 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1393 91),Z5591,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),(R Z6938 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3089,(R (R Z7468 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z744,Z4268,Z744,Z744⟩,⟨Z1545,Z6257,Z1545,Z1545⟩,⟨(R u121 Z2525 121),Z7053,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3251,Z7699,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,(R Z7812 u104 104),(R u65 Z127 65)⟩,⟨(R u91 Z973 91),(R (R Z4762 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1819 36),(R (R Z6646 u44 44) u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u101 Z2732 101),Z7251,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z499,Z3783,Z499,Z499⟩,⟨(R Z1200 u85 85),Z5071,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2160,(R Z6859 u104 104),Z2160,Z2160⟩,⟨(R u121 Z2932 121),(R Z7375 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z675,(R (R Z4032 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1425 91),Z5966,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2379,Z6980,Z2379,Z2379⟩,⟨(R u121 Z3138 121),Z7633,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z770,Z4464,Z770,Z770⟩,⟨(R u91 Z1590 91),(R Z6318 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2573,Z7113,Z2573,Z2573⟩,⟨(R u56 Z3272 56),Z7735,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3303,Z7759,(R u65 Z19 65)⟩,⟨Z806,Z4548,Z806,Z806⟩,⟨Z1641,Z6512,Z1641,Z1641⟩,⟨Z2627,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2627,Z2627⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3596,(R (R Z7832 u44 44) u108 108),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z1026 82),(R (R Z4798 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1893 101),Z6738,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2813 56),Z7282,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3860,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1330,Z5136,Z1330,Z1330⟩,⟨Z2222,Z6897,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R (R Z7427 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z701,Z4144,Z701,Z701⟩,⟨Z1501,(R (R Z6073 u44 44) u108 108),Z1501,Z1501⟩,⟨(R Z2432 u103 103),Z7008,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3192,(R Z7661 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R (R Z7778 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4688,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1657,(R (R Z6576 u44 44) u108 108),Z1657,Z1657⟩,⟨(R u36 Z2655 36),Z7168,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z406,Z3654,Z406,Z406⟩,⟨(R u86 (R u82 Z1132 82) 86),(R (R Z4852 u8 8) u72 72),(R u86 (R u82 Z1132 82) 86),(R u86 (R u82 Z1132 82) 86)⟩,⟨(R u37 Z1961 37),Z6789,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2863 56),(R Z7335 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z608,Z3886,Z608,Z608⟩,⟨(R u91 Z1380 91),Z5180,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),Z6922,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7449,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z718,Z4210,Z718,Z718⟩,⟨(R u86 Z1531 86),Z6194,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2461 u44 44),Z7024,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3208,Z7680,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3434,(R (R (R Z7799 u44 44) u104 104) u108 108),Z88⟩,⟨(R u86 (R u82 Z926 82) 86),(R (R Z4745 u8 8) u72 72),(R u86 (R u82 Z926 82) 86),(R u86 (R u82 Z926 82) 86)⟩,⟨(R Z1761 u100 100),(R Z6620 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2688,Z7228,Z2688,Z2688⟩⟩,⟨⟨Z481,Z3749,Z481,Z481⟩,⟨Z1180,(R (R Z4901 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2109 121),Z6844,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2879 56),Z7356,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z647,(R (R Z4002 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1397 27),Z5674,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2362,Z6942,Z2362,Z2362⟩,⟨Z3100,(R (R Z7472 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z754,Z4304,Z754,Z754⟩,⟨(R u27 Z1554 27),(R Z6264 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R (R Z7061 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3259,(R (R Z7712 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R Z7816 u104 104),Z141⟩,⟨(R u91 Z982 91),(R (R Z4767 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1825 36),Z6656,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2748 u85 85),(R (R Z7258 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z506,Z3811,Z506,Z506⟩,⟨(R u56 Z1210 56),Z5081,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2164 u108 108),(R (R Z6863 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z679,(R (R Z4044 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1429 91),Z5994,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z6986,Z2388,Z2388⟩,⟨(R u121 Z3149 121),Z7643,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z774,Z4478,Z774,Z774⟩,⟨(R u91 Z1597 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2579,(R (R Z7121 u44 44) u108 108),Z2579,Z2579⟩,⟨Z3276,Z7739,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3312 u120 120),Z7765,(R u65 Z23 65)⟩,⟨Z813,Z4596,Z813,Z813⟩,⟨Z1645,(R Z6538 u104 104),Z1645,Z1645⟩,⟨Z2641,(R Z7149 u104 104),Z2641,Z2641⟩⟩,⟨⟨(R Z295 u72 72),Z3613,Z7838,(R Z295 u72 72)⟩,⟨(R u82 Z1030 82),(R (R Z4824 u8 8) u72 72),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1902 101),Z6754,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2843,Z7296,Z2843,Z2843⟩⟩,⟨⟨Z566,Z3864,Z566,Z566⟩,⟨(R u82 Z1348 82),Z5146,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u37 Z2284 37),Z6902,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2973 121),Z7431,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z705,Z4163,Z705,Z705⟩,⟨Z1507,Z6084,Z1507,Z1507⟩,⟨Z2437,(R Z7012 u104 104),Z2437,Z2437⟩,⟨Z3196,(R Z7665 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,Z7783,(R u1 Z42 1)⟩,⟨(R u86 (R u82 Z910 82) 86),Z4722,(R u86 (R u82 Z910 82) 86),(R u86 (R u82 Z910 82) 86)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6592,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u56 (R u36 Z2659 36) 56),Z7179,(R u56 (R u36 Z2659 36) 56),(R u56 (R u36 Z2659 36) 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3668,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1136 86),(R (R Z4869 u8 8) u72 72),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 Z1971 37),(R (R Z6822 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2867 56),Z7339,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3976 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1384 91),Z5190,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z6926,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7454 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z722,Z4230,Z722,Z722⟩,⟨(R u86 Z1537 86),(R (R Z6205 u44 44) u108 108),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2477,Z7030,Z2477,Z2477⟩,⟨Z3233,Z7685,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3443,(R Z7803 u104 104),(R u1 Z100 1)⟩,⟨Z936,(R (R Z4752 u8 8) u72 72),Z936,Z936⟩,⟨Z1765,(R Z6628 u104 104),Z1765,Z1765⟩,⟨(R (R Z2698 u100 100) u120 120),Z7234,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z486,Z3757,Z486,Z486⟩,⟨Z1184,Z4914,Z1184,Z1184⟩,⟨Z2135,(R Z6848 u104 104),Z2135,Z2135⟩,⟨(R u57 Z2916 57),(R Z7362 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z666,(R (R Z4014 u8 8) u72 72),Z666,Z666⟩,⟨(R u27 Z1401 27),Z5735,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z6972,Z2368,Z2368⟩,⟨Z3105,Z7476,Z3105,Z3105⟩⟩,⟨⟨Z759,Z4412,Z759,Z759⟩,⟨(R u27 Z1565 27),(R (R Z6268 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2562,(R Z7074 u104 104),Z2562,Z2562⟩,⟨Z3264,(R (R Z7716 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z181,Z3545,(R (R Z7820 u44 44) u108 108),Z181⟩,⟨Z1008,(R (R Z4775 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u36 Z1834 36),Z6678,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u56 Z2764 56),(R Z7269 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z510,Z3823,Z510,Z510⟩,⟨(R u86 Z1229 86),Z5086,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2168,(R (R Z6867 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u121 Z2941 121),Z7383,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z683,Z4052,Z683,Z683⟩,⟨(R u21 Z1449 21),(R (R Z6004 u44 44) u108 108),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2403,(R Z6993 u104 104),Z2403,Z2403⟩,⟨Z3166,Z7647,Z3166,Z3166⟩⟩,⟨⟨Z780,Z4506,Z780,Z780⟩,⟨Z1620,(R (R Z6466 u44 44) u108 108),Z1620,Z1620⟩,⟨(R u82 Z2583 82),(R Z7129 u104 104),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3280,(R Z7743 u104 104),Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34353 ok34353)
