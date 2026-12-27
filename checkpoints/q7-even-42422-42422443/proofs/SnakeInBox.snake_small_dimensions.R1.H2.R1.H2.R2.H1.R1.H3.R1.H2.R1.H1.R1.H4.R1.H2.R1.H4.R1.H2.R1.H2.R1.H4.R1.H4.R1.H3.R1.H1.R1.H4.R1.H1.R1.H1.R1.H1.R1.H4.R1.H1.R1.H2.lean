import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 6862900449926877265948) (lf 11342766243) (lf 11342766243)) (node (lf 114912455614661) (lf 16577708126) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915945) (lf 8560081961807954444302) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288604685) (lf 878304192388087836) (lf 3288604685) (lf 3288604685)) (node (lf 7449485359) (lf 8265042150715703230492) (lf 7449485359) (lf 7449485359)) (node (lf 134704470204565) (lf 129751768203276) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 1062963868517138458) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635278484) (lf 13087637548) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564839) (lf 9298167911833444024360) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520916) (lf 122057602613296) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606975724) (lf 8117504248913009967172) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4362346527) (lf 1144019867797536832) (lf 4362346527) (lf 4362346527)) (node (lf 8523358271) (lf 136351925076026) (lf 8523358271) (lf 8523358271)) (node (lf 57731139264581) (lf 6493974566855176880140) (lf 57731139264581) (lf 57731139264581)) (lf 3227925))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378440740) (lf 8264898035527627112476) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128657491771530) (lf 1112516660705427468) (lf 128657491771530) (lf 128657491771530)) (node (lf 1126030764565946594) (lf 882786895388688404) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 83417800140907063963435012) (lf 1144000076588236828) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715618958) (lf 9298167905236374257692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101255893) (lf 140747018862606) (lf 15101255893) (lf 15101255893)) (node (lf 1040503) (lf 8707745996286051516448) (lf 1040503) (lf 1040503))) (node (node (lf 51129237069837) (lf 878304193998700596) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 7379562415175108132908) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 127556637229126) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106334) (lf 8560280156475442823248) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863938201) (lf 1026937276360065108) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 123158724870216) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 7305703363693911605260) (lf 125909316706469) (lf 125909316706469)) (lf 3375401))) (node (node (node (lf 1105927) (lf 3309953) (lf 1105927) (lf 1105927)) (node (lf 3959808045) (lf 9297933718055750565916) (lf 3959808045) (lf 3959808045)) (node (lf 15034097864) (lf 882803945067020336) (lf 15034097864) (lf 15034097864)) (node (lf 140203773452463) (lf 7674737328758622568468) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 13087522846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105564995961004) (lf 6862945487022662680606) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711950537) (lf 13288128538) (lf 16711950537) (lf 16711950537)) (node (lf 17249018089) (lf 7674638258362913259556) (lf 17249018089) (lf 17249018089))) (node (node (lf 87971467526284) (lf 1144013270727770164) (lf 87971467526284) (lf 87971467526284)) (node (lf 1007675) (lf 8486511175887282241582) (lf 1007675) (lf 1007675)) (node (lf 70925010214945) (lf 140752387571806) (lf 70925010214945) (lf 70925010214945)) (lf 14167680482238421270592)) (node (node (lf 55528894308389) (lf 1117015862219309152) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119008) (lf 138553498501216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9003074085041038983332) (lf 8191291194421656813580) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408183))) (node (node (node (lf 94567463469188) (lf 10201686040) (lf 94567463469188) (lf 94567463469188)) (node (lf 26941055082509) (lf 9297969746852769595420) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308434414017740820) (lf 1112516666074136668) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 999887084514967578) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 1008898684836642856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098979476296319124) (lf 9371954882630858309662) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 130852622024736) (lf 1810525) (lf 1810525)) (node (lf 9372081034554964132026) (lf 7305793455477668479024) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606352326799) (lf 1144021520219095098) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362510381) (lf 9371954894725486215220) (lf 4362510381) (lf 4362510381)) (node (lf 123709890896033) (lf 5903624713299868942348) (lf 123709890896033) (lf 123709890896033)) (lf 1157563659344150720)) (node (node (lf 125906229469349) (lf 16912572540) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1466394) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 936826793187557390) (lf 1908841) (lf 1908841)) (lf 3375445)))) (node (node (node (node (lf 1161947396767268868) (lf 3309933) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 11745419427) (lf 8412426952121298173980) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 17181335680) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 7674728318260832927758) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1225023082331226124) (lf 954870333855924252) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 91277957943850287122137102) (lf 9298059818845317169180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232641372183) (lf 9529671694) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 1153042459476590618) (lf 7852433461) (lf 7852433461))) (node (node (lf 1270046982769180699) (lf 1144021519279570988) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2023591) (lf 138549740404776) (lf 2023591) (lf 2023591)) (node (lf 1135030266232471708) (lf 140749300564016) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609204256988) (lf 9445669822222513602628) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6509830173) (lf 1008916277022687304) (lf 6509830173) (lf 6509830173)) (node (lf 4228243487) (lf 117660629778496) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971941) (lf 8117288045344570212364) (lf 59930430971941) (lf 59930430971941)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 9150341751067296202780) (lf 128104447402149) (lf 128104447402149)) (node (lf 663565) (lf 1112485874513608718) (lf 663565) (lf 663565)) (node (lf 139104127639781) (lf 7674566191972782178324) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 99516071190675) (lf 878297595452440606) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719405) (lf 9150611967044938924060) (lf 3288719405) (lf 3288719405)) (node (lf 15101255881) (lf 96766955749396) (lf 15101255881) (lf 15101255881)) (node (lf 2089207) (lf 8560226086891635212320) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521685) (lf 954862086377865268) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 109962706092076) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621446814) (lf 122059750096976) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9408965512754617893054) (lf 8707863116264642429008) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008894837821505688) (lf 1144030862913814612) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8657575969) (lf 126457259802696) (lf 8657575969) (lf 8657575969)) (node (lf 134705812644037) (lf 8707655913298387664908) (lf 134705812644037) (lf 134705812644037)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 878304192119652376) (lf 11208351879) (lf 11208351879)) (node (lf 163831125213218) (lf 7895990175650529263644) (lf 163831125213218) (lf 163831125213218)) (node (lf 5839167571) (lf 1112497972765573188) (lf 5839167571) (lf 5839167571)) (node (lf 139654017630382) (lf 8707800032884510294036) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2080579607) (lf 878296496611885096) (lf 2080579607) (lf 2080579607)) (node (lf 483379) (lf 9371720695450234617886) (lf 483379) (lf 483379)) (node (lf 1117015867253227720) (lf 15570108442) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2056315) (lf 8117450188125295378468) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489035404) (lf 900827140340645946) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16778748082) (lf 7379535397975390371892) (lf 16778748082) (lf 16778748082)) (node (lf 123710025212113) (lf 130857722298476) (lf 123710025212113) (lf 123710025212113)) (lf 141304358969569)) (node (node (lf 88255274414894044026257412) (lf 1144037459983581280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 138553766936676) (lf 1614019) (lf 1614019)) (node (lf 131407277777123) (lf 9445669791436188024844) (lf 131407277777123) (lf 131407277777123)) (lf 3244349))) (node (node (node (lf 1215997190170861574) (lf 1134990678310223896) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7315234829) (lf 8264979100320919928860) (lf 7315234829) (lf 7315234829)) (node (lf 14295916693) (lf 78074720927756) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 882795691481792538) (lf 2056403) (lf 2056403))) (node (node (lf 1261025489527685140) (lf 13087604776) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 466967) (lf 6862963506918730334248) (lf 466967) (lf 466967)) (node (lf 68725718556701) (lf 108862657576996) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067565) (lf 7674737344151785357360) (lf 8658067565) (lf 8658067565))) (node (node (lf 855771900802154638) (lf 954870336271843392) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8389140525) (lf 138550545711156) (lf 8389140525) (lf 8389140525)) (node (lf 17248821409) (lf 8117234002149041668108) (lf 17248821409) (lf 17248821409)) (lf 3318163)) (node (node (lf 125905692565637) (lf 1135043458626453624) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229558448218118) (lf 12013830180) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 66527500755017) (lf 8191075022739054264334) (lf 66527500755017) (lf 66527500755017)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3260783) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 9371657643955939688476) (lf 15503515783) (lf 15503515783)) (node (lf 15638012101) (lf 135799081484300) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 7674737325460087685134) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 1026927927893983260) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 9150539909450900865052) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038163) (lf 107761669537806) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 7231916398394055458848) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888236565) (lf 900827139535339566) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543157) (lf 7084360466799689891884) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 122058944790596) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634616894) (lf 9445723865418042146884) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6510092321) (lf 13423370312) (lf 6510092321) (lf 6510092321)) (node (lf 12953575599) (lf 126456722931776) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280644) (lf 8781370831999322030092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 6862963500321660567580) (lf 128105521160357) (lf 128105521160357)) (node (lf 893021) (lf 882803943187972116) (lf 893021) (lf 893021)) (node (lf 138554371817644) (lf 7674584206371291693076) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 99516339658901) (lf 878307491057238046) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477609) (lf 9150620974244193681436) (lf 4362477609) (lf 4362477609)) (node (lf 14430052505) (lf 120956211920916) (lf 14430052505) (lf 14430052505)) (node (lf 13872528070710259515496) (lf 8560280130087163756576) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1946329101) (lf 1026919680415924276) (lf 1946329101) (lf 1946329101)) (node (lf 16711688377) (lf 9371954890327439704108) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 140751448047696) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 9445795936206219739228) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1008911880453062808) (lf 14362894422) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744817) (lf 139652204838996) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081079461) (lf 8191237151226128269324) (lf 134706081079461) (lf 134706081079461)) (lf 3326251))) (node (node (node (lf 891803995751956615) (lf 900827138058944536) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3288702989) (lf 9150368772665060474908) (lf 3288702989) (lf 3288702989)) (node (lf 14430134419) (lf 1112516664463523908) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 8707854076080038838292) (lf 958547) (lf 958547))) (node (node (lf 10268893331) (lf 864783496760524840) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 8265006123018195828766) (lf 1466515) (lf 1466515)) (node (lf 1117015867253129368) (lf 96767761055776) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599019) (lf 8117504231320823922724) (lf 16980599019) (lf 16980599019))) (node (node (lf 52229017165847) (lf 1008908580441292858) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362559517) (lf 9297996781644673400884) (lf 4362559517) (lf 4362559517)) (node (lf 15101321377) (lf 7231763265011608305676) (lf 15101321377) (lf 15101321377)) (lf 141304224751809)) (node (node (lf 125905424130211) (lf 1117018065000661092) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 139653412798566) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 9445732841830971326476) (lf 128108608413863) (lf 128108608413863)) (lf 3350935))) (node (node (node (lf 95668115988618) (lf 756690508633669660) (lf 95668115988618) (lf 95668115988618)) (node (lf 130303739076749) (lf 9297996768450533867548) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804037) (lf 90169349013516) (lf 14832804037) (lf 14832804037)) (node (lf 1728691) (lf 990888681219162138) (lf 1728691) (lf 1728691))) (node (node (lf 1261038684137005076) (lf 810742500255236140) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1515699) (lf 95668786282536) (lf 1515699) (lf 1515699)) (node (lf 123709890977949) (lf 127554355527716) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224768237) (lf 8707800048277673082928) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999903581552427150) (lf 1008913531800387648) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389042205) (lf 9298023806540972556346) (lf 8389042205) (lf 8389042205)) (node (lf 15504023779) (lf 882782497342177292) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 13154803780) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738601) (lf 7674584203072756809742) (lf 66527500738601) (lf 66527500738601)) (lf 3277151)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 6862945485923151052828) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925315) (lf 936847138179645452) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 8781587005880947834894) (lf 15906726115) (lf 15906726115))) (node (node (lf 29139004497941) (lf 1116978478823964700) (lf 29139004497941) (lf 29139004497941)) (node (lf 855780697969049742) (lf 9371909845535072895004) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430036119) (lf 122055320911886) (lf 14430036119) (lf 14430036119)) (node (lf 16443547861) (lf 7674728328156437577760) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944730714125) (lf 11678081070) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543145) (lf 7084387488397454164012) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862875) (lf 140750642741316) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358887615) (lf 9445795923012080205892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 106113677910169) (lf 1144024269602144328) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 9372081002112122585152) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425541) (lf 7674584201973245181964) (lf 128108474425541) (lf 128108474425541)) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881915957412) (lf 8264916049926136627228) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 663625) (lf 135805256138778) (lf 663625) (lf 663625)) (node (lf 69826438291503) (lf 8117360107336654782484) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136348821) (lf 1008893187278503966) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 139648446742556) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239449) (lf 10737680410) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710259417144) (lf 8707908125872637149216) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 88521223348365) (lf 13087703092) (lf 88521223348365) (lf 88521223348365)) (node (lf 9150449853405299277976) (lf 138550008840236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329633) (lf 130856648556636) (lf 70925010329633) (lf 70925010329633)) (lf 70926889590881)) (node (node (lf 1017911383462019235) (lf 1026943869671735392) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695649) (lf 125359358771296) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003074085041039229092) (lf 7674737324360576057356) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391797))) (node (node (node (lf 3020136461) (lf 1026904287253135384) (lf 3020136461) (lf 3020136461)) (node (lf 368653) (lf 7084360458003596869660) (lf 368653) (lf 368653)) (node (lf 51132995510293) (lf 1044949474772582480) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 792721498568917018) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 954855489308098600) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 109961766567966) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846135515) (lf 120957017227296) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 8560280132286187012132) (lf 17114816731) (lf 17114816731))) (node (node (lf 86441664369572614550765582) (lf 13087752250) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8389091381) (lf 8486403092794760036404) (lf 8389091381) (lf 8389091381)) (node (lf 15101305041) (lf 8559928838321111941132) (lf 15101305041) (lf 15101305041)) (lf 1157564759124410560)) (node (node (lf 99517413531813) (lf 15436636262) (lf 99517413531813) (lf 99517413531813)) (node (lf 954873085387358340) (lf 12013633548) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266394278) (lf 5903624714399380570126) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567))) (node (node (node (lf 5435940877) (lf 783712106397941788) (lf 5435940877) (lf 5435940877)) (node (lf 129753983254668) (lf 9298023790048298139676) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295802005) (lf 114358605185036) (lf 14295802005) (lf 14295802005)) (node (lf 8121131109) (lf 1044942872669356058) (lf 8121131109) (lf 8121131109))) (node (node (lf 101715631349909) (lf 1008913530458210348) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023609) (lf 102265856147496) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 107763951239216) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 8781641067768174051376) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 35736342749213) (lf 13087801408) (lf 35736342749213) (lf 35736342749213)) (node (lf 11658900732827557789724) (lf 9298167921729048674362) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 15504007331) (lf 999876089398640652) (lf 15504007331) (lf 15504007331)) (lf 3293455)) (node (node (lf 1368103) (lf 9298185917435860516888) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 13959618640) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 7305703364793423233038) (lf 136904835916005) (lf 136904835916005)) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 7379409283991684235292) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 15570722920) (lf 13490512069) (lf 13490512069)) (node (lf 128108608430249) (lf 8707655914397899292686) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5436088333) (lf 864776899690758172) (lf 5436088333) (lf 5436088333)) (node (lf 61026184060943) (lf 8412616103305648078876) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002017000365523092) (lf 130851279847436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 1071971067906097178) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673631771) (lf 1116999921515298860) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564823) (lf 125355600674856) (lf 1564823) (lf 1564823)) (node (lf 1008927827197329564) (lf 127555160834096) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153060609606975708) (lf 8191291225207982391364) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6509830175) (lf 1144021520621748288) (lf 6509830175) (lf 6509830175)) (node (lf 4228341807) (lf 138550948364346) (lf 4228341807) (lf 4228341807)) (node (lf 57731139264549) (lf 7231844329804901122060) (lf 57731139264549) (lf 57731139264549)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 10920940896786848227366) (lf 8412471988117571960860) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 663621) (lf 1112518859728715788) (lf 663621) (lf 663621)) (node (lf 1941613) (lf 936830091722440724) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371656237074) (lf 1144021518205829148) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1071961176664227982) (lf 9371954881531346681884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150857) (lf 9932324884) (lf 14430150857) (lf 14430150857)) (node (lf 974951) (lf 8781532972581023940640) (lf 974951) (lf 974951))) (node (node (lf 6241361947) (lf 878307492533633076) (lf 6241361947) (lf 6241361947)) (node (lf 8120639513) (lf 105564659515436) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479638) (lf 129755660517446) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099734106302) (lf 8707854109065387671632) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123708011454621) (lf 14228217940) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 9371954905720602493000) (lf 1581121) (lf 1581121)) (node (lf 134706081112293) (lf 7674638245168773726220) (lf 134706081112293) (lf 134706081112293)) (lf 3457321))) (node (node (node (lf 4764852231) (lf 878288798956634136) (lf 4764852231) (lf 4764852231)) (node (lf 1342104577880981538) (lf 6862972507520915324956) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1712328) (lf 1112496871911751728) (lf 1712328) (lf 1712328)) (node (lf 139654017663206) (lf 8117504222524730900500) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230220957683957892) (lf 1116979578335592478) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995961000) (lf 6862963501421172195358) (lf 105564995961000) (lf 105564995961000)) (node (lf 15101141145) (lf 13959299098) (lf 15101141145) (lf 15101141145)) (node (lf 141303956185273) (lf 8117360116132747804708) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120957017759892) (lf 1144021519816441908) (lf 120957017759892) (lf 120957017759892)) (node (lf 12752216242) (lf 136351119769646) (lf 12752216242) (lf 12752216242)) (node (lf 12987084341976450695200) (lf 129757942218856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304359002361)) (node (node (lf 55528894341157) (lf 1117015865977405536) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231053472) (lf 139653010145376) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892455) (lf 8560226075896518934540) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 94568470126730) (lf 13087473688) (lf 94568470126730) (lf 94568470126730)) (node (lf 3288702989) (lf 7084387479601361141788) (lf 3288702989) (lf 3288702989)) (node (lf 12544308438262509764628) (lf 1112516666208354398) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056439) (lf 1044923081459761178) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 1008913530189774888) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 9298185920734395400222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057749) (lf 140748226822176) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 7674728336952530599984) (lf 2072701) (lf 2072701))) (node (node (lf 122608365609119) (lf 900825487919087680) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362510365) (lf 125356405981236) (lf 4362510365) (lf 4362510365)) (node (lf 141302345474209) (lf 6493920523659648335884) (lf 141302345474209) (lf 141302345474209)) (lf 3219847)) (node (node (lf 125905424130181) (lf 16913031292) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687899719) (lf 2023450) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 990869989521309710) (lf 66527500755045) (lf 66527500755045)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 86871887822876) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 17181892736) (lf 15638012103) (lf 15638012103)) (node (lf 136904835670185) (lf 8560172033800502018062) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1543675923) (lf 963856091493089308) (lf 1543675923) (lf 1543675923)) (node (lf 97318524477583) (lf 9371846795140289593372) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104422856248672326) (lf 87970459942926) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980582645) (lf 7231862355198526914592) (lf 16980582645) (lf 16980582645))) (node (node (lf 1270046982634954770) (lf 878304193596047406) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 2023575) (lf 139649252048936) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 108864805060676) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8191345268403510935620) (lf 2089087) (lf 2089087))) (node (node (lf 4362346521) (lf 1026930675532202056) (lf 4362346521) (lf 4362346521)) (node (lf 8523341871) (lf 123158187999296) (lf 8523341871) (lf 8523341871)) (node (lf 64328477483045) (lf 8191075021639542636556) (lf 64328477483045) (lf 64328477483045)) (lf 3473689))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 9297915703657241051164) (lf 128104984289447) (lf 128104984289447)) (node (lf 761925) (lf 936847138313863182) (lf 761925) (lf 761925)) (node (lf 139104127590573) (lf 8117288049742616723476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 810734803673841694) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719401) (lf 9298185919634883772444) (lf 3288719401) (lf 3288719401)) (node (lf 16711950551) (lf 107762072190996) (lf 16711950551) (lf 16711950551)) (node (lf 2023655) (lf 8707800039481580060704) (lf 2023655) (lf 2023655))) (node (node (lf 2214830093) (lf 963869285632622644) (lf 2214830093) (lf 2214830093)) (node (lf 16711622837) (lf 8265105209906579554348) (lf 16711622837) (lf 16711622837)) (node (lf 1144036915530088606) (lf 127557308317776) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 2105473) (lf 8781650092559614853200) (lf 2105473) (lf 2105473))) (node (node (lf 8265006124671624773784) (lf 1144030866671910996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862469153) (lf 136352864600136) (lf 70922862469153) (lf 70922862469153)) (node (lf 134705812644005) (lf 8781442889593360089100) (lf 134705812644005) (lf 134705812644005)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 864774700667502616) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 8264925057125391384604) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 936856486645727300) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 8781587009179482718228) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838675991) (lf 810740301231980584) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 7084387480700872769566) (lf 1482931) (lf 1482931)) (node (lf 1008923978503880856) (lf 15838576666) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523849851) (lf 8560172045895129923620) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 954865384912748602) (lf 1302559) (lf 1302559)) (node (lf 137451705688242) (lf 8264979113515059462196) (lf 137451705688242) (lf 137451705688242)) (node (lf 123710025212065) (lf 140753327095916) (lf 123710025212065) (lf 123710025212065)) (lf 141304358969537)) (node (node (lf 88255274414894044227608580) (lf 1144037463741677664) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630403) (lf 139653278580836) (lf 1630403) (lf 1630403)) (node (lf 128108608643271) (lf 8560280119092047478796) (lf 128108608643271) (lf 128108608643271)) (lf 3277117))) (node (node (node (lf 96217938911367) (lf 1144021517937393688) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390243469) (lf 8412553052910864777244) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785989) (lf 81373255860236) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 936838887815544858) (lf 2056371) (lf 2056371))) (node (node (lf 10330428900450345598996) (lf 1116999921246863400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516135) (lf 7379472340983537303592) (lf 516135) (lf 516135)) (node (lf 12839492374438441811996) (lf 114360215797796) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067549) (lf 8117459201921619902512) (lf 8658067549) (lf 8658067549))) (node (node (lf 999887088878010510) (lf 963875882702389312) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8389140509) (lf 139650057355316) (lf 8389140509) (lf 8389140509)) (node (lf 141302345375905) (lf 9445399575458545303564) (lf 141302345375905) (lf 141302345375905)) (lf 3416479)) (node (node (lf 125906229436549) (lf 1144050654123114616) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 16577232932) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 8560009904213916385294) (lf 66527500754985) (lf 66527500754985)) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 6346436651858344083484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1112477078286237708) (lf 15638077641) (lf 15638077641)) (node (lf 1117020816129196200) (lf 9445624756539425865742) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14161191059) (lf 1035935127148740636) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 9298113862040845713436) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134471) (lf 108861181181966) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 7674638256163890004000) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236557) (lf 954858787842981934) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639465) (lf 7379508371979579588652) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 127556503011396) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985967) (lf 8781650085962545086532) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521357631641) (lf 1135017066589290568) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575583) (lf 136352327729216) (lf 12953575583) (lf 12953575583)) (node (lf 107598382910851810972958756) (lf 6493992581253686394892) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 128105521225897) (lf 7084324429206577840156) (lf 128105521225897) (lf 128105521225897)) (node (lf 761869) (lf 936847138716516372) (lf 761869) (lf 761869)) (node (lf 1135037413930598572) (lf 8117306064141126238228) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525703317) (lf 900806796221415454) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681343016) (lf 9298194926834138529820) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711868569) (lf 122055723565076) (lf 16711868569) (lf 16711868569)) (node (lf 113643749955258445950943288) (lf 8707854082677108604960) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237020685) (lf 1026927929504596020) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 125355869110316) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051105) (lf 122060555403356) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808609) (lf 9445795942803289505896) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 303139) (lf 1117010368419266646) (lf 303139) (lf 303139)) (node (lf 141300197744801) (lf 123159664394326) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497435301) (lf 8560172032700990390284) (lf 130307497435301) (lf 130307497435301)) (lf 3440943))) (node (node (node (lf 1155211) (lf 963877532842246168) (lf 1155211) (lf 1155211)) (node (lf 7315267629) (lf 9297942725255005323292) (lf 7315267629) (lf 7315267629)) (node (lf 14698569875) (lf 1112518863486812228) (lf 14698569875) (lf 14698569875)) (node (lf 1007699) (lf 9445723839029763080212) (lf 1007699) (lf 1007699))) (node (node (lf 10671562903) (lf 878307491728326696) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 1117015867118911640) (lf 107762877497376) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980599003) (lf 8191291207615796346916) (lf 16980599003) (lf 16980599003))) (node (node (lf 52229017165839) (lf 1008913531397734458) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389140539) (lf 8265006135112823734324) (lf 8389140539) (lf 8389140539)) (node (lf 141302345490641) (lf 7305550241306580729868) (lf 141302345490641) (lf 141302345490641)) (lf 141304224555201)) (node (node (lf 99517413499043) (lf 1135032459752079460) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 138555109113976) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 8707908114877520871436) (lf 131407143526599) (lf 131407143526599)) (lf 3375425))) (node (node (node (lf 783713206178758790) (lf 878294296783290396) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96768634421388) (lf 9371783744745506291740) (lf 96768634421388) (lf 96768634421388)) (node (lf 16443482325) (lf 96766418878476) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 999895880608120858) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929301) (lf 878300894926897196) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564857) (lf 8264952085320225423400) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 129753378816036) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768221) (lf 8781587024572645507120) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1318945) (lf 1026926277485690944) (lf 1318945) (lf 1318945)) (node (lf 8388976669) (lf 109963645616186) (lf 8388976669) (lf 8388976669)) (node (lf 15772459235) (lf 891789696731136012) (lf 15772459235) (lf 15772459235)) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 6198808653873847435288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 16577511494) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731139051561) (lf 8560027918612425900046) (lf 57731139051561) (lf 57731139051561)) (lf 3293535)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 7084306414808068325404) (lf 57728185999397) (lf 57728185999397)) (node (lf 1925339) (lf 1112503466565697548) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 8781641049076476379150) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 1116999920441557020) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071961176731410598) (lf 8412724189696705167388) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 118211661586583) (lf 127552879132686) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 8117450185926272122912) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946378261) (lf 13087653934) (lf 1946378261) (lf 1946378261)) (node (lf 4362543129) (lf 7379535393577343860780) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195679) (lf 114362497499206) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358756543) (lf 8560226107782356140102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863954585) (lf 1008922874092453972) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 8265096218100487585864) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425509) (lf 8707601870102859120652) (lf 128108474425509) (lf 128108474425509)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468516) (lf 8412490002516081475612) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 794705) (lf 1112485875721568288) (lf 794705) (lf 794705)) (node (lf 201219084509286) (lf 7674728321559367811092) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 6641530511650192507012) (lf 1008913529518686238) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 9298275991627431346204) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711852233) (lf 11006148634) (lf 16711852233) (lf 16711852233)) (node (lf 16712114409) (lf 9445795903220870905888) (lf 16712114409) (lf 16712114409))) (node (node (lf 121506840682645) (lf 1116999922052169780) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 139649520484396) (lf 1531963) (lf 1531963)) (node (lf 70925010313297) (lf 140752253354076) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590849)) (node (node (lf 1351717) (lf 1026943873429831776) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 9298185957018279116896) (lf 141300197630113) (lf 141300197630113)) (node (lf 8707908163813707907236) (lf 8560181039900245147660) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473717))) (node (node (node (lf 95118293049477) (lf 1026927927625547800) (lf 95118293049477) (lf 95118293049477)) (node (lf 892973) (lf 7379508363183486566428) (lf 892973) (lf 892973)) (node (lf 12544308438262509879364) (lf 1112516665268830288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056437) (lf 882793492458504218) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 954870334661230632) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070931) (lf 122056528871456) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 9445723847825856102436) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357582479) (lf 1116994971498381370) (lf 88521357582479) (lf 88521357582479)) (node (lf 3959791645) (lf 9298059832039456702516) (lf 3959791645) (lf 3959791645)) (node (lf 17248821469) (lf 8707502790911056789516) (lf 17248821469) (lf 17248821469)) (lf 9482770506747171569856)) (node (node (lf 95119098552453) (lf 1135033563021803622) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026930679425286276) (lf 16577036300) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 7674512145478718750734) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162439))) (node (node (node (lf 3288604687) (lf 878297595318222876) (lf 3288604687) (lf 3288604687)) (node (lf 1062946280693858444) (lf 9371810766343270563868) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134705007206597) (lf 120955675049996) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 936857579513495578) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780629) (lf 1026915282369413164) (lf 10805780629) (lf 10805780629)) (node (lf 1564851) (lf 9371810772940340330536) (lf 1564851) (lf 1564851)) (node (lf 123709890928797) (lf 108863462883376) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653533) (lf 8781713125362212110384) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214846489) (lf 1116999922857476160) (lf 2214846489) (lf 2214846489)) (node (lf 11658900736126092673052) (lf 125356808634426) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15772442787) (lf 1044912086343434252) (lf 15772442787) (lf 15772442787)) (lf 3457297)) (node (node (lf 3154452519) (lf 139648178307096) (lf 3154452519) (lf 3154452519)) (node (lf 57729259987013) (lf 16577593424) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608659657) (lf 7674638246268285353998) (lf 128108608659657) (lf 128108608659657)) (lf 3514795))))) (node (node (node (node (node (lf 286727) (lf 3178857) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 7895918118056491204636) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147973) (lf 16577790056) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 8781442890692871716878) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219405) (lf 900827138327379996) (lf 5436219405) (lf 5436219405)) (node (lf 7449600047) (lf 109961632350236) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 140746884644876) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 1044956066809085978) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404224882845128286226) (lf 1135014320024813612) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023615) (lf 126455112319016) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520860) (lf 129754184122416) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606910172) (lf 8560226106682844512324) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2214830105) (lf 954873081494143048) (lf 2214830105) (lf 2214830105)) (node (lf 4228341791) (lf 139650460008506) (lf 4228341791) (lf 4228341791)) (node (lf 55531981545509) (lf 7305631306099873546252) (lf 55531981545509) (lf 55531981545509)) (lf 3375385))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 10920940896786848227364) (lf 8486258964412544385052) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 761937) (lf 1112519959240359948) (lf 761937) (lf 761937)) (node (lf 68726792429613) (lf 990873288056193044) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371454885892) (lf 756691608145297438) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 8486529180390187106332) (lf 1450033) (lf 1450033)) (node (lf 16711868629) (lf 87970862596116) (lf 16711868629) (lf 16711868629)) (node (lf 974935) (lf 8117504229121800667168) (lf 974935) (lf 974935))) (node (node (lf 18143888187405) (lf 900818890849321012) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 9298023798844391161900) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708973726) (lf 130855172161606) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881521099733975230) (lf 8781641085360360095824) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123708011454617) (lf 14228676692) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362477601) (lf 125357748158536) (lf 4362477601) (lf 4362477601)) (node (lf 130307766132933) (lf 8117360102938608271372) (lf 130307766132933) (lf 130307766132933)) (lf 3506473))) (node (node (node (lf 4764917767) (lf 878294296514854936) (lf 4764917767) (lf 4764917767)) (node (lf 163830319906850) (lf 7379481341585722294300) (lf 163830319906850) (lf 163830319906850)) (node (lf 1835217) (lf 1112503468981616688) (lf 1835217) (lf 1835217)) (node (lf 131407344877742) (lf 8191291198819703324692) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309060) (lf 1134993976845107230) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995944616) (lf 7895981169550786134046) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711950489) (lf 14764703770) (lf 16711950489) (lf 16711950489)) (node (lf 16712016057) (lf 8707655926492527198244) (lf 16712016057) (lf 16712016057))) (node (node (lf 120957017759884) (lf 878307492936286266) (lf 120957017759884) (lf 120957017759884)) (node (lf 137451705688242) (lf 139649654702126) (lf 137451705688242) (lf 137451705688242)) (node (lf 12987084341976316379168) (lf 130857453863016) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 141304359002337)) (node (node (lf 88253503491431971867082756) (lf 1135030260728823904) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933327044768) (lf 126459138850916) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616135) (lf 8707800028486463782924) (lf 61029942616135) (lf 61029942616135)) (lf 3522871))) (node (node (node (lf 1171471) (lf 1116976279800709144) (lf 1171471) (lf 1171471)) (node (lf 7315267629) (lf 7379535384781250838556) (lf 7315267629) (lf 7315267629)) (node (lf 14832804051) (lf 1112518865902731368) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 1062937480237678618) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768341) (lf 1026927928699289640) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098977826827436180) (lf 126454441230366) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332555767837) (lf 96768029491236) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889607261) (lf 8707746005082144538672) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 122606218043535) (lf 900827140743299136) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140533) (lf 126455917625396) (lf 8389140533) (lf 8389140533)) (node (lf 17248821457) (lf 7231790286609372577804) (lf 17248821457) (lf 17248821457)) (lf 3227907)) (node (node (lf 99517413499013) (lf 17046790270) (lf 99517413499013) (lf 99517413499013)) (node (lf 47833655336967) (lf 12013797408) (lf 47833655336967) (lf 47833655336967)) (node (lf 57731273498697) (lf 7231844330904412749838) (lf 57731273498697) (lf 57731273498697)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 9150296715071022415900) (lf 11745419399) (lf 11745419399)) (node (lf 14027399365) (lf 1112467182681440268) (lf 14027399365) (lf 14027399365)) (node (lf 1117020816129425608) (lf 8707745986390446866446) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812111379) (lf 1008892087766876188) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221927) (lf 8412670146501176623132) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104422856248672278) (lf 90169483231246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 8560027928508030550048) (lf 16712114405) (lf 16712114405))) (node (node (lf 1270046982769172498) (lf 878307492130979886) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 9076653869361316282518) (lf 95669054717996) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 114362363281476) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726687) (lf 8560280149878373056580) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6509830169) (lf 1035937874786959432) (lf 6509830169) (lf 6509830169)) (node (lf 8523341855) (lf 9298167925027583557696) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 8560009903114404757516) (lf 57731139018789) (lf 57731139018789)) (lf 3490073))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222821) (lf 6420241642551826022428) (lf 101716705222821) (lf 101716705222821)) (node (lf 892997) (lf 1112503466699915278) (lf 892997) (lf 892997)) (node (lf 138554371817700) (lf 8191075026037589147668) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 117108525670547) (lf 837756401438113822) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477615) (lf 9371972895929856196636) (lf 4362477615) (lf 4362477615)) (node (lf 15101255833) (lf 108861583835156) (lf 15101255833) (lf 15101255833)) (node (lf 2023639) (lf 8781587015776552484896) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521677) (lf 1008905281906409524) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 9371909854331165917228) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 129756331606096) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 9445732885811436437596) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1008911880453079196) (lf 1035945571368353878) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268019740704) (lf 138551887888456) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108474179749) (lf 7674728317161321299980) (lf 128108474179749) (lf 128108474179749)) (lf 3260715))) (node (node (node (lf 13355901063) (lf 878307490654584856) (lf 13355901063) (lf 13355901063)) (node (lf 3288703013) (lf 8412499009715336232988) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 1112503470323793988) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 9445669795834234535956) (lf 1007733) (lf 1007733))) (node (node (lf 5838725143) (lf 878300894658461736) (lf 5838725143) (lf 5838725143)) (node (lf 1532083) (lf 8264979101420431556638) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227672) (lf 15972810778) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523833403) (lf 8781532974780047196196) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022454287) (lf 954870335869190202) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362559541) (lf 8412553066105004310580) (lf 4362559541) (lf 4362559541)) (node (lf 15101321425) (lf 639588114645499916) (lf 15101321425) (lf 15101321425)) (lf 141304358772929)) (node (node (lf 95119098552483) (lf 15301959780) (lf 95119098552483) (lf 95119098552483)) (node (lf 1728707) (lf 9298276031209849946212) (lf 1728707) (lf 1728707)) (node (lf 131407277777095) (lf 9445723834631716569100) (lf 131407277777095) (lf 131407277777095)) (lf 3309885))) (node (node (node (lf 86871016292486) (lf 711654512359882780) (lf 86871016292486) (lf 86871016292486)) (node (lf 130304007577765) (lf 102265050841116) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330785941) (lf 9395453964) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859795) (lf 882802288551657498) (lf 1859795) (lf 1859795))) (node (node (lf 1261038683667218452) (lf 1144006673658003496) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 319511) (lf 94569274638376) (lf 319511) (lf 319511)) (node (lf 123709890978005) (lf 120957285662756) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389501021) (lf 8191291214212866113584) (lf 8389501021) (lf 8389501021))) (node (node (lf 999903581619609750) (lf 963877535526600768) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 3557138461) (lf 8265006138411358617658) (lf 3557138461) (lf 3557138461)) (node (lf 9445746397716005126304) (lf 720652908340920332) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 1144050657881211000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007083520135) (lf 12013928496) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731273269289) (lf 6493992582353198022670) (lf 57731273269289) (lf 57731273269289)) (lf 3162463)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 6420223628153316507676) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 1112485874379390988) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020815994978472) (lf 8560226076996030562318) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 945853788350218387) (lf 10470121500) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 131403384938639) (lf 8265105201110486532124) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038151) (lf 114358739402766) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 8560081971703559094304) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214830107) (lf 1008913530592428078) (lf 2214830107) (lf 2214830107)) (node (lf 3825639449) (lf 98967589650476) (lf 3825639449) (lf 3825639449)) (node (lf 1576312652513853470) (lf 129755526299716) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304358985951) (lf 8781695121958818873412) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 106113677910173) (lf 1135017070347386952) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 138551351017536) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304034852) (lf 7231862344203410636812) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 828759099802173604) (lf 7379472334386467536924) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 892941) (lf 990890334245060628) (lf 892941) (lf 892941)) (node (lf 138554371768492) (lf 8560027921910960783380) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 99516071190661) (lf 954849991749959710) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524526761) (lf 136349911810076) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101239497) (lf 127553281785876) (lf 15101239497) (lf 15101239497)) (node (lf 13872528070710259515448) (lf 9445723845626832846880) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6241361941) (lf 1035935128759353396) (lf 6241361941) (lf 6241361941)) (node (lf 16711622825) (lf 126455380754476) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329681) (lf 127558113624156) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 11208532131) (lf 1135024763170685014) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 9298185951520720978006) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705543946405) (lf 8707745985290935238668) (lf 134705543946405) (lf 134705543946405)) (lf 3178801))) (node (node (node (lf 1171595) (lf 1008889888743620632) (lf 1171595) (lf 1171595)) (node (lf 368677) (lf 9371729701549977747484) (lf 368677) (lf 368677)) (node (lf 8043744303020015894674) (lf 1112519962998456388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 9445777882225291624468) (lf 811091) (lf 811091))) (node (node (lf 10268893319) (lf 900812293779554344) (lf 10268893319) (lf 10268893319)) (node (lf 3557072917) (lf 9298023791147809767454) (lf 3557072917) (lf 3557072917)) (node (lf 14967087323) (lf 108862389141536) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 8707800041680603316260) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915351) (lf 1026927929907249210) (lf 52228882915351) (lf 52228882915351)) (node (lf 3959857197) (lf 105565196386356) (lf 3959857197) (lf 3959857197)) (node (lf 123710025113761) (lf 7674485122781442850828) (lf 123710025113761) (lf 123710025113761)) (lf 141303956119745)) (node (node (lf 125905692565667) (lf 1135032463510175844) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 139654620758136) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 8781695091172493295628) (lf 131407143297191) (lf 131407143297191)) (lf 3440961))) (node (node (node (lf 2214715405) (lf 774704907143184412) (lf 2214715405) (lf 2214715405)) (node (lf 129754184655012) (lf 7379562406379015110684) (lf 129754184655012) (lf 129754184655012)) (node (lf 14832803989) (lf 107761535320076) (lf 14832803989) (lf 14832803989)) (node (lf 2007157) (lf 936856480001851418) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 878304193461829676) (lf 10268893333) (lf 10268893333)) (node (lf 1515687) (lf 98967321215016) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 130852890460196) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 8560280138883256778800) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18144022470681) (lf 1035935129564659776) (lf 18144022470681) (lf 18144022470681)) (node (lf 11658630516849915559964) (lf 9298059835337991585850) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15369789603) (lf 936825693675929612) (lf 15369789603) (lf 15369789603)) (lf 3211535)) (node (node (lf 8412526040113556504708) (lf 6346382606463792283672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 13959299123) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500509225) (lf 8707601871202370748430) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 89464347826477860678582308) (lf 7822176177757792567324) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794187) (lf 1112510063635562508) (lf 1794187) (lf 1794187)) (node (lf 16040943843) (lf 8707908115977032499214) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801155093) (lf 1134992877333479452) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071953480082833550) (lf 123155772080156) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609976533143) (lf 129751902421006) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 8191237162221244547104) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237069845) (lf 1116999921649516590) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120705081) (lf 102266124582956) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 120959567364166) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204578824415) (lf 9445669823322025230406) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226783) (lf 8265105225299742343240) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 8781388846397831544844) (lf 130307497681093) (lf 130307497681093)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3178881) (lf 13221666949) (lf 13221666949)) (node (lf 1044936280432255142) (lf 94568469331996) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6510223433) (lf 1112496870838009888) (lf 6510223433) (lf 6510223433)) (node (lf 201218077802542) (lf 8117450179329202356244) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 7822122132367603810436) (lf 1035914785042776094) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544936) (lf 9372062967922403770396) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295834777) (lf 11811553306) (lf 14295834777) (lf 14295834777)) (node (lf 136905641238713) (lf 9445804910420125663264) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506840682637) (lf 1135006071473012788) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 105564793733166) (lf 516155) (lf 516155)) (node (lf 53332555735073) (lf 127558247841886) (lf 53332555735073) (lf 53332555735073)) (lf 70926889394241)) (node (node (lf 29140078370853) (lf 15033524320) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194036617376) (lf 126458870415456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9003056068993060733092) (lf 9445624755439914237964) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522869))) (node (node (node (lf 774704907278172292) (lf 1035911486507892760) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7315234829) (lf 8264952078723155656732) (lf 7315234829) (lf 7315234829)) (node (lf 12544200348022960848916) (lf 1062963873282097232) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007267) (lf 936836688792256538) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 963862688562855976) (lf 14429708439) (lf 14429708439)) (node (lf 828761849185206420) (lf 9150593953745941037086) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16846151899) (lf 127554087092256) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 8707863092075386617892) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606352326807) (lf 1116999922454822970) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389091373) (lf 123157382692916) (lf 8389091373) (lf 8389091373)) (node (lf 15101304993) (lf 8781289767206029213708) (lf 15101304993) (lf 15101304993)) (lf 1157564759124213952)) (node (node (lf 125905692598437) (lf 16644137080) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 16577052686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 8117234003248553295886) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975))) (node (node (node (lf 5436088335) (lf 810733704162213916) (lf 5436088335) (lf 5436088335)) (node (lf 1433647) (lf 7822320292945868685340) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 122055186694156) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131061) (lf 990906273405468698) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393365) (lf 1026927928967725100) (lf 12416393365) (lf 12416393365)) (node (lf 1466535) (lf 109962437656616) (lf 1466535) (lf 1466535)) (node (lf 139103322218653) (lf 114361021104176) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 8560181070686570725444) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342749209) (lf 1135012668542779456) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 9150611983537613340730) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 1062926485121351692) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178773)) (node (node (lf 6912548903) (lf 6420178592157042720796) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874311) (lf 14765416540) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608659625) (lf 8117360104038119899150) (lf 128108608659625) (lf 128108608659625)) (lf 3391845))))) (node (node (node (node (node (lf 286739) (lf 3211625) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 15839158380) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899561) (lf 7305793436785970806798) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219425) (lf 954848892238331932) (lf 5436219425) (lf 5436219425)) (node (lf 7449468943) (lf 9150485866255372320796) (lf 7449468943) (lf 7449468943)) (node (lf 52232641470535) (lf 81373390077966) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 1062970465587003418) (lf 7852564533) (lf 7852564533))) (node (node (lf 1270031589472165906) (lf 1144008872681259052) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1368215) (lf 136350717116456) (lf 1368215) (lf 1368215)) (node (lf 1135028616763703452) (lf 130853695766576) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054703836) (lf 8707800059272789360708) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4362346525) (lf 963880280748900424) (lf 4362346525) (lf 4362346525)) (node (lf 8523341883) (lf 109964048269376) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971973) (lf 7674566187574735667212) (lf 59930430971973) (lf 59930430971973)) (lf 3408153))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 92369446043676) (lf 97318121824421) (lf 97318121824421)) (node (lf 893009) (lf 1153057303689166860) (lf 893009) (lf 893009)) (node (lf 1639378441399468076) (lf 7231844334202947633172) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 83418980840616371656237060) (lf 878294296917508126) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 26941189365801) (lf 125354795368476) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150809) (lf 90169885884436) (lf 14430150809) (lf 14430150809)) (node (lf 2040055) (lf 8191291205416773091360) (lf 2040055) (lf 2040055))) (node (node (lf 2214830101) (lf 900827139937992756) (lf 2214830101) (lf 2214830101)) (node (lf 12416622761) (lf 9371810775139363586092) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479582) (lf 120960238452816) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881518900173848766) (lf 8560289163674697580624) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 864779649745649816) (lf 1135023663659057236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8657575985) (lf 9298185943824139583560) (lf 8657575985) (lf 8657575985)) (node (lf 130307766132901) (lf 8560081960708442816524) (lf 130307766132901) (lf 130307766132901)) (lf 3162411))) (node (node (node (lf 10134610055) (lf 837753102903230488) (lf 10134610055) (lf 10134610055)) (node (lf 163831125229612) (lf 7822203199355556839452) (lf 163831125229612) (lf 163831125229612)) (node (lf 15034097864) (lf 1112516663121346608) (lf 15034097864) (lf 15034097864)) (node (lf 139654017663150) (lf 8560226080294565445652) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1237015) (lf 1144021518340046878) (lf 1237015) (lf 1237015)) (node (lf 434227) (lf 8264916051025648255006) (lf 434227) (lf 434227)) (node (lf 16711753881) (lf 14898937882) (lf 16711753881) (lf 16711753881)) (node (lf 9445854497302812360888) (lf 7674728330355460833316) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120956816359564) (lf 900822189384204346) (lf 120956816359564) (lf 120956816359564)) (node (lf 137451705688242) (lf 7084387492795500675124) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101321437) (lf 140753058660456) (lf 15101321437) (lf 15101321437)) (lf 141304359002305)) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027619828400288) (lf 136354743648356) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 108203214782563847118798886) (lf 8781587004781436207116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178813))) (node (node (node (lf 3154370575) (lf 1116999920173121560) (lf 3154370575) (lf 3154370575)) (node (lf 3020201997) (lf 7822257242551085383708) (lf 3020201997) (lf 3020201997)) (node (lf 14295916741) (lf 1153057309863182440) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 1071944679626637338) (lf 2056419) (lf 2056419))) (node (node (lf 31338296188949) (lf 11275427880) (lf 31338296188949) (lf 31338296188949)) (node (lf 466983) (lf 9372080983420424912926) (lf 466983) (lf 466983)) (node (lf 68725987057693) (lf 107763145932836) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 8781532981377116962864) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 954868683447631936) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362444829) (lf 136351522422836) (lf 4362444829) (lf 4362444829)) (node (lf 15101206689) (lf 7674512144379207122956) (lf 15101206689) (lf 15101206689)) (lf 3260675)) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229559387750471) (lf 16577200160) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 57731273498665) (lf 7674566188674247294990) (lf 57731273498665) (lf 57731273498665)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 9297870667660967264284) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035269) (lf 98415686139916) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425576) (lf 8781532962685419290638) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 5570207763) (lf 5570207763)) (node (lf 105015240155279) (lf 116558702215196) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419007622332438) (lf 96766553096206) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114389) (lf 8707601881097975398432) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 900815592314437678) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 6862999537914772619308) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 120959433146436) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634747966) (lf 8707854102468317904964) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293657) (lf 13422911560) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 9371954901322555981888) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 8707583855704349605900) (lf 59930162274341) (lf 59930162274341)) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289445) (lf 6641602571436743295004) (lf 128104984289445) (lf 128104984289445)) (node (lf 565261) (lf 1153057303823384590) (lf 565261) (lf 565261)) (node (lf 130307833233580) (lf 7231862348601457147924) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136283283) (lf 878304192522305566) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362477613) (lf 126454307012636) (lf 4362477613) (lf 4362477613)) (node (lf 16711868617) (lf 114359142055956) (lf 16711868617) (lf 16711868617)) (node (lf 2039929) (lf 9445669802431304302624) (lf 2039929) (lf 2039929))) (node (node (lf 6241394717) (lf 1008913530995081268) (lf 6241394717) (lf 6241394717)) (node (lf 12953526425) (lf 123156845821996) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051153) (lf 130855843250256) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841377) (lf 9445777921807710224476) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1008911880453079192) (lf 14362435670) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691323553) (lf 139651399532616) (lf 106115691323553) (lf 106115691323553)) (node (lf 134706081079493) (lf 8117450174931155845132) (lf 134706081079493) (lf 134706081079493)) (lf 3309867))) (node (node (node (lf 13356032135) (lf 900803497686532120) (lf 13356032135) (lf 13356032135)) (node (lf 401453) (lf 95667980976156) (lf 401453) (lf 401453)) (node (lf 14698602707) (lf 1112511166905303108) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 8191345242015231868948) (lf 958563) (lf 958563))) (node (node (lf 84023517438318590189256710) (lf 837761898996252712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 9371783745845017919518) (lf 1466531) (lf 1466531)) (node (lf 1117010369560772760) (lf 90170691190816) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114833147) (lf 9445615761434799013924) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165851) (lf 963872584167505978) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362559533) (lf 102266661453876) (lf 4362559533) (lf 4362559533)) (node (lf 17248821471) (lf 5903597691702104670220) (lf 17248821471) (lf 17248821471)) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 15302418532) (lf 99517145063587) (lf 99517145063587)) (node (lf 1859779) (lf 136354877866086) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 8560289126291302236172) (lf 131407277777063) (lf 131407277777063)) (lf 3326269))) (node (node (node (lf 95667109314694) (lf 878288799225069596) (lf 95667109314694) (lf 95667109314694)) (node (lf 130304007577741) (lf 9150422815860589019164) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 87970325725196) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 936845484885409818) (lf 1859763) (lf 1859763))) (node (node (lf 1261038684137005078) (lf 1144021519011135528) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 93696104730989123072213014) (lf 6862972514117985091624) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218715) (lf 122056797306916) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 8560226095687728234544) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 999903581619609742) (lf 1008911878976176192) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8389042221) (lf 105565599039546) (lf 8389042221) (lf 8389042221)) (node (lf 6913040483) (lf 792710503452590092) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 8412526040113757855906) (lf 1144052853146370172) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575462789314) (lf 16577331248) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500738633) (lf 7231862345302922264590) (lf 66527500738633) (lf 66527500738633)) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 6641584557038233780252) (lf 57727112241189) (lf 57727112241189)) (node (lf 1794243) (lf 1112496869495832588) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 8707800029585975410702) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 117658213859356) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 120955809267726) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 8781442900588476366880) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521691) (lf 1035935128356700206) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 9297969755648862617644) (lf 8120639541) (lf 8120639541)) (node (lf 1576329145255452702) (lf 130855037943876) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304358887647) (lf 9445777908613570691140) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123705863954589) (lf 1144024265844047944) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 139650862661696) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 7305649320498383061004) (lf 130307766132963) (lf 130307766132963)) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123428) (lf 7822194192156302082076) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712209) (lf 1112510064172433428) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 7674638249566820237332) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 963857191004717086) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 138548935098396) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950549) (lf 129752305074196) (lf 16711950549) (lf 16711950549)) (node (lf 13872496543863466164280) (lf 8781650066171335786528) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6241361933) (lf 12080734260) (lf 6241361933) (lf 6241361933)) (node (lf 16711622809) (lf 136350985551916) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 129757136912476) (lf 53332689952801) (lf 53332689952801)) (lf 70927023611969)) (node (node (lf 15235063971) (lf 1144031962425442390) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 139652339056726) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229124) (lf 9445615748240659480588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375413))) (node (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 6862999529118679597084) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 936857586157355078) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 9445795896623801139220) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 10671546515) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 8265042151815214858270) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853203) (lf 114359947362336) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 8781587017975575740452) (lf 17114816747) (lf 17114816747))) (node (node (lf 52228882915343) (lf 12483387450) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959857181) (lf 9298023803242437673012) (lf 3959857181) (lf 3959857181)) (node (lf 141302345490593) (lf 8117206980551277395980) (lf 141302345490593) (lf 141302345490593)) (lf 1157564759124410592)) (node (node (lf 125906229436579) (lf 15436177510) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276696404162) (lf 139654889193596) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870068535266394310) (lf 666610811921399822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522881))) (node (node (node (lf 3288457229) (lf 878296495806578716) (lf 3288457229) (lf 3288457229)) (node (lf 129754184654988) (lf 105563585773596) (lf 129754184654988) (lf 129754184654988)) (node (lf 16443416773) (lf 108861046964236) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 990899676335603738) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 900827139401121836) (lf 10805780631) (lf 10805780631)) (node (lf 1515671) (lf 7379535391378320605224) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 140748495257636) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 8707854091473201627184) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214846493) (lf 12886040640) (lf 2214846493) (lf 2214846493)) (node (lf 11658900736126495326236) (lf 123157785346106) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 15772475619) (lf 990868890009681932) (lf 15772475619) (lf 15772475619)) (lf 3260687)) (node (node (lf 8412526040113757855876) (lf 105563317338136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 13960110160) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 7231916388498450808846) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 10920940892388331929636) (lf 7895963154052764991516) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1925259) (lf 1112511163147206668) (lf 1925259) (lf 1925259)) (node (lf 16846282987) (lf 720657306387431444) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801187861) (lf 1135014318951071772) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176731410574) (lf 9150593952646429409308) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 9076798001593970114710) (lf 130851414065166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 8560172043696106668064) (lf 991351) (lf 991351))) (node (node (lf 1946378253) (lf 1135014320159031342) (lf 1946378253) (lf 1946378253)) (node (lf 3825541145) (lf 9297996777246626889772) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612375) (lf 122059079008326) (lf 140202699612375) (lf 140202699612375)) (node (lf 140203773386943) (lf 8191345275000580702288) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677893785) (lf 1026937272601968724) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 8412724213885960978504) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 7231916387398939181068) (lf 130307497681061) (lf 130307497681061)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3277185) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432255140) (lf 9150359765465805717532) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15034097864) (lf 1112503467907874848) (lf 15034097864) (lf 15034097864)) (node (lf 201219084509230) (lf 8191237155624174780436) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 7822230220957885309074) (lf 10604339230) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318457409704) (lf 9372080982320913285148) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711852185) (lf 13153894426) (lf 16711852185) (lf 16711852185)) (node (lf 16712114361) (lf 7231916400593078714404) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572181645) (lf 1135014320561684532) (lf 121506572181645) (lf 121506572181645)) (node (lf 483355) (lf 109962840309806) (lf 483355) (lf 483355)) (node (lf 70925010313249) (lf 130856782774366) (lf 70925010313249) (lf 70925010313249)) (lf 70926620958785)) (node (node (lf 55528357437477) (lf 15033983072) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231119024) (lf 136354475212896) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9003074083391570215076) (lf 8117504218126684389388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359031))) (node (node (node (lf 85771370446980) (lf 1035935126880305176) (lf 85771370446980) (lf 85771370446980)) (node (lf 3288703013) (lf 98966515908636) (lf 3288703013) (lf 3288703013)) (node (lf 12544308438262509879316) (lf 1153057308252569680) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007251) (lf 990879885126008858) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 963877533915988008) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319140) (lf 9298167906335885885470) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126021967399051474) (lf 129753110380576) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16846119099) (lf 9445795905419894161444) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014166282383) (lf 1144016569262653498) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389091357) (lf 9298167918430513791028) (lf 8389091357) (lf 8389091357)) (node (lf 141302345474257) (lf 666609712409772044) (lf 141302345474257) (lf 141302345474257)) (lf 1157564758855778496)) (node (node (lf 99517145063557) (lf 16644595832) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276495052932) (lf 12013699092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 720654007852548110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293511))) (node (node (node (lf 5436219407) (lf 878300893853155356) (lf 5436219407) (lf 5436219407)) (node (lf 3288719375) (lf 7896107269240841109532) (lf 3288719375) (lf 3288719375)) (node (lf 134705007206549) (lf 127552744914956) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 999913472794427418) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 11543863340) (lf 12416458905) (lf 12416458905)) (node (lf 1466519) (lf 123156577386536) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 120958090969136) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 9445624786226239815748) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53328528793625) (lf 1135014321366990912) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592315) (lf 126456320278586) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 1071933684510310412) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 6912598055) (lf 6641539521041959993372) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874309) (lf 16577691740) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 8191147080333092323342) (lf 136904835915977) (lf 136904835915977)) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p29578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x253c1a586db0daa26dc39889b490bb217445e809d1f61263600e800d06560cdc06080211f9221744d6809d095e12541ec898d1f9b32d465583fb19593f2600e800d06560cdc060833105e60bc47e5834d1f9a211e2558fc9108e3e847e7c6d506953f2604e8fc89f9b0bdc17982f1083a01544a7834b0db6148c295855102d13f2617982f1095e12ac7e48989128e1cdc1a586db132d3f2e19b833112d6212c257809d12c63f262f68cb49ea70bbc7a987849f8f1e2441387d49f8b1a2c3634fc39a360fec6954fc1872a1b3c483cf6b0e4923c6670808319052286450890706b6257a14fc8f1053d3efe335830c9f7b0c7c11180ef0f4620643c54fbb867e330a7dcc6cf0ce53dae20e80550042007c00a800d0a4a3dac0cc81689f6f3e9c0bd8c6f1f6b01e46454fb382ae32e27d8c055190e32cc0ab8ca29f5f1aa41cf87250e4e19ac146830c9f5b330c0908d269f57003401083db133626e4496898907a607046734fa780aa014c66b8c9500ea31e27cbc6930ec51db667e8cfb07f233e23b1c6cf0e0504b670f812d1abd045e3b18d61022e35a23b1c121022638aa35dc053194632940898c6a86770cec2ffc41308850cee3b1833b0bc2107c48c876d11ce2774322864703f61a9c36286bb0bfe17e42e685cf05862734006802107b6263c47382a500aa014c00f83951f263e5c7d381bb03e60f041658173061a0b84063821f01ee025c3d2886101d23ea63b7878c9f4f3e9c0e087a1126d3e9e67583f919cd1db63b689dc9f4b14840b84f99859a1aa436d86728edb1db43b148fb9f3223ec1fc805519260a1c69248fb80aa32441438d1691e323c40df81bd126123c647d81c111e11e8616582de85c70b2c171476d91ce07ec15285e100a6008400a800d0f42263c7d284c5096e12ac43083d907e226bc18f8f991f26032c11187a30eda1e2c04180ee9f4b263c4de843d1f330154697828719291e862f084c10bfe131c25d84af137a275c43089a3135e1a8c18f84490196088c3d087a30ee61db43f2878b091a14e407747638676239c3b189190c6e0aac7cc4fa380a6007c006827703e13e8642a88690e7a212a7ccc055191e0a1c6834f8580aa014c7c28fa1010a3e627d0c05500a6323c7cec07918e50cee7ce863706761d8a7ccc07f18d11d8e47389dd0ec6263c02a80530042005400684431f0a10f44de84b709560f641f88f9300f202146474f8580aa014c64a87a998f201dc67e47638bc213042ff8605098e12bc4de89d7139a21844d786a303fa0c7c065818d1e6e03bc40088390f090cee7ce89dd11ce0a9431b85e10676263c2ff8605098e275c4e688610d4607f418f8f370446200441c87a086771aec36282a50bc200541fb833b0bf2275c1f98f9886770fdc35d86c5051a0a4430886410b9a172419d43e58e6e25da19dc9e507ee003401083db04fa107c19d843f137a1cdc4bb82b711fe18bc7c2433b939a0fdc006802107b61a9c20f841d00aa014c00e8015098a12dc25589a3135e11541e98d0b18ea2fc464883e5061a19cc070814b00d21dd43b187a91f421b8c31686e11a2a0cec12e82469f4332fc4f086d5067e255a7cec41d00aa00840068fa307ee3e84355820f05460e441cf839d13ba25dc4f288bf0bf23e741ed89cd137a12dc25589a3135e14ac1e985131a213e8e02a829d083e007c00688e713ba263c35384c10c0a26f44e68f9d12ee0adc47f81f10c5e06fc14f4fa180aa0a7415285e1002a0fdc1f989dd13ae1b1435d8f989f3f20e43f24f9d8e7a1cdc4f089e5073e3e6e36787229f33239c0fe83f700aa014c010800d08863e641ec89a31f263e5c1f189af095612cc4de8861087a0c7c0c68bf704461e8c3b6878b01e2025c04e82e1126d3e6625284b7135e26f41f1843d1a353e1602a80531f263e5c7c2825d1a593e1602a805300f20fe47c24f979a363e5603c8c929f2731e463a83f918ed0a7e0298c7104ba33ca14ec29d06020a7a7c8c55d01f604ec0d84709836a084a16ec2cb05b91c16384865b0e093e3e16686d506913e3633385b89f170b341a145c18d2a1c1a2ddc6ab041615e42ec43c78b7619742e043c3878e0bcc1e14f8985e60c0411d4bd397262f4c3988bd49f0f04f401c805e9f0b383412e8d509f071d341ca87249f030ccc11e4f7f806e3d8a7bec1391ef502ce0598f7b80a600d402f4f79876e0ec41864f77892a0fc2030c05304e200dc0304f75865a08f47b9c301077d1f0e01a813f00bd1ece01c83da85130a2417787b3104e1f0a1f9c3cb07e53dc6029803900c13dbe1968333035d3db61358060847f081c2ee423984720bd411f4f6b81a60344292841d00513da602a806e9ecf083c2b885d89ecb0ccc7a54f6380a601823d3c82f0f4d1ebe19283c08ed31da43d74f618c2e10827afc4db0ce53d7630b862e9eb720c43d447fb8ff61ea27acc28104893d5e01982190b1a071a7aac32f0789207641a881c8fb720bc3ed4f5390721efa7a6c3a10d9e3d327a8c26d0c5d1e3e417878e8ff720c43ba479f903e1e7a3fcc7fb0ff13d3e224848c9e9b1aa428e87450e493d2e355820706193d2636d83469e8f07440f180289e8b1aa43208f43841e177a7a0cbcf0bce2c1a79fc5e517553cf610385d89e7708cc115830c9e7301341fa4f378ade171a79ac1cd03b600a2358c69f0d61) (ReplayFast.packedGroup 6 0x12344a78385116d3d2617786b70f7e398641c882084bb0a7c730825d0aba15644e48ecb917e218402a80531f6d39860c788c593c21cec4bb47a386421a7c76546e79d92088a1c1c8190f4509761c188ff072a24b44308383053e107c318895704ba068c0ce889500a622fc081805918d909764e4825d117e05ec66c86e719bd097602988c502f631bc12e8cde9c67026c08b49c980aa14740b5492d859a3d2245cc099022d0e0e43088e7031e0c841ca89c910b21aa414f869f003a003449682cb064a0f040d18551033a1c944ab89190cb60b240fd838305c202f425089eb1ea622e24f5c0cb019222da4e4c055056e0a6417a83be925b21644ab89e106b224da45cc32102e603ba14fc9bd031e1ccc4f2818f138224b414f80530d9e216445c8703028e255c34b889513030d5c49b496f813e13940818e2492a31f54412c827104924b64e9818e9173007400686cf0e061a5434b80c08dcb1a4c381429f831e107400e800d1c66140c14f813b0dca030242ac06719151b964f5832507820e541c4c9bd0e66279214fc18f0d5e38cc26686ad083a14042818053053e05043728195137a1ccc1c488fe8513019c14443899f1e014c1c482770dfa38d473043898d3e0a941d782b710c2239c4ab89e5123222fc19182c90d9e1c8c0fd838900ce032431b82888dcb3e944e989c90dca06ba14fc18f1c6610742818053028210742808503053e1c2c3998fa5133621540ca88b90a4e3ec404e892d108f1a5c71a429f883a14047c7884712a20a7c1a7896e853f107428089c90d9e0e8c14f495f81de25067d4882a908f3e3c39f829f0cb61b3c4c0895f1c6a0d544a0429f853e1bf4423897685cb0b2c17248478496007c0068e3503da21844738e351f1e3e8449b8355108e252a14fcf8f0e021a5c349824b003e00340f6829f119e0d54465429f84960a7a719c18f08ea11cc7194fa58e661cd44b74859859a21627d0c1bd126d3b6636787009c6738cc4de4ecb84461adc764c7a3103220a2719c41d0e72274c71a8e33021e14147c7893706ae255a730c053003e0034139862b03e538d6165832505c138ce44a84ff13c127ae4de89d38e7e25da3dcc7b9104527064f08739137926e60418fb4920f11d4061416f872605a20b5c16b060605ba45ec8bd026604746b6411780a6045c48349b58d523f02372c3a10dc9264e02981409187270420e832507820e541c989eb0a4e230c288817f13170cfc73049898d2e1c0a4b9c6970ec5249602981448faf1dc43eb490780a6241a096c079195d045e08b812c920f045c71248bd80a63624434ce2b0232397a42eccc918fe044c66e4789904e1e2242cc38f0685213e0298cc918fe048469a47b789f21c0a0c7c18f13b91b9602a80dd1f490cee04b80ea831f0cec0c7834b126d1606353868d133e0bd4363434b8d4e1a4419586c6831f0d2c24286a711ce0cec010801f003a005400682d310d21b1c346868f07be07cc0c784c5098203041f888bd0b02216442e898a8b0307047648847109d063e19d86a710d21b1c34789a30676239c1a586a710d21b1c33a868d0d161a3c00f82d3001a07cc2c0818f00420f7c32d89cd083a140424286a703823b2437284c713261cbc4cb8395120d1b960e0831305a6007400680c110c20b1c35280cb013a0b5c71987b70a621dcc4da4581883a1404010800d07be0c4c16982c70d4a00744cd89b9138a11240e08ec91312131c0608855013a0b5c7198e351c5e1edc37285811035063e4b9818f06ca27120c7c973004200341ef83130e7a24944e981c1031e3e8426389931d9317cc1e98eca831f0b1c065809d031e0b5c4c680ea92fb20d43c34973883a1404010800d07be0b4c00e896712de25cc4be81c109c63b241e98963098e03047d0809d1c65206e3b9881b0cad26d63f28f4e935b3e7c3c24869869621a425d84c1066e0cc44738313135a218417983131346032c35284490d12027407687850f0e1dcc3b587e50fc63d3c22f834d0a623e2c4a849ad8d4a259c4b7884b08921a2404e80cb01da1e143c387730ed61f943f18f4f0a62117a4c6c7b90f0d21a61a584850d4e239c19d8021002a0fc44c7898d002a00841f882f510d1267e2b885da90d30b4c00f800d13ae176c2b881f310d227324c6c5ed07c634823dcc8350f71261617b82f300aa05a42a88170927b1b6c39249318ee61efc177485d813a3f321a5c33b0d4e21741a586c6925720e44004925934e1cf44b3485d91ce0cec20e868d0d161a3c348885d125224ac498893d095e12ac492892d0a0217cc2718d3490bb007c348800d0d1a07cc347868b11ce0cec20e801d135e12bc25584b30a0203047d5885d117b267c4c28869838217cc678485d90ba070442c89d3013a138c658485d908e2164434884f09c617cc76c4847813a329a1a5c34b094a26ba1a5c8470696268a423c32b126d0d2e198834b12d60d3445e434b866225dc0068015066e12bc255833b11ce211c4d6809d003a0cac06082f705ea0bcc353805500420d2c33385db1eee05c44c6873d10ba1b3c4f0498d9f6222e242ec73d0e6e26d436a89ee908f211c00e800d06560cdc06082f705e601544c6817110b926d639b834d12bd0d2e17982f106960d344ab49ad866e2182423c01d001a0cac19b80c106620bcc1788fcb069a211c45ec2f305e2)) (q (ReplayFast.packedGroup 6 0xf961f289e4870b08bc7c242898d520cd436386010c0e15f4317867305f60bf43918645056a0a620c7cf8f126e255c1ab889482eb063c0ba89d3051105d60c782890e660e140ba832f0ee227923dec69f0cf63d3c35b8e610fc91dc61ca83c085130a244de438585120e144de476f8d2e0b8a1c2c18f070a274a35dcc0306190e160ba819f112a05d435d8289031e0e144da8388870b21640ba8199033e1aec07d88470512107425384b10a0611043b783851f091dbe47088d9119622944b788ce870b0ebc35d8175033e0a2420e84a70a061c1425883850d5a03ec42380f701fe063c35788830ede18ac30a884e8edf1c1420f801f001a0afc0f6862f0d261c0c333866b0b7a0c3410786128d770a244e0818e870b008400684a709620f6208bc6bb022d0a260ba818f051206841c289928ed70e6c4964385834201543b7816b095a130c25c809701620e1433d867d12510e161c2800d00420f6434f877111b2235446e88a5089203343de876b0fce208c7a7848f0d6e0fec65f814f19a51ef602987e308be13840a24771870a268c029814509c21a7c4d7844908be1f8c3b5882311061ada3b7c1a100a6151c0a2448b8ee21ef21c2c321062e232a144c89510fa05d414480fb04b90a2643e8175095a130c25c818f003a00343b783851142030c24588b308860a2245ac6a90d9e1c82144c00d00420f6400a83f100aa014c2b684e102ee0a244c38fa71f6a22aa144c00d00420f6434f80cd116a1aa436787250e420df41cd839f0c6e22dc3b988d5128e258c144890e916f1a7c46c89671296244c144c32105620b240fd82888ee7033434f80550cf6112422f87e10ee61f9424788b9117a396c1fc8e5c916b033434f88b70cf6112422f87e10fc61dcc3b587e510463d3c28988ed132e0c8471648b382961a5c20e85470ec614aa245c175031e12e426184ad001a00841ec88b30a9a22d445f851d116e122c4b58735136d22de4d4873512cd22d645288d10a3a1cd4476448b8a16005401083f1117e147424589970e6a258a245c321089219ec34f80530bea1adc41088230ee61dac3f287e3091611841fc8f931986044c66b48b380aa2722450c69f00aa22821c2c87d02ea12b426184b9031e1a7c02a83851143045c270854702d622841908655116a22cc33d85f50d6e208c41a88b708921f8c22f48a180aa045c2a3816b0caa22921c2c175065e1dbc256841d10b20f041ca83930a560e1446e88cf11da22940818513198d0e1600e800d02ea12e406182cb065e1a5c16f83c107220e4c1ca830506020f0c42c802109860f64256801507e2063c1c28559083e263c32388fb12310e16190841f0e0a1c0c13686671142191c2ef89a3123222fc4ab89af13ae19ec31c80cd0a260b241c2476f90fa05d425c841d003a003428381170186268c0c788c5031e05d408b88e7095a130c4c2876f0cf60c8434f89ef132e26dc27485f508921adc22f882313c320d43f14985831e05d407a80fd0596239c26186a9072a0c341e2867b054a07e444187a290fb05d443e8894917b03340ab8f4e9173379c1fc8de4915736146c183f91b0d21f625c800d0042130c1ec84ad002a0fc402a805310961aec2ac854702d621f408881191a9e36146c18d8b1b0e055c455487d9096015435d854702d6156425c800d0042130c1ec84ad002a0fc4029887d1ada35e46a68d731aea35c40a988ab87f222ca43ec84b024a32e2425c55d00a61efe3c3878d98f6047463647878266046466246bb812e014c45e80530f19097602986bb194631ac2ae8121196105d612e89e5031e05d43b7c72d13c105d60ba88608cab05dc32a429f89fa068c4924175831e0c8c3df829f003a00343b787871d9605d404b80bb017a03b419284a107820e4c4f54175853e1efc0c783230ede1e1c7658055108e05d407680c701921aec0b7886c82eb0a7c3df818f06461dbc3c38ecb02ea2614400c39307811e360928111025235da0bac32302ea21b4064817b01dd05d604c88ab019205d4077478782e6068c0ce80f101de025c064884710da0264455476f831e0c8c3df829f0d3e007400687870f1a1dac3b787e31056212c22b867b0d6e20042a881a3033a02f442388591172026c04e887c91733ec4651833f1159200622b801d001a3b2c05e88470cf6239c40089371106138404e84a908be11244d7480188ae200445c889490971efc14f884b1c3e38cc765c4fd124938ce00e800d017a221c423892901321aea70fc84b11ce063c12e829f13ca128425a8e1e9c5b17d435b4e1f8f1a1dbc41587850ee61f94191869f00aa220c4d786b701961944246850b0a2627260b588be9097239c14f87bf033a09740c789a30f1a1dbc41587850ee61f94191869f096a12844f588830d6e19444f289af109622fa441c5f5131d212e289848c8f7f25dc12e818f0e6a279212ec29f003a0034354825d0d9e1efc2ae854709fa13e44e48f83017a22fc716888312ce212c0ba8e1e9c5b007400680bd10c222544d1817d1c3f026c32a47bf831e0a7c12e87bf0a9a154428e8eca929f1a543814801925238cc43e47bf8d9e1aa4392837d07360e841cf88bf11ce218406483230dca1a7c4ab8919139a0b240fd85f10cf23d2232ac0551bb238b40ab8e1e870b1a7c2f581fd0d6e20843b987bf0fca200417785c70caa) (ReplayFast.packedGroup 6 0x1e623eec7f510811f363fa87cc8f83204c41f40cf903e033a3b2c81f0ec91e0e40f87dc8ecf20bc3f642ef8f820bba067c783019d00263b380088ecb1d9400441178d56045a7cdc6a91f35219619a886491b30f2446c45818bf216024cfc6ab133d3e0e3548f829ecf1aac7b3423f8d5608fa1fac3cb07e90fbe1e583ee80e701540394f3987963ce2390c6a90e410d2616683488e531aa439447238d521c8a22ac3cd08a9018e029806280bb014c02e46c78d4e1b1a393c6a90e4d0256168809485c30b2c17045db8d56176a7a1c6ab1e85177e35585de8baf1aac2eb4f3d8d563cf22ecc6ab0bb1177635585dc87e30f2c1f8457d879e15f21ebc3c907ad0f7e1e483de87bb0f241ee43db87920f6a0dcc2cf037101b602a806c80bf014c02f449f8d5a127a2dac3c90b6923861e488e081371cac04d41758e5605d23d9c3c90f653e9628b88110fe3204c3f84fa18baa084a2dac03f08f616d41ef4d8789b2361a037c0550aba3e4407d83b503522374024828b00dd3e4e145830c902b1fd440a45a98b3216a43394f87879211c41ef4f6b8e1a18fa7b2c2930c893d4e01d81f0924b014c4924f4980a63e1a765c6930e010f661e48471007e0f6240ec55f0889195e1778657103a1f020fbc231061907be0fb801103dd3ad602a8049052a01ba72ec325065e02ea6c3c4d70ce527266c3812b1391361e6c3811f1cb9398612387d98ed21e5a3e2c2ef0fb21f124b5c75d12d61d7a3c8c8310f21397e72f8123025e397272fcea5022a39f2719c32d077938b626986151eca183270fc6150c2615c42ef4e1187920f626f2c1dd0471378e1e684209baf0f2401f83da9b7336e409181351bad36e66ee811b1bc536164b889830e6625ea6bbc6d90e4935ce20984469a9f15842224d4d8182051a601c719052e191a1ccc9b502010d1e1668399068d27be4f7812b022a04bc6bb49ef93de04dc0918d6c93df362408f8e5e93d7199c30f85db0c950d16166834493cb1ba43768eb4904f0e9c1bb4803904e200a4eecfad1b7e048c6ba49d781f6051a49ec5471279274e00c81f08f87014c3e149c9822a35d24e0c78f0f8d26f608a81271c4526de38e86728eff20c43bf49b586060ef24d7c3c90a0211ec23589a28f03207c3c047f7904a1fda3f4c8270fd126a619b830c934710844cbc61f0c3a19ca038c05500e1264e3d68795021125f60f982d906191f8e4be87e28aab1554222494780a604f44a349878276140a4c2c561088126066dc80771c2125de38f852692df1c5c323496b8d161c1a4b3c42112c70f3c339495b867e0dda4a5c32f0779251e02f8063006e09d22a9c55308891f2e40987ca927b11d4281492980aa24a4005806c926f1354293492d879200e42d683da92530154492c13d00bd246635686a90a55244e35686a90a45243e2e686448d7b1af4339479590261e5247fc3b307720c3247dc2d1059e00a2476c5cd080a0fca473c4750999238601e847d07b123760ad815f061920263fa880891b300fc1ee48d588361492468c6a9073624f2392c6a90e49233e36a870091970cd411e48c5859602c419482e086870b341a148c38aba141245fc055117b0bdc179817086870e641a148ab872a0efa430c56b0889212e436806710f120de14c820f0c851dce73088368edf10747b583950a45195617b82f302d10b7e41c8836853f1a9c19a86c684bb055c083418f83460f0a0bcc1d904e504861ce8298823304847104117840e176a04dc18f02ea0a7c4bb809b096e1a5427c884a813705d40c7829f12ee0154010801d001a268c08b84e10aba15642a384fd02d6225445f81790136025c05e84c5098612b44ee83d9131e1dcc4d7409b80aa05ac45f89a300a6008400a800d0caa026c04f8861126e0ccc26184ad0ede0f641f8898f03c222ac4e6811907a6396a08bc053022e051c08b8175031e107c00e800d124a0684060870505960c9c34b82df03b20784317411782ea063c14f8977003a003444a825d022e02f406184c50d2e212e4ee87350ec6279212ec8951166063c425825c9167007400680fb01790a7e00e800d053e225445e8f8f12ae230c45981a5017a211c4c048b38e0a0cb420f801d001a0f0408b82fb01861a5c45948c3865a15741e083c307220aec48c824111fd22f627c8695053e225420f8f8f0e061c144ab866b1166260243ec39110f922ce19688b305be076431748b98aa20f0245bc3c106060402459c693065a0b2c0f082de8227389c6b281131c411ede34a87b69143165c33948838d4e0cd47e2487d84060ae414c48658d4e181c36347718d4e3f121f2c4650ce50e2607d80ba870b080c15142898cd21c0a0c7c175031e0b2c193869705be07840ec82e11f1e107c20e862f0e0a1c0423a86cf0a060e24058813b0512220c4ad88c310c90a261a5860b087e0e120c7cf8f02ea107c20e80550042007c00e818f10fa1a9c19a868b0d8e182c21f8289137a24dc4ab83e511421dc2144c3350d161a9c36386010d9e1c04144845509221c9445a88a5873e1912450c05305760e14139487d82ea220c19689dd07120e541df82bb10f9220e4de89d313b921f67c7893712ae1dc61aa88fe831f1a540c784ff0e061c1433186cf0ee2213e1c489dc8fcb0c0411a477182ea107c029833509761b1c303843f0c5e0e1413982bb137a))) (q (q (ReplayFast.packedGroup 6 0x13e434a86fe9beb14746f9c3a10e4d37be70e8def1be6161c6fa4e1da1ee16342c78e1ca1ef38342c48e0aa1eb00fc1ef4b0f86ce0db41ad8b4694672c3c5888a2f069a28ca588cb0f06a20d5c58850f384da4292483c2cb05a2241a7e0c5cd0c8a0a640258fc0961f28c45878363163130b6597843d16512c7e12c82551b352c5e6168b25162e0d3458f4c2d985a2c641ac8b10985b0d4c1b28b0e81a303540688028981b30b4606807f183530b603b808518593f6616582d11fb143968728d0c9aa336b403f8d50996b086465a50f18b2e361a860c04318ed385e06c80288f5343047ce87a89ab7385c6d48d5b00fe371270bce171de201e47014e17810a01dc70b50ef9b0e1be42398508a1db3244875c07f19f143a62398d86a1cf174c79c50e587fe0ff46854b7586e20d5c5ba4f9d80fe3e7286bc0771c11435686b90d4a0c319f483050e38bd62aba870c6ab0d52190a86fc04d07e5437601d80baa1b72dcc542810315b12d8e5e48b7b06b22d8a86cc5fb133d41be01d80bf017a0b2c83750d7a1ae2c1c2f98bc6a1af17d42f78b02a1ab2bf45d285f11755434e007800b01c10fae24f83eb09a543463868516a19f0ccc11d50cd8ace111a865c5590881432610785d8841300a447d82090619431e36886d30841413e01e904ea18b0e2c38750c38bc61a8a860cc69191e021464a50bf801600640fa50bd852e42ee0af8070a1730a0412350b7827a140a85ac67d0d6d42ce1c78344a163068c1e050af82e242b60258f68a1571b2c38750a98d2e23123ccc09d01d5056603c80ef02b21e643c250a78d8215a426650a58c2e18c2851c6cf0e49428626a8420a13f361c37a85009f0f00fc7c350798ab641e240cc0371031427646a852307421c8a84dc161035d01be09d806ea133106c31750978836140a7d8c035027e0172240c4811f61425609e9028a12703fc07b830ca1231a9c307501f8c6a18bc368901ea11f169479f508d845e422e13682c4a11316947ae508782c201b2842c6fb0ac61414841c41b0c59420601f85ad07bd41fe13e8070a0fb186c30c847b08d619ca83dc3bb058941e637d85009f0f16cc7c350778b6609b483b41c78366071a83bc3df1fc618ba806d00d132d41d62a88524a0e7058441f50718c2e191a831c69b20c541be048830ca0db11e42088e1082cb3e4c0b2806ca0d715c4339506989ba136c82a506789ba1082832c49907e124f626a813f1279418e0f387a0a09f11e48275061862e1aca3f5c7670fd5417e28285030d2a1b44339505d881620ca82dc3cb08163dda083c08d020d41661378f62a0af0a1c3fd50558b3a16bc3395053902a1de2828c471209f100c70840098f2a0022826c039103140862a3850088cb13542a385030a0a11cc23289678dea40844b3504b8d2616e27c9c06d1f263da2824c32905c1411e1cb8344852b0a5414b830c82cf05940b3830c9f270e747c9504589aa14022ccce1107b61664233504383ae00a2083c14f020d1f9e2ad8500891b011c024830c88bf1124246845f13c21f9a820c03d207f11e470840fd803207ca07ac0fd01ea0c3281ec3cb1ec140ee027830ca073124422a447f8dfa11fc2835037a01a19ca81ac5b31ea140ce2d98f3ea063080c14d502f8b4a1eca308c5cd0c2140b6138902b806e0172814c26f00c5409e23a80bea04b158c28243e78b8a0f9a811c62b0589408630d901f8c3219ca80ec0bb017a406e34e87a0a0331a6c172501783da07c42d882e09f6f06cc7db50159b0e19cc30d84209083015430b85a71081404e1e48420a023124c22a490f8c2e243a807c493201b024c22a4f538b66375a062cf5305c102fe062800f017d21064208ffea01713641a2500981fe06c27fec5b10b3e3ff2803c6f50ce540162ce85af07aa361c28390038c521082800c83f05263ad40af815b11ba3cec1da82c29fff18b46f1c6fd0dea361c6f186729ffb361c28285030dea0f927fdc3970fa13d4630b8f5087d300141f44ff98dee19ca7fbc6fb0c593fd6193869d05c13fce1378f709fe31b042b487609fdf00fc2d983de8db70e6c36d87289143168c4504fed8ae217627f5c7430e053fa6036804706193f9e23c83de9fcb092c7b84fe38c361864233c46708ee19ca7f0c49901c13f7e1d781b505453f762d3862e9fb716943174fd9806a030a7ebc03704d601727eac7170a453f4e36f834681af035c06d80288ff701a43fd82449fa304f403146998d32120a7e7c1b30489072e2e683ee814b00bc0e580a50afe115c1ef4fcd894e0fc27e5c49507dd3f26005806c9f8b00e402f4fc188160fca420c1b710813ede14382449f6b06d40144fb188de19ca7d6c3bb05853eae01e83de8bf31a342fc85710b713e9e046810a9edb17141f44f4f87d218f43efc8150fbd3cfe01e847d07bd3cde1498f6893d7101447040f981e603e418648418b3617242be483f852601c241cc04b00e520d62e78212906717341f94831809601b2417c66313d5207e2b284449033014c7b646a38d463cda2e3c6a30b8d1236352848c90271a947a746b58d3e1ad235cc69f0d711ace34f86b28d6f1a7c35b448f8d4a123a388c6a10e211c3e350870e8ffb178c79f42d7858e0b5a3e8c2cd1f9d1f3e3e887ce8f631f443d8479d90621e723bdc8190ef51fd641a88328fdb20d43fe47999072) (ReplayFast.packedGroup 6 0x1c6432452358c2a184c2b885bea4671b0430943e588e60f92918c6c10c2948be38d875ea08b1524822522d867e091a915c6c10ad21d7a914c55d08ea14220d5c0fb0aba04ec28481ab22c202fa913c6c5067148960408cd6a4470f3c0db80288feb0b2c06046ef8be22a9a177c6ef0fea0bba869c20f0bb9125e24b90d2a443205431e521f8106334290ec3250619486e36284d0a433012c1f98fc3a15a083c7e149778a9613544bb4ef98c82183a77ac2d9017d3bae77a8eeb0b8a3be290bc6ad0d5214a2909c04b2425485642381f28d7b0c340fb86bd0c1d484e24a81610aa214a41fa864100e5484619f8a309f371d1c7cd520f84ee274a906c0b705c21a5c284520b87220efa904d15f017d481e1c8829a9017108c4054eaf874e3aba902c7cb06f5480e1ca8726a3f711a48fd45158246145236ec6dd069148060a78516a3ff17541fa51fd822a0cfc8dd51fb812640e28fcc13f0a0547de360860e9fab12447ea50ef88ea156c8778502a3eb1be4280474187561c343a051f38b9a0fd28f8c71d0dc147be09f85069037206c41051ed87260ef2746c58f0b0e3a32730ce61020947ae16582cf03e547a626184bd0a01479e2c389ce93ab1bb44ea51e583b244a2244c7930f020282067c33f16350116045804501ca122406751e3804607b28f0c297107147568ea8cdca3bf021c5f251dd850218fa405c42d1a591f3e3e7880a83ef08a40fb51db810e33ea8ecc5cf0e11475e1278115067e42e43ec91baa31b021c66f505fa0be10827e1c831231a42b21ffcfc307fe0fe469051d5810e340a874c50521d214228e9c28f00e20e4c160504383d6410a8e8c05713dd473e20d8630a39b01247c951cb809620c40ad8f92a3931aac356804b07e93af613685a7045e42440f782cb1d7921a609b8868a38f047c0988ca282bf0a3c0af8072a38b14bc29d8d409d7b3af4145828f1fd2470e1da823305893af67b48071057e011c0af8f3a81b70a4c8da90bd0c2e191c06d82c10cd60eec392451d8a3a14842664eb79d7a14d475b51c18d560fd28dfc62d083614028deccaf1986041c69451bb829e04228dcc41b0c6546de2498672a36b058403851b380923da28d8c013004e07b28d7c38f0fa146b634d87a0a357196c33385bc9fd323747f440db8526185c7b28f370c8e0afc160807101b60e841968f4aa3531ab406e830ca1231aac84851a78c120b128d2c3251001468e12c870d167546862e2870d17a1451634985bc8b3310442cc4b11849e4512587cb0f16212276087889ca1630c948584fdd84da3f728b8c39322e145461c39150a0db00f483650b5862e42d281cc4db2071467e08e8fa6a33b00e470848658d1a2192062c0c503dd466e1fd8f6ca3331024221519787220a828cac53121a1464e2b38812a3231a6c2db48a5914a190a810c54b0a05317e26c9054985f13548104c2798be309c03c8c2ea31f171431e518d873a0a6a8c5c5a703e146260a18fc4a30f3d5c8c2c79f0f55460e054802889df13bc21041cb892a102c0e55181809641724b1c3cd12c545fe2038442a2fb12841f841078222041a4d1c2710c651006200844289db0f2423584ed134545ee02584629baf16b46eb4fe7807a3f9a88ec5a5223945e620785a507b545de01c84711c2145d624a84caa2e710342215171833244027dac3cb009e3ed28b7c4970a491a7602989ee81e3143c07840b78d3a02dc82441a1816206828b6c6790be21ace19086b2a2d718dc387516988ea0b828a7c387229d03be06580ee906f107c02a88370539459e06e8170a2cb159c2225163897e02ea8a9c67d22a54586192915f8d2e1e828aec0b10281377e19f8ddea22719f4889515b873e1c9a8acc6cb0e21455e1cb8646a2ab1a2c3b1515392a2444a123c7a7048d3f1e7e380e8a2a31b3438842e3864e1a6c0f082e2a29f1b342888710a29b0cac170514b86561a443d05149883e2716136863093371a7405c8e34913b22744e284e91335269e1cb8f8a8343014c0a081a1028e02c420e832905c242a434e8500913b227427284e7134d227644384e31139451e198874b11550e66197819f0731451619f912b0fb242e28a1c3a70dd61d028a0c2631b6944fe0d98f588a2b0cfc895800720fd0dde1d38376890b012c41883f10296121428a492982c224a289ec32905b944ee0438ea0a273010c7b6417d820a05f41ba5137852642b289ac691118944ce12c8db493a7002c4e95131803216ec1f948178c7a1ec63d88816a25f15c42eb43778dd60dda896c7970ed20922895c33f0246042a894c32705b9449e2d8859f0ce544960cb8830a24701f464e51218c2e42846bb8420a23f169c1388f5c88831534220507f8f1e1e9c0848243029641fa88ec41108e20f5a88dc559102544662ce85af1b0e140288bc549088144562b284469eef169c31a4813880e11023ccc1611061118e1e584031eed1176231865108b90ba618a879881e3033440940e981e20ba40745113862e1ad281dc04d20754446386863a96330cfc58c510f80720f7a886c21d22173b2435b5109872605b417b83c0a20f17c43d1510587961082881c04b07e1117e28980cd08bd440619783c0a1ff1adc3f68822a1fb06fc0e0837a81fb002c07e48b7865e22da3dcc7b905ad43ee0a68104a1f300ec060802303e543de33d86b49c3b)) (q (ReplayFast.packedGroup 6 0x10b4687421b9a4e10c46964217805a259c10b83f72081085e4b3802d04361194041813318fe3cfc2e28bd917b6109c640859d0b5e085c6c38c7d252214dc642870d090e1fcc28b814f18d9121e40a911088cb020c23281328437259c0168c790cae039469585c517ee2fec1f0863708fa3cfc897821b19d610d4696859d0b5e085c6c38d2904ce41e469885390e1a18ec40788110f061fc47b685170082052c243807284373cfc2d9821a8caf31e4047865712cf3f3c0418fcf0fcf108c63a47e18b4643c23e7c0830f9710b463a421780aa085a23cc03d08f210441ee477f8dc61f9a3bec5b31fcd195e0168465882223821a0c42f2535085e26a85471226135423a91fb185e1bf44b3402d805a0d0410b846519be09bc7b8845b8846334a10bc217068200b4232865708461df43bf8fc51ee2043c125826f08b51dfe68a826f00c6043c3e58cbe8caf108c32b477d996e3fcc655465799ce3fcc679458b80163d8a2c1c02f03664a82232c4270681116e0be8cca868332bc66b8217005a33ac1a092a91f890f9e238841123390d063e78cea842f2064016c217005a31e2142c329241900b610b802d050a0cf62178d0c85df09b412c8b28850b10cc6938f87043710d46964217884600b42148c75024a07267f784710267109463d402d826600b41e887cf084600b6016813399d6333c0418c70820f135c62f40a1829e4a74083402da55600b40508285039232946378cd902660f8431b814905aa085c10d8cdc850b07240418c7b18d604a41f0863702920b5410b8c7f043717145578a5f0bba0bd416e42178b4a086c52f40a1a55600b40e4821708e2022c5ec8c6b18de2f6c02a80a118fa050423240a198fe0ff42e283e10c6e14dc1428c850e1a195c31d817b101a203c3bf87830b060282142c3e7083641e210dd14b05ca0b74193860f0cba0bd42ef4217885200b20e4c12501cf10d40734125884e3202073c08319bd00b69558c79255a00b4072cc79011f10cc693408b882201162d283d6805b34b466b8b6508e234b4657812504ce0b545ac8411005a34a426a854720f24a942808d310f5a1b8c1d49204805b32bc0928d2b0b8a099c016808b195e039c07285c505aa099c2708125005a2fd45fc81b324ba1e6c3e381c9038a05ec0c5858b042e011487e837522220cf41a082ee811734ac65782d509c22fd45fc81b324ba1df43cd80a7014207240e28685011e022c10b821b08b609243f0828512614976285925c96b30f8431b83d70b4a16bc8978d2b05ca17145ac52a59f764a925b2ccaf07c218dc1fb847107ae16942d7912f1a56171417282d516c94ab621a8c78a5573434669808318e91f3e3e792ab1f9d3c8612a8f20a557335c696826f00c63d8c01a8caf2553043c66187cb84aa05f616a808d067e4a943d587ad0f021e543e5817d01413f3e6868fa5885e31e2790c33f25491f3e21687cf177a1f0c21a8c748f9f10b46698d0d19ce32ac3e78bbd8862343a572d2851a211f3e40e90cb08263464689837b84ae049c16a86e90b120dec3e78626843b0c8410e463d8d2e0b921f4c63d101a203c7ad878307d2091240bc42908663c822dcc7d91f4d15ce2b986210cb616e232bc5370e1a3e922c1c0031ed9121e59a8ae5056e06045c843e78df6156c316912f1779092640b8fce808b0b540d9880d101e1e747ad8783008a07240e28fcf04920f9c2c585830436085c1428341090e195a953c0051ed923ce47981c111f90286017812705aa0282952c1b304914a8e08d833f036609548968fa6a5430b540e4529f80aa0a3c1044c118fb20412332c6650b79303e6088c0f061945161e784190c624514317529d8f221fbc28b4fa59f4a18ea94dc423085636fa728c1311ca10a2632f8288a53315745e152978776158c0d84e25823e04dc71252958c361c8a949d1ad22be18d2948c47520f13efe3318fbea51f1c0432e8620a51b11b404980bc95fb2eac5d485eb15f94a2e08f81371d0d4a2608f812b1cc94a1e116822706194a162a68444a5071bec2b191bea4ff0bd493f4e51826e3942940c07900ea3aa293fc2f30545495630b862ca38b471469985351a7540de03c925488ff11fc28386f5206d408626a813b204145d62a89174a4fb053c6f0527b8a92111293cc41b0a0d49de1c782c2a1a3055c8685275a4da0afc16283911ef24402939c30d24d60b0c938c3950c8d49ae146926a8feb0b443fa526f8d561a9c309526d85960b3c0f6526b85220c32934c047072647aa933c41321954996676925f8ab211128f5d09124bd25f601d91eb0032011c4be526388264452930c4130881497e0f9921d8596487292ec78f2379496e2618508a3b301248ec437b8dd20ea41bd525980f2328292bcc9524ab01d466b52538cb60b92928c4df0841426e8da828f0aa2058490b90870092426a886c3212219426e8498fe9076a426a927c079193d493634d9048980b008c07d90dc8d77301435d524b827648a2924c6a90c91491e2c7858719e1491601180110185490e09881371ca5482607d813b08ea482491452418826433291fd0a30c8d18462058610a47b09e415f52378d4e1aa43af50df8362034c0d646c38b9a1b0c86f92371e7548ee0988caea47315ac22348338fa21dac3ae45ab8b561a5c0f746c38b9a20cc30990df009e1b0c18692378522) (ReplayFast.packedGroup 6 0x2a662a78756952b304c61184851849281e13486ed148128165028a07152a144c5514a078a22143c54c4a05940e28142868a10a1af012414580729aaf369403f8d569aa347e46a8808521ad47e66cf8ee300f237da8c1c04900e545061329140a1fb1bb409a84591525436651c8a4109c628da810c32902013e3682191ac840b02d48c14201840a08027b0c03700bd3cb630f84209db711f48fc4eb988ea4082746c03712493a2645290a29cd3185c75a829318be436403886471e9a18b26f4d09324352f260ec8b2a8403080401447c983660cfc95a8375055643f43e44bbb8dae1c82150c20305412ed602a8f6096bf13f43824adf99da34d410c8cfe93cb1594409405796be015c56f86ed0dd23df401a90590f863d8c12589e5103211142a685651e5a3b6c5d3c33f23fa06cc8964b5f80ae2b7c37686e90f86207c7444adf806a41643e180571a6e1bac4fcc4450aca352a4f2c9e51d661bac40f8eba93cb207c4f2478b850e1f7a02bcb5f0f1627e402b85ff006a416440c803d1a2a2b7c2c48b8d867e39e256fc33f1cd12b5656a8b8d03022b7a56ac19103062b525afc5ff1f1620647c492768f171e2c5c14ae38cb63e324fcc5ff0f1600d482c803d10320f1c5e445758aea06e23bdcb5f069a2e32044c66d0cce137a02bcf7d103200d482c85ff00ae02241e883c70f162f22044c3d11d1a37a475c40578bfe00d482c881907a20f1c3c58f7d012e4b5c96c8ba70112015c5714089830605ec5dd84c313f1015e1528057088a10dc2a684c10952130c0b58bcd176a27e40328323019603b43bd8088a5b317fc01a90591032491c679858d1a854b5e1fb8442a5ab3e0c22252518cb6199c2df457b804e06e433686670af64942968c34d17052c0e9688b030bc62c12968c5f10bd62f12750c5f125a13a3e18082f304760b0a6f4d2d71d1e1634750478b8f8600d482c92d486f337a44c58067048e1f1c1bc477b8ef61e2a96bc5870b123a2a96ac81f0e094b4e288898a8c03180408b52779f160e5c93b4579841615e40dc52d1838233c295fc30105e608d28b4c6172025419e3238643041e176a5a8c40d08812d1e2398c2e8b330f248338598965b0a5c0394b2b864e457a563c32b22d12236165832706190db6446835506de0db4538488d911a295c1b98b50911b0d741ad8a6091170dbc1ae8b4690db222c436850f11192b165628b2b158e144c5984ac5965a2b142868ac8965b143c2888b2ca57b0d3c1b4836116a12f4e95f8bd3257a2e5a967c3c90b3a4052804c56920114afe38592bea0f300fc83c5145879245128ecc22923b148960429224a43f021490f41ab88ea06aa8f6c19523d9472e8e491caa58f152c963513f849a44fa961c59f25853db60308f6c9d7f1a2475f4bf588522fd24bbc16312ed4b361368f7698bb002462e415981920562802c3c920094b2e36b8420a59337d48ad80708a5712b429552c789aa42da962ceb5217a3fa2804c3b920111f3e13a8f708b2f165c3e752a180724a82961c1b72557174c95548ed91da002c950518f84e218ba81fc643114a35da21fc03922f100f601e903e8813102421f5139881a45da3efd1390fbe463a960d2bd17a54afe5e992bf257b1cd495e52bf8e5a2e5295ec73b17ad4aee15c832d24153dbe45e8f6ea07f103481f52b9881a4332812c6fb204948a67c8813b17fa45849144fad85263eb27f6c00b009e3fb41ed52b788c6002c828506b89b6137420d8717214a18bc32186f720d54ad619f824725671f1c1ba52b1841615e42ed52af834a44041e18391057d3afe18a809d05ad098e13182671d7d4ab618282fb203d2c3e55c8ab50e662a72519ca33161e4ab452b834f14b14ab61b0835514c529769568a5c81ab034c06a806ca55b0d541b68a68a55718642be519f894a12ec1f8512b9ed20e740364ad98df64292228cba115b214445d740d988a2036404a5027871e1b82004c00908462fc2603c04b07e52ff609d80fb204d2f7e01a813905a10026878800908522f647be8bde801310a460390f117b223ec8208f4900822fa40d9802f17fa2f8419f8008871302340d987650f2644aa004c08d0012467a168c2cb05a20e22954c40b0b9a184a167c2cf059600ec0f952a58c2e4282496c41112594a862d2840507b54a6e2ed864aa5231694316525d859a0b2c910c939241b0d344ac51df8c5616fa878d1df21e148161b28353169d410601c827120812fe623e8bf8a1fb1e7c0e250f197da43c42138be5180e018482c826f17d200d40318bdf021e09540be8be0a1e32f940418bd89edb19bc33082cf059609ac01b904d1eda16dc0fa4b4d97c22f7c19f82d5169923ee02983c9007223ea7b6c26b006e3db283cc26d20830b3c16585b303e940be16a825516252b0e19f8ac29fb310448174f6d845e49b26ebc83b0fd2123a62fc2930c2e19125fcc13f1fb129e653c835914c52fd6219842f1e012d9680f86fd0c691f3e2d19014842f00b410b4485805a4ab410b87cf0096118c2424b59880a375a242d2ad0f9e012c20183f30b86020c63e8537215a121413e92210fe5259e28284a10a0d1f3e3e792ac8caf109c9564217810631da016c02d042e195c01a905919ae1fc62138cde8caf085c637842919ad18ee21a8c6e842f00b410b87c3006a416410dc21b084e121e2128d3688cb)))) (q (q (q (ReplayFast.packedGroup 6 0x1c412581e706f2280c22f89c9031226e42288d8a88bf2e7c5cd8ad7173a2e8c342845e9407280c4e489b916522ddc19f8d6c940710f44e443798dc628141bc8a9d087a370421a8f2886f3280c540818306f133268818ec8979b231429f832921960b8447080a9016a1e8411f8bcd23f20f2c7eb8ec9239242b4025929e979b3f5c42e8a84971b39e474f8e0b171a2f3223fcb7d057d115619482e10a7e02a446287a1016e0b2c136847f0c6a426437d8503220212b422a92ac88ff167c6649101060a361c7fe84ad08fd332687786fb0ab6291635386a90ead14fe5228db322020e4419487a1199214fc30a81e7057d308e6f7835d14de290c6118a189bdf284c5168a3f184707ec6114a078e0a281c55b8db78dd61ba47874a078e0a3c4478c8a071b6d14fe4628a4522020ca41708395072236cc6f78b3322e202d43d080b70966131450285290a7e09b415f453f8e0a14fa731ca7d1512138c540453f9c2234cc29f8e9d085e362a29fcd410dd614fc5504def865223147eb87a099930ca446287a11fae3322557caaf1cc6048c7584cc9a2022164462823f166629b419f8cc89703398c6c6833f170136ce8808859065223143d0823f016e0aec0f0822f21ea3f5c5998ba9154e2a146afc3d3151d291619487a1047e0b2c1d88a45045e357c9434a4587620ca411f8a4524de357e18486ba948b0b2c7bc8a4516e70a2c8d94a4586520b8405488c502de2dcc3d080b505963de47da823f016e3f5c6af81e7056e2364918911523f229145018dcb00ce35626afcfb5036a0afc0f88b7d041a3e341e48885088648cc8fc4bcf867e2f360a68a00975336cc5c68b8184b228c25b9c3290f4223142bc4aaf825e045474245799fae27ba11fc0b706520b2c2f08579047e1a9c348834b098e131417088c507620eec7bc87510a124a1c7eb8b7313de2a1444b8a2712aa17b45574b738d3a225251aca8914ca0d7451a4b0585c2211c34d863495fb2dcc57e85e90bea2c125bfcab521c6289a4e8c6a9072a48723c6c19f020108fe11f878d0af2274415f81e71606074c0f289cd21aa2dfc4e783011bdd2dfe35585790bc20b2c90e8f7907260ebc1f688b716f702a491182050796176a1f6c3ed166b01c402849d193a21e3442c82b716fa2c0c34d88c516f617ac5bf8b3506b62aba5bdca2715f20d6c57649d18f1a27445be8b030d3623145bd4b7d87221aac107921c96f7274415b8859166e2ad41ad8b8096e72bf45e785ed160d27463c6888d13a20afa599c3af13dd27463c6823f0af2178419482cb03a6079c4e689d11552435458186ab1666255410283ed0bb6177430e9272966708fc42c8b7d108e0d7c5e6488d8652067c05881008f1b21642bc8329111a040405881e1057608fc3c6488d8af2078415d823f10b2067c3c6cb3316f60d6c553423f8af20ca43c68227047e0ebc4468b438cb217be07d82e0847f1e3415d8859057215e4113857f016e0ca408080b11fae43d411f90ad0bde130c258840716e62234354816916852dce20390ad07260e545a1c5291686282c5028a9d14da060c4c54b43939226e46378b29831205dc56d45ef968617bc5948b7306b62a125a1cb37170209045a149978c8e106c8088996847f0ca415c85e1059621bc3fe8f4b047e045c1ca861d0c8d1ff63fe8f41175121be261884b888a10523c6c78d109615fc2bc8d5f03a60adc58186ab1c4a21bc102895507da4874028839300e1389691e89de90df21bc8104d5f90de15e46af803b2041357e2bc857f03e206d44378d5f22020c1493a4d7d9afa04546c74d5f8afe0b2c7bc86ab16051e362bf90d4826304c43c68d5f024635a2098c1311c4937be2bc832903a6079458186ab243a08444aa889d00512f1e50c8a2b06ba284a44ec2e10cbe0252437c5790afe2c0c1d786ab243a083c15f81e521aa02dc87a81a510961784194844501f62f1c170865f0cba175c04a8fb4909715fc2bc85e1016e0ca4006801f00a610740d0886f03e243d413690d516061aac42582e1108e196c283869d034a0ebc1dd8445113a48745e38723109e490c6e64bc78baa1052425c6ab0342107c20e85790bc202dc19482cb05b603ec34e85030a0e1d4c88087010602199c93985d88af30ca48d6914b178e2c0c05b91610af244f4058841d0a0e0ca48d68fab139a01542f082b905764a4c6f78f9301f6015434e816910953e4e2f08f88978f02dc8b08579227a02c420e8507065246b44e6841f0f4219748a585e105962f1415c8f4b24e23cf25e2c0b110de03ec34e486f913217c4438457990de15e25d2cba5178a17a45e34f418bde2f3a2bcc3290bc208ec89e83290f4219748a591ad0bc22c0c2ed83cb21aa0fb42bc820490df0ca43d08659227a02c405480b522c2452c8d68859016e0b2c437820112aa2c0a558cab10bce28a2539ca6914de1ccc5394a3b955629ac1ae8a3a92ab082c90d486f8602006c20b84190a0e3d0415c82bb0c5a3dec7c980fb02d221bc4aa88fd06b62242437c3c90bc237bc4f7886f00ce21ea7a0cb03041e10643168f40a47b17c44744f419ef648f2581cb031e822f1a274c32905960f2c81d820489cf13a4273899ca437084410251f987fe344a786c42f1a253b2663f8dcba502326a611c21d0cee308a612cdcb085e3c322f9c5e70be62ea2611cec90d61) (ReplayFast.packedGroup 6 0x2a40b781a10986111402a820d096202dc19482cb06f208147c681cf036a3eac7bc90910829074e106858501f6068425884c30b8e1abc0dd80a90a7e1a94028823f054a216405b82cb07ba19d4104841305a615e410281d3036a206c4e88a050a5209646bc8c1f067e3de45398dd085a70adc5be860f2086015443a825908a108262c2820d016e0a9411f80510a7e06ec2e3885903421a9407d83dd0cea12c4261840b07220adc2c280a9016a14fc3528051047e0ca4169839106120824436876f1a79102e05b82a5047e014429f81bb0b8e21640d086a50b0a03ec10683dd0cea12c426186af0af208140e981b510362744502852904b2373a1eec2b90576078411780731f562e041ee8ba8841b161407d853f0d4a01440d0823f10b202dc10682bb03c208bc7d58b81175221bc025816f07bb10bc1ee420d8036006400a858501f6068425884c30b8e1abc05a80b7041a3eac4e9840b22e20e4c0b78379009211148f584148817161405b8fab01f614fc3528051034208fc42c840b13a20124108860f171a10bc1ee8d8c88170adc00d80150962130c50285291a7a102c3078955166908362c280fb034212c426180b50a7e0144194906310ba083493a89d110e201ac0b74871a42e2814600485d8652418c15f467590e6222433a867b16fa44340fe88929037284c51b821d145919d643d8873043a22222e3c53f00a206842638ab48b5b200c2e345858a7e014411f82a510b20ca4165913d05c2211c0dd86590cea1a4408083af21264a1c0fc85850b5a184e55d8a3f06ba29ba2d6d10d178d16160dd82a5056e2ad451384e7149d15e6443889910e2087443c453f833e02c40a0881922790de616591c9009616141fa40518a7e043c1bc8051047e21740d280fb050b043c142813088ff04ac08f8e5a86f33f5c0f2c05d016a44f2028c613021e0ca423f91ad0b4e15e40288fd703ca10d494541e586120c1460e8123181d0146194861308fe46b434d82e10af20de43318309015216b42d381e5021e068405b87c30a12425c38090e10776166c82184130816014454a842f025630f22cdc4170a0515e6194861308fe1a6c17091ad0b36075c29f81e5021e02dc16585791b0e0afc1c8921d041a08144b185030a0e1bcc957478da51235f22bcc3290c2611fc34d82e1235a043c07d85788c2714fc08781a1016e0ca4165822f165644f43d084c3016a1964284805d16663cea23fc1a108fe131c307447f88fe14fe0878613034a1e3429f80fb05091e367eb80fb227914fe29f8613821e1a9430989ee8d4b3f5c34ecf7b2279184e309810f034202dc92d4613821e0ca48af8fd703a60de413681e7108e1a5c15d81e5047e02dc165885d13de42442819097082e1b4c6c387010afa16164aa8f7886f3130c0d041e58342130c029841d016e043c28189ef01f6014c09841a183ca068444a81e503421074029823f016e0ca41bc841d0a06014c4f7853f81f604c21bcc1a50d3a2174283915f098a0de2273c1fb221908760fd821d064219ec885445f9372495a22ec02d19a911466348c7900fa31ba1eecd59179e35ea169c9d1243a1ab490b8c631842096456241e5847e216405b82d30cea1a5c348869b03ca44f404b80b107ba138428481a50f86114455a8a85151e2a9c55b83d308ba278441186b10e561cb488083951571115651b8a6706ba2a4a228c509034a217430a82bb08a20dcc1af8b1c88a32ce41ad8b8287bb079489e80fb08a2079489e80b1016a0b4c34d86910d2e08fc42c80b7059611541d88e2d155e0b4c34d8691016e0b2c42c823f0cb21a5c0f2913d016a02c42288455076238b47bc844707ba2a148fc84e90416111c54291f9180e372c7bd8c7e88ab440422a82bb0c2a3dec880839516662c3c6a3445587ba18d402e845488a30b4c34d80b703ca44f405a83dd01621a4434b865910b20b2c228861505763cec31a805d076211565998a071476357c51a445183ca44f40588f7b03ca08fc169869b016e44f405a83dd1a26079411f8cf105a61a6c89e86910d2e19d40d280b710b208fc05889ef095a069422891010e561d3488a845514fe2a2c5438a8314fa299454486a508921b2c35885850592206a22accc907fd11461ca83b11a8e2adc2288d5f154d1146545872d150d0796169832905b614fc16982db0cbe02541658329016e216411f82d30cb21a5c348869b05b6184c1bc8101075e487494383bb0f1a3f5c46c865b08a2117c0f282b70c6a11545878a031751115663f84351ca107960da84471fae0afc0f2802908aa309444284e71329117e2238723051a0afc0f2845e88a30b2c194885905a6196434d82db0d2e1a443c680b7047e184c1bc810103320ebc90e92870776111c005820d13a609b422f84509407395479990fd1e5d184e194878d050a14fe0d2810085a70ca417080fb05a5117e7eb82cb0d5227449438455057e079c46c8f0d184a35ec0918e6288a30de42288455243a319c6308c3902462c3a22ac2271f6a0afc8fc81e707b911467eb82cb08a2115494382bf03ce2364786445598b6109c6324451a1b635ea169c3290f4214fc22a8bcd06f212cc26282d286f308bc30a861303ce11fa169c85906521e8405b88c50a123f5c117926f21960b8427080b5012e0b4c26486c122e244043808301072a0e4426c92750a46)) (q (ReplayFast.packedGroup 6 0x5548318871147905562f0823d02f205542bb81b7018a18b413b4179954e17cc51340b581e201440bc80b482df17c45558a4d14122a34271806702dd0a9e5488abb14a21ff451484e302df0aac6fe415182a22ac4554415182a2288c2f18a2482a317ac2f88aa4816b03c410e8773015200441ee8305081602dc19480b50d3605448d640b5802208743b980f121aa2dfc2f083dd0726102c0288329016a0b8432e85db1072130c40987a8816b02d44e8805109861d5c43640b5816e102c1ee8305002202a410e877301e21a5c194915f108e01440a8817921aa2dfc2f0839313a20b2c0b780fb02aa0f0c0db86fb016a2f144e640b5816a0fb45bd41798bc23e020b7c0b708160f741828011015208743b980f10d2e0ca48af884700a2054405a85e113a20b2c5bf8fa302aa483c91141558bb2265c2ed41518bc2274416581e116fe267c2b889970bb103c602880f102a208743b9801107ba0e4c20589d102aa05bc0bc420998de489490f8e9282f301c43d4416f888e12c4931820882ab0144078886d108d05460d28753078503c610e877300220f741c989d110b202dc19482a720c605440aa80f114d628245568a8d15522a6c28886810b9d03c60aa8151043a1dcc00883dd0726274442c80b7059203c453981790f1a05bc54f42c98cf21a1454840f180a227440a8815501e21d5c1e140f1816e216402889d107ba0df41c98011043a1dcc153815108160ca483180f1076603ec684913d03b20aac5134179957e206c55085cf157505560a88329043a1dcc00883dd07262744028869105c2139c43640f1948e27f45218a5514a6293452586850a221cbc8ac85cf107629443f480f1096629220a8c329054e418c10e877300220f741c9837d081627440288859016e06941e1872b0eaa2adc0a88a4713fa29545288a4d0d0a05e450a86b310420b7c8ac8513095a29220a8c32920c62a9c1be8ab70cfe2ad45368a0b157205440bc8a2682a30b2434f81fb06421acc41082df12624564855815102aa0a0472c42a7843a1dcc008840b00a22164153857f10ba21bc31a8873147a189412c8da890e729c41208a4090df21642058011043a1dcc42e82a910dd173e39985ce90e32adc1ae8a6c90df004410e8773147921b607d83c2854f08743b9801110b20ca451d869b05c203ec19491ad03c2004410e877307ba0e4c4e8805107860a9c3aa84e78d8212cc104c52904110a9e02883c3037602dc42c8011043a1dcc22a840b0d0221741538abb1456139c52042a78e56308c51e835d054e286242eca4314a60d7451646818cf61a0455d484b85be45423b9c19f22b90876446821c89cf0a9c273421d843a1f0c3b9476f864243da10ec21d108e42a47bd421d8022102c4e880510ede0f0c0cf80b7151e0f0c0cf81a5065203ec89e82e1037600dc348869b00ba076410e8a531096292a10ec85d10962aec5158aab0be2087242ec5c714422a7c10ec2ab0439212e2718d3b0f1b1ce43978abc8edf0b2c1ee830511fe1e3405a876f00bd206e5508a0f0a222afa0d0ca6903422a823feca0d00ce29423c6c32905960f7418288ff02011dce7b0913c8edf02c40a1469d84b2374c1328da68ceb19d434e807b00fe3aa234ece15010e37aa33ace951c0201f477745cf8d621dcc8a845c7953e2a6c2f88a2085a711143d441e58ffa2e92008c5c700a206941e18753021e102c4e880b70652173c02981e5083219d402e800b00220b4a33ac0b70b8e01440d283c30ea6043c0f292790652274420585cf0cea1a720f2c329016e01444e8840b0b8e06941e187530b9e1e340f290630c5a156c3b7478d865202dc02889d10816171c0d283c30ea6173c3c681e5821e40ac0f2478d80a2171c0d283c30ab61e3433ac32920c601442e381a507861d540ec84c30ce91e3631182748b9f043c4f792790c8e1e347fb90630c61171e087840b13a2014405b85c70786173c4f78509212e1bec323878d84ee1e3412d884b10ba206c6b7812b1cb121766bf812b1ccd212e12d8115023e36046c8881b85022c323b7c76f025e048c732476f9d66045474346a58d4a3a6c08a8e768d4b04bc0918e5a8b9f043c7bd85ce8ceb435430a8aae8b9f40842e3c0fb021e0a1689e8f61050916162c28cff18f601dc64b4585826e04d46354579992e01fc693453f998601fc64444e9826e048c6b743dd865201441ee440b80a20ca41c883dd877a2d0c90e437980da0a62169c329040a0402106c199072605b2104ca051a7902a619480a9113906861ae8a3882df1cb45514051865205bc3d08659059608247bc83b10cb6161405b91ad1f5645848a581a1098612c43ab8051041a1ca411f92d5082908fe02791fe841b1614194816f0f42196432e820907620b2c7bc805122c2452c0d084c30eae1c5c258876f041a02dc8d68fab047e13a4425423f803211141fa8414841b082c27485d680a308240b7916122960684261875709620ca43d0865905963de41d8865b235a161429f86a500a208fc15280b71e7647dc2e787290ede255420c8891113619d4439862d037e09e443b42098b0a05bc8a5853f00a206848b884c3096203ec8808395161e28142948d4083a72adc3968ab8839f1ce455b416f837614fc02881a1047e0a9405b85c7098611140b783cb079219d4117841482df074c8b8858501f6) (ReplayFast.packedGroup 6 0x1aac3538afc9453002c24983f0944b1d443f446298d56004c00686290842431c26d9126944713748934a2187ca40e250ac00918b12836773827f1c1d21c65068013001a18a4865842109de150c279859f0d2621c46c384c98d4e1322506c6930c5618a42d385b3001a004c506800b0b3e1084277844510e2361c8e08414941f2cdc59d8733165d283637d82cd05e20bec2c282a5049e0efc6048be1074e2c62505c2c50f51282618085db114921c635686d310e1281e44d83da8aef176c2ee8577140b1c7c3234a0386363f1c1d648018b7a09b42db46558caa20024fec6cf0d161d0c380432389fe253a110c32301d217c404b822103760b72434c8691ac204d46c447e38daa1c1a230c5fb225d112618f86790be21ada076c44901da1f8c2304879857221e24f7c18300ce379a4f0c32d05760efa4a5c19f1295274e19682bb077927461c882b70779254617382eb075a25448b649cda0760fd24dcc68f0fd1257e00e800d017525064af86b6891b123403945198a321e32089c11311b2360c0888d7081d742d44a080ea935f0c941df40f381e600424d6c643041e191a384c5b30c5d193e95885db079e00a22cac30d250e1c2410581ec8b27185c321420d81a608320e3c5930c9e1652019c033038d265e1ac8a2e931b185c87089631b0e2ed24aac41d176901be0378cc3131a353c4aa498d825632e2037c06f010632e2037c06f12ab04dc662406f97c62f8446c8ca300f20214644806f197924c65df8bc10e762e2a496c92d20491d6e394875a925b1f8484248d9812e471a44ec46b1b0e417a2d4c6ad0d560fba083c107237115f626b84d90b520f5c23d841b1b0e172c2be801907e5173e33d850d0b9d1fd606983a11e95165e3fa8d87251a401c283441d89ae10742cb489ba0d245a244cc325065a07ca449c0131ec5224637886f712c5223695f8e328d6b1a5c1704249849a0922351c30105e608f2329c1ff0c721a8a328c679220d1936058913c891f123c41086b50c9a19446eb870e891f0b7c7cf870f0ca6123a443d2c3201e19ca02ec26f00b9221683e8ff68a3f113c28f84de90f71d2c3914879865a080c11a487582f231ca439c4db084121c6227912690df44ac14d486d881a3d4a42ed12b02d9216602785d507e513ee2e28249850209221f4c5c505020fa227ac4fb09ea13fc4d744ed88f613b241cc44508860a4c8568e6890370a4c8ec822f1e6e01c4161800b003249a2409cf69008e0afc8e992868ffb289c1588a768ff3250488947f78e86428a3f4c3310d8d1e361ca8d7685d33afc4c682e88ee7137429146bb89f615b234fc747077d1a76348914c81bf037c70b40ed819603b2342c0cb0892027424789ad01d91a065dd88b50c6119be81685b31fde41f427f89a28c67178431b872b0e1a22d45d78bd10bd217b45ea829f161516162f982ff17e1131e316826d0b790bfe319800917ee17fc5f6866f0cc217cc17f84c70b790bfe17882fd17da0bfc11d84c79032131a17fc63300122fdc17882fd05fe0bec35d866f0b0918ce2f98bed0cde198417e82fb05e20bfc3118633098e20642df868104761aec2c2d17f0bb62c0c2c284c108891a062ff863397ee10d45ec8bed1eda2fa42c78bed21e23db42f9866f0cc2188c2df8bdf059a0b2c5a645858cc20bc42c246138b8a09222e3c5c717ed17ce2e3917317ed17be20684468b8f109c0044585a22a1b1a2a2c19d00d9150e311850f80122fda273c54b02c224da263c42f17b112b6386853915c11146496827488172fb45fb808517b10fb613f8c2a81e3191439140b581e202d20e7ca9d039e2ad21eec6e112c50df61e486310b7d0ca60fe822285c70e5439242c988be1142153c6d91ebd0a166b88daf023a359210ec085190903c60788c3b010a30fa100d1f907fe43920efc0871b5905560aa8cfe834306640364179a43e489467e416f989a021460b415599b2020463d40f18102020c62240b7883a105c01440b5982630540438c1a81530c248e640519ad2390c0428e3880230ca405b885900a2004418083bd034a06640cf80b50406081c8c180f101f644f417082e3045207640ef869100ba055451d80a9160a436434e81a108aa184c27185e3156502a6028832900220c041de81a50332067c05a8203230603c407d82e3227a07640ef805d02aa02dc28480a902f20804319816e8403107c20c820082f321d443b820082df09646d282651901055605b85090b0903c6008832900a20c040aa83bc816b02d4028832900220c041de80fb00a20ca40088301077a067c0d28284816b0ca4028801106020ef40cf80b7151e0ca4028801106020ef40cf81a502de1b8c07880b5077e1cac0cc81730d022a740bc8ab509c61ac441587f90a8a10f45058a850a1e12c454b41798dc61a04395817309c62ad435887f70a8505be07880b5065201440088301077a067c0cc81a5077e216405b8ab70e8e2a3c55a8a6d14162a7455c867b0a22173a078c32900a2004418080f1077902d6194805100220c041de80b501e31a442f740b5816a0ca4028801106020ef40cf8199034a02dc0a88b7d230603c40aac0fb108d03c62e38509054e05bc51340b5865201440088301077a1a6c2f7401180a2216405b83290596274420583dd060a0044054821d0ee603c42f080b50d22452c1a58751098e))) (q (q (ReplayFast.packedGroup 6 0x2a6c178832f1bc6253c06089cf1272218c4d281c113110b9e01380132315089619f8e74843f0894173821e837f23cc0de81bf12652a7609b83c919f12a6e01380130b4e07ca526ca4d0389164687f8590952727b439889e8941b283414382811bed1f963f28a8f826e07144bc83c9074e33e23f2ca8f026e106420b83cd11d20cb43f283bf060a0bec1ca838f0dc2228431647e591d20cb454781370fca0efa0b7c16f18851f9609b8419079e008400d830505f60e441c98de300e62a4c5e487e5149e2a5e3d484450786004c01281a5031e02ec54ac131112d1f9609b832d0fc92a4e20c862f0b4e24041e4801304c52a460048c4a951f17b4546c3c91a252a2e00d8f6894cf0bd47b946bf88320f3c1e58a088bdb17842f68137079e0f241e589d9022e176c474820f12360aac67c45ed8bda1afc5458a6695070cb41df4a8183ba08da533c5e114ce17b435f8a7d0b8604dc4e789df12f20cb45418a81150f0bf411e4a83838a10641e4863113c6077439691ab046e279c180820301e1299e20c90e114cd2a0631589010d26258c95d86d514ff246c120895894fb2a0c4ef46bf8bc229f419889788bdb17840e28a810d4e0d2c5388a7d150e1afc53f85e7139e23a431585ed13c6264439e84c1137d179e2f388e895032a04545c5e313bd2a0654089de950f0cd453e4a818746178431181c507920f34357873f0e6a29ac4e789bf13ce18ac35486cf228a449c17d8009189615343924a6f8d521b3c4b14919862a24624c4c09d1c5d246604e80ec84c73d8c1318d9f04be365246bc3c907963b9c2e28ee090031a342de44c7882a235a09bc2a51232131c2c283cf0832008453381370c5e3ffc316826d100226244e785e30bce277c44188e89313299c1528585131233c2400c919098e0f3c1e585d713b104de20c81c51232131c4008631228a299c1e6912714de04da533c3cb079e175c1e48c4918a2299c62a4137923207142638801228a2a0420c86310dea04da540c02700260d2c461c86503d904de0e28919098e200448084190c621b548a283cb079e175c1e4801313be27644f389590e6a1ccc4bc89bf0482246c1c882b9236223a47b190b10bd6230c09b889690030f2c1e785d707922004315868d14d62a0415d8a69123622e4542c9df13b22a0e2f588e891733c541438e0a898f24641e484c71172344a540c4190c620adc53544c7883243841e783c907960d2c5388a7d05ea0cd435f85db12c629fc32186cf098d29fe1e783c9079a46c42de901e94fb10643b886c714f31a343164a7185e2198436348b99172170c20c86430ed63d9432289df12b217ac47482b510fa24041a78978917324641528585083243840e283cf07920f2c4ec81170bb6389417a8301135a273c53790f314a629ac8d588b91f0529be20c83cf0042378c7cb4a678b8a276248cc1c50832105c1e48a6705f20c1435386a921c231544f389df0e1a1ccc39a8c4f137e25e448c819d0781299e1e48a6714de09bc63a4989838a273c538897914f2277c39a89e70d9e1dac4c4922094f3452c345893912c629ce36a920c94e30aec8b088e9038224e2537c2a50b0a10647ee83cd0c5e18c445086d5120225641a7835512f2458449c485b93c624e41ac836512b225e41c7885a94d7278c4ef873b12f129a600d82b71ed1294e52989be94cf17fc1e48a5d88523432529c9e30e72277a526c9e70e6a277a525c92f0e6e250a449c9e70e62278a42dc331078104de1e48137023e39da295c4170a56149a0e2c3c91a3210bc0e28c848d63081c2ef41c5838a34c4358885b112625e44eac01320b20f0a449c85b0d62224c1378a5290b7216c35889d5078625e2523c2751ec527566a58a470792004c40c85ff00be0f1c923844524be2d7c4ea8a4a90b7216c40c8d090d622932529cd09149b0e94671485b8bfe291c0098a4d00ae017c6a383c9078e1ac467b858d085a3aec72b818b14a6193442d4a4d87920f1c68482391a8e297452688e494bb086467b4a4da48e293252ac92306b22512529c2d50b1a24ca0e2c013038a342482c83c91a3210b46a5417f915e254c0bf884894a31aac18283090d520a643254a4f8832169c8c741c58d62021c6714007800e0712358c3c90d623462526c58d1dbd292e2168f308d631ac42178c8490e3424c91347c9882e21c23cdc33f03661f2415882ad038a091e123879a9493142c24f46b18026292233dc67b0d612926492842b1a75291e1e48d189487015426e8f2c947b42f475a91b51aee022494d4a3994f20d341b28a70946b11c420183d69187165c8d548718dea230a3fec501017214122cbc5a718fd150e07d84750276165a0f5c62b0b6621c451a8a3d0076078c01b8a39058a07ac2a1856910d205243fe83411b3d07ae51c862b10e228f40f5803b006e11142b581491f1e28ca51cca3d0ea6150e31585b310e228d40f5803b006e11142a18131028e3e3c1a08dad1b6236bc2978a5d147128d621988710b6610bc68746299ca614d472745438b6628d42a185a7082a002c24a862907e91e1e35587a9215a20c410788dd033a0ce208cc787023238f251ec871147928fe25483f4947b004c0068693218e1c0a434c869025604bc0938d68946b110c51a88710b6628ee686842b1a4d28de4d6899f0c8528d62128871006e28b62148c7a9457) (ReplayFast.packedGroup 6 0x1e92089c0ed00de07141e48a4d12f6260c396897f0336044c2f3867f0231179e0378a4d0226248c4bd81c513061cb44bf87ff01da043c009802509f2030c3354113838a01bc526819b12f6260c396897f0206044a0cdc19b01d911fe076810f00de04dc0e28013004a1dac3ff862508fe1b542f38e1d0186152c4ef47ff8ffe361223fca930e761cd44f8419b821e1812089c06f038a0b2c34b8a6f13061ccc4b880ed0792044a081c1370bce03b403781c50e0a0b2c34b8a6f004a043c009883513062514399897109f202f44b8810f1ef60f24081847f1b0604546b841038792066c08188b0906b0b2c34b8a6f0e6a0d444b047a5818611d433fc0ed021e004c01280c30d2a01bc09b81c50dfe12e436787ff0f4a25c2335c1c500de03b408783c9002619ac4c1873312e213e44b4809f0aba389c095805f1ac919ae1ab876b1289152e0e283c9079a1cfc39a854b0d2a120c27c89be8a9704dc38280ed021e071420b83c90a0619ac1d4836306a2389c4a189210a962342335c66b0ed60d44490809f129919ae4d5809f1285179e34b88ce81db03b441a43c5879e0f248c840ed8c4a179c44b8137038a03b427e89fd0fd903b6312885b0c4a19ac2f38897026e105c1e486910d3a44d456380970ffa47bc25583c51202079c4f189cf10c626944d8867f063603b242dc7e513c521560138013118607d2335c66b229620d633586250bce225c0378137038a29ac0e284fd0d2e3b643ff466b80de07143358a6b0cd618942f38897038a13f4411c9bf0e7e277a3ffc7ff13961cd44e147ff8e7e1cdc4f647ed93ce1cdc4df466b8fda1a2c44b85e709fa189409b81c50ffe19ac38047ff8d161a9c4b189fd0daa292c1a689530e6e25823f6c9e30c4a1f961b289388f4b1ccc4c1462580de25e22dfc06f05af29ac0e2417f8d3616fa037c17f05ae1574037817f05ae068c09b81c507921c146db889e80df05fc16b81a30026017c1e4806f023e31d2081c10300df01bc6b8454593be279c39689e285af071431282d70a8a179c3d289bf13ce13fc39789e28bcf04dc0e283c90bcd1e960bf8625032a105c16b85450a4e067c1e4813b0d3a26fc4608863134a24e44f3809d0a2238fa16bc17f0c4a067c0ca817305ae178409b81c514a61c1409d84ff108e03ae460886313be269449c80c9062e0274075454582fe18940ca8137038a105c1e489fd0a8a480c4f185251b6e1294280454582fe451c1528585026e27f419883950c4a067c0ca82d7038a105c1e48655094a14042a246558d52105c013801b004a14940708faf061a3cec41a46258caa05fc09b81c5002600944df87a50176030c31284bf0d2a1c0436787e48f4b195404b817f02e60b5c2f08013004a0c94079901d0352218c0dd8393077e0a9411788e9043e1e947d480e88fcb279c3e4c73313bd195620b8655026e1c1428186950e021b54423889712720d5c4ac4655838a294c34e889713c60dc449c4625838a004c01280bb0186069425f8a5282ff04dc1e480130c4a0f0c0bf865510321f248a5885a8f93004c32a805f02fe278c0e28a5313be1cb44f383950ed642c43d0c95906b224e232ac3c314d2089416b417f878629a416b817f044b17fc164417f826e1c141e182b7123629a415d81c50026017c3e18b5f24ee19544df8445116e23040bf854110a905fe1e48e99044a05fa39cc4190d7f0e4493846b787923452343c2b71ec60b22302c01300bd17b67b482c8822704642ae81128973004c01280bb0972030a245c4450982110a10ac3c3038a004c02f8925031e1c1410a42d78d6e181434382b7123629a415d83cf07920f2c2f682d70bae22e424589d88d6f18143438a69056e0aec09b81c5079e0f241e58a8d09161adc4ec89e30bae1ba46db82d71b6a38346a780791e0d1ade20c83cf0796122c4ec85d70c8e1b3c4fe87010d260a12343c1370792004c312cf63078a2402302c13707920f0c2f683cf0796299c2ed89d9038a18144f187051a9e354454592bb0916344a302c3c90dd236dc7728db51a9e021478345ed826e07141e48013124a179e38285459b6e278a245c5e714fa273c34687e885af10641e783cb0d7e191416b83c0878b096c8994269a282367c1348ee485cf273c31289e2850b38944e7411982320a1216bc2f50bb504de2f683c9026e344a10ac21505ae272c39689c685af1ccc39c89f0842b27a44f6872f1385071e00d8544826f2a3c09b862308320f240e3862d042a0cc430282d705f62a4486683c485af10640e3862d0b46085454786a7026e258c131c3310832105c8a39027077d085620c81c70c5a168c2d38a8f153a04dc1e6826305ce085416b88a0842b071452983c30f42069410a42e787922fc216bc41907920c1418490e118aa0a6c140891a84c72a3c09b82f905e20cbc1928963042b07145298013004a0f0c0c780bb00be1f2454a41c78fca085409b83c90026071c17382631201071e547813708320f240e38331228e482c5458647141a246a0e3c137151e299c3f282150c5642442f6862308320f3c01083cb0c1e23cc2ef90710722482c4d782f1061e0cbc6f18939139e0f241e681c10d0e071c3ff87ed0916208c16b80970d6e269434a84828d6f027435b886691e71f9410a862b21222a3c09b8419079e0f240098021004a0e5436789af077e)) (q (ReplayFast.packedGroup 6 0x4c4a5805e8bcb18e4862447f88fe062c0c6897088ff21340c8885687ff21bc14e43c79ed244ac818436f89c615e2089c213022627c21a3c3cb07ee110c1ff40f187960f3c34380f10bc2045c4f189d904260dbc4ef83c5139e17941a343c588320f3c1e4869f0d1a0774347436f93c6084c1e583cf0d0e03c42f0811713b217a41a3c22b13210b9e100899084570f241e586fe826f0d1c46040f193c603c409b822505ce1a1c15d821306de25e209bc68705ce08bc20c80f10c5a006c1e2813705760ae47b485ff05920eec1098b1f120904de11582e701e20f1c30689790d8204da1e3c3c50d0e0b9c20c80f10c5a182c53581c50ec2207c2b48cdf1902020c696422b878a1a1c173822b079e006c1e584bf0bbe180c5358f37088607147f882c8878b278c34380131ec60aec4bc868705ce004c7b182bb04260dbe1a986c108fe1d62173c41901e218b46a1868705ce03c44f189cf056a246c1e583cf022e1064322801b1ed20f2445c82bb12f2491c0ec87e485cf03c420c862d1a860896173890081e31a1c20c83cf07920f2c112872b026e084c089897f13e20aec15c83950c6203c408b85b70c8a196c39140f188320f2411785fd24a203c2112c9e3038a106411283c70c6224041e2836f127108964f181c50d0e004c00d82330fda1ca47b482251ec60aec83187f58fca25e2394c68708320ad43188728878f207c34383c90026006c0ee82bb056a0f1c34f87611ed241642b48ec88e53004c34382b51ec60ae41e4822f0c0e1fb492887590ec208941cf854f05261ca23f6c3bb1fe11e9631b90aa85db0c7c17681fb122a24740c689408dcf0a942c2801b05923da4036828b2352050447381448d0f278c37088e90dce084c36086870eae0a9410986c10bc21e92343c2130e9a17fc36083bb0bc20a941e783cb0d0e277c33b87a303f207f42ef89d88d0f1064009801b1e6e1a1c32347a5879e0f2c4ef86770f4607ec0fe83e312351e3e1b2835312411cf60c580cb1f791b9e4f182130dc20b0c47485e10e560a941e783cb0e7a1d647a2897913be276418c86770d6607f4373473d93c6084c36086e08e5f207c10944c7903e0f241e58201098d1bfe40f84148dc3278c109881f07920f2c100841513211a7e1e783c910011a3e31885b68cff106c84e4545a0f215121b5c39506d50cce19987f48cdf0f34439466b872a1a7a32ad0410cdd0a9e35482a686d30da4445462587464b02281c5510a0518160ca91a48c031d4c5af45ed8d16289228cc74d0a31179e1ca8f9a8b7f0bfc62042138dc6084a0bec11102f914563c7851482b3020c0ac454b809225f22a2c03f20ed141e9378e1e890b05cc24244bf879e0f2c30042138226279c0cd8213072a0f0408989e703360c9449c835908ff1dac4ac43e39e8a27620e1c185194906fe0df88e5119a070c46443739ec617b216bc1fb03fa245a109c13712f20b5c0898417042612dc0d185070346009400981a5017a017c098869d114621fc3b583591101084e16b811304260bec1ca838f06d6258434883591285084e10982d706620efa13cc3c9079a1a3c2414213838a004c1098605027a41641f142138226279c03782a505fe0ebc16b83310d4e12fc43d87270cb61fa42818f3b1f7e0dcc2a28331038a105c013801300360f2c15b82790426160423f81f28a8b1064013801b079618c431682b70b02084a281c41702ba45ba25fc2d708320f2c25f82b70c8a160431682d70796106425f82b70c8a160401382bb0662105c009827903e61a4417087fd0a0512fe16b833106e712fc1b9450387c6071225fc4190c620b5c0e2841710aa1a4423fc2e10ffa0f8e37586e91a6d0dce03782a505fe0ebc16b83310226105c8a583e306e6067c0ca847f0d1e12943f485250caa480a23fc4170026009423f437382260b5c8a583e30ed60dca23fc0c10a02051a1f1c90906de250a16bc1c505ae294c0d18545112e1dac1af895886e70dcc43b835f11e90dce1b9835d110108d60ec823487bb159c3d44113838a1c2c089854486d7106420b8305071e0f72089c70b038a066c1f1836b096e0b2c089436b838a0f8c25b89a500de0f2c49c84ab098213144d8899110c6040c18a858106d627621f1c9e30e5e26fa1b5c3e30d09044e3538419082e004c01284c50d22258c370838f2162044a0cdc979026f278c0e2819b026e12dc1b5806f06c7040c1b1436b838a0f3c1e6868d11263e641a9895886c713044c84137838a0e8c535411980de2194081c9cf07a62692076c9a5013e24e204cc7ed12f101be03780ed021e0f24009805f0132236408d8d708133388408f8d6480df01bc08180ed021e004c012836280df04dc037870502061a44076810f082e004c012869d158e02f4262850280df071404c8893013201bc0e2898312fe1cbc08c897086c7458c061409980de02641b1897f020603b40878137038a0f2423f8db68133040c076810f026e105c1e480130d161b3c53786ff05960bec3fb89070a8e30c428184bf01310d8e1b58362813324e404c886288ff105c28284b70a0d0dae1b580ec86c703b423f8363127d11fe0e281190337278c39e89be8233040c076810f0026009426284b7022702f434e41038c4a03b423f810306a22572081c625022616fc081854b05961a5c537410381da043c00980250206) (q (ReplayFast.packedGroup 6 0xc940fc82cb03fe03c41e783cb07860ef4180836b0e721a6c34885df0c1e09ea0fcc1ff11d2278c0ff82350556246c1c88f8b12b207e41af889683f3278c10981ff046a03c40df8325077a218420b801b133647b40d189a500da14041b789be837f07fc0788419003606fc11a89e312720d6411182ab12b207e448d422383fe23a20fcc38f0ed60d0c0368379135a0a720dfc1ff11d208944ef82e7037e1b842f08225079e0f2c19085e5038a278c34386b3104220a416f83830652088c0fd81fd098607e43a683e305d907e60fc81bf0dc208940ff80f108320bac2fd864306660b5a261c3cf07961d6435b85fb1e8a2442194c2e713c6182419484c30cf91ade4ba83651269130e37085e1064208940df82e70bca278c34386b310520e0c11183290c12208416f81c503fe1d3426182eb85d607e41e589990f4a141a33ec4c30e450ca637085e1044a06fc17385e513c61a1c359882907060c8442885fb0652217a304c6e1044a06fc17385e513c61a1c0e287610eae1aa41ca8863088a1784359882907060c8407883c90b7e0cbc2f4822303f20c3406a87a88bcb17843958213127e265433e85fb13b607f43d145ad834a3d52173c0f107920f2c1fb84430ed906fe0ff80f10832009c009862d03e606fa13dc1ff01e208ac57e8d0284c70f3c1e485ac844b0f3c1e482250d1a0b9c13d82630b5b16f403085b684c703c4112868d0d4e0f3c1e683c905ce098a1cfc50519f90b9e0ff80f1046a451c0898755088a1b041e483cb04560b9a13dc2250d1a1a9c07883cf07920f342df8673073e46ac2db81bb04f50e7e07882250d1a1a9c1e783cd0792098e2df86730d82098c0cd427b891603c41e4801b079609ec20a8201132a249c3d4835900da0d0c4a4427b83fe03c454d8ce4844b07fc0788419004e004c31681f3073e06fe2d6827b044a06fc76245ad83fe009c00981f3083218b40788a46873f07fc013801303e6106431680f1046a451c0898755088a09d41cf44e39a5a0ffe03f8c9c873f07fc013801303e610643168f63044a06fc76a80851b350df620c80130042006c01283cb135a193c321423591d20ac44bc41ff81e207fc10189e3046a0df41c8801b12720d644ac834306f109e608b827886fb08d43fa89e28667006c1ff4235866607fc10180f1064e08d41be417f879e0f240bf437d88320f3c11281e10d360df2199c0f113c61064271862d066616b430481ff04261d641cf86310a6e0f3481887130bc9182616582cd0c1117964508de489c7138c2d689e304260cd419387590ed61822271c4e909c607fc10180f104ea1792304c78f14a917960098f630b0d16b6271887903fd161e1e485ad1ab5138e20c84e303ba18c4274880b0d6d138e4f182130b0e14dc20c862d09d207fc07884e28a6f1a9c354875889c7080c271802700263d8c0fa8d5b064e14da2c3c4190c5a13a40ff820301e20f241968587232e16b64058c530a6d161e19684190c5a13a40ff820301e2438443e853798ba0f2400d806d10162374772913b1e0d13a639789e289c707643fa43ed93be09e64ec85e3139d07fe4f1827913ce09e420c8647097e0fb419984e3055a18b4089872b01e20f24365891b13b2273c0ff86390bca15bc7738efb1076161c2d644e38832044c323875513ce246c222801b1ed203c44ec863909c50fb613c81130832191c25f875907da278c4f3872b12361b2c4ec81ff0c72179441d880313be430c4e743ed93c609e43ab80f107da0bec1b5838f0d361e821f6c32d0ad20ef21e2ce051d2e01d46d543338c0e0f1213cc279072a066c38d871907360e8400d8f6901e20ccc1f6890d123e0d4c48543ed8792108c5064333855a006c7b4881f1cde3bcc6fd8eed02ae1bfc454427981e210644f1821304f21d343a584e90c8a1c5c10383cf0796176c3018505088a006c7b4891b192a019c460869f00ce230410383cf0796176c3018505088a0f241f6833309a10fb61f685be8a0b26fc21e899089d3278c10982790e9a13a4282891b088a006c7b480f1137e138c1408287002637fc29785371bfa322c49287a88a0b111400d8f6901e2246c37f84e289d3278c10982790e9a1aa438a891b097e1114196801b1ed203c427187290c1201fc0338079118203c420b801323da017c44b850509d2355a304c9bf01e20cb422289d90e5210f44c8801b1ed2106420b83cf0792004c1e683cb050216fc6fc8df70b8a3804304862d139e380c2c78ded04521af43d4805f23da45ba394c01b1ed21bfe14382811bf5138e00986ff1de6386403d807700ce3ab46e384e311811bfe1e480130dfe38147078087010a322c6ae89250856386a37fc01300fe01f403380791d2e23046d584e3832a017a25fc3cf07961ac213cc2ad04f2278c10980f1103e334467e801b1ed20fe603e8c8e855b246c156897884f3278c109856901e2006c7b489e30426218437f841907961d8425f864519f6084c3b084bf13b22184078841907f20f1431682790b8a235c8f38efa84f3004c1e58e0100f2369c4928f7d1dd609e44d284e3137d0fe61e480130c161ea48768f631efa0fe48f28723924e0d944b246ff842610646fd86ff0ec212fc3228ef3050e246a37fc56904251a3e17b868e862f0c5c3dc91128d3f0f341e580dd093d1a3e183823c8d0f1a0c33b893a8bd3) (ReplayFast.packedGroup 6 0x1bc17f80f101da1a5453783cf079a1a9c25d84a50ce61dcc0ac89b10a0a1434694415980261114033805f111e14140ac4165854a01bc17f80f101da1a5453789e682b331e408f8cc282831a2c537409d80de019c00880f108320f241e689a509f21a5424184b5097226448b083471fba1c12033c0f100ce05040ff809d137d050604e80f10ea626fa09bc06d0591040636a8136813b03c4033809d0022051427f89a4819329a416440b3860a0bec4488276813b019c07880110192025c3e180ed016646bc080809d13cd0406296844510c625640c680e919ae33643c2853b0a5e212a064c0f1019203b600889a4813b1d1c04e406781e200440338f7d134a032634a805080cf068c4df81a3088a0654008841700ce1c2c29389a50192071439988c113be144425d85051a51032600d806d088a0eec3d44067802203c403382cb13361a5c53789aa80cf03c40ca819f02e60044064872b0e8e1d444a180670ff227b2064c0f1002202764d289e70d9e0c8a033c9ab118e21ac34a805101920c5419d405187920f3427f8482802303c403381c300a20b2c34b884714de0044854809d1efa065420b8527137e11144f3886311820c7c288838d18fa0564694409d8022014416580f10d2e29bc1929161108e070c20b8013013a3d8c3e1881904e247b43f18527118225644df89e703064b4a04ec01b00a203c400890a9064a070c4df844510c60b240c6806d2256082430287510dcd00460788051108e070c22b8013004a017c05e801101e6035422282c880a3004c22b8025013a030c0e1859b00be019c078801b112e03b44df8445031213940fc8d691c8601447158c35186e01e431483b502ca377204ec06701e2004c112821f0e561d1c3a881f91272279c4ef82c706260274350876f10c620b4197819f02823d8c4e8891b03f60e2c3e280c70201050604e8863033e050210fc1c5044a070c009801b127226fc222821f10c6063404e8caf194a08ac0ca8c6b00da01e4643422b995e329429d8925196108960788067012e08940fcc3cf07921cac3a8893913be1a2418b81bb037a07040fc89ce844b004c01284570182087e0cf832f22e20f041ca852b072a0e44180801b00da070c1e783cb1236230439c89e7137e11140c185df04563adc4f741c381e21d4c0e181a303ff13f430089d50289070e22b80f1002600940e1884703fe02f418180108387004c02f8457004a030c10f8013004a030c0e1855d1529070e00980250186225c43180ed0385087e0788753034a22da0dec939037a240210acebf0f760e0c10f41ff908e1d4c009802521621ebc0d280bc83f31a4c8ef40eb879e0f3454282850d5602d43498fb8816b0f3c1e5837d0bad019e0788419079e004c00d83cb016a1cac03788e9065a019c39c80eb054a0aec15c8f3705fe3d8c32386451e96428c08b86030886140c16440eb8e722a0a033c0f10bce12fc0fc81ff123608dc39580eb03f21abc07885e70026019c7b1821513c209c495f4067803609f47b480f10e5610641e7802100ce24045e489e104ee0c1417d8de3152d019e1548e051b560f148d7806700b209044578195110107e607882bb057224048d78a7e81d703c400981f905763d8c07591af0572246c25f85e7044a08de4f3822b8c722762075c06f1206220c305860701d50896110822f0bda09044ae422184b209546ce41ff872240c20fcc0f1065a004c00d920b077e0f0c7b489df1106122c95f87a9124a293c38240eb91fa0f4c47b40b5816a03ac474419b8336144445340eb81e207143a987510e8e106419681f901d6081c25f86030e72191c1de801b053201b484381990d3e1342075c1c503f20cb42f080f10ea611143a88457002607fc0b983b304421ea402f8f630bd247b45e480ea8443006c036908703321a7c85341ff81e207143a384190c8607e411081fe8447224413a422180360f1a0ffc0f1038a1d1c0fc832d0bc21d4c222875108ae105c00983cd07960b2402f8f6323da274c5e4888d0a4e0c0c1c781bb03ba127c2668399012e07fc4f389df12b2173c4d841ff9376270c4978679062d07e60788753088a004c00d83bb057607e205ac0f1038a1d4c2228013003602d41dd83b111d2274c0fcc2b906e502d607881c50ea61d443a380b507720ecc26383cb079e0df42eb8445038a0f240fc83ed03fe2a1c4f389df13b2273c33d88211256194c48d82a104063fa44058c5083ff03c431181ff142a22420ffc309188e316c11b808500c230820fcc0f1079e0f2434985b704c6102c44881f9181a30a460a8079188907e600d90311ed102d61e583cf01e21d1c1be85d70ea611143a883c9079a07e454283ed065a1a4c2db82630b7a1bc405a912705f60ef20fcc0f10ea6111400d867522560ef419684c68337142c286869f11bd044e0438cd281e313a4089819b03f203c40ff87610d8208ac1cf421387f233420ffc1130336156c0fc80f1079233e40dfc42b19fd05fe0f3817e822706fc19281f901e20f3c1e682130226278c173899104561b042b4875703fe1a6c8318f9912020d744ac41ff83fe06fc10980f1064a044c43081f911d20b9c4c8822b0bc21cac4f183cb0d82277c33b86b310563ea441483830ad21d5c1d98173079e006c4e7860f1e8a3da448d87a903f617a41108862822722ac0894213837e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd44ef84b7098a12ac26088631362264408181190b0223a44ec81fd046a1cf2013c0f100a21d3c01380b50d2e03b402f809d01320c7439580e9070201641d68067019103b62e183cf0792178453e83ed03c216f202cc7d5104a027402c809880bf02d404e80f10022017a074c05101e21d144f340b580a203c43a289e701e2014405a8011046a0a9420c8745004e170c3218141055902d605a80e912710326064895881d302741c08099063a03c439589590192454c1d640c98302040205ac09d069a24e204cc05101e21d3c4ef402780a203c43a789df013a014407887450e560f3c1e589d913ce02d41c085e1013224e4830882105be032401382cd05fa25642ef86cd22d5009e078805112721d14355809d08320f3c1e686730d260d84480834d12b2060c7fd8647097e009a064c09d14e603c204cc0f100a21d1405a85e1013a279c1c086ab063a1cac00883cf079a0f2c16586970ce61b2436a89590d72208441682df0fae1c3c03386371e860ab2033c3ad06a2062c44b90a910c5009e013801303e61aac078801107920b0c2df822280bf08d45e480b280b30c7439586b880a3027402883a70b0a0262028c05101e20f3c1e681c50df21bcc92e8673002248dc0e24051802203c400980ed00be3d8c09b82cb0d2e42a40288bc914de11fc06481c500ce056c3f1815900b221ac4d588ef06360ac41d68a030faa025c412869d21ee27b202cc067026e0b2c078869714de004c0768f6300be03240e2815b0fc605640bf90a9002211fc5e4805910ae238c4a989bb056203a44a8865080b303c400980ed1ec6017c09b869701920714033815b0e0e1b241658a6f0fc605640bf90a9002211fc5e4805102ca0c6c0778059129a268446d844901d10596424884505620c641d687d305be453c8a888430a16143434f885281df03c400980ed1ec6017c09b869701920714033815b0e0e1b241658a6f0fc60564854801108fe2f2418d805921ee03bc15880e9140606144ae40ef819207140788137002603b47b18bc911d61b0426340e986360f341e582b1075a280c3ea87d3012e1e2416f86b50d3a03bc8a882f7149226ca033c0c901e204dc165869714de004c076805f2152004423f8f63179201444b88165109a25a44698983128a0c7c033883b104a1e2487b80e912f6061604b869c826f004409b897882ef1b3c3458fea80cf1b341c3870b229e1c4403388b082cb3e3c0784137937e03c409b872b0e6e1cfc4f3915513bd04de07881c502b604dc367870702ee4834008839b106505061018332826f07140ad8141026d056e92e8184828303c436a9220826f0714008896a81db00444bc815b01da0a942c28099038a00440c280f112d61b544ac815b01da0a942c28099038a00440c280f112d61b5409b819102b21d7c1a8834d02ca225a09bc0f1054a161404c81c500221d7c4b8895302b204dc1a6892f0d3a025c1a8888f2152280c42b4137802225c4078847f030e223c854834d125d03b60768141088a004409b89d7035d04de00d8136828303c40ad82a50b0a29bc34b8099038a00440c286cf0b82004c01280c3035a21a444b40ed81e2056c152858514de1a5c04c81c5030a1b3c2e080ed028a004c01281931a9903b6009802501862a5204cc01101e202640a080ec830b004407892371121056e0ad809c8307004407882ad1ff625620adc0110192071491b80f102b64974448417781e21a5c49c4165927242a434e8863012e280a0adc277002203240e2923701e20f2405985bf1122056c34b87e302ca24020b7c33f1cdd05961a7895882b724041b0893882b30e041bf896080a302e402840598702208441682df0fae1c441d682b100b1032600880c901db208c4bc40c98e560044078868b0ec60262059c2af12010276008897880cf142c34f896d0a1a260a02cc19b11dd0046009801b00ce017c02c801122560b4c008801300ce017c02c809d003644ac1ee409d80ce105c008838f072a0e4c179830105f60c1418180590026017c07883cd07960f0c3a980b3112211142938587093e096c47a8877158a23e40c4898a80230164009806700be0044078809d0ea60f0c1df81c7064a059406487a911121584098409d80b2004c033805f01e20f2407683bd078602741788891088a21d40bc82091016077a076c011134a0164078869501da1d1c53782f1077d03b600d815901da068400d815901da3da4078805900ce05941df84190026009405d81a90596056c5be864302de2244184829a82df01641df88610026019c02f83c9101609a413b890081db01640338165077e218407641658026009472e415987920f34078869509061114078869500b2004c033805f08320f3c010840b02b201bc1df880b05f2378a0acc40b082e0f3c1e483cd0de64094339880b02dd03b602c801300ce017c3d440c98d2a0f2400983cd004a16b427c80bb0905027617c830507790166078809d0ea611141dd801300ce017c06482a501e202743a9858507761d1c009806700be004420b80ed111e267447c869500b205940c2817710ae056445d4165879e0f34609835b0ce61b544a940ed854a03c404e85850776004c033805f01da225a0acc4a70a460832076c18901da016448040ed982622446c7825b1201027604e81c502ca03b43e489be81db059404e8445054a) (ReplayFast.packedGroup 6 0x31ec08e816688bb1cd455c4167849a059a22dc0a506fa185c870840b07ba03921becc8f02cb0df40b28c8d005e321a1b5cdf11bb60dac017845a82cb14fc6468165190d116e6f88dfb1bc205946ed4449810e0622052c0a500c2019430b8fdd0f5102961f080a500fa0624224845b02024254175445b814a01e4021845b18e231b463a813f20da31aa09fc02f027d116e21180a48893029422484231fb243aa228ce71027e0b9a224cf9d01490e2603282c8814b02941c4826f20b23d7401a85a305ca32bc67582d504aa2c521c4c389084333f403d8cd6871302940218f7d08424164080909500560e246758043195e10ac09f8e7c884302942108fd91a1910860528ceb1efa32bc0188cfd04be107616a8cfd02b6330a052c065084210746d6906d0149107620e808e87133c047638e3b071239d2210c341083b01941649229083a4474686441d80ca10bc052c0a51ae910668709000814b36646b38d55005e029220bc0550526317c75a90bd20e2267c15481f88693082c26c834917f62fdc661818701d20cfc11c82c704020fe620a8af687db054c7d943e38f1a191a1eec84103210f5610584d90552167c2d8898c87a73eac0ef8480846f0abc11b43cf8a6237221e6cfe70c2e438451b871d23f641521e5c42f1e090f268d583b0878f137c2bd845300510f164a78fee8763022426f865f0b790eb610c8c70873f024c26f439b8d9e1d1438143998e8a428a1c7c645114a0a621c6c36f1aed0e2e31680cd83be033438142c7871634aa102c27b1d5e3a4a057c1b7007601542a5922303e6081405580af058d0e2e67e821919d50e0e2bd838180520dfe229809486fb097c646437385e20bf411e926c86df0c044cf88a486d7093c6fd4363892226da1adc6e9104d0d4623e8d87201a404a1a3ca21224d0d0e38e882e86773d4c25a8fee86673ad441f83bb0ad248dc7d6822d11b90ca6233871d0ee50c8e2358fee8643108c2128dae8563186c158431f88223d4a18cc09d0c9d03de07b815d092d0c5e39f8b54851f135402a9073236a139c809828f25290c462b1831086270ec491743118b4a0a942c283bb25063fdc91b907c86170a4c0a0900085ff185c4b742ed88ce022a175c4250846343a11ac3a5049e08d2173cef700c23b0a052c043027d001e017813504be0b54003825f05aa029216fc69b221d0b5e5ff8d392002325a09fc11b011a06cc19f87650f263e9a02ec13f006a01745f780eb19f10b4e37d8a45125906ae75c81ab117a4822166c33f20fd0b1e77a906e856313740e142af89ba187c0e141918c2e04648708190855b494c39040eb80a603aa155c79102110aa630b8ff68543127c26542858c2e4384074427b874a0ea4684427980a6071a0b4c30b060a05a490b42778f623daa134c6fd168d098e64e802d1a9109060ef8236826f09bc09b4237a1c23d7c0e14235822a256a0c4c429031108ae1ea88848343010c0d0422590360b22111c1df09bd00460088a42843f00448014215802213ba06bc01101ad037e00880de81a30044068420580220812108c0111f19082e0088bb483ff004495241fd8022410a0fdc011202907e6008912083bf004486341c7802242820e2c0111e8d070e0088420837b004479a4029802200a20d6c42f19a506861438f4e833709547db419180222ed420e82732131062663780a708b600e40c440a7814e062a0c6c2870c25062e645807f19a105fe172914b0c9a11cc26940a782fe10dc0538f370016062682c87f082ff116c0bf90f117ce06240c387f08313109466c418780222ed426b84d920aa03b20c2c9930485060e36f834882ff06147b8817f19a2338466a818319ba188c2284185886e05fc311880b19a5060e12983fd07d105fe22d8f71049633446708cd519be018466784fb1fb233720b3c02f05aa1e6a0b2c2d502b7046c3cd4159802216d402a83db1c22168427a84ed113900063c0800081d3004430b8bb500a64a94074841d0b9218b47fb8e890b2505063559248826f162c79b41198c2e317c87085c901d1040e12a8582820309bc84440f18f6612d488740ef82ce1232076c471221d03ae470813f200a3cfa074c0110c2e01544aa8ffe819b197c26f40a788ba3382051c2070bfa267a000c0a70002028a064c32703c246b205ac39105ea0c9419680fd06f102ce5339196813b00441058211005102660088d7725961c92037d0d5133e2bf2033c40d2229017e03c8df880b3030c25e80ba80a31ab4264402784061912012c2f7136900868918cde803701fc649401385ea0c9c2834011802225e4078805900a2277c02f85e1004e01bc0e280110026008400d802507961cd44f38a6f05e20bf417f864f054a08d40598a8107d9017e2f083cf07961984349827901d5014602c85e1004e01bc02884c1068e264202cc027038a004407883cf079225e402f89df0e6a279c02c869314de161411a80b303ba477a02cc01112f203c40288027038a017c4ef873513ce3d3446086cf00b224e4188806f00ce26940818991095226c406687bd0a1623449064067804e01443db80f080bf009c0378051096e0d8c0788051098a218c01384b7134a1a2c3538059127201bc00883cf07920f34432823511d20bfc10a8673037606f4315925080b3009c03781c500a2004407883cb05961a5c537897913ce)) (q (ReplayFast.packedGroup 6 0x185c87081c303f21f84154426983fe007430b90e120e2191438e85d304d20c62197c1ff003e007430b90e10c5a1bf437a92ab063328843394133885204ca112c0851a05013682e804d04490bbe2318403001600545034225a0763cec36292a8830b0a943d4416d9f2a31da0a8c85d00d904761f8885909320e0a08cc06b00bd03a612a82591b2d039630b9105079218b437883c709be113c11f40a5933e192202fc05f13023ba202fc05f1aa601fc6d0405f810a017a035c61700d603a4052806102f20a9413682930b0a029e8708812814b03a403583e1014e03940bc80a5069228ea052c0e901ca01ac0bc80a707c20d2405380e500d605e47b8824b1f8a043c0748ceb036602947b4806d04fa052c6618fbb03090296053861707c2029403580e901ca05e41638cd717f62fdc7e2823900aa011c66181431f763f9c2ce889b141205b46948f8b029e2b02072c0a701d204dc7e780a501d23ad41f08c5f026e3cdc005899f0c2e029c02a901307be18b427980e4814f01ac1f08189010e029c11280e900d605e41f08189010e02945f786230012185c7e2818719fe14f40a18fe7079a32f451b8d010e1647f40a7929c814f01ac1f08189010603a475a8055014a185c62f8f37026e267c2ed800b0cba1f9c63890131fce0f7c3168c6b09e60b940a48127014d03a603580e900c20b22074c06b059203a408c842119290466052806b059203a41f0861720b209bc01a80390c5e429410084150d260b94657902f19d503a61f08189010e01f4109905900720472067c27f016b0cfc06740a785aa297a035c0a700c203a40358f871f9d01ae1be8bf501d20df417780a700c20cbc2058eb5217a04647f482f700aa02941f086171fde00fc2d98f530efa404c7ae844d0676424c08384bb147a02d4035923b028e025418c81bd02a2205a177c37d014e01843d480a507c240d4100841505dd0df6053806101d231e21b5c291075e0b02074c429014e01840748f870fcd0cbe13680da816b02d40d741079d6a42f47f48147201103a605380610265033e127812306ee48b43e340a7820e03a405390bd014a0f8411c8201082a033c7c5832f058e3eec57b432f844a3df4190842319cd0c8621182e79956056c65f4225884633e2067c0a507c21054100823904e6033c1638aeb04b2093c6d140cf819e02143f340cf84e63e2c6398259019e32f20b3cee3085e368a08cc11917f5041e07480a7217a02940838f7d04e63e2c1128239058e059c12782d79f762ba20b3c2731b463b04737826702cd089605390bd020e3e2c0748f7d014a08e413982d708d5059e19f8ae8820f03a40838f710496116c08380a7217a3e2c07480a50c4600247e2810f1e9200e411c861700aa404c1128167084a33b20b3c2e702ce109466242e7994632d4130c33f15f1089675a8055195233945f78cbd027e4b1402082f7210e0e0a083c0e9014a029c205810718f233f46758caf04c21072083c61700aa404c85e8225201609cc11c810705af021463f83ad18da0cfc638825515d1041e1398bef197a31cc083811f09ee119a112c22518e20214672422588fa09cc11c87bf028e11ac042825f142606461d68c7e82332f6c0428bee81d3029c75a80a507c2317c83984170bb6022410540a781d21ea47be811906d6010c6758caf027e14fc053411981d21ea47be837d008601fc65e8ce5027e32a2074c0e91efa08947e7822501d248a417540e9814a0f841128415054a1614074805304de42547ae90a52356046434987030b7a0eec83d866d05821a64146823b219e0bdc19a8141093e133a0a0c61720d6070a074c225032205040744191814a0f84112841504020b5c03c819085af10ec190855d174108961128ff305ae48a407242d7844a3fcc2149229026508961128141192908967f98225046b01e424642259fe631c46348ff3008631ac09f8c6c8283010c6578ceb027e330a08cc6590cc904068d5836f0e4a28da074cd55085e3822017ce3908a200bc17340a79d8238dc09f8e6e814b029c03085a7014a08940bc40a5814e018430b80a51d7a438420583dd063e0bac30b80a7014a43840308ebd08160f746938061086631e2052c0a700c202943d490350469029e0538119020204dc05280e9023b108c64840e9814e046409b80e88233047405382a50b0a0f8416482931e6e3ad408c814100e241c400b800b0082011c1d0830d1e760b0c192832f05ae06240418c71028a31b405d813f18d50b5e16482a50b0a0464072411d814e0a942c280a50c2e18dc20c811d0202425416b842b19210476053811d0c2e0a942c28419014a12362148c68846b31a40c8c42f1921047630b80a7054a161420c80e9814a3252053c11d02f202941f0862303220024053808717de323c0748209884a33fa0c8ccfd023a05e40528c95049e0f8430b8cd719d6330c1a4811503660cfc693907f0f8e08d43719291085634320bcc179041221d40438c78823b04747be87a908160644139908908ff0bac5fa8c7888fb32a40428c6a823b02941be811d08fe11f2245c42b19f1120e67684818856339a0adc25f05aa00bc0ad447f8c2e4384311800901d23f64175447d99fa093c22dccaf083b33ac017841c823b02941be861721c2102c1ee845b023a11ae2148c7288cf09649088cbc823b02146388c6b18da) (ReplayFast.packedGroup 6 0x91c0e881e3250e4aec063907121460b8c8a4866901a21a641b68455145e0ba44fa424784da084c11ac1eb0dca077c00f81ec84270db452089971461055e001805b226e185c87082a50b0a0eec1098157250d084e1368a0a8413000c30b90e104da0dac102c03b054a161407a80bb00b2216407c41f99ea2000a0e2c7170aae1d7a0dcc49d02ba41d20c3c6971c6a1ad41168a0a82af0eec2b490de82732f0c5df8735171504de92c8c84826b0a44838871912e5048e51386ef156903d601d80170046024494381ed05b20c349358fa081c300ec7da830d2076126407a80e0823f490c6b581351b99023e0478b1706d22d5c1aa8b70823b09b417980330d6a04260f0863481d708b481d81c481ab09b42d881e11c6a0b12019c2910065023e1d192bd162d016e89b82c8806741c41ca82bc803746a481d83f08007006c0358d1b0006014c30b8033009a016c2e68593114a023c0fc405b8036000c019804d058e08e402981ff207a330c6948cfd00b632540ab81831f762b0413f8aef02420e748b3823e80b7006c67580030066013467e825f19860b1c11c805303fe40f40c18fbb15d2016c50c81150236335c7be8cae819f2fe4075405b827a012c029805b1d6a01b40a880d701ba439c0dc404d854a16140674033800600cc0268208811f0bf47e0404d8066173430b88a521c20a942c2804c8067006c0478d2719d6000c029903d006608e41638cfd04be330c091845b192a060c7dd8a1902721082019c0331fe6000a019c01b011e32546958ceb1a1a163406a82c719fa097c7dd827f048e00ca06ac01b17ee000c029903d04de3d7406a83c8811f000c09b808f003628ea047d04f0096000c47d801b058e08e408e87990212050c72f808e823b012c001803900a640f4201811c811f08141e18a1a803701ac11a8ce9011e000c00d862300120a1411a806b19260b5c649805303fe347c84a826f0426429200dc23500d633a411a8003011e01ac08f82391a4233ec10c801b046a01ac5f9808f0c460024001820b030e33040c18201067e0fe208fc05303fe425409b826f214a05ac68f8cc11926055c08f4235846a000c3118009011e033c029903d030632ec672833f010e1f0c6678ca7027a046c53642358006023c11a831b00fe1f0c0b2431b8006023c21186230012033c67c82ff8072414211ac6230012033c029903d009647243e18f6904fa0bfc11a87c3064108d626b84d900a608d217fccbd19520cfc0d98255023616e412142ef89460fd211ac03920aa3f1427a83de819f014c81e81ff0c2e09bc85290e115b2378c2e9903e811f01ac0478ce9000608d4311800901aa023c1778ced191a339465d82ff019e33da177c08f0006188c004823501aa014c81e8799030604241e18cf719763394134c3a7067e2dba11ac00300a640f4047862300122fac17785cd046a09a2177c00300a640f404782ef191a01fc6728ff304de0f247ae42ef811e33b43118009000604dc6728087199e0e0c01c8480846b164c104826f1eba42943618747234d08261048053207a012c11a42698c2e173481f408f80d6023c13442d780fe33ea134c4251a39084e0b583ed023f330412a8f8f1585035630b805303860abc13790e1023d023e31180090c2e023c06a826914a20bbc109426981aa45ec175420980a640f430b890f0b9a08d4452804f0531035606a808f04d2413c104807f02c909a606a808f0427108c876418b8426021c0c540e58ed6455c1a240d58006188c004805301aa00e41c1826881ab000c16b9181011e035456f8321091503568c0800300a640f41e48617071646040018053207a0f248e4804b0c460024072909900b60d24025800300a640f48c083c92106077c26f844f01ca113416b86f705ca426402d808f047201ac0a880d5004a0ec44f98a1b06360eb21d8c4230d490eb650e89f3142e1a1450f437d80960df21c1d1c90096014c81e8f7d258a3ad417b838286fb28fc603414182c61c7c294411f8282047a17fc61721c2014c81e84db055e0bfc38b8643135a174c14c867307221bdc53c87588693402496242d780a63df401a826980963ad441881510af6035a11ac5cd0b260fd436c851e823f18bc37291ce8213000c02986170e2e164c2e982370dee18b43468a98811f000c029903d0c46002430b826f21c218bc8e7869303be1c0c0a08f631ee2002c26f83b1089e47ca001c00319d6023c001806b1a35023e08f87a90212000c0478c190c2e173445290e10099047e8c0808e8213023c47680030679023e0018c7905ae1ea416b800304ce023c30b82a50b0a438411a82691986047c64a8d291f76055c0d9912d02110b5e0018267226e0b1c89b82390416000c4188fd304e60b5a197c3d30c5908d600182351a19023e0018c790006023a11acfa5000701ac0018ce9000608d4638400380d6000c086c42918ed000e00187a9046a04cc2118c7517b6188c004820b09b2135c1a44003846a188c0048133226e31a46368bdb084631d40d98255067e09a463e8157065e09f412187ad0ed21e543bc810d000601a2197cc6d0c46002419f8bdb0c2e191483885d30ed6255c30b903d1ffe16bc6c342698c2e07fc26a832f04d200742d7859d134e0eb211ac23506fa1ea211ad13704690eb618c86f523e10df689b808508d50d2682a8a3483f3))) (q (q (ReplayFast.packedGroup 6 0x2c40bc80f5033a0efc198811f0262073a123d0e101ea0c3412384b1047d066600b8147033104864d681210c8d066601981790c2e06c40d380f503323d343238837006602ac0bc8551019a40f20ccc033002e02ac0bc81b103321a7408f8bd30f5242b4320837c8333188c30b850f000600cc0bc81a701ea06c487080fd02c2006c2608786803705842ea83f1003612ac19c40ab806602ac0bc8295033202c214ac033015605e414a819301610a5601982950f52185c3788017006605e487087990416137c3388106852b188c01980ab02f2185c870850f0ad21d8486f8205096608fa13fcb6f16aa0d645ca40ab802e051c0554225832a02c2055c225006605e430b90e10c4606c41d983b90a1e02ac3d4424790b2006a112c0330ad205e2102c75d0ec21c644d441bd80aa08140de421d80aa077c30b910500064b0c870821d2426033210ec6230dee143c3398569089e1134266421381b200a20ebc1d716ea2d241af8b5a842303d48f042098ed6455c7c5420586fe082a08fc11f0246351a0fecb67062e2d720fcc64117a5075e5448a6506b2296a07cc61701f205de96287a882cf012c3d4416187ea12a41f940c7a38a2fd406340919a120874048415d8d5a470207cd1c914a10386070877b16f10386070836506b22db2070cb4b06a62d4a00bc6170066005c07a80e081d703ac4d683790c8d03ae335839b035d036e1aa8b6e8173012c1778c06802f00cc00b80b190621ea2048c3411e11005e0018033015a005c30b90e101220b6c16c80b9016205140cb80ab01b608fc2668299069641c438981772106221a06dd1a922ce14844d640ab9d6a3fa2048c003006602b405580fb012102b617e80f8812300cc0018091015a129411f80ea815b02ac01980ad02c21ea2065c9ad01770a6432340ad802e02440568003006602ec0558195032e3e2c30b90e1258601ac31b815d0d1e009c0b890af061e22fc02581bd0c6a036c3af80cb02ce34c41278a0e8197075c25181f9171227dc5cb8b9317162dbc06583870e66123a0fcc187162a0d3458e41d7985a061c5c3843d1715061e1b0834f169d036e32080db08960fd20aec0030076185c87081f3067206d446e87a88123000c01980bb002e02ac01d8617018243e40488093004e0bd419a815d053205c428e907082bb06540cb879902ba0fac266415d9f16185c870803300064b0c32181092146061c0b381571a622d8c1d3815c830f04d45b1815d02eb48149688b6882bb2e4c2f18b90826b089463f41098ec21c4c7fc40f985e208f416740eb919603f48cf40178c2e005c07a803301c347843d440bb8c2e43849618fef065e18b423780db106e191a00bc033002e0b2c00182d901561ea430b90e1000602ec048830d052a175432240bb80aa00ec7da88dd01c1009e34780270479005e30b80030066005c07a80ba802f00cc001861721c202ac07c868f002e00ec96182d101f6257c86e80bf13ba008c0498f8b03ea03ac068869503be19ca07cc003007630140f940bb85e60c0411e80fd165a1ea200bc01705e60c040018033017503d61d0839d0c8d02ee01d823d01fa07cc0119245017601647e64017800600cc31180090c2e438401d801703ea008c0da80bb01f205e200bc0ab0006188c0048617007603ec86e80bf002e008c04881f301d606c425084b507e103ae87089e1077223fc013cf4b004d036e34a8fb881a328e452c8a6106a6295a055c1790067000c13680eb01a202ac019813502110346075800300b609b406d80d504da061c31a40ab81d6000c02d861721c20a942c2826d01ea03ec16c903b015607e40f0815d01a20afa0aec195058902ae15285850c2e438400180eb05b240ec13680f5015627740fc889503f9055e1e58dc281d7016c001826d06d6016c0758157028e000c13680db02ba1f440ba8a3310fa0eec7cb9070837304c4109415d826205720bac26d0fa208d41dd8a3282bb09b47c5821282af03ac001805b04da036c30b90e1054a161431a909903de1f440a3928714660eec43e90710372428a075c00300b609b4055861721c20a942c2803b01ea08140fc80fb0182055c116928701d640ec8a4919f023a3f8437886cf032e213c698415780760a942c281ed058a0afc00c83b5032a0342063cdbf079e3702055c61721c20a942c2800304da016c0fc85b1018e051c01d8157015602e40eb81e1118a0b64019903b042202dc8a488870de21b3c1a589ad061a3f8424c81970999055e001805b04da0dac00180c7028e00ec02d861721c20a942c2826d01ea055c1da8195033e40ec7f0926b0b29055e001826d054a161430b90e1018e051c07a803b03f2016c89b82c5044e03ac07c914901820474378809b026d0476234912681a33f8493540c780b6000c06880c705220ebc08e90710ed605d2063c0d1000607e42d8913704da055c0018f8b018e034409881f90b62016c30b90e1054a161496181750776091c94392bb093a057483882a720e905d6001826d1465031e068800303f216c489b826d018e055e0f08e3514150346001803b03f2016c10481d704da0a942c2861721c2078401980f505b240ec014913701a20eec0ba813681a3000c0fc805b041209b40f082c4818f000c02d826d06d6016c0fc82090262000c0b9861721c20a942c2826d206a06ec7c581571466) (ReplayFast.packedGroup 6 0x3c06c80470c2e1dc434582f7066e038404d80ff0416077c20a8703042a135c27982a081eb422c001401b8c4601ac00780d90006185c2cf85b30b62006c11b80c7082a263a00cc0f5003102de5d7811d0271006e001800f00d6006c05b811f8c2e082c1c68a36823b1cdc5c3401b8c4601ac00780d9008e000c06385b3082a0474315801b05220b0208ec00f0c4601ac06c9023008d006e00181e10c561f4400d80188233185c51b40d98012315a02dc28d057d011e30b862d000616c42cf804700b6015430b8236816f018402f405b8006003c035805b2149029618083950722029202dc27104da017a023c003214a09b430b80471bca18b2023d255008e000c00790a504da09c402d806b0c2e16cc0f4841500be01541ea820b146e348436c84df08a61d2c57e809d00dd011e023925480934354065404780064294136827102f2003c00185b3082a42940f481d500b614dc136827100d6185c51b8713224e036422980471a42017c05b8749009201ba06cc00f00d60306105805e808f000c02d8537001e185c51b8713224e42940f481e703aa09b4138806b09ae1134229805f016e011c024820501820362084c093202d03fe007811881f30e9c13f40f5849e09646d040eb9e3a36f403c8e1281c33c746de80851a11016e30b805b0c5903660a381b0819704d478d40c787ee3d4c100405b80060184035800f00b6185c02f805501770dbc04c8a3680b743cc001404d8fd202ea00bcdbb085e3bf2007c0030c46003c00b850f0396185c2e688a50b2643842d3890f2586428c1cc87f70e8e3be4084823103ee126c4e64017801e185c00185a7259a17348c0838f04521842007c00f002e07fc0268f8480b322641e18977077d0136007801703fe00540ae801d00064b0c1528f5121e616142d886f50631005e001804d002e01842054017809a003c00192c30c2e03fc08e8003001e013400b861700b2268c0bc4059800603fc07a404d802e003c026805a802f003c00180e105523d4400b805905e20bec1df40ad8d7e032a02cc003001e185c07f92c300b21bf437a8de31b0e03643394059801e157407080031ea2005c7ae827101fe4b0c11290e8802f000c0708f51002e0bcc17d8f5d04e203e200bc00301c23d74138800f1ea20aa430b8623002e0bc417e8009183202b4538823d0c5a316491d80eb09ee048a00bc00301c23d740078f510552185c2ae811f03b21a3c0ed81cd17fa005c7b7817100b2031c0d790a31aee47a208fc00f01c2185c08f86fd0c59047e2ae800301fe4b0c6c3903d001a007c2a181f305c2412445f81ae823b3e146f140e181c203fe30b90e081c3003c311850f01c2000c07ac5b12586361c075cf852079038600185b12586185c15290f30b0a1bd46f18d87224e03661f2801d2021034e1f6927d1bcd02ae5df80ab1781034626d8a22818f21642d480248177219416240b186960a7c0f74091826e34c202cc6a30d1e08f47a582030c9500ce5e18bc10e622e2a012d03b20ca0c32007c00300c2003a00dc187170d00665908b13069a2c6a00bc05500960e04105400f8066003c0128017044a052200bc033001e009430b86bf1296006400b800300760dcc0138059016207b400f801a80b300648524025801e051c00c800f0c2e4384001803300760dcc01282d902ee0512012c0190066000c01d8373001e005c01281450f523e14025806d0326006a012c0190c2e0824047401b800600ec30b90e10b624b0c10f824103be0e7c08e80c08033003c0198145044a185c00180170b6608240078147028a18ac0f481e703aa00cc3d48f8500961e64892820b005203841cf86d90eba031a007c61721c2000c00b85b100664b0c00d805908163e140128e35004e1afc007809103d617b410f8241046a077c0f68fb50e8e1d4c89380190c8e11342278379041a1332048c0030036016400b85b1004a38d430b82090371003e00791e2804b00cc02c8f850006102c30b80170b624b0c01282e10122087c12080cd201205e2048c059002e009492680030d3a00cc2d987a902f242b40d88569012207e41be40b185b2185c35f83bd01e64384962903b0b624294335812101d50166001805905b2006c019803b06e6185c870817702f1016600d8033000600ec1b98617004a009c0f680230032491402c8fcd21b9009e351832d004d009600d8617041228ca00dc6170006005c019862303aa079c0f4862b0a1e082400d81311f0a40f4068802502ce00a2012c61721c2114c06c8095224e08fc17b8303004a1b6496280ba8037000c96180170b62185c311850f006602c400d8a671f0a40f411b80d307c6012c1c8829881a702c400180170b62006c3f4803314ce079c31592c30c2e188c2d9850f041205e481e823707c61e341c88379033a024458789dd238a2f045ae835916ed006e01981670066005c00181dd03ce188c28781790c2e438407d81b1034e02fc25a80f5003502c631180330c2e4384287817906921ea2055c72d1785005e069803301621a8c0558f750d1e000c00b840b0c2e009c19387a900961f440a381bd1465034e01980b10d4602ac7ba80170816185c0138327028e04c410480d0816300cc058811f006605e4205861701a603fc123411f806605e40cc8225033200cc0bc811f0bda08743d4411f833200cc00b80ab0c2e)) (q (ReplayFast.packedGroup 6 0x32e136801108fe03267f787090d2a1b4438140c78b763cf480b40c1a24e167c20a855d07ca3ff4249819f099902fe1fb80c70b520fbc24981fa816f28cc27e8a0f03fa061c06d40afa1922c0a054c53b0a6a3c2a053c5d902ba46dc1fa409d956a117453b401180223ddc13892cd0f510046008809d027a40b2052c41b09b2135c893862c813b1ea4008826d0c62186c8e786350b3e02742ae8501184e0f9204ec00304da027431a80110b621fa4901826d0c6a18c430d859f239e157428083e501562fec29a8c00813b1ea4008826d0c62186c31a85b10b3e473c2ae924b0a021b741f2808f05f20b82008c06100221ea2035c1d31569004613686350b6602a4008806b04da18d400185b10fd2480c13686350b6610540638bab175e1cb45d6406b80c202943d4806b00060b048ad8bd3012101ae31a85b1009a1ea2008c061014a000c04e806b0c6a004433185a9014e03248598c0b240602bc0d181a5096a02fc0dc40af815647145fd40a785f20c141df830900060a8c15f40118c6a167c04e8003014e3dd48a483af0021029e3d4809d076a0ebc81d86350b3e16cc001806b24060afc8648161014e02a609b8a3a814f18d42d980ab238a28ea035c34b0fd219742d8863504da299c7ba85d901fa01aa04ec09d0d4e1aa45e98c26813b0274052c26d0f51028e393872105e6196c363409d8f5218d42cf800322920b140648011011e0e5c160406b87ea12bc1f9401183a208b479e928703c6037c4e6400f8a9e3f52006c2971409000e001800d0022003c311806b01b2185c870911f18ee017c18f8bf481131b74104406f84ca0d6a02fc28507b9004e195801280b7094c1f44059849a13ea00dc2fd00350126127879a808f142c319402784aa05f200fc4050af9007618a868480370c1c054401984ae2e9a00bc0d702e10046035800f001a000c88f8010801b188c035800f01b2000c30b8047001a005c00c8747003600fc2d986430efa4ac401392148037003c006862300d6036402380190e8e185c51b85ed002e006a00cc01d0c2e000c0068019231e005c311806b001e036402386fb01de007c024801d0c2e005c311806b001e03640068047000600648c7805900b607140bc405b801e007430b80170c4601ac06c800d003e011c0018019231e016437d820b019610540f28089022d0166351868f0e860cd44658f4b0406192200ec06b001e188c06c8047001a185c0018019231e005c00f90e10df60074024c77d020e05e200ec06b001e185c0018019231e005c00e84150091007e035800f0c2e000c00c918f003d0076311806b001e0364023800d0e861a9c30b80030032463c00b86fb018e017c60189ad0c861f4495885db015e1a740f9803f082a051c0988a6514b60d3453a40198006018430b800f001a188c03580d9008e18ac00185b3002e00740f0805918061f44063841500310166007806b003f005c02f401d8c2e003c00680030c4601ac06c804703d618ac2d980170de21054690805f00aa016c3a18a36802f000c030800304da188c035800f01b2011c00686f70c2e005c3a383b7003a190c83892b10572031200ec00d002e188c035800f01b2011c3a38118802f000c136801705260b0200bc06b001e00460b68d1a801b000c030862300d6003c06c8047000600347f7812300d6003c001800d206a017a006c00f0c4601ac06c8047001a005c02a81ff023e000c00880a30bda185c00dc415014a3482006c0170022000c00d81ff001a007c00e8f5100b100760ff801d0c4601ac00780d9008e1bd400186170b3e43841a3405b945601bc57e912705ea06d4084809c802f000c311806b001e0364023801700aa02dc02d80a6816f003c311806b01b2011c00b811f0006029e00880a30bda185c20a80cb014b009c86a40a38c2e09b414980a6802f01ac007801700bd016e30b859f0b6208da00bc01b0c4601ac00780d9008e00442f68003018e105400b805b21aa079415c8227022e0d0c32e870280b7185c2cf85b1131e08da00dc06b001e017c001826d0022188c035800f01b2011c30b8415002e006c07086bf057248fa00dc0110c4601ac00780d9008e0294851801b01460ae4324401b801e188c03580d9008e00440018017082a09b42f6805b00dd004600180610182188c035800f01b2011c001801b01fe015400881ff0789006e060862300d6003c06c8047003607fc02a809b01d5006e05b806b001e105402f801b019503be17c83090479006e311806b001e0364023801b018203bc09090d481df1a2c0088702816f030430b90e1000609b4311806b001e036405b829318be0b141038577045a03ba05bc00f00d603ac0078003003609b420a806b018e005c070862301b2011c44180c1016e154416440b783ca02dc32082c081c307bc1a590d48183000c030800301c23e1c00180e11fde40d4311806b001e0364023894f0da60302070c62300d6003c06c804701ea006c001861702923d4407f8055042a038444180c7082a1a8c85180b681ff006c0018f5101fd052600780f5082a006c311806b01b2011c44180170243079408b811d8cba199c38140f58036000c30b918f023a03d400d862300d6003c06c80470006185c7f781210247015410581df09e60f12090d18f00bd047600d806b001e047420a90d51a41047607a862300d6) (ReplayFast.packedGroup 6 0x2be05782c2816312dc26083d6812718ac136872b1772024c1a5888316ba2bfc0e08cf481272efc04882bb22c22bfc7508b5c80e31cac00180b08037000c0088535003601347f98093033a0adc03880d281271cac00180110a6a006c026826d012602c65e987270137456c74740938e56000c05184c1087202c200dcff30c460024395803324060ed41d780ab0d4e006c06940338e5600ca026c0d70aba1cac00886230012000c7f9804d0192026c11080d303be474c38186590d16006c1da809281af1cac00880031fe601340648221165d03267c380c8809b1cac31a85b30b5e013411080b7966e02dc066403380660356051893081a7493c641401b80363fa2063cbbb116a4a42049c72b01260332008c72b0022031c06e80d31d4e3bb41d583c300063cac73f8281067e037a069c0d3010e035407a872b00220374069854101ae09ec1e180c700a639cc08a833f14ee2dbc27886dd038503d6069854101ba0044395856d01ad037e5b789a71679037606a80dd018e034c1378fb100c2331c659802719dd03760638d11085634ca06ac0c71a52031c63e808301a7004466d80c780221cac06a80f501fe031c06e83c30e5609ec29c800301be09c407e870d01a639bc0b78115029e480415587ee81fb3bcc7418ed702b61f0c72540df8e56000c3408d2f0e1a2e5a06ec0c7002205e2069c72b172e1c9c36d8bbb01bd031e07f80f50a720354008872b00060ea4063826f1f6234bc38680d3005a206482c800b01ba39040508e7a81a709bc7d88003137a034c0b581170211031e07f801101aa03d406380fc81e742cc5c240c7818e09b42178d751b3247f43ec8f20818f27240018d2f0e1a0ea429c872b0d0203cc0638d75029e145c08b87ef22121e4453d8b27237613f41ae8b98818f1cac3868003018d03ce001868101e62e3c8848ae1029e09646ba41178d022b2450884fd0c622b9c36e835d159d0426069816b0212480c568410981a605ac57040ff81ea14e4008872b0ada035c07e80f501aa0044395856d0a72000c23f826f08563c9438680f31032095476840fd81aa343207ac01101aa335a079c6811661035606a808701e6014c06a82a50a6a00443958003031203d438680ff020e03f45e1410797761c8436c81c281ff03d4386801101aa1cac00183a7054a0f0c5cb86db22b62dbc59e82831bbd03d600880f481fb3f0c1be40f580063382079c0d5002203be152817881bb42b441881510516442417b80dd1e720b148818603047503ae5cb82b7215a31da06ac4230852004439580031a2e1c340758e9101aa0f0c13d8b971bea2b4c0a78e6c81d7000c008842901d6345c386872b01aa31d413786811676018c27e863117ae1b741ae8b8481d710a4008872b000615b421180d481af0f0c13d8b8a81ab14d439580d71d223b9c386827b01a9035e29a872b01ae345c3868bc301aa1c9c1d0818115b5035e3958ea31b061c341378681178502a60418c8a802300446948011085202a463e8f7d00c2331c659815b19dd02a60088d01002202a4214909518f902a600880a91e0610ac78f40a98022108c2128f0a802302a4008870d0e56000c1d380d681bf22d417980f920c618b206bc2a50502035c8ad8b9714ce037a070c2810185037e1528281240e2d12008c01119fa03ac00880e1085e037a075c0111475038684a8c7881bf3434008c42301be02a429a870d00221cac00180db2531037e2128d0e81b71c9c8ad90ba819b1a0459d40c78d02031a062c9c106e902ce0428c828153000c69780030846345a008c0111a52004405480c5019a1c3437f872b00060e9c06b915b01662e5a06bcb4524062cf2066c011015233f2062c0110189030e061913e8023004464c807f01523404008c0cd0e56188c004801101ae01fc7be816481af02a464780a90e56188c004801101ae339406cc28704ee066a06bc0a90006327c001807f1a0d03565e19203171503363d480a9819a425451d80cd0e56000c137868120523df484a82a50b0a004421180a91a22345c3868bc31676068c1628b9722520d845b540cd819631e4065847f019a31f4001872b054a16140088c8303561c3429a872b18d6157416a8bc3055a2d72066c0cb0e560a942c2801118e1032e2178a5c818b000c69740c38f6218fa060cb3b058a2e5c1b08b2b16d502fe00180a3006612dc2608e10816f1cb459c40b1975a2e1c3988bae8023018400840a797862b6c2898bb2813b03340e14093966e1cd459140918272024439f873717a9024609c8b970e662e4a023c131013900463d48003002222d40658047007604ec00180c504da0244053809316ca03ec946409380761bf437a826d009a3e3c89380b102764a34049846d01e6030a058c2c503c202da053cbfb17b601e45ee40478022000c06280cb1f0e1bf437a826d116a0244023862f0162107c30c8f8f0182211c0f790bf2576089c79e80bf014e07940ab80d5167e37541438d58814f029c20a40d580f2327c8d18c98818f096459d40c1858a02dc11686b4808f000c00880c501963e1c04886fd0dea09b445a81eb0b3e013406a8f8f016e0ed406380c1067a165c6e38dc11836011a060c00304da03140f5859f076a031c7c387e70dfa1bd4001807917ba327c64c8c9b008f030402340c584da169c11791c3211a16ac15f8fdf0189)))) (q (q (q (ReplayFast.packedGroup 6 0x82015cf49031210dc1f380ed005601948268ff30ae609e4027802d04c633d466680191a7d013e6748d231982006468f402b9e9206243e1904d00550046212801f0052161400884370006013c0c480830249013e21b8003016210dc0018427009d0046212801f005210dc02880110312085c47840118022006e2148c828023109400f8427005201442c28429021a32047c38c71213631f4636801118fe17141fe8bdb0876006c6429111101a3d6c7904011886e0c441478c85002231f2028c0d3084e013c0b6911d0852029c6344029805228b200fc01f084a0bfc014402b80fa32346438027191100a67f984271a6d007e212801f226e10dc164848d145a01e421b80030806413c8288471146a4adc2ae83d918d6002c0158a2918fa31b463883f107e6023424c85f907d60b5408d80e30912097200fc585084a28b405f801f0052014402a91c9015d014605480c08053014400fc0c101ce007c01480c6803f007c063c435193903065ed8c6900aa109c0578c80817f10dc2c28425145a019421382c900f2014464040b78d262b8c38040b385ca11ec16f40b19e6e002c75a830b08e215741ef899f1eca106c30f861d0a02412c34983330e0102be8288403146a28a42d792ce80371bec2b1801a803f101460385cb0ba201548e4801f2026440c4f58b590096472c0af83b5046618840ef89670aba05fc4384051a0a2100c51a855d145216742d7847100a2427c82a40ab8806022a053cc7f0b8a0ff40d0409b9fe610c46a440158136005204fc431190101361f6804c809f327403c8c80802b005420184631fda3f2a012cf89070900562028463092a15442d4804f002a058c6f48024800300043d540158aa2118c24a800b002a23542cc409b8136100c2d4409b880621642a884951f9605042e99093065245d204ac4311a29024e172914b05ba0c9432d875a81231c34070408b87e244c41094071811a2c4200dc01b04562e82035c40324310136645814f191100ce0428c80805f3d242244029880642b451a8f67180d007630c861b05d9006e88c91be802300443958003003600a445a801d005e00cc03887a90e1a02bc84786fd09fa13e423e8ab91fde2ec404f82e516d500be008801d00061cac01488b5003600ba00ec01b00520134035872b002200a40268033003604d43868003116a0cec11c8b0b003a2f542f585f10bea2f445e58baf080644ba00ec70d0e56007405883e1225e4682035c0110066022a026c0030e5600a445a801b0a6a004402680391ee23f1431583df0f6612ec04883c3032a128c053404d800614d4023870d003601c2019c0f10c563dc2014c01b0c460024008872b000600a40639291009a00be29a8bc30e1a3f640384029803614d4008872b000600cc386804700d600e47e2818f005215b435d917720a2443c230818904f6476c5c885c523a900a639580111f8a063c01c806100a6000c3118f491efa02fc5e987270db62eec390830306020bcc31686690aea0b7404a8029008203e40ba8b950dd600ba035c1790006011c2ae8003008e0044395833b00d608e4049920317ae2c2c3758ade81271ea4395800301b62f4a035c0a301262f5a019c01b0a6a0044395800300d60f0c0bc8033007215b48288189010e341a035c5350036004439580030116014c01c8fc50136063c035810717a5026e395804700661c2c0ca80ab014e26e42578e108117000c038407384e618d2038c0b31a0d01ae25b84c12339006e29a80110e56000c00d806b018e01cc5e1870d00e101ce88e856c80d7006c29a80110e56000c039870d008e15b419d806b116a1bd427e8ab9011645845b5835701e5022e001872b116a00445cb808b019a18ac51a83a90311022e1b38b9680d70044395833b000601ac3939203013501ae008872b0ada0cec311800917ae024c5e9862500d609bc15b82c9215a00b40c4808301d501ae00880030c6a18c40358f710c360b2401680e920a2100c8e48a2920a901ce00d8011000601c67f988f080d71cac05b401b8a6a188c00480110e56000c00d870d00d6031c5e1807100e6423c37e84fd09f22ae47f78f8f05ca2e141ab8b6a80e701c4001872b0022031c2d2833b0116104423c804d08ee12dc4a786151fb60b9436a82bb16d62e141a68b9680e301cc008406b80361c3429a8003008e157400d870d00061cac29a804700d622d4008811d067601c40d1916115722dac1ab91af170901c6386872b00e22f541e880030c462e5c18e80c1179603245e890c91e7a0b0a064c6790ade178c2c840c18e1a18ac0604071910617b4162862b016101ae395800300d6480c34080a304da01c2035cbd700221cac19d809317a60ed40d1806b06e22dac8d6901b1f560b72049c3d10696131425b84ab16d627ec5d88bb70d062462023c72b1786480c45a80d4803b028c1a584c5096e12ac5b589fb176200745db401b80223fcc001801b01a6011c049911d015f00442d2872b000604740458411094212dc306861522061ac2049c0110c460024039d291009b16940458411096e3f8c355860c808f14d420884391741006e29a872b0006013400d88b50126157431580030e5622d40088ff30c46002408e80d30162351402383b5033a0aec8e590d70bba2c0a023c0b11fe6000c05782b51e7a07947f384b507be002c0398197008d) (ReplayFast.packedGroup 6 0x447405e800301ae099c201818d0165069e21980b0834710d40d18116834b002406b41a3885e06940048d17081a068a0d2c1a5085e49040d18407081a342c3c58d12834b0fdc0d1c985085e10cc95c8d0e833b045c24280d6805b035c01680b282df10bc0114149906202ca010c0210291002603880092572000c08b843502dd065623892c682df05bc001821a82df00240388f49004500260ca807116a2001c038819516a240dc038819516a201c400484e1071205bc8c4400980e217cc0588003032a01c42a384d508e230bc489802300a609e488782af0c3a3b2c34980090ce506560ca917300e106561c48071000600660548117000e413400c4191832231ca0bec4310161040603086170006014c0e183c90c5a05f440f828880e306740ca819d00064594038819d000606940ab881f22fe104c6698101034506960d3819c832b01dc001407180e20674001856702b101c60ce800300e201de2a6815880e3067400181a500ee01c488d819480ef06940ce800307c2069c03a807702ae207c209810119a106960ce8003034a069c038c157080e01c20d3c0030ab205620d2c19d0006185c1f0815702b2207c20985590202063c02981c30176057c316811d20ce176c1808098834701ec67c419d833a34545de925f01f5067e03d8cde833b10b408b925f033310ac69b419580ea3352088c08d022243ea07fc54709aa14941b189368187030c07f419380f6334a0c7cc73031701ec637418980f602a2084c07b0211061603a8ca4808b45e4005840f008a45f420441018c2e0614080418791a2411c8384185823a419c50490a283071b740c181c281e7491c0798589012506062168cde82ff185c02981c309e205620bec2230385040630b89c5020218b20bbca370e4a057c180899e82eb01ec67f401981fa021400c80c082e306cc03f414d8f8602c2061c14d018505be01a905902cf10c408b40cf819e059a0b6c4e3021104ee09d802282cf03747f980f082cb03ec7f980a682c714e43a041618ac60b4a00dc55b0035057e20d903e82bb20e40014159888a000a0abc4430005054601f8158829307c47fa81f4828f041c8d04141914218ba07fc3ed01fd04ee21a81168187054c06141398b1200440714045881e0112099c255026504de12b818c8003049c16a8001033504d62bf8010826706cc82b40cf81264a8c0674007800e1082098c0071f75049600391bc8247001c5fd4121800e371208fc007186504660038e46822f001c6964115800e3b52089c0071d5504360038e488213001c7784103800e3c8a07fc0071d4d03f60038d2881f7001c68640f9800e3c1a07ac0071e0503ce0038f0481e3001c71d40eb800e3912074c0071c95039e0038e4281c7001c65740e1800e393206fc0071c5103760038e3681b7001c79540d7800e34ba06ac0071d25034e0038ea4819f001c73a40cd800e388a064c0071d01031e0038e6a8187001c73f40c1800e330a05fc0071cdd02f60038d2a8173001c79340b3800e346a058c0071a4d02be0038d308153001c66b40a7800e33f2049c0071d8d022e0038ed2810f001c7604085800e33aa041c0071da101fe0038e3080fb001c76b4079800e386202ec0071929011e3868046804b0b1401282c08067001c7a48d0c805f0a0c3ef4023800e31e2010c1b703f5007e2c68010803711cc8fa401183364614081400f95b637cc5e14007884e001a004c4db001d001e21180110012001c68a8085190200bc24340078012108c00880870312001c0308f7d0036109403c401b8012108c00880870312001c7be8061005e0b9c6734007884600440428c750392108c0088007010a10dc001801b18e2007c02c8c7e803f108c00880850266447463a4007803e018400484231a16007c0088bf3054a33a40108d21047208640038d1d019e32b405982d515e9001e21180110012008469082191a16007c01c84370006349489f87ab010e1e043cf81891efa001c65640218012108c6858fd9003f0434004c423002200241ff8009084600441528023003e00847a4818a8047007c21b8009084600442bc84370006108c0088033084600441528022806701fc64f4023831601fc7be805c8043108c00882a521d9007e21b80090846061400840098846004400f80091a2a00847a4918c8043121c004c01f001210dc00180392542008a004c01f00120bac0308423086e000c68b8011050200cc688804b054a339c12480c30b861c346038d1907ee044c3e180208067108c00887990225007e21180110066007c21b800308460044152806a803f108c00f403b854a1f3a011c403209e012c02a808a802f157409d8f9108ea03ec914803b116602f40d480230726005a03cccc519da056c65840718856347202ecc8700e23222010c13d004101460cd91850b1e040a027d0530c7d00ae2168d368053013466d8cc7029a3262010c0030df6158c8128509030644ac7b480930536083c0eb8309125a02e420a4011802200840158061005100ae0088ce5084a33fc0108cf91e9233442c2802b1a0a01746548027197900ae008802119f2188c3e74029884e3412010c46b002310940088d0f0042206467387c319564a8c65f40218022007e2148c748023109421b801f005200447a4802b00061f0c82680211e6e01042138ccb196e04fc6794021884e)) (q (ReplayFast.packedGroup 6 0x30c00c800f0026002401780db227210b4789402f8012035c93d8019801e004c0008d3301622d44232400f8032003c01787c3001e00bc02b8033000233fa00ac015002500ce0178017006600f4011803d00020532019c013002e1f2c019802f1efa000403d8cd880671f0c017c019005e20740194043827a4a5c25e90b68067004c2168043014600cc0178019001e142c00480651032156489c8d731d9e3a2c766816b009d028e017801924ce028a021c02f0032003c89c80330085028e019802f0032003c28580650ab244e488d816b01b2028c0278cd281b3002468b40a38026188c07c404f82a6002405140438326003c00c802f227233e2019c02f001e3a347a48033019e346406c8ce680673d240098009085a345a017c0190012000402180330ace464c027844707ee34e467f802f1a39013e00c80330ace00046b98d34806700cc0008cd8808b464c66c40438032003c40c80430012000469c8d3b01b233b2019c0190066010e0098001222a10342324033806600240008d388067010c00780331032011400980011a7633b41bd8d34808700640a980012332347469d80430e1a0a1c0274033800205d200cc013085a00cc007850b01f6004c31180188067003c0818013085a00ca081c0010161003e0388001002e31ec00791150026005c20687ca801f002400b8c83001e004c00b8c6f085a061463a400f802e32140a985590a1600243868539001d028e29c850b095a480c45a80a315a22b5439d8adc808b038c02280011961033e2168012808b01140099139085a32aa022c01718d5004e06780130002040c66c4013800201148bf8d1d00864a146998153001234e409980128207459402240cfa4be011603880130002045c0588045014e1f0c04dc0e302b60302022d0950152002406b826f1f62038c012c19b0f5a030409887950221004e0098025008a005c09080371ec6009400980450136044c00b812104d6042204dc0250026005c022812100023a34081404580c201c2012c013004a01840128819000234dc6828e8d033d009600b8c810002005c63d80c30ab221b400b911b1ae631d463b8c7f003b17141fd81a08027021493280018002004c04d8057103200946538431004a004c000809b1032011400e8129019e10347f98b51233a445476e84571dbe14cc0a986eb232a1fac275410d885a3442012c0250002004c067840d00720f6c2bf80110089009604d80010026015c0128431196d03e678b8f19026e3bfa067c02508560252012c0cf0002004c04d8009003a05cc032826f1032009408682bf065a3e2407c410da4fe0e4407cc81f0781033e2ff80008137007403d8001250a340400e807b00ca002414e801d02a614cc0228001002610ac67c840d0f660a1c04d8d090aca498c4f28d03225e33ec2e28b4081371c348ca87f3102a18fa022c0450012341c00980090856026c68b409f8cfe027c29140c9a2520b7419282c4813f137436b81c2808b01ec00ec01d22ca000200ec431003a004c66f8cd11fe601a200ec013003a018466f401d999e01141528239003a0a0c022800900ca337410c82a5053a2bc2022c0450002004c21f80698856334a022c43119bd00760048ce0802b005c3e54013802e027c0048013002a005c63e401580d2005c00a818e802710ac0098017190a033c00b8c75026a0002009c0c9002614c43868017228620f43b390d118d9004e29880c90e1a1cac067850b00d2000400b86eb002610ac6cf40138ace30545f6803d10da358c6c982d5002608e40c88af30c7a2c02009c86d081a159c02285a5003a004c31688b516c1033e03480cf002e31ca067c0170315032600b8c8280d301a4061c0170012320a034c001250a005c63e806902a6000400b916518dd01a60618287002e43045ed80690eea10ac7ad8c750a8a066c63840c3a2fe0002003c3bb24550006038842b00023df406181bb000e0a940648ff3019d03260618431021a4a8c06440c38862001c21580c3209a018407c40c3822a3fcc0494001818610c4000401f8a9e007a061c0a9018604b409281a5050e1e5c3ca87690eee01a4002842b048a3f9407d412d82ce00d482c8007825a3df4003412d80ca04b4218816c825b0184042812d01ba02fe95180be825b018404280e300ca4a8c29f401f8d820c4a000c1170012059406b812d00c200540039059001600d4071800101f60214059905b003e02f2000c0a900860a1c07d808508b206cc12a800102f61fea0b2c12d1fe60054003412d802a0e22038c01700450056215807116a201c400480170046035c2e38015016610c408b816500eb3f6405e85c51ee209c41248084809f013c0344073802e31d2038c55501f5005e0389285002d01c600b843300e202c426a854708ea261c81b407180e204b2009c01322be46b4039401780ea019403880e308be005c0d34185881a261203ac1a3030a0194217807519a6005c2198d0e834701c403a916519490616038803d081a43340c2407180ea01c40d681a300e210342238559035710cc66c41a9881a445a057c77f015d068e0389036831b17748d04071831a01c209ac40d247101c621780711a2e04d41439241219a45fc68983f70fbe342a0c6d2b9026b10bc07d81a3026a3fbc23881a6826b02140d1842f01f6000c06b81a708e2063409a83d6831b) (ReplayFast.packedGroup 6 0x1140ae8cd119ba08e410c8260806b185c0228055038e33645f38be5113601a2017c04500aa185c33782b102ba33441058be717ca3d740a080d119ba08e46678219049a2bb2016d285015100ae1e18b948007000c01a90591efa005406a4029801e000c7be80fb0f86005421580d2800701840014013802a02a2001c0150152004c00780290126000c21580828007031c19f811b000601f47e890950496021c2dc90b88053004c0089095013602fa009c015001e037c0788171019a01fc79082550f561e7c01480dd1eae0464009800301d200a406e811f000204f4494816101d602440704029801e03c484a80138856039a007d1731fb200e400080530006004c827800e8027004c00180d680273fcc009402196162c1c3968b088037001469c4017903e04742ed815e800300bc0298617002e025c010802d0052071c158855502860394038801b000229b200dc017005e008401680290aaa025c0298617038e050c8169029008e049c16a804f00ba02341d2825f067e006a014c017012e00ac0b9803f007a40b480c804702e605ac09382d5005227fa01fc02f002e025c0bf8142807b00bc02986170c5a008401680318c2e056440f8215013900ae0158044802f005c019802f004201dc016402f80420192015c02122ca00b200bc01700561f0c025401780420194010802d005e005c8b28050805f14cc01581730c2e014c0e1850b004200b402b816b00ba01341d2804f01120cfc5668acb0a3202b2016c0030079009e20981008043008492f801c804300847f98025806e10ac025402180420094013805d004200ac018806100c6011c08782d50092013a013c0211ee200da012c0351ec5008602e801d004209c412592410ace464c2f78047036644fc3d5879f004a01647ab802e804309c4023805d0c6e0a7400e80210432009402283a505022cf493183c280430a041258045074a44fc3d387b50565005e7be8044802b005407d8027010a005c053881902dd005e0b9801501f6202c013808500c203ba00ac5c70246009c04280150022000c08b8017014e16d401f847107be16846c3825b0afe00840718127018204c4046802d0f2e0414092814b01fd00b600888090f9a189c03780ae8043005400181170022007409185c7004e02142da803f08e20f7c2d08d8702a201541a884a91db6195a00bc027010a005400181171032195a00ac027010a00fc00885b5003a015409185c7002a20640ce8fef064640cc2d9826d004100560088027010a048c05380150caa005a00ac0d7004e021401f8173022e00b48408e11017a0fdc0538265003a00440bc8fc50f86043c06080e3011a04c4140805b002a3982016c4710021009e0b98027003a01e4011807300f6000c016904f019501ee03c813a80e701cc03cc0110f86009e0718027018101d607192a3018101ce0b98178800300046ef4071800236e2035c001193901960008c9e80bb0004647405180023762027c0011911012e0008c96808f000464640458002322a021c00118d100f60008078806f0004648403380023262017c0011c0d00ae0008c86804b000464d401f8002328200ec00100b9006e062810a80331c3429c80a0802f0204011401582960522008c0b1002210ac07d4011802a029c058817d022e000c06b8017016601d40084017800200540be8117000601ac02e401582fa045c0588ff30021004e0538075016500462198022801f012c055400989e2070a002c0b1088a0004058800519fe325c22180091a3a2dcc02a8637001e34cc2b284131a76041c0c68d34801f15340584009a2fe02c2002c00f016200242b385651a7615346998cd9000a34dc40887c10dd2058a007c0b1001215342b28d3b1a661c348ee4009816217bc687802b000b02c400488611a760a042aa8d331ed620347ad800f1a3a0244676806118f609447ac8005101e1e0c92092b91a6a466c687400f8162464c004c0b1054a05540308ced001234748cc8d35080209340d9913f230e343a004c2a502aa0184676800900b234d2004c5ff0161001e31b850b0a72011a000c0010022004c0038413001e11046994007802a001c00080090022004c69c8d35003a347403d8044802b004c008800f0002343c5a88d328027040c008c01300220052009c011001e005c63e8011002e06a40114011819e004400c8013032a03ea009c0130033033c0088007227215540c940138312001a008c01f22720042003c013001e001c68040138036001c007803d00320f9c93380f5005e004c3e1881901d60144045401b800e003c00d80b9000e00f40178019001e004c3e188190272022a00dc019007a44e400d401f801e03f200dc0070023003c0868012800f006401e805300260024311854709aa00cc053803d1032004c003801b002202142c780fa80230044042401b807a00641f38019007a004c311803908e20f7c05b8c2e800f00f440c8085000e006c008c019007a24f400880e2803700f400c80130afe03b40794011802200ba003c0190a8e019400d86a9000e05a200dc03d0b0a006c0548819007a006449e80e3005e0094042401b8d82007c01e801907ce135400d85470026188c492803701ee010c79d92348067154c88b81c3009e128c0199044809f027c0e1403d80e2003c00b8c7d002610b400c81a900e500ce0ef928e805f))) (q (q (ReplayFast.packedGroup 5 0x497c042402b8076009c015804919da33cc0068011054a099437683a5007d00ae0088049001a0a9402c8d37103e0e943828d3b0dd200aa02cc01100b601647bf824b1ec2043c024800d00320cfc28a87c706ee27e202dc2a500920044006881f0e0a0e94376802a80b301ac218804a809300ec00892b9000a10b40cc403b804e01840078482804f012401d802724be045a01dc03b006d01467a4800d22720052024c049009f110c0084049808a009c69b8011081a00da022c02922e6004201dc027037600ea01fc81f04ea1c141e18b24806f10b4002402988560012013c00f000a00dc01c802902b2055c2a68026807310ac00d4037a4be00a2018c11b067e0b349594019805a0062017c42f0009006600c800508563312016d25f002900668b98014800b03ec222855901f611142b380051a2e00dc68784311a2a057467c824f01f600340978cbf0a2a0cfc3e38377103e3462002c0fb005e33e40168005003232fc14080b50aa6346200cc02d000a025468880fb007231d40178cf900c2339c22280190ad600c201ec70d15f500e60168433000900b607d8ae5197e00b463a87c3195600bc67c91d7254600346738061128d00c60488d18805b03ec6a7802f005a33e2017c0fb088a03ec2a680fb007215940188039005e00dc07d8b731a2218dc9648d190886104c6858637031a344a01cc44501f500d68149059032e3f22018c0fb088a159c07d402f801a45fc00a4019801a005400c85590009006600c843318e9006665f800d002a00c4688802f19f2015c6558019006900c6006854d002900be65f800d005e00142968015006200d62b28d188063053c38691950fe61f748a1402f802a15242af87c31a22346400c8caa805b020400640218002010a006c0a9088a0084054802d19b60034670804500aa45fc2b2841319aa338c0838cdd2342177486991b28043110c054400d801a337c0108cd30c7602a40068cdf086244e466c4021830200360228617041600340308c6f085e334c7f785b30c5a13cc0d5400d801a011410580a900aa0084222851b00610086022820b0c2e18b401a802f004200f401c8cd8801b00bc006403989c20f24007843318dd00360068039008a185c02a803d106202ea01ec0450416057c05485fb08850086022820b02be15c4671815d19a2185c02a8be717ca378c02f84d91b0e029466e81770d1a333c11c8211043202640104039801a32e4022815d19a2185c02a862d03be00bc6718187078609a2017c81f015100360548553005e011402a82b10c2e00341a281c7197205746688ce3007209c463781450786474419f83a714c500e60549261199e) (ReplayFast.packedGroup 4 0xe00e8003085e019c00240038006007c00e80070c2e4594006812b0866012c00c927b006605ac29c804d01120cfc5668a01115a0022003d165001a0074001801f004200cc219801b00ca15640034021803a2d44017401d8002010c0018022802f05740074003807606ec000842f18fe4a1400b8003001e08e40c8825f1906007463b8001001e320c63e80552326279400683c304f63214083803c803b16342e283fb0bee201c402879d0fb64a9c7ab4017885e00049428c7d18fe0154222815d16e6110c64184070aca31dc2ee81471909003e2ff800f0416015430b917f02b23ad440f854d0ab202ec00b862c801f000c010808102b2159c006400b8102000e053800118e610bc8b98cf88003009c0158003001634140078005037e009c015800300163414000806119ca1f0c6548cbd0236023419f813f036609540208f6900da09f40a58c110485000e01580270006045a005c03f0002014c02b8819006211140ae826f20b200d400d927b103a03240058183003a442403640319032015c000803f005634dc6798cb7103a353c0d98d4b1996003416a8255075200c201fc4e1008900ee8b98004805700ac0089173006d00ae0288036803b018c27e808e80030004035803722e60072013c02700563d8409e802d805a0032013c0270056)) (q (ReplayFast.packedGroup 2 0x33c467b818d19d100260028003000e0034000800b18e10016003800d002a002443680048013004c0048007001a0054007803880270024009801b0052001c006886d0029004e003800d002a005c81a8024801300b4003d1650022000c0428f87000200bc0114003800e17fc0018007802600440dd922900e9) (q (ReplayFast.packedGroup 1 0xfc92f8d36800300dc0008011081a013c000c00124be195a001c007001a00540018005008e005c67a8009088a110c5b9854d0bfe15942038cef2592) (ReplayFast.packedGroup 0 0x18001022e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29578 : (runProg 6 (evenMask 217) (s29578,get4 s29578 0) p29578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h38 h56 h68 h77 h85 h94 h102 h103 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),Z5061,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1845,(R (R Z6012 u4 4) u68 68),Z1845,Z1845⟩,⟨Z2682,Z7114,Z2682,Z2682⟩⟩,⟨⟨(R u8 Z367 8),Z4144,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u21 Z1152 21),Z5150,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2163,(R (R Z6728 u4 4) u68 68),Z2163,Z2163⟩,⟨(R u57 Z2952 57),(R Z7374 u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4356 u56 56) u120 120),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1387 91),Z5401,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2376 u102 102),(R (R Z6824 u4 4) u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3206 u94 94),Z7742,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u8 Z785 8),Z4550,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1560 27),(R (R Z5702 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2544,Z6934,Z2544,Z2544⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1013 u4 4),Z5081,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6088,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R Z2748 u85 85),(R Z7178 u77 77),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z480,Z4186,Z480,Z480⟩,⟨Z1199,Z5176,Z1199,Z1199⟩,⟨(R u108 Z2250 108),(R (R Z6747 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7450,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z680,Z4424,Z680,Z680⟩,⟨(R u27 Z1403 27),Z5454,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,(R (R Z6852 u4 4) u68 68),Z2427,Z2427⟩,⟨Z3258,Z7804,Z3258,Z3258⟩⟩,⟨⟨Z816,Z4600,Z816,Z816⟩,⟨(R u91 Z1598 91),(R (R Z5770 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2577,Z6973,Z2577,Z2577⟩,Z3508⟩⟩,⟨⟨⟨Z88,Z3891,Z88,Z88⟩,⟨(R u21 Z1044 21),Z5100,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6454,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2850,Z7257,Z2850,Z2850⟩⟩,⟨⟨Z509,(R (R Z4240 u56 56) u120 120),Z509,Z509⟩,⟨(R (R Z1251 u72 72) u120 120),Z5196,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2266 108),(R (R (R Z6770 u4 4) u68 68) u77 77),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u108 Z3095 108),Z7504,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R (R Z718 u77 77) u94 94),Z4466,(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5567,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2455,(R (R Z6877 u4 4) u68 68),Z2455,Z2455⟩,(R Z3288 u56 56)⟩,⟨⟨Z898,Z4662,Z898,Z898⟩,⟨(R Z1655 u94 94),(R (R Z5848 u56 56) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2593,Z7011,Z2593,Z2593⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4106 u56 56) u120 120),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1107,Z5125,Z1107,Z1107⟩,⟨(R Z2141 u44 44),Z6660,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2934 121),(R Z7302 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z560,Z4286,Z560,Z560⟩,⟨(R Z1356 u94 94),Z5297,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2329,(R (R Z6791 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3155,Z7643,Z3155,Z3155⟩⟩,⟨⟨Z759,Z4512,Z759,Z759⟩,⟨(R u30 Z1511 30),Z5637,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2476,Z6902,Z2476,Z2476⟩,(R Z3316 u120 120)⟩,⟨⟨Z924,(R (R Z4714 u56 56) u120 120),Z924,Z924⟩,⟨Z1765,(R (R (R Z5966 u4 4) u68 68) u77 77),Z1765,Z1765⟩,⟨Z2647,(R Z7060 u77 77),Z2647,Z2647⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3816,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z973 91),Z5067,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1850,(R (R Z6026 u4 4) u68 68),Z1850,Z1850⟩,⟨Z2689,Z7129,Z2689,Z2689⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z4156,(R u8 (R Z376 u4 4) 8),(R u8 (R Z376 u4 4) 8)⟩,⟨Z1173,Z5155,Z1173,Z1173⟩,⟨Z2188,(R (R (R Z6732 u4 4) u68 68) u77 77),Z2188,Z2188⟩,⟨(R u57 Z2956 57),(R Z7387 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4368,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1391 91),(R (R Z5413 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2381 u102 102),(R (R Z6828 u4 4) u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3210 u94 94),Z7747,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u8 Z792 8),Z4562,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1570 27),(R (R Z5728 u56 56) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2554,Z6940,Z2554,Z2554⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,Z5085,Z1019,Z1019⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6124,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2784,Z7194,Z2784,Z2784⟩⟩,⟨⟨Z488,Z4200,Z488,Z488⟩,⟨(R u8 Z1204 8),Z5180,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2254 108),(R (R Z6752 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7464,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z684,Z4434,Z684,Z684⟩,⟨(R u91 Z1423 91),(R (R Z5469 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2433 u103 103),(R (R Z6858 u4 4) u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3263,Z7809,Z3263,Z3263⟩⟩,⟨⟨(R Z825 u72 72),Z4618,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u30 Z1622 30),(R (R Z5779 u56 56) u120 120),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2581,Z6979,Z2581,Z2581⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z5107,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u57 Z2067 57),Z6536,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7269,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z4256,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5221,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2270 108),(R (R (R Z6775 u4 4) u68 68) u77 77),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3105,Z7525,Z3105,Z3105⟩⟩,⟨⟨(R Z723 u94 94),Z4476,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5588,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2463,(R (R Z6881 u4 4) u68 68),Z2463,Z2463⟩,Z3296⟩,⟨⟨Z908,Z4670,Z908,Z908⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5858 u56 56) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2621,Z7015,Z2621,Z2621⟩,Z3601⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z4114,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u30 Z1115 30),Z5131,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u108 Z2147 108),(R (R Z6713 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2940 121),(R Z7310 u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4300 u56 56) u120 120),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1365 27),Z5315,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2348,(R (R Z6797 u4 4) u68 68),Z2348,Z2348⟩,⟨(R u30 Z3173 30),Z7652,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R Z771 u77 77),Z4520,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u30 Z1515 30),(R (R Z5648 u56 56) u120 120),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u108 Z2480 108),Z6911,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3326⟩,⟨⟨Z928,Z4724,Z928,Z928⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5974 u4 4) u68 68),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2655,Z7077,Z2655,Z2655⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3822,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z5072,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1858 108),(R Z6040 u77 77),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2696 u120 120),Z7137,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,Z5162,Z1183,Z1183⟩,⟨(R u108 Z2197 108),(R (R Z6738 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),Z7424,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z672,Z4384,Z672,Z672⟩,⟨(R u27 Z1395 27),Z5432,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,(R (R Z6843 u4 4) u68 68),Z2392,Z2392⟩,⟨Z3234,Z7758,Z3234,Z3234⟩⟩,⟨⟨(R u8 Z797 8),(R (R Z4576 u56 56) u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1584 91),(R (R Z5743 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2562,Z6944,Z2562,Z2562⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,Z5090,Z1030,Z1030⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6194,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7207,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z497,Z4212,Z497,Z497⟩,⟨(R u8 Z1218 8),Z5184,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2258 108),(R (R Z6758 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3073 u44 44),Z7475,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u30 Z688 30),Z4446,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1427 91),Z5493,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,(R (R Z6862 u4 4) u68 68),Z2438,Z2438⟩,⟨Z3268,Z7841,Z3268,Z3268⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4636 u56 56) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1641,(R (R Z5813 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2585,Z6996,Z2585,Z2585⟩,Z3525⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4084,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u21 Z1098 21),Z5112,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2106 121),Z6556,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2917 57),Z7280,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4270,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5261,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2274 108),(R (R Z6781 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3136 121),Z7540,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z731,Z4486,Z731,Z731⟩,⟨(R u30 Z1503 30),Z5596,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u108 Z2468 108),Z6891,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3303⟩,⟨⟨Z913,Z4684,Z913,Z913⟩,⟨Z1712,(R (R Z5865 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2630,Z7030,Z2630,Z2630⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z4126,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1140,Z5136,Z1140,Z1140⟩,⟨(R u108 Z2154 108),(R (R Z6717 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2944 121),(R Z7337 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4318,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1378 91),(R (R Z5336 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2359,(R (R Z6802 u4 4) u68 68),Z2359,Z2359⟩,⟨Z3186,Z7664,Z3186,Z3186⟩⟩,⟨⟨(R Z776 u77 77),Z4528,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u30 Z1519 30),Z5661,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u121 Z2516 121),(R Z6922 u77 77),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3339⟩,⟨⟨Z932,Z4732,Z932,Z932⟩,⟨(R Z1813 u103 103),(R (R Z5990 u4 4) u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,Z7087,Z2662,Z2662⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z5076,Z1002,Z1002⟩,⟨(R u101 Z1899 101),Z6070,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),Z7150,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z471,Z4178,Z471,Z471⟩,⟨(R Z1195 u85 85),Z5171,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2205 108),(R (R Z6743 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2980 121),Z7445,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z676,(R (R Z4406 u56 56) u120 120),Z676,Z676⟩,⟨(R u27 Z1399 27),Z5443,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2411,(R (R Z6847 u4 4) u68 68),Z2411,Z2411⟩,⟨Z3246,Z7767,Z3246,Z3246⟩⟩,⟨⟨Z809,Z4588,Z809,Z809⟩,⟨(R u91 Z1591 91),Z5752,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2570,Z6951,Z2570,Z2570⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u68 68),Z5095,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u38 (R u8 Z2024 8) 38),(R Z6280 u77 77),(R u38 (R u8 Z2024 8) 38),(R u38 (R u8 Z2024 8) 38)⟩,⟨Z2824,Z7232,Z2824,Z2824⟩⟩,⟨⟨Z504,Z4226,Z504,Z504⟩,⟨Z1232,(R (R Z5189 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u108 Z2262 108),(R (R (R Z6764 u4 4) u68 68) u77 77),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3077 u44 44),Z7483,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z708,(R (R Z4456 u56 56) u120 120),Z708,Z708⟩,⟨Z1446,(R (R Z5504 u56 56) u120 120),Z1446,Z1446⟩,⟨Z2445,(R (R Z6872 u4 4) u68 68),Z2445,Z2445⟩,Z3276⟩,⟨⟨(R Z878 u85 85),Z4650,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1651,(R (R Z5839 u56 56) u120 120),Z1651,Z1651⟩,⟨Z2589,Z7001,Z2589,Z2589⟩,Z3564⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4098,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5116,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z2135,Z6614,Z2135,Z2135⟩,⟨(R u121 Z2930 121),(R Z7295 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4278,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1347,(R (R Z5273 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u101 Z2310 101),(R (R Z6787 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),Z7553,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z749,(R (R Z4500 u56 56) u120 120),Z749,Z749⟩,⟨(R u30 Z1507 30),Z5612,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u108 Z2472 108),Z6897,(R u108 Z2472 108),(R u108 Z2472 108)⟩,(R Z3312 u120 120)⟩,⟨⟨Z920,(R (R Z4696 u56 56) u120 120),Z920,Z920⟩,⟨(R Z1760 u102 102),(R (R Z5954 u4 4) u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2642,Z7038,Z2642,Z2642⟩,Z3620⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4134,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5146,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u108 Z2158 108),(R (R Z6723 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2948 57),(R Z7358 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z603,Z4344,Z603,Z603⟩,⟨(R u91 Z1382 91),(R (R Z5359 u56 56) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,(R (R Z6819 u4 4) u68 68),Z2367,Z2367⟩,⟨Z3196,Z7676,Z3196,Z3196⟩⟩,⟨⟨Z780,(R (R Z4540 u56 56) u120 120),Z780,Z780⟩,⟨(R u30 Z1525 30),Z5691,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u121 Z2529 121),(R Z6927 u77 77),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3388⟩,⟨⟨Z936,Z5045,Z936,Z936⟩,⟨Z1819,(R (R Z5999 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2675,Z7109,Z2675,Z2675⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z5063,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1846 108),(R (R Z6014 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2683,Z7115,Z2683,Z2683⟩⟩,⟨⟨(R u8 Z368 8),Z4146,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1158,Z5151,Z1158,Z1158⟩,⟨Z2168,(R (R Z6729 u4 4) u68 68),Z2168,Z2168⟩,⟨(R u57 Z2953 57),(R Z7375 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z621,Z4360,Z621,Z621⟩,⟨(R u91 Z1388 91),(R (R Z5404 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2377 u102 102),(R (R Z6825 u4 4) u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3207 u94 94),Z7743,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u8 Z786 8),Z4552,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1564 27),(R (R Z5703 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2545,Z6936,Z2545,Z2545⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1014 u4 4),Z5082,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u38 (R u37 Z1906 37) 38),Z6092,(R u38 (R u37 Z1906 37) 38),(R u38 (R u37 Z1906 37) 38)⟩,⟨Z2753,(R Z7180 u77 77),Z2753,Z2753⟩⟩,⟨⟨Z482,Z4188,Z482,Z482⟩,⟨(R Z1200 u85 85),Z5177,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2251 108),(R (R (R Z6748 u4 4) u68 68) u77 77),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7451,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4428,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1404 27),(R (R Z5460 u56 56) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2429 u103 103),(R (R Z6853 u4 4) u68 68),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3259,Z7805,Z3259,Z3259⟩⟩,⟨⟨Z819,(R (R Z4606 u56 56) u120 120),Z819,Z819⟩,⟨Z1606,Z5773,Z1606,Z1606⟩,⟨Z2578,Z6974,Z2578,Z2578⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4056,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5103,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z6456,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7266,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z510,Z4242,Z510,Z510⟩,⟨(R (R Z1252 u72 72) u120 120),Z5210,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2267 108),(R (R (R Z6771 u4 4) u68 68) u77 77),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3096,Z7506,Z3096,Z3096⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4468,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R Z5581 u56 56) u120 120),(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨(R Z2458 u44 44),(R (R Z6878 u4 4) u68 68),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3291⟩,⟨⟨Z901,Z4664,Z901,Z901⟩,⟨(R Z1656 u94 94),(R (R Z5849 u56 56) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2594,Z7012,Z2594,Z2594⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4108 u56 56) u120 120),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u30 Z1109 30),Z5127,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R Z2143 u44 44),Z6676,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2935 121),(R Z7303 u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z565,Z4288,Z565,Z565⟩,⟨Z1357,Z5301,Z1357,Z1357⟩,⟨Z2341,(R (R Z6792 u4 4) u68 68),Z2341,Z2341⟩,⟨Z3158,Z7644,Z3158,Z3158⟩⟩,⟨⟨Z760,Z4514,Z760,Z760⟩,⟨(R u30 Z1512 30),(R (R Z5639 u56 56) u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2477,Z6905,Z2477,Z2477⟩,Z3320⟩,⟨⟨Z925,(R (R Z4716 u56 56) u120 120),Z925,Z925⟩,⟨Z1773,(R (R (R Z5968 u4 4) u68 68) u77 77),Z1773,Z1773⟩,⟨Z2649,(R Z7062 u77 77),Z2649,Z2649⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),(R (R Z5069 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1852 108),(R (R Z6028 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2693,Z7133,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z408 1),Z4158,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1180,Z5156,Z1180,Z1180⟩,⟨(R Z2191 u44 44),(R (R Z6733 u4 4) u68 68),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2973 121),Z7401,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4376,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1392 91),(R (R Z5414 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,(R (R Z6839 u4 4) u68 68),Z2382,Z2382⟩,⟨Z3211,Z7754,Z3211,Z3211⟩⟩,⟨⟨(R u8 Z794 8),Z4566,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1571 27),(R (R Z5734 u56 56) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2556,Z6941,Z2556,Z2556⟩,Z3436⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨Z1022,Z5086,Z1022,Z1022⟩,⟨(R u38 (R u37 Z1910 37) 38),Z6138,(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨Z2797,Z7196,Z2797,Z2797⟩⟩,⟨⟨Z491,Z4202,Z491,Z491⟩,⟨(R u8 Z1207 8),Z5181,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2255 108),(R (R Z6754 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7465,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4438,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1424 91),Z5481,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2434 u103 103),(R (R Z6859 u4 4) u68 68),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3264,Z7810,Z3264,Z3264⟩⟩,⟨⟨Z826,Z4620,Z826,Z826⟩,⟨Z1626,(R (R Z5783 u56 56) u120 120),Z1626,Z1626⟩,⟨Z2582,Z6980,Z2582,Z2582⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5108,Z1095,Z1095⟩,⟨(R u121 Z2093 121),Z6538,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2858 u103 103),Z7270,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u27 Z522 27),Z4262,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5247,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2271 108),(R (R (R Z6776 u4 4) u68 68) u77 77),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3106 57),Z7527,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z724,Z4478,Z724,Z724⟩,⟨(R (R Z1499 u77 77) u85 85),Z5591,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2465,(R (R Z6882 u4 4) u68 68),Z2465,Z2465⟩,Z3297⟩,⟨⟨Z909,Z4672,Z909,Z909⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5859 u56 56) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2623,Z7023,Z2623,Z2623⟩,Z3602⟩⟩,⟨⟨⟨Z343,Z4120,Z343,Z343⟩,⟨Z1133,Z5132,Z1133,Z1133⟩,⟨Z2148,(R (R Z6714 u4 4) u68 68),Z2148,Z2148⟩,⟨(R u121 Z2941 121),(R Z7312 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4304,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1371 27),Z5317,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2352 u45 45),(R (R Z6798 u4 4) u68 68),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u30 Z3174 30),Z7654,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R Z772 u77 77),Z4522,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u30 Z1516 30),(R (R Z5649 u56 56) u120 120),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2481,Z6916,Z2481,Z2481⟩,Z3331⟩,⟨⟨Z929,Z4726,Z929,Z929⟩,⟨Z1799,(R (R Z5976 u4 4) u68 68),Z1799,Z1799⟩,⟨Z2656,Z7078,Z2656,Z2656⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z5073,Z985,Z985⟩,⟨(R u108 Z1861 108),Z6044,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2698 u120 120),Z7144,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4172,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1184,Z5163,Z1184,Z1184⟩,⟨(R u108 Z2198 108),(R (R Z6739 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2977 121),Z7426,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z673,Z4386,Z673,Z673⟩,⟨(R u27 Z1396 27),Z5433,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,(R (R Z6844 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3239,Z7761,Z3239,Z3239⟩⟩,⟨⟨Z804,Z4582,Z804,Z804⟩,⟨(R u91 Z1585 91),(R (R Z5747 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2564,Z6947,Z2564,Z2564⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1033,Z5091,Z1033,Z1033⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6202,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R Z2804 u102 102),Z7209,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z498,Z4214,Z498,Z498⟩,⟨(R Z1223 u56 56),Z5185,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2259 108),(R (R Z6759 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3074,Z7476,Z3074,Z3074⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨(R u91 Z1428 91),(R (R Z5495 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2439,(R (R Z6869 u4 4) u68 68),Z2439,Z2439⟩,⟨Z3270,Z7850,Z3270,Z3270⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4640,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1642,(R (R Z5819 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2586,Z6997,Z2586,Z2586⟩,Z3539⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4092,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1099 21),Z5113,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2109 121),Z6560,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2924 57),Z7282,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4272,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,(R (R Z5264 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u108 Z2275 108),(R (R Z6783 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3137 121),Z7541,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z733,Z4488,Z733,Z733⟩,⟨(R u30 Z1504 30),Z5601,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2469,Z6892,Z2469,Z2469⟩,Z3306⟩,⟨⟨Z914,Z4686,Z914,Z914⟩,⟨Z1726,(R (R Z5869 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2632,Z7031,Z2632,Z2632⟩,Z3614⟩⟩,⟨⟨⟨(R Z352 u103 103),Z4128,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5137,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u108 Z2155 108),(R (R Z6719 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2945 121),(R Z7338 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z592,Z4320,Z592,Z592⟩,⟨(R u91 Z1379 91),Z5345,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,(R (R Z6803 u4 4) u68 68),Z2361,Z2361⟩,⟨Z3187,Z7665,Z3187,Z3187⟩⟩,⟨⟨Z777,Z4530,Z777,Z777⟩,⟨(R u30 Z1520 30),(R (R Z5668 u56 56) u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u121 Z2519 121),(R Z6923 u77 77),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3341⟩,⟨⟨Z933,Z4905,Z933,Z933⟩,⟨(R Z1814 u103 103),(R (R Z5996 u4 4) u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2663,Z7091,Z2663,Z2663⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z5077,Z1004,Z1004⟩,⟨(R u101 Z1901 101),Z6072,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),Z7161,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z472,Z4180,Z472,Z472⟩,⟨(R Z1196 u85 85),Z5172,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2211,(R (R Z6744 u4 4) u68 68),Z2211,Z2211⟩,⟨(R u121 Z2981 121),Z7447,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4408 u56 56) u120 120),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1400 27),Z5444,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2412,(R (R Z6848 u4 4) u68 68),Z2412,Z2412⟩,⟨Z3247,Z7772,Z3247,Z3247⟩⟩,⟨⟨Z810,Z4594,Z810,Z810⟩,⟨(R u91 Z1592 91),Z5754,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2571,Z6956,Z2571,Z2571⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u68 68),Z5096,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u38 (R u8 Z2026 8) 38),Z6304,(R u38 (R u8 Z2026 8) 38),(R u38 (R u8 Z2026 8) 38)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),Z7249,(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z506,Z4228,Z506,Z506⟩,⟨Z1238,Z5190,Z1238,Z1238⟩,⟨(R u108 Z2263 108),(R (R (R Z6765 u4 4) u68 68) u77 77),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3092 108),Z7487,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z710,Z4460,Z710,Z710⟩,⟨Z1447,(R (R Z5505 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2449,(R (R Z6873 u4 4) u68 68),Z2449,Z2449⟩,Z3277⟩,⟨⟨Z883,Z4652,Z883,Z883⟩,⟨Z1652,Z5841,Z1652,Z1652⟩,⟨Z2590,Z7005,Z2590,Z2590⟩,Z3568⟩⟩,⟨⟨⟨Z290,Z4100,Z290,Z290⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5117,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R Z2138 u44 44),Z6616,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2931 121),(R Z7297 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4280,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1353,(R (R Z5294 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u101 Z2313 101),(R (R Z6788 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),Z7556,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z755,Z4502,Z755,Z755⟩,⟨(R u30 Z1508 30),Z5615,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u108 Z2473 108),Z6898,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3313⟩,⟨⟨Z921,Z4704,Z921,Z921⟩,⟨(R Z1761 u102 102),(R (R Z5956 u4 4) u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2644,Z7045,Z2644,Z2644⟩,Z3642⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4136,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1147 u94 94),Z5147,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2160,(R (R Z6725 u4 4) u68 68),Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R Z7362 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4346,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1383 91),Z5372,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2368,(R (R Z6820 u4 4) u68 68),Z2368,Z2368⟩,⟨Z3198,Z7685,Z3198,Z3198⟩⟩,⟨⟨(R u8 Z782 8),Z4544,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1526 30),(R (R Z5694 u56 56) u120 120),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u121 Z2532 121),(R Z6928 u77 77),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3395⟩,⟨⟨(R u27 Z941 27),(R (R Z5053 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1821,(R (R Z6000 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2676,Z7110,Z2676,Z2676⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3793,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z5065,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1847,(R (R Z6016 u4 4) u68 68),Z1847,Z1847⟩,⟨Z2687,Z7116,Z2687,Z2687⟩⟩,⟨⟨(R u8 Z369 8),Z4152,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u21 Z1163 21),(R (R Z5153 u56 56) u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2170,(R (R Z6730 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u57 Z2954 57),(R Z7384 u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4364,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1389 91),(R (R Z5408 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2379 u102 102),(R (R Z6826 u4 4) u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3208 u94 94),Z7744,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u8 Z788 8),Z4554,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u27 Z1565 27),(R (R Z5704 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2551,Z6937,Z2551,Z2551⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1015 u4 4),Z5083,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6096,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2771,(R Z7182 u77 77),Z2771,Z2771⟩⟩,⟨⟨Z484,Z4190,Z484,Z484⟩,⟨Z1201,Z5178,Z1201,Z1201⟩,⟨(R u108 Z2252 108),(R (R Z6749 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7462,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z682,Z4430,Z682,Z682⟩,⟨(R u91 Z1421 91),Z5462,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2430 u103 103),(R (R Z6854 u4 4) u68 68),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3260,Z7806,Z3260,Z3260⟩⟩,⟨⟨Z822,(R (R Z4608 u56 56) u120 120),Z822,Z822⟩,⟨(R u30 Z1620 30),(R (R Z5775 u56 56) u120 120),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2579,Z6976,Z2579,Z2579⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z5105,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z6464,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7267,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z511,Z4246,Z511,Z511⟩,⟨(R (R Z1253 u72 72) u120 120),Z5214,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2268 108),(R (R (R Z6773 u4 4) u68 68) u77 77),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3098 108),Z7509,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R (R Z721 u77 77) u94 94),Z4472,(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5583 u56 56) u120 120),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2461 u44 44),(R (R Z6879 u4 4) u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3293⟩,⟨⟨Z904,Z4666,Z904,Z904⟩,⟨Z1657,(R (R Z5853 u56 56) u120 120),Z1657,Z1657⟩,⟨Z2600,Z7013,Z2600,Z2600⟩,Z3579⟩⟩,⟨⟨⟨Z300,Z4110,Z300,Z300⟩,⟨(R u30 Z1110 30),Z5128,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u108 Z2144 108),Z6692,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2936 121),(R Z7304 u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z566,Z4292,Z566,Z566⟩,⟨(R Z1358 u94 94),(R (R Z5303 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2342,(R (R Z6794 u4 4) u68 68),Z2342,Z2342⟩,⟨Z3161,Z7649,Z3161,Z3161⟩⟩,⟨⟨Z768,Z4516,Z768,Z768⟩,⟨(R u30 Z1513 30),(R (R Z5643 u56 56) u120 120),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u108 Z2478 108),Z6907,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3321⟩,⟨⟨Z926,(R (R Z4718 u56 56) u120 120),Z926,Z926⟩,⟨Z1774,(R (R Z5970 u4 4) u68 68),Z1774,Z1774⟩,⟨Z2650,Z7072,Z2650,Z2650⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),Z5070,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1855 108),Z6032,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2694 u120 120),Z7134,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4162,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1181,Z5159,Z1181,Z1181⟩,⟨(R Z2193 u44 44),(R (R Z6734 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2974 121),Z7407,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4380,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),(R (R Z5427 u56 56) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,(R (R Z6840 u4 4) u68 68),Z2388,Z2388⟩,⟨Z3219,Z7755,Z3219,Z3219⟩⟩,⟨⟨(R u8 Z795 8),Z4570,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1572 27),Z5736,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2557,Z6942,Z2557,Z2557⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1026,Z5088,Z1026,Z1026⟩,⟨(R u38 (R u37 Z1911 37) 38),Z6140,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7197,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z492,Z4206,Z492,Z492⟩,⟨(R u8 Z1209 8),Z5182,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2256 108),(R (R Z6755 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7466,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z686,Z4442,Z686,Z686⟩,⟨(R u91 Z1425 91),Z5487,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,(R (R Z6860 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3265,Z7836,Z3265,Z3265⟩⟩,⟨⟨(R Z827 u72 72),Z4630,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1631,(R (R Z5784 u56 56) u120 120),Z1631,Z1631⟩,⟨Z2583,Z6993,Z2583,Z2583⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4080,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1096 21),Z5109,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2096 121),Z6540,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),Z7271,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4264,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5251,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2272 108),(R (R (R Z6777 u4 4) u68 68) u77 77),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3118 57),Z7529,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z726,Z4480,Z726,Z726⟩,⟨(R u30 Z1501 30),Z5592,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u108 Z2466 108),(R Z6885 u77 77),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3300⟩,⟨⟨Z910,(R (R Z4678 u56 56) u120 120),Z910,Z910⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5860,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2626,Z7026,Z2626,Z2626⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z4122,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1134,(R (R Z5134 u56 56) u120 120),Z1134,Z1134⟩,⟨Z2150,(R (R (R Z6715 u4 4) u68 68) u77 77),Z2150,Z2150⟩,⟨(R u121 Z2942 121),(R Z7333 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4310,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1374 27),(R (R Z5323 u56 56) u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2356,(R (R Z6800 u4 4) u68 68),Z2356,Z2356⟩,⟨(R u30 Z3178 30),Z7662,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R Z773 u77 77),Z4524,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1517 30),Z5656,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2485,(R Z6917 u77 77),Z2485,Z2485⟩,Z3335⟩,⟨⟨Z930,Z4728,Z930,Z930⟩,⟨Z1801,(R (R Z5982 u4 4) u68 68),Z1801,Z1801⟩,⟨Z2657,Z7083,Z2657,Z2657⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5074,Z989,Z989⟩,⟨(R Z1867 u68 68),Z6056,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2699 u120 120),Z7148,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4174 u56 56) u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1193,Z5165,Z1193,Z1193⟩,⟨(R u108 Z2201 108),(R (R Z6740 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),Z7430,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4396,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1397 27),(R (R Z5439 u56 56) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6845 u4 4) u68 68),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3240,Z7764,Z3240,Z3240⟩⟩,⟨⟨Z806,Z4584,Z806,Z806⟩,⟨(R u91 Z1586 91),(R (R Z5748 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2567,Z6949,Z2567,Z2567⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u68 68),Z5092,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u38 (R u37 Z1915 37) 38),Z6210,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7211,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z499,Z4218,Z499,Z499⟩,⟨Z1228,(R (R Z5187 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u108 Z2260 108),(R (R Z6760 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3075 u44 44),Z7478,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u30 Z690 30),Z4452,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1429 91),(R (R Z5499 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2443,(R (R Z6870 u4 4) u68 68),Z2443,Z2443⟩,Z3271⟩,⟨⟨(R u65 Z859 65),Z4642,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,Z5826,Z1649,Z1649⟩,⟨Z2587,Z6998,Z2587,Z2587⟩,Z3545⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4094,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5114,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨Z2112,Z6564,Z2112,Z2112⟩,⟨(R u57 Z2926 57),Z7289,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4274,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1324 30),Z5266,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2304 101),(R (R Z6784 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),Z7543,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z737,Z4492,Z737,Z737⟩,⟨(R u30 Z1505 30),(R (R Z5604 u56 56) u120 120),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2470,Z6893,Z2470,Z2470⟩,Z3309⟩,⟨⟨Z916,Z4688,Z916,Z916⟩,⟨Z1752,(R (R Z5870 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2639,Z7032,Z2639,Z2639⟩,Z3616⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4130,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5138,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2156 108),(R (R Z6721 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2946,(R Z7354 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u108 Z595 108),Z4324,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1380 91),(R (R Z5348 u56 56) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,(R (R Z6804 u4 4) u68 68),Z2362,Z2362⟩,⟨Z3192,Z7674,Z3192,Z3192⟩⟩,⟨⟨Z778,Z4536,Z778,Z778⟩,⟨(R u30 Z1521 30),Z5670,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 Z2523 121),(R Z6924 u77 77),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3384⟩,⟨⟨Z934,Z4906,Z934,Z934⟩,⟨(R Z1817 u103 103),(R (R Z5997 u4 4) u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2667,Z7092,Z2667,Z2667⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1011,Z5079,Z1011,Z1011⟩,⟨(R u101 Z1902 101),Z6080,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2738 101),Z7167,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z475,Z4182,Z475,Z475⟩,⟨(R Z1197 u85 85),(R (R Z5174 u56 56) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2214,(R (R Z6745 u4 4) u68 68),Z2214,Z2214⟩,⟨(R u121 Z2982 121),Z7448,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z678,Z4412,Z678,Z678⟩,⟨(R u27 Z1401 27),(R (R Z5450 u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,(R (R Z6850 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3251,Z7775,Z3251,Z3251⟩⟩,⟨⟨Z813,Z4596,Z813,Z813⟩,⟨(R u91 Z1596 91),Z5761,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z6957,Z2573,Z2573⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3887,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u68 68),(R (R Z5098 u56 56) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u8 Z2029 8),Z6312,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z7251,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z507,Z4234,Z507,Z507⟩,⟨(R Z1249 u120 120),Z5191,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2264 108),(R (R (R Z6767 u4 4) u68 68) u77 77),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3093,Z7488,Z3093,Z3093⟩⟩,⟨⟨Z712,Z4462,Z712,Z712⟩,⟨(R u30 (R u21 Z1449 21) 30),(R (R Z5538 u56 56) u120 120),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2450,(R (R Z6874 u4 4) u68 68),Z2450,Z2450⟩,Z3280⟩,⟨⟨Z894,(R (R Z4658 u56 56) u120 120),Z894,Z894⟩,⟨(R Z1653 u94 94),(R (R Z5843 u56 56) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2591,Z7008,Z2591,Z2591⟩,Z3570⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4102,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1105 21),Z5120,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2139 u44 44),Z6618,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2932 121),(R Z7299 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4282,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1354 u94 94),Z5295,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 Z2316 101),(R (R Z6789 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),Z7558,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z757,Z4504,Z757,Z757⟩,⟨(R u30 Z1509 30),(R (R Z5634 u56 56) u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u108 Z2474 108),Z6899,(R u108 Z2474 108),(R u108 Z2474 108)⟩,(R Z3314 u120 120)⟩,⟨⟨Z922,(R (R Z4710 u56 56) u120 120),Z922,Z922⟩,⟨Z1762,(R (R Z5960 u4 4) u68 68),Z1762,Z1762⟩,⟨Z2645,Z7047,Z2645,Z2645⟩,Z3645⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4138,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1148,Z5148,Z1148,Z1148⟩,⟨Z2161,(R (R Z6726 u4 4) u68 68),Z2161,Z2161⟩,⟨(R u57 Z2950 57),(R Z7371 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4348,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1384 91),(R (R Z5378 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2371,(R (R Z6821 u4 4) u68 68),Z2371,Z2371⟩,⟨Z3201,Z7737,Z3201,Z3201⟩⟩,⟨⟨Z783,Z4546,Z783,Z783⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨Z2537,(R Z6929 u77 77),Z2537,Z2537⟩,Z3412⟩,⟨⟨(R u27 Z945 27),Z5059,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1824,(R (R Z6006 u4 4) u68 68),Z1824,Z1824⟩,⟨Z2677,Z7112,Z2677,Z2677⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1849 108),(R (R Z6018 u4 4) u68 68),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2688,Z7128,Z2688,Z2688⟩⟩,⟨⟨(R u8 Z373 8),Z4154,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u21 Z1164 21),Z5154,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2181,(R (R Z6731 u4 4) u68 68),Z2181,Z2181⟩,⟨(R u57 Z2955 57),(R Z7385 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4366,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1390 91),(R (R Z5412 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2380 u102 102),(R (R Z6827 u4 4) u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3209 u94 94),Z7745,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u8 Z791 8),Z4558,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1566 27),(R (R Z5713 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2553,Z6938,Z2553,Z2553⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1016,(R (R Z5084 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6100,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R (R Z2775 u53 53) u56 56),Z7192,(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩⟩,⟨⟨Z485,Z4192,Z485,Z485⟩,⟨Z1202,(R (R Z5179 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u108 Z2253 108),(R (R Z6750 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7463,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4432,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1422 91),Z5463,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2432 u103 103),(R (R Z6857 u4 4) u68 68),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3262,Z7808,Z3262,Z3262⟩⟩,⟨⟨(R Z824 u72 72),Z4614,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1621 30),Z5777,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2580,Z6978,Z2580,Z2580⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z5106,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z6480,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7268,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z4252,Z512,Z512⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5215,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2269 108),(R (R (R Z6774 u4 4) u68 68) u77 77),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3100,Z7523,Z3100,Z3100⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z4474,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R (R Z1496 u77 77) u94 94),Z5587,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u108 Z2462 108),(R (R Z6880 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3294⟩,⟨⟨Z906,Z4668,Z906,Z906⟩,⟨(R Z1658 u94 94),(R (R Z5857 u56 56) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2616,Z7014,Z2616,Z2616⟩,Z3598⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4112,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u30 Z1112 30),Z5129,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u108 Z2145 108),Z6700,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),(R Z7305 u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z577,(R (R Z4298 u56 56) u120 120),Z577,Z577⟩,⟨(R u27 Z1364 27),Z5312,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2345,(R (R Z6796 u4 4) u68 68),Z2345,Z2345⟩,⟨Z3172,Z7650,Z3172,Z3172⟩⟩,⟨⟨Z770,Z4518,Z770,Z770⟩,⟨(R u30 Z1514 30),(R (R Z5647 u56 56) u120 120),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u108 Z2479 108),Z6909,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3323⟩,⟨⟨Z927,(R (R Z4720 u56 56) u120 120),Z927,Z927⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z5972 u4 4) u68 68),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2651,Z7074,Z2651,Z2651⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z5071,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1856,(R Z6038 u77 77),Z1856,Z1856⟩,⟨(R Z2695 u120 120),Z7135,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4164,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1182,(R (R Z5161 u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2194 u44 44),(R (R Z6736 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2975 121),Z7408,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z671,Z4382,Z671,Z671⟩,⟨Z1394,Z5431,Z1394,Z1394⟩,⟨Z2389,(R (R Z6842 u4 4) u68 68),Z2389,Z2389⟩,⟨Z3233,Z7756,Z3233,Z3233⟩⟩,⟨⟨Z796,(R (R Z4574 u56 56) u120 120),Z796,Z796⟩,⟨(R u91 Z1580 91),Z5737,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,Z6943,Z2560,Z2560⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1028,Z5089,Z1028,Z1028⟩,⟨(R u38 (R u37 Z1912 37) 38),Z6168,(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7205,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z495,Z4208,Z495,Z495⟩,⟨(R u8 Z1215 8),(R (R Z5183 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2257 108),(R (R Z6756 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3052,Z7467,Z3052,Z3052⟩⟩,⟨⟨(R u30 Z687 30),Z4444,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1426 91),(R (R Z5490 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2437,(R (R Z6861 u4 4) u68 68),Z2437,Z2437⟩,⟨Z3267,Z7839,Z3267,Z3267⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4634 u56 56) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1640,(R (R Z5785 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2584,Z6995,Z2584,Z2584⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R (R Z5111 u56 56) u120 120),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u121 Z2102 121),Z6552,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2916 57),Z7278,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z534,Z4266,Z534,Z534⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5257,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2273 108),(R (R Z6779 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3132 121),Z7530,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z728,Z4482,Z728,Z728⟩,⟨(R u30 Z1502 30),(R (R Z5594 u56 56) u120 120),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u108 Z2467 108),Z6886,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3302⟩,⟨⟨Z911,(R (R Z4680 u56 56) u120 120),Z911,Z911⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5863 u56 56) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2627,Z7027,Z2627,Z2627⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z4124,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1137,Z5135,Z1137,Z1137⟩,⟨Z2152,(R (R Z6716 u4 4) u68 68),Z2152,Z2152⟩,⟨(R u121 Z2943 121),(R Z7335 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4312,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1377 27),Z5328,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2358,(R (R Z6801 u4 4) u68 68),Z2358,Z2358⟩,⟨Z3179,Z7663,Z3179,Z3179⟩⟩,⟨⟨(R Z774 u77 77),Z4526,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u30 Z1518 30),(R (R Z5659 u56 56) u120 120),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u57 Z2490 57),(R Z6920 u77 77),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3337⟩,⟨⟨Z931,Z4730,Z931,Z931⟩,⟨(R Z1812 u103 103),(R (R Z5984 u4 4) u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2661,Z7085,Z2661,Z2661⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z5075,Z993,Z993⟩,⟨(R u101 Z1898 101),Z6064,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),Z7149,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z459,(R (R Z4176 u56 56) u120 120),Z459,Z459⟩,⟨Z1194,(R (R Z5168 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u108 Z2203 108),(R (R Z6742 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2979 121),Z7432,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z675,Z4404,Z675,Z675⟩,⟨(R u27 Z1398 27),Z5441,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6846 u4 4) u68 68),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3245,Z7765,Z3245,Z3245⟩⟩,⟨⟨Z807,Z4586,Z807,Z807⟩,⟨(R u91 Z1590 91),(R (R Z5749 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,Z6950,Z2568,Z2568⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1037,Z5093,Z1037,Z1037⟩,⟨Z2011,Z6212,Z2011,Z2011⟩,⟨Z2806,Z7230,Z2806,Z2806⟩⟩,⟨⟨Z501,Z4222,Z501,Z501⟩,⟨Z1229,(R (R Z5188 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u108 Z2261 108),(R (R Z6761 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3076 u44 44),Z7481,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4454 u56 56) u120 120),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1430 91),(R (R Z5503 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2444,(R (R Z6871 u4 4) u68 68),Z2444,Z2444⟩,Z3274⟩,⟨⟨(R u65 Z866 65),Z4646,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,(R (R Z5834 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2588,Z7000,Z2588,Z2588⟩,Z3563⟩⟩,⟨⟨⟨Z247,Z4096,Z247,Z247⟩,⟨(R u21 Z1102 21),Z5115,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2117,Z6570,Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z7291,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4276,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1331,Z5270,Z1331,Z1331⟩,⟨(R u101 Z2307 101),(R (R Z6785 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),Z7544,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z739,(R (R Z4498 u56 56) u120 120),Z739,Z739⟩,⟨(R u30 Z1506 30),Z5606,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2471,Z6895,Z2471,Z2471⟩,(R Z3311 u120 120)⟩,⟨⟨Z918,(R (R Z4694 u56 56) u120 120),Z918,Z918⟩,⟨(R Z1759 u102 102),(R (R Z5871 u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2641,(R Z7037 u77 77),Z2641,Z2641⟩,Z3619⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4132,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z5144 u56 56) u120 120),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2157 108),(R (R Z6722 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2947 57),(R Z7356 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4332,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1381 91),Z5353,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,(R (R Z6805 u4 4) u68 68),Z2365,Z2365⟩,⟨Z3195,Z7675,Z3195,Z3195⟩⟩,⟨⟨(R u8 Z779 8),(R (R Z4538 u56 56) u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1524 30),(R (R Z5689 u56 56) u120 120),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u121 Z2525 121),(R Z6926 u77 77),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3386⟩,⟨⟨Z935,(R (R Z5008 u56 56) u120 120),Z935,Z935⟩,⟨Z1818,(R (R Z5998 u4 4) u68 68),Z1818,Z1818⟩,⟨(R Z2670 u56 56),Z7108,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1012 u4 4),Z5080,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1903 101),Z6084,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2740 101),(R Z7173 u77 77),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z478,Z4184,Z478,Z478⟩,⟨(R Z1198 u85 85),Z5175,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2222,(R (R Z6746 u4 4) u68 68),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7449,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4416,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1402 27),Z5452,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2420,(R (R Z6851 u4 4) u68 68),Z2420,Z2420⟩,⟨Z3257,Z7803,Z3257,Z3257⟩⟩,⟨⟨Z815,Z4598,Z815,Z815⟩,⟨(R u91 Z1597 91),Z5768,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,Z6972,Z2574,Z2574⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3890,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u68 68),Z5099,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z6320,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),Z7252,(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z508,(R (R Z4238 u56 56) u120 120),Z508,Z508⟩,⟨(R (R Z1250 u72 72) u120 120),Z5192,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2265 108),(R (R (R Z6769 u4 4) u68 68) u77 77),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3094 108),Z7502,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z715,Z4464,Z715,Z715⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R Z5547 u56 56) u120 120),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2451,(R (R Z6876 u4 4) u68 68),Z2451,Z2451⟩,Z3283⟩,⟨⟨Z896,(R (R Z4660 u56 56) u120 120),Z896,Z896⟩,⟨(R Z1654 u94 94),(R (R Z5847 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2592,Z7010,Z2592,Z2592⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z4104,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u30 Z1106 30),(R (R Z5123 u56 56) u120 120),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z2140 u44 44),Z6628,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2933 121),(R Z7301 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4284,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1355 u94 94),Z5296,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2325 u77 77),(R (R Z6790 u4 4) u68 68),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z3150 121),Z7565,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z758,Z4510,Z758,Z758⟩,⟨(R u30 Z1510 30),Z5636,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2475,(R Z6901 u77 77),Z2475,Z2475⟩,(R Z3315 u120 120)⟩,⟨⟨Z923,(R (R Z4712 u56 56) u120 120),Z923,Z923⟩,⟨(R Z1763 u102 102),(R (R Z5962 u4 4) u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2646,(R Z7053 u77 77),Z2646,Z2646⟩,Z3649⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4140,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u21 Z1151 21),Z5149,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2162,(R (R Z6727 u4 4) u68 68),Z2162,Z2162⟩,⟨(R u57 Z2951 57),(R Z7372 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4354 u56 56) u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1385 91),(R (R Z5399 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,(R (R Z6823 u4 4) u68 68),Z2374,Z2374⟩,⟨Z3205,Z7740,Z3205,Z3205⟩⟩,⟨⟨Z784,Z4548,Z784,Z784⟩,⟨(R u27 Z1554 27),(R (R Z5698 u56 56) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R Z6930 u77 77),Z2541,Z2541⟩,Z3413⟩,⟨⟨(R u27 Z954 27),Z5060,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1830,(R (R Z6008 u4 4) u68 68),Z1830,Z1830⟩,⟨Z2681,Z7113,Z2681,Z2681⟩,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29578 ok29578)
